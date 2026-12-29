//! Lua parser plugin — full-parse mode.
//!
//! Handles `.lua` files.
//! The plugin parses source with Tree-sitter inside Rust/Wasm.

use intentumdiff_plugin_sdk::{
    cst::CstNode,
    hash::structural_hash_with_memo,
    tree::{SemanticNode, SemanticNodeBuilder},
};

wit_bindgen::generate!({
    path: "wit/plugin.wit",
    world: "parser-plugin",
});

use crate::exports::intentdiff::plugin::parser::ExamplePair;
use crate::exports::intentdiff::plugin::parser::Guest;
use crate::exports::intentdiff::plugin::parser::LanguageInfoRecord;
use crate::exports::intentdiff::plugin::parser::ParserMode;

const PLUGIN_METADATA: &str = include_str!("../plugin_metadata.info");

fn language_info_for(ids: Vec<String>) -> Vec<LanguageInfoRecord> {
    let metadata = intentumdiff_plugin_sdk::metadata::parse_plugin_metadata(PLUGIN_METADATA);
    ids.into_iter()
        .map(|language_id| {
            let info = metadata.language_or_default(&language_id);
            LanguageInfoRecord {
                language_id: info.language_id,
                language_name: info.language_name,
                language_short_name: info.language_short_name,
                monaco_language: info.monaco_language,
                default_filename: info.default_filename,
                language_file_extensions: info.language_file_extensions,
                author: metadata.author().to_string(),
                plugin_version: metadata.plugin_version().to_string(),
                last_updated: metadata.last_updated().to_string(),
            }
        })
        .collect()
}
struct LuaParser;

const TRIVIA: &[&str] = &["comment", "whitespace"];

const SEMANTIC_TYPES: &[&str] = &[
    // Root
    "chunk",
    // Function definitions
    "function_declaration",
    "local_function",
    "function_definition",
    "method_index_expression",
    // Required for Rust's scoped RENAME_VARIABLE promoter to recognise
    // parameter binders; pruning the grammar's `parameters` node lets
    // same-named identifier leaves escape their lexical signature scope.
    "parameters",
    // Variables / assignments
    "variable_list",
    "assignment_statement",
    "local_variable_declaration",
    // Statements
    "if_statement",
    "elseif_clause",
    "else_clause",
    "while_statement",
    "repeat_statement",
    "for_statement",
    "for_in_statement",
    "return_statement",
    "break_statement",
    "goto_statement",
    "label_statement",
    // Expressions
    "function_call",
    "method_call",
    "dot_index_expression",
    "bracket_index_expression",
    "binary_expression",
    "unary_expression",
    // Lua operators are ANONYMOUS tree-sitter children. The shared named-only
    // CST converter omits them; retain explicit spanned tokens to avoid
    // + -> - and similar behavioral changes hashing as style.
    "operator",
    "vararg_expression",
    "table_constructor",
    "string",
    "number",
    "true",
    "false",
    "nil",
    "identifier",
];

fn is_semantic(node_type: &str) -> bool {
    SEMANTIC_TYPES.contains(&node_type)
}

fn source_span<'a>(source: &'a str, node: &CstNode) -> &'a str {
    let Some(line) = source.lines().nth(node.start_line as usize) else {
        return "";
    };
    let start = node.start_col as usize;
    let end = if node.start_line == node.end_line {
        node.end_col as usize
    } else {
        line.len()
    };
    line.get(start..end).unwrap_or("")
}

fn label_for(node: &CstNode, source: &str) -> String {
    if node.is_leaf() {
        return node.text_or_empty().to_string();
    }
    // Literal containers label with their captured source text (SDK-shared, issue #47).
    if let Some(label) = intentumdiff_plugin_sdk::ts_convert::literal_label(node) {
        return label;
    }
    match node.node_type.as_str() {
        "function_declaration" | "local_function" => {
            // tree-sitter-lua aliases local/global declarations to the same named
            // node and does not expose the anonymous `local` token as a CST child.
            // Use the declaration's source span to retain that semantic modifier.
            // A declaration starts with `local` or `function`; what is between the two is layout.
            let is_local = source_span(source, node).trim_start().starts_with("local");
            for child in &node.children {
                if child.node_type == "identifier" || child.node_type == "name" {
                    let name = child.text_or_empty();
                    return if is_local {
                        format!("local {name}")
                    } else {
                        name.to_string()
                    };
                }
            }
        }
        "assignment_statement" => {
            // First variable in the variable list
            for child in &node.children {
                if child.node_type == "variable_list" {
                    if let Some(first) = child.children.first() {
                        return first.text_or_empty().to_string();
                    }
                }
                if child.node_type == "identifier" {
                    return child.text_or_empty().to_string();
                }
            }
        }
        "local_variable_declaration" => {
            for child in &node.children {
                if child.node_type == "identifier" || child.node_type == "name_list" {
                    return child.text_or_empty().to_string();
                }
            }
        }
        "function_call" | "method_call" => {
            for child in &node.children {
                if child.node_type == "identifier"
                    || child.node_type == "dot_index_expression"
                    || child.node_type == "method_index_expression"
                {
                    return child.text_or_empty().to_string();
                }
            }
        }
        "dot_index_expression" | "method_index_expression" => {
            // table.field — use last identifier
            let ids: Vec<&CstNode> = node
                .children
                .iter()
                .filter(|c| c.node_type == "identifier")
                .collect();
            if let Some(last) = ids.last() {
                return last.text_or_empty().to_string();
            }
        }
        _ => {}
    }
    for child in &node.children {
        if child.node_type == "identifier" {
            return child.text_or_empty().to_string();
        }
    }
    node.node_type.clone()
}

fn is_class_like(_node_type: &str) -> bool {
    false // Lua has no built-in class syntax
}

fn is_method_like(node_type: &str) -> bool {
    matches!(
        node_type,
        "function_declaration" | "local_function" | "function_definition"
    )
}

/// Separate a Lua function's declared name from its lexical `local` modifier.
/// The grammar aliases local and global declarations to function_declaration,
/// without exposing the anonymous modifier token as a CST child. Keeping
/// "local add" in the function label breaks stable entity anchoring and makes
/// scoped parameter edits look like unrelated function deletion/addition.
/// An explicit modifier child preserves this meaningful source change with
/// its own precise span, while the callable label remains "add".
///
/// Rehash affected ancestors: the synthetic child was not in the CST hashes
/// returned by the shared converter and must not be silently style-only.
fn retain_local_function_modifier(node: &mut SemanticNode) -> bool {
    let mut changed = false;
    for child in &mut node.children {
        changed |= retain_local_function_modifier(child);
    }

    if matches!(node.node_type.as_str(), "function_declaration" | "local_function") {
        if let Some(name) = node.label.strip_prefix("local ") {
            let name = name.to_string();
            // Ids count the comments too, which are not in `children`: with one in the body,
            // `children.len()` is the number of a node that is already there.
            let last = node.children.last().and_then(|child| child.id.rsplit('.').next());
            let index = last.and_then(|n| n.parse::<usize>().ok()).map_or(0, |n| n + 1);
            let modifier = SemanticNodeBuilder::new(
                format!("{}.{index}", node.id),
                "declaration_modifier",
                "local",
                node.position.start_line,
                node.position.start_col,
                node.position.start_line,
                node.position.start_col + 5,
                "",
            )
            .build();
            node.label = name;
            node.children.push(modifier);
            changed = true;
        }
    }

    if changed {
        // Keep the ORIGINAL full-CST digest in the new hash input. Computing
        // only from pruned semantic children could erase operator/keyword
        // changes that the CST preserved, incorrectly reporting style-only.
        // This also incorporates the explicit scope modifier and child hashes.
        let source_cst_hash = node.structural_hash.clone();
        node.structural_hash = SemanticNodeBuilder::new(
            node.id.clone(),
            node.node_type.clone(),
            format!("{}|source_cst_hash={source_cst_hash}", node.label),
            node.position.start_line,
            node.position.start_col,
            node.position.end_line,
            node.position.end_col,
            "",
        )
        .children(node.children.clone())
        .build()
        .structural_hash;
    }
    changed
}

fn convert(
    node: &CstNode,
    source: &str,
    id_prefix: &str,
    parent_class: Option<&str>,
    memo: &mut std::collections::HashMap<usize, String>,
) -> Option<SemanticNode> {
    // Lua threads no class context and sets no parent_type.
    let mut semantic = convert_semantic_classed(
        node,
        id_prefix,
        parent_class,
        memo,
        &|t| TRIVIA.contains(&t),
        &is_semantic,
        &|_| false,
        &|_| false,
        &|node| label_for(node, source),
    )?;
    retain_local_function_modifier(&mut semantic);
    Some(semantic)
}



use intentumdiff_plugin_sdk::ts_convert::{convert_semantic_classed, node_to_cst};

/// Retain Lua operator tokens excluded by the shared named-only CST converter.
/// This augments its output rather than copying its general conversion rules.
/// The source token is a semantic leaf with its true 0-based span; the original
/// named-child positions/IDs remain unchanged across identical edit shapes.
fn retain_lua_operator_tokens(cst: &mut CstNode, node: tree_sitter::Node<'_>, source: &[u8]) {
    let expression = matches!(node.kind(), "binary_expression" | "unary_expression");
    let mut named_index = 0;
    for i in 0..node.child_count() {
        let Some(child) = node.child(i) else {
            continue;
        };
        if child.is_named() {
            retain_lua_operator_tokens(&mut cst.children[named_index], child, source);
            named_index += 1;
            continue;
        }
        // Only genuine expression operators, never punctuation/keywords used
        // to delimit declarations, calls or tables.
        if expression && matches!(
            child.kind(),
            "+" | "-" | "*" | "/" | "//" | "%" | "^"
                | "==" | "~=" | "<" | ">" | "<=" | ">="
                | "and" | "or" | "not" | "#" | "~" | "&" | "|"
                | "<<" | ">>" | ".."
        ) {
            cst.children.push(CstNode {
                node_type: "operator".to_string(),
                named: false,
                text: Some(child.utf8_text(source).unwrap_or(child.kind()).to_string()),
                start_line: child.start_position().row as u32,
                start_col: child.start_position().column as u32,
                end_line: child.end_position().row as u32,
                end_col: child.end_position().column as u32,
                children: Vec::new(),
            });
        }
    }
}

/// Deepest tree-sitter tree the recursive CST conversion will walk. Some inputs nest one
/// level per character or line (`[[[[`, `((((`), and a few thousand levels overflow the
/// stack, which in the Wasm sandbox is a trap rather than an error. In the sandbox the stack
/// holds about 800 levels, so this leaves half of it free.
const MAX_TREE_DEPTH: usize = 400;

/// Deepest JSON nesting of the output: two levels for each node of the deepest tree. The engine
/// reads far deeper ones and cuts them itself (core #428). Before that it read 128 levels, and a
/// file nested deeper was refused either way.
const MAX_OUTPUT_JSON_DEPTH: usize = 2 * MAX_TREE_DEPTH + 2;

/// The same limit for a file with syntax errors, where deep nesting is mostly the grammar's
/// recovery and not something the author wrote. It is the depth every JSON reader takes, and
/// the depth the SDK's hostile-input check reads.
const MAX_BROKEN_JSON_DEPTH: usize = 128;

fn error_envelope(message: &str) -> String {
    serde_json::json!({ "error": message }).to_string()
}

/// Depth of the tree-sitter tree, measured without recursion.
fn tree_depth(root: tree_sitter::Node<'_>) -> usize {
    let mut cursor = root.walk();
    let (mut depth, mut max) = (1usize, 1usize);
    loop {
        if cursor.goto_first_child() {
            depth += 1;
            max = max.max(depth);
            continue;
        }
        loop {
            if cursor.goto_next_sibling() {
                break;
            }
            if !cursor.goto_parent() {
                return max;
            }
            depth -= 1;
        }
    }
}

/// Nesting depth of serialised JSON (strings skipped).
fn json_depth(text: &str) -> usize {
    let (mut depth, mut max, mut in_string, mut escaped) = (0usize, 0usize, false, false);
    for byte in text.bytes() {
        if in_string {
            match byte {
                _ if escaped => escaped = false,
                b'\\' => escaped = true,
                b'"' => in_string = false,
                _ => {}
            }
        } else {
            match byte {
                b'"' => in_string = true,
                b'[' | b'{' => {
                    depth += 1;
                    max = max.max(depth);
                }
                b']' | b'}' => depth = depth.saturating_sub(1),
                _ => {}
            }
        }
    }
    max
}

fn bounded_output(json: String, has_errors: bool) -> String {
    let limit = if has_errors { MAX_BROKEN_JSON_DEPTH } else { MAX_OUTPUT_JSON_DEPTH };
    let depth = json_depth(&json);
    if depth > limit {
        return error_envelope(&format!(
            "Lua semantic tree nests {depth} JSON levels deep (limit {limit})"
        ));
    }
    json
}

/// The syntax tree, and whether the grammar found errors in the file.
fn parse_source(source: &str) -> Result<(CstNode, bool), String> {
    let mut parser = tree_sitter::Parser::new();
    let lang = tree_sitter_lua::LANGUAGE.into();
    parser
        .set_language(&lang)
        .map_err(|_| "Failed to load lua grammar".to_string())?;
    let tree = parser
        .parse(source, None)
        .ok_or_else(|| "Parse failed".to_string())?;
    let depth = tree_depth(tree.root_node());
    if depth > MAX_TREE_DEPTH {
        return Err(format!("Lua syntax tree nests {depth} levels deep (limit {MAX_TREE_DEPTH})"));
    }
    let mut cst = node_to_cst(tree.root_node(), source.as_bytes());
    retain_lua_operator_tokens(&mut cst, tree.root_node(), source.as_bytes());
    Ok((cst, tree.root_node().has_error()))
}

fn process_impl(source: &str) -> String {
    let (root, has_errors) = match parse_source(source) {
        Ok(n) => n,
        Err(e) => return error_envelope(&e),
    };
    let mut memo: std::collections::HashMap<usize, String> = std::collections::HashMap::new();
    let sem = match convert(&root, source, "0", None, &mut memo) {
        Some(n) => n,
        None => return r#"{"error":"Empty semantic tree"}"#.to_string(),
    };
    match serde_json::to_string(&sem) {
        Ok(s) => bounded_output(s, has_errors),
        Err(e) => format!(r#"{{"error":"Serialisation error: {}"}}"#, e),
    }
}

impl Guest for LuaParser {
    fn get_parser_mode() -> ParserMode {
        ParserMode::FullParse
    }
    fn grammar_id() -> String {
        "lua".to_string()
    }
    fn detect_language(filename: String, _content: String) -> String {
        if filename.to_lowercase().ends_with(".lua") {
            return "lua".to_string();
        }
        String::new()
    }
    fn preprocess_source(source: String) -> String {
        source
    }
    fn example(_language: String) -> ExamplePair {
        ExamplePair {
            old: "function greet(name)\n    print(\"Hello, \" .. name)\nend\n\nfunction add(a, b)\n    return a + b\nend\n".to_string(),
            new: "local function greet(name)\n    print(string.format(\"Hello, %s!\", name))\nend\n\nlocal function add(x, y)\n    return x + y\nend\n\nlocal function multiply(x, y)\n    return x * y\nend\n".to_string(),
        }
    }
    fn process(input: String, _language: String, _filename: String) -> String {
        process_impl(&input)
    }
    fn trivia_node_types() -> Vec<String> {
        TRIVIA.iter().map(|s| s.to_string()).collect()
    }
    fn language_ids() -> Vec<String> {
        vec!["lua".to_string()]
    }
    fn language_info() -> Vec<LanguageInfoRecord> {
        language_info_for(Self::language_ids())
    }
    fn priority() -> i32 {
        0
    }
}

export!(LuaParser);

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    fn compliance_process(source: &str) -> String {
        LuaParser::process(source.to_string(), "lua".to_string(), String::new())
    }

    fn compliance_detect(filename: &str, content: &str) -> String {
        LuaParser::detect_language(filename.to_string(), content.to_string())
    }

    intentumdiff_plugin_sdk::plugin_compliance_tests! {
        process: compliance_process,
        detect_fn: compliance_detect,
        detect_cases: [
            ("code.lua", "", "lua"),
            ("notes.unrecognised-extension", "", ""),
        ],
        grammar_id: "lua",
        language_ids: ["lua"],
        samples: [
            &LuaParser::example("lua".to_string()).old,
            &LuaParser::example("lua".to_string()).new,
        ],
        exported_grammar_id: LuaParser::grammar_id,
        exported_language_ids: LuaParser::language_ids,
    }
    use crate::exports::intentdiff::plugin::parser::Guest;
    use intentumdiff_plugin_sdk::testing as t;

    #[test]
    fn grammar_id_nonempty() {
        assert!(!LuaParser::grammar_id().is_empty());
    }

    #[test]
    fn language_ids_contain_grammar_id() {
        let gid = LuaParser::grammar_id();
        let ids = LuaParser::language_ids();
        assert!(
            ids.contains(&gid),
            "language_ids {:?} must contain {:?}",
            ids,
            gid
        );
    }

    #[test]
    fn detect_language_known_ext() {
        let r = LuaParser::detect_language("test.lua".to_string(), "".to_string());
        assert_eq!(r.as_str(), "lua");
    }

    #[test]
    fn detect_language_unknown_ext() {
        let r =
            LuaParser::detect_language("test.xyz_notareal_ext_9z8y".to_string(), "".to_string());
        assert_eq!(r.as_str(), "");
    }

    #[test]
    fn parser_mode_is_full_parse() {
        assert!(matches!(
            LuaParser::get_parser_mode(),
            ParserMode::FullParse
        ));
    }

    #[test]
    fn process_impl_accepts_raw_example_source() {
        let example = LuaParser::example(LuaParser::grammar_id());
        let out = process_impl(&example.old);
        t::assert_valid_json(&out, "process(raw example)");
        assert!(!out.contains("\"error\""), "{out}");
    }
    #[test]
    fn space_between_local_and_function_is_layout() {
        fn shape(node: &serde_json::Value) -> serde_json::Value {
            let children = node["children"].as_array().into_iter().flatten().map(shape);
            serde_json::json!([node["node_type"], node["label"], node["structural_hash"], children.collect::<Vec<_>>()])
        }
        let shape_of = |source: &str| shape(&serde_json::from_str(&process_impl(source)).unwrap());
        let one = shape_of("local function add(x, y)\n    return x + y\nend\n");
        for gap in ["  ", "\t", "\n"] {
            let source = format!("local{gap}function add(x, y)\n    return x + y\nend\n");
            assert_eq!(shape_of(&source), one, "{gap:?}");
        }
        assert_ne!(shape_of("function add(x, y)\n    return x + y\nend\n"), one, "local is not layout");
    }
    #[test]
    fn local_function_modifier_changes_semantic_tree() {
        let before = "function greet(name)\n    print(\"Hello, \" .. name)\nend\n";
        let after = "local function greet(name)\n    print(\"Hello, \" .. name)\nend\n";

        let before_tree = process_impl(before);
        let after_tree = process_impl(after);

        t::assert_valid_json(&before_tree, "global function");
        t::assert_valid_json(&after_tree, "local function");
        assert_ne!(before_tree, after_tree, "local modifier must be semantic");

        fn declaration<'a>(tree: &'a serde_json::Value, label: &str) -> Option<&'a serde_json::Value> {
            if matches!(
                tree.get("node_type").and_then(|v| v.as_str()),
                Some("function_declaration" | "local_function")
            ) && tree.get("label").and_then(|v| v.as_str()) == Some(label)
            {
                return Some(tree);
            }
            tree.get("children")
                .and_then(|v| v.as_array())
                .and_then(|children| children.iter().find_map(|child| declaration(child, label)))
        }

        let global: serde_json::Value = serde_json::from_str(&before_tree).unwrap();
        let local: serde_json::Value = serde_json::from_str(&after_tree).unwrap();
        let global_fn = declaration(&global, "greet").expect("global callable name");
        let local_fn = declaration(&local, "greet").expect("local callable has SAME name");

        let modifiers: Vec<&serde_json::Value> = local_fn["children"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|child| child["node_type"] == "declaration_modifier")
            .collect();
        assert_eq!(modifiers.len(), 1, "local scope must not be discarded");
        assert_eq!(modifiers[0]["label"], "local");
        assert_eq!(modifiers[0]["position"]["start_line"], 0);
        assert_eq!(modifiers[0]["position"]["start_col"], 0);
        assert_eq!(modifiers[0]["position"]["end_line"], 0);
        assert_eq!(modifiers[0]["position"]["end_col"], 5);
        assert!(
            global_fn["children"].as_array().unwrap().iter()
                .all(|child| child["node_type"] != "declaration_modifier"),
            "global form must not acquire local scope"
        );
        assert_ne!(
            global_fn["structural_hash"], local_fn["structural_hash"],
            "scope modifier must affect semantic structural hash"
        );
    }

    /// The host refuses a tree in which two nodes have one id, so the file could not be read.
    #[test]
    fn a_comment_in_a_local_function_gives_no_duplicate_id() {
        let source = "local function f(a)\n  -- one\n  return a\nend\nlocal function g() end\nlocal function h()\n  -- only\nend\n";
        let tree: serde_json::Value = serde_json::from_str(&process_impl(source)).unwrap();
        fn ids(node: &serde_json::Value, out: &mut Vec<String>) {
            out.push(node["id"].as_str().unwrap().to_string());
            for child in node["children"].as_array().into_iter().flatten() {
                ids(child, out);
            }
        }
        let mut all = Vec::new();
        ids(&tree, &mut all);
        let count = all.len();
        all.sort();
        all.dedup();
        assert_eq!(all.len(), count);
    }

    #[test]
    fn param_rename_and_local_scope_keep_stable_callable_name() {
        let before = process_impl("function add(a, b)\n    return a + b\nend\n");
        let after = process_impl("local function add(x, y)\n    return x + y\nend\n");
        t::assert_valid_json(&before, "global add");
        t::assert_valid_json(&after, "local add with renamed parameters");
        let old: serde_json::Value = serde_json::from_str(&before).unwrap();
        let new: serde_json::Value = serde_json::from_str(&after).unwrap();
        fn callable(tree: &serde_json::Value) -> Option<&serde_json::Value> {
            if tree["node_type"] == "function_declaration" && tree["label"] == "add" {
                return Some(tree);
            }
            tree.get("children").and_then(|v| v.as_array())
                .and_then(|children| children.iter().find_map(callable))
        }
        let old_fn = callable(&old).expect("original callable add");
        let new_fn = callable(&new).expect("continuing callable add");
        fn params(tree: &serde_json::Value) -> Option<&serde_json::Value> {
            if tree["node_type"] == "parameters" {
                return Some(tree);
            }
            tree.get("children").and_then(|v| v.as_array())
                .and_then(|children| children.iter().find_map(params))
        }
        // The Rust rename promoter requires an actual parameter-list ancestor.
        // Matching function names alone is not enough if this CST node is pruned.
        let old_params = params(old_fn).expect("old grammar parameters scope");
        let new_params = params(new_fn).expect("new grammar parameters scope");
        let identifiers = |node: &serde_json::Value| -> Vec<(String, u64)> {
            node["children"].as_array().unwrap().iter()
                .filter(|child| child["node_type"] == "identifier")
                .map(|child| (
                    child["label"].as_str().unwrap().to_owned(),
                    child["position"]["start_col"].as_u64().unwrap()
                ))
                .collect()
        };
        assert_eq!(identifiers(old_params), vec![("a".to_owned(), 13), ("b".to_owned(), 16)]);
        assert_eq!(identifiers(new_params), vec![("x".to_owned(), 19), ("y".to_owned(), 22)]);
        assert_ne!(old_fn["structural_hash"], new_fn["structural_hash"]);
        assert!(new_fn["children"].as_array().unwrap().iter().any(
            |child| child["node_type"] == "declaration_modifier" && child["label"] == "local"
        ));
    }

    #[test]
    fn local_function_operator_only_edit_preserves_full_cst_hash_evidence() {
        let plus = process_impl("local function add(a, b)\n    return a + b\nend\n");
        let minus = process_impl("local function add(a, b)\n    return a - b\nend\n");
        t::assert_valid_json(&plus, "local addition");
        t::assert_valid_json(&minus, "local subtraction");
        let before: serde_json::Value = serde_json::from_str(&plus).unwrap();
        let after: serde_json::Value = serde_json::from_str(&minus).unwrap();
        fn operators(tree: &serde_json::Value, out: &mut Vec<(String, u64, u64)>) {
            if tree["node_type"] == "operator" {
                out.push((
                    tree["label"].as_str().unwrap().to_string(),
                    tree["position"]["start_line"].as_u64().unwrap(),
                    tree["position"]["start_col"].as_u64().unwrap(),
                ));
            }
            if let Some(children) = tree.get("children").and_then(|v| v.as_array()) {
                for child in children {
                    operators(child, out);
                }
            }
        }
        let mut old_ops = Vec::new();
        let mut new_ops = Vec::new();
        operators(&before, &mut old_ops);
        operators(&after, &mut new_ops);
        assert_eq!(old_ops, vec![("+".to_string(), 1, 13)]);
        assert_eq!(new_ops, vec![("-".to_string(), 1, 13)]);
        assert_ne!(
            before["structural_hash"], after["structural_hash"],
            "a meaningful operator-only edit under a local declaration must not hash as style"
        );
    }

    #[test]
    fn process_impl_empty_returns_valid_json() {
        let out = process_impl("");
        t::assert_valid_json(&out, "process(empty)");
    }

    #[test]
    fn process_impl_whitespace_returns_valid_json() {
        let out = process_impl("   \n  ");
        t::assert_valid_json(&out, "process(whitespace)");
    }
}

#[cfg(test)]
mod depth_limit_tests {
    use super::*;

    fn error_of(out: &str) -> Option<String> {
        // A tree can nest deeper than serde_json reads by default; an envelope never does.
        if !out.starts_with("{\"error\"") {
            return None;
        }
        let v: serde_json::Value = serde_json::from_str(out).expect("valid JSON");
        v.get("error").and_then(|e| e.as_str()).map(str::to_string)
    }

    #[test]
    fn deeply_nested_input_is_an_error_not_a_stack_overflow() {
        for input in ["[".repeat(5_000), "(".repeat(5_000), "{".repeat(5_000), "- ".repeat(5_000), "x\n".repeat(5_000)] {
            let out = process_impl(&input);
            serde_json::from_str::<serde_json::Value>(&out).expect("valid JSON");
        }
        for (open, close) in [("[", "]"), ("(", ")"), ("{", "}")] {
            let balanced = format!("{}{}", open.repeat(5_000), close.repeat(5_000));
            let out = process_impl(&balanced);
            assert!(json_depth(&out) <= MAX_OUTPUT_JSON_DEPTH, "{open}: depth {}", json_depth(&out));
            if let Some(message) = error_of(&out) {
                assert!(!message.is_empty());
            }
        }
    }

    #[test]
    fn long_chains_and_sums_are_read() {
        for (shape, expression) in [
            ("sum", vec!["1"; 151].join(" + ")),
            ("chain", format!("q{}", ".f(1)".repeat(70))),
            ("calls", format!("{}1{}", "f(".repeat(70), ")".repeat(70))),
        ] {
            let source = format!("local x = {}\n", expression);
            let out = process_impl(&source);
            assert_eq!(error_of(&out), None, "{shape}");
            assert!(json_depth(&out) > 128, "{shape}: depth {}", json_depth(&out));
        }
    }

    #[test]
    fn a_broken_file_keeps_the_depth_every_reader_takes() {
        let input = format!("{}{}", "(".repeat(256), ")".repeat(256));
        let out = process_impl(&input);
        assert!(json_depth(&out) <= MAX_BROKEN_JSON_DEPTH, "depth {}", json_depth(&out));
    }

    #[test]
    fn a_tree_past_the_limit_is_an_error() {
        let source = format!("local x = {}\n", vec!["1"; 2 * MAX_TREE_DEPTH].join(" + "));
        let out = process_impl(&source);
        assert!(error_of(&out).is_some_and(|message| !message.is_empty()));
    }

    #[test]
    fn output_the_host_cannot_read_is_an_error_envelope() {
        let input = format!("{}{}", "[{".repeat(128), "}]".repeat(128));
        let out = process_impl(&input);
        assert!(json_depth(&out) <= MAX_OUTPUT_JSON_DEPTH, "depth {}", json_depth(&out));
    }

    #[test]
    fn json_depth_skips_strings() {
        assert_eq!(json_depth(r#"{"a":["[[[{"]}"#), 2);
        assert_eq!(json_depth(r#"{"a":"\"[["}"#), 1);
    }
}
