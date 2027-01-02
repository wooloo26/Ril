use std::collections::BTreeSet;

use lang_source::span::{FileId, SourceFile};
use lang_syntax::{
    directive, lexer, parser,
    syntax::{Ast, Mode, Pattern, StmtId, StmtKind, TypeDefinition, Variant},
};
use serde_json::{Value, json};

use crate::{
    analysis::LspState,
    protocol::{fs_path_to_uri, span_to_file_range, uri_to_fs_path, uri_to_logical_path},
    workspace::canonicalize_uri,
};

fn parse_text_for_symbols(uri: &str, text: &str) -> Option<(SourceFile, Ast)> {
    if directive::is_suite_file(text) {
        return None;
    }
    let logical = uri_to_logical_path(uri);
    let source =
        SourceFile::from_bytes(FileId::from_path(&logical), logical, text.as_bytes()).ok()?;
    let lexed = lexer::lex_with_recovery(&source);
    let kind = parser::infer_file_kind(&source, &lexed.tokens);
    let parsed = parser::parse_with_recovery(&source, &lexed.tokens, kind);
    Some((source, parsed.ast))
}

pub(crate) fn document_symbols(state: &mut LspState, params: &Value) -> Value {
    let Some(uri) = params.pointer("/textDocument/uri").and_then(Value::as_str) else {
        return json!([]);
    };
    // Fast path 1: reuse warm AST if already cached for this document.
    if let Some(cached) = state.cache.get(uri)
        && let Some(ref ws) = cached.latest_package
        && let Some(ref typed) = cached.latest_typed
        && let Some(file) = typed.hir.files().find(|f| f.path == ws.entry_logical)
    {
        let file = file.original();
        return json!(collect_stmt_symbols(
            file.source(),
            &file.ast,
            &file.ast.items
        ));
    }
    // Fast path 2: parse-only directly from open buffer or disk (zero typechecking / package reload).
    let owned_disk;
    let text = if let Some(open) = state.documents.get(uri) {
        open.as_str()
    } else if let Some(fs_path) = uri_to_fs_path(uri)
        && fs_path.is_file()
        && let Ok(raw) = std::fs::read_to_string(&fs_path)
    {
        owned_disk = if raw.contains("\r\n") {
            raw.replace("\r\n", "\n")
        } else {
            raw
        };
        owned_disk.as_str()
    } else {
        return json!([]);
    };
    let Some((source, ast)) = parse_text_for_symbols(uri, text) else {
        return json!([]);
    };
    json!(collect_stmt_symbols(&source, &ast, &ast.items))
}

fn collect_stmt_symbols(source: &SourceFile, ast: &Ast, items: &[StmtId]) -> Vec<Value> {
    let mut out = Vec::new();
    for &stmt_id in items {
        let node = ast.stmt(stmt_id);
        let Some(full_range) = span_to_file_range(source, node.span) else {
            continue;
        };
        match &node.value.kind {
            StmtKind::Macro(definition) => {
                let selection = span_to_file_range(source, definition.name.span)
                    .unwrap_or_else(|| full_range.clone());
                out.push(json!({
                    "name": definition.name.value,
                    "detail": if definition.is_template { "quote fn" } else { "meta fn" },
                    "kind": 12,
                    "range": full_range,
                    "selectionRange": selection,
                    "children": [],
                }));
            }
            StmtKind::Function(fun) => {
                let sel =
                    span_to_file_range(source, fun.name.span).unwrap_or_else(|| full_range.clone());
                let detail = match (fun.is_meta, fun.is_with, fun.write_mode) {
                    (true, _, Mode::Shared) => "meta ^mut fn",
                    (true, _, Mode::Mut) => "meta mut fn",
                    (true, _, Mode::Ref) => "meta ref fn",
                    (true, _, _) => "meta fn",
                    (_, true, Mode::Shared) => "with ^mut fn",
                    (_, true, Mode::Mut) => "with mut fn",
                    (_, true, Mode::Ref) => "with ref fn",
                    (_, true, _) => "with fn",
                    (_, _, Mode::Shared) => "^mut fn",
                    (_, _, Mode::Mut) => "mut fn",
                    (_, _, Mode::Ref) => "ref fn",
                    _ => "fn",
                };
                out.push(json!({
                    "name": fun.name.value,
                    "detail": detail,
                    "kind": 12, // Function
                    "range": full_range,
                    "selectionRange": sel,
                    "children": []
                }));
            }
            StmtKind::Type(decl) => {
                let sel = span_to_file_range(source, decl.name.span)
                    .unwrap_or_else(|| full_range.clone());
                let (kind, children) = match &decl.definition {
                    TypeDefinition::Sum(variants) => {
                        let kids: Vec<Value> = variants
                            .iter()
                            .filter_map(|v| match v {
                                Variant::Constructor { name, .. } => {
                                    let vr = span_to_file_range(source, name.span)?;
                                    Some(json!({
                                        "name": name.value,
                                        "kind": 22, // EnumMember
                                        "range": vr,
                                        "selectionRange": vr
                                    }))
                                }
                                _ => None,
                            })
                            .collect();
                        (10, kids) // Enum
                    }
                    TypeDefinition::Data(ty_id) => {
                        let peeled = lang_hir::Program::peel_refined_ty(ast, *ty_id);
                        let kids = match &ast.ty(peeled).value {
                            lang_syntax::syntax::Type::Record { fields, .. } => fields
                                .iter()
                                .filter_map(|f| {
                                    let fr = span_to_file_range(source, f.name.span)?;
                                    Some(json!({
                                        "name": f.name.value,
                                        "kind": 8, // Field
                                        "range": fr,
                                        "selectionRange": fr
                                    }))
                                })
                                .collect(),
                            _ => Vec::new(),
                        };
                        (23, kids) // Struct
                    }
                    _ => (23, Vec::new()),
                };
                out.push(json!({
                    "name": decl.name.value,
                    "kind": kind,
                    "range": full_range,
                    "selectionRange": sel,
                    "children": children
                }));
            }
            StmtKind::Effect {
                name, operations, ..
            } => {
                let sel =
                    span_to_file_range(source, name.span).unwrap_or_else(|| full_range.clone());
                let children = collect_stmt_symbols(source, ast, operations);
                out.push(json!({
                    "name": name.value,
                    "detail": "eff",
                    "kind": 11, // Interface
                    "range": full_range,
                    "selectionRange": sel,
                    "children": children
                }));
            }
            StmtKind::EffectAlias { name, .. } => {
                let sel =
                    span_to_file_range(source, name.span).unwrap_or_else(|| full_range.clone());
                out.push(json!({
                    "name": name.value,
                    "detail": "eff alias",
                    "kind": 11, // Interface
                    "range": full_range,
                    "selectionRange": sel
                }));
            }
            StmtKind::Sub { name, items, .. } => {
                let sel =
                    span_to_file_range(source, name.span).unwrap_or_else(|| full_range.clone());
                let children = collect_stmt_symbols(source, ast, items);
                out.push(json!({
                    "name": name.value,
                    "detail": "sub",
                    "kind": 2, // Module
                    "range": full_range,
                    "selectionRange": sel,
                    "children": children
                }));
            }
            StmtKind::ForeignUse {
                name,
                target,
                items,
                ..
            } => {
                let target_name = target
                    .iter()
                    .map(|s| s.value.as_str())
                    .collect::<Vec<_>>()
                    .join("/");
                let sel =
                    span_to_file_range(source, name.span).unwrap_or_else(|| full_range.clone());
                let children = collect_stmt_symbols(source, ast, items);
                out.push(json!({
                    "name": name.value,
                    "detail": format!("ffi({target_name})"),
                    "kind": 3, // Namespace
                    "range": full_range,
                    "selectionRange": sel,
                    "children": children
                }));
            }
            StmtKind::Binding(binding) => {
                if let Pattern::Binding(_, name) = &ast.pattern(binding.pattern).value {
                    let sel =
                        span_to_file_range(source, name.span).unwrap_or_else(|| full_range.clone());
                    out.push(json!({
                        "name": name.value,
                        "detail": if binding.is_meta { "meta let" } else { "let" },
                        "kind": 14, // Constant
                        "range": full_range,
                        "selectionRange": sel
                    }));
                }
            }
            _ => {}
        }
    }
    out
}

fn collect_workspace_symbols_from_ast(
    uri: &str,
    source: &SourceFile,
    ast: &Ast,
    items: &[StmtId],
    query: &str,
    out: &mut Vec<Value>,
) {
    let matches_query = |name: &str| query.is_empty() || name.to_ascii_lowercase().contains(query);
    for &stmt_id in items {
        let node = ast.stmt(stmt_id);
        match &node.value.kind {
            StmtKind::Macro(definition) => {
                if matches_query(&definition.name.value)
                    && let Some(range) = span_to_file_range(source, definition.name.span)
                {
                    out.push(json!({
                        "name": definition.name.value,
                        "kind": 12,
                        "location": { "uri": uri, "range": range }
                    }));
                }
            }
            StmtKind::Function(fun) => {
                if matches_query(&fun.name.value)
                    && let Some(range) = span_to_file_range(source, fun.name.span)
                {
                    out.push(json!({
                        "name": fun.name.value,
                        "kind": 12,
                        "location": { "uri": uri, "range": range }
                    }));
                }
            }
            StmtKind::Type(decl) => {
                let kind = match &decl.definition {
                    TypeDefinition::Sum(_) => 10,
                    _ => 23,
                };
                if matches_query(&decl.name.value)
                    && let Some(range) = span_to_file_range(source, decl.name.span)
                {
                    out.push(json!({
                        "name": decl.name.value,
                        "kind": kind,
                        "location": { "uri": uri, "range": range }
                    }));
                }
                if let TypeDefinition::Sum(variants) = &decl.definition {
                    for variant in variants {
                        if let Variant::Constructor { name, .. } = variant
                            && matches_query(&name.value)
                            && let Some(range) = span_to_file_range(source, name.span)
                        {
                            out.push(json!({
                                "name": name.value,
                                "kind": 22,
                                "location": { "uri": uri, "range": range }
                            }));
                        }
                    }
                }
            }
            StmtKind::Effect {
                name, operations, ..
            } => {
                if matches_query(&name.value)
                    && let Some(range) = span_to_file_range(source, name.span)
                {
                    out.push(json!({
                        "name": name.value,
                        "kind": 11,
                        "location": { "uri": uri, "range": range }
                    }));
                }
                collect_workspace_symbols_from_ast(uri, source, ast, operations, query, out);
            }
            StmtKind::EffectAlias { name, .. } => {
                if matches_query(&name.value)
                    && let Some(range) = span_to_file_range(source, name.span)
                {
                    out.push(json!({
                        "name": name.value,
                        "kind": 11,
                        "location": { "uri": uri, "range": range }
                    }));
                }
            }
            StmtKind::Sub { name, items, .. } => {
                if matches_query(&name.value)
                    && let Some(range) = span_to_file_range(source, name.span)
                {
                    out.push(json!({
                        "name": name.value,
                        "kind": 2,
                        "location": { "uri": uri, "range": range }
                    }));
                }
                collect_workspace_symbols_from_ast(uri, source, ast, items, query, out);
            }
            StmtKind::ForeignUse { name, items, .. } => {
                if matches_query(&name.value)
                    && let Some(range) = span_to_file_range(source, name.span)
                {
                    out.push(json!({
                        "name": name.value,
                        "kind": 3,
                        "location": { "uri": uri, "range": range }
                    }));
                }
                collect_workspace_symbols_from_ast(uri, source, ast, items, query, out);
            }
            StmtKind::Binding(binding) => {
                if let Pattern::Binding(_, name) = &ast.pattern(binding.pattern).value
                    && matches_query(&name.value)
                    && let Some(range) = span_to_file_range(source, name.span)
                {
                    out.push(json!({
                        "name": name.value,
                        "kind": 14,
                        "location": { "uri": uri, "range": range }
                    }));
                }
            }
            _ => {}
        }
    }
}

pub(crate) fn workspace_symbols(state: &mut LspState, params: &Value) -> Value {
    let query = params
        .get("query")
        .and_then(Value::as_str)
        .unwrap_or("")
        .to_ascii_lowercase();

    let mut out = Vec::new();
    let mut visited_canon = BTreeSet::new();

    // 1. Scan all open documents first (preferring live buffers and warm AST caches).
    for (uri, text) in &state.documents {
        visited_canon.insert(canonicalize_uri(uri));
        if let Some(cached) = state.cache.get(uri)
            && let Some(ref ws) = cached.latest_package
            && let Some(ref typed) = cached.latest_typed
            && let Some(file) = typed.hir.files().find(|f| f.path == ws.entry_logical)
        {
            let file = file.original();
            collect_workspace_symbols_from_ast(
                uri,
                file.source(),
                &file.ast,
                &file.ast.items,
                &query,
                &mut out,
            );
            continue;
        }
        if let Some((source, ast)) = parse_text_for_symbols(uri, text) {
            collect_workspace_symbols_from_ast(uri, &source, &ast, &ast.items, &query, &mut out);
        }
    }

    // 2. Scan unopened `.ril` files across `workspace_root` (parse-only, skipping suite files).
    if let Some(root) = state.workspace_root.as_deref()
        && let Ok(files) = lang_driver::collect_ril_files_checked(&[root.to_path_buf()], &[])
    {
        for path in files {
            let canon = path.canonicalize().unwrap_or(path);
            let uri = fs_path_to_uri(&canon);
            if !visited_canon.insert(uri.clone()) {
                continue;
            }
            let Ok(raw) = std::fs::read_to_string(&canon) else {
                continue;
            };
            let text = if raw.contains("\r\n") {
                raw.replace("\r\n", "\n")
            } else {
                raw
            };
            if let Some((source, ast)) = parse_text_for_symbols(&uri, &text) {
                collect_workspace_symbols_from_ast(
                    &uri, &source, &ast, &ast.items, &query, &mut out,
                );
            }
        }
    }

    json!(out)
}
