use std::collections::{BTreeMap, BTreeSet};

use lang_hir::{DefinitionId, DefinitionKind};
use lang_source::span::{FileId, Span};
use lang_ty::TypedProgram;
use serde_json::{Value, json};

use crate::{
    analysis::LspState,
    macros,
    protocol::{authored_range, extract_position, line_col_to_offset, span_to_file_range},
    workspace::{WorkspacePackage, canonicalize_uri, logical_path_to_uri},
};

pub(crate) fn definition(state: &mut LspState, params: &Value) -> Option<Value> {
    let (uri, line, character) = extract_position(params)?;
    let text = state.documents.get(uri)?.clone();
    let offset = line_col_to_offset(&text, line, character)?;
    let (ws, typed) = state.best_typed(uri)?;
    let file = typed.hir.files().find(|f| f.path == ws.entry_logical)?;
    let file_id = file.id;
    if file.original().source_text() == text
        && let Some((declaration, _)) = macros::resolved(&typed.hir, file, offset)
    {
        let name = declaration.definition.name.span;
        let target = typed.hir.file(name.file).original();
        let range = span_to_file_range(target.source(), name)?;
        let target_uri =
            logical_path_to_uri(state.workspace_root.as_deref(), &ws, &target.path, uri);
        return Some(json!({ "uri": target_uri, "range": range }));
    }

    let offset = file.expanded_offset(offset)?;
    // 0. If cursor is on the path argument of `Meta::embed_text("assets/...")` or
    //    `Meta::embed_bytes("assets/...")`, jump directly to the embedded resource file on disk.
    for (&path_span, (norm_rel, _)) in &typed.staging.embedded_resources {
        if path_span.file == file_id
            && offset >= path_span.start
            && offset <= path_span.end
            && !norm_rel.starts_with("blob:")
            && let Some(fs_path) = crate::protocol::uri_to_fs_path(uri)
            && let Some((manifest_dir, _)) = lang_driver::find_manifest_for(&fs_path)
        {
            let target = manifest_dir.join(norm_rel);
            let canon = target.canonicalize().unwrap_or(target);
            let target_uri = crate::protocol::fs_path_to_uri(&canon);
            return Some(json!({
                "uri": target_uri,
                "range": {
                    "start": { "line": 0, "character": 0 },
                    "end": { "line": 0, "character": 0 }
                }
            }));
        }
    }

    let res = typed
        .hir
        .resolutions()
        .filter(|(span, _)| span.file == file_id && offset >= span.start && offset <= span.end)
        .min_by_key(|(span, _)| span.end.saturating_sub(span.start))
        .map(|(_, r)| *r)?;

    if let Some(target_id) = res.definition() {
        let def = typed.hir.definition(target_id);
        if def.name.span.file == FileId::BUILTIN {
            return None;
        }
        let target_file = typed.hir.file(def.name.span.file);
        let range = authored_range(target_file, def.name.span)?;
        let target_uri =
            logical_path_to_uri(state.workspace_root.as_deref(), &ws, &target_file.path, uri);
        return Some(json!({ "uri": target_uri, "range": range }));
    }

    if let Some(mod_scope) = res.module() {
        let target_file_id = typed.hir.scope_file(mod_scope);
        if target_file_id == FileId::BUILTIN {
            return None;
        }
        let target_file = typed.hir.file(target_file_id);
        let target_uri =
            logical_path_to_uri(state.workspace_root.as_deref(), &ws, &target_file.path, uri);
        return Some(json!({
            "uri": target_uri,
            "range": {
                "start": { "line": 0, "character": 0 },
                "end": { "line": 0, "character": 0 }
            }
        }));
    }

    None
}

pub(crate) fn references(state: &mut LspState, params: &Value) -> Value {
    let Some((uri, line, character)) = extract_position(params) else {
        return json!([]);
    };
    let include_decl = params
        .pointer("/context/includeDeclaration")
        .and_then(Value::as_bool)
        .unwrap_or(true);
    let Some(text) = state.documents.get(uri).cloned() else {
        return json!([]);
    };
    let Some(offset) = line_col_to_offset(&text, line, character) else {
        return json!([]);
    };
    let Some((ws, typed)) = state.best_typed(uri) else {
        return json!([]);
    };
    let Some(file) = typed.hir.files().find(|f| f.path == ws.entry_logical) else {
        return json!([]);
    };
    if file.original().source_text() == text
        && let Some((declaration, _)) = macros::resolved(&typed.hir, file, offset)
    {
        let locations = macro_locations(
            state,
            &ws,
            &typed,
            uri,
            declaration.definition.name.span,
            include_decl,
            None,
        );
        return json!(
            locations
                .into_iter()
                .flatten()
                .map(|(uri, range)| json!({"uri":uri, "range":range}))
                .collect::<Vec<_>>()
        );
    }
    let Some(offset) = file.expanded_offset(offset) else {
        return json!([]);
    };
    let Some(target_id) = symbol_under_cursor(&typed, file.id, offset) else {
        return json!([]);
    };

    let mut seen_locs: BTreeSet<(String, usize, usize)> = BTreeSet::new();
    let mut locations: Vec<Value> = Vec::new();
    for span in collect_symbol_spans(&typed, target_id, include_decl) {
        let f = typed.hir.file(span.file);
        if let Some(range) = authored_range(f, span) {
            let target_uri =
                logical_path_to_uri(state.workspace_root.as_deref(), &ws, &f.path, uri);
            if seen_locs.insert((canonicalize_uri(&target_uri), span.start, span.end)) {
                locations.push(json!({ "uri": target_uri, "range": range }));
            }
        }
    }

    // Search downstream workspace importers for cross-file references matching the target
    // definition's canonical `(uri, start, end)` (immune to cross-mount FileId differences).
    if let Some((def_uri, def_start, def_end)) =
        canonical_def_key(state, &ws, &typed, target_id, uri)
    {
        let loaded_uris: BTreeSet<String> = ws
            .logical_to_uri
            .values()
            .map(|u| canonicalize_uri(u))
            .collect();
        let candidates = state.dep_graph.downstream_candidates(
            state.workspace_root.as_deref(),
            ws.package_dir.as_deref(),
            &state.documents,
            uri,
            &loaded_uris,
        );
        for cand_uri in candidates {
            let Some((cand_ws, cand_typed)) = state.best_typed(&cand_uri) else {
                continue;
            };
            let Some(cand_id) = find_def_by_canonical_key(
                state,
                &cand_ws,
                &cand_typed,
                &cand_uri,
                &def_uri,
                def_start,
                def_end,
            ) else {
                continue;
            };
            for span in collect_symbol_spans(&cand_typed, cand_id, include_decl) {
                let f = cand_typed.hir.file(span.file);
                if let Some(range) = authored_range(f, span) {
                    let target_uri = logical_path_to_uri(
                        state.workspace_root.as_deref(),
                        &cand_ws,
                        &f.path,
                        &cand_uri,
                    );
                    if seen_locs.insert((canonicalize_uri(&target_uri), span.start, span.end)) {
                        locations.push(json!({ "uri": target_uri, "range": range }));
                    }
                }
            }
        }
    }
    json!(locations)
}

pub(crate) fn prepare_rename(state: &mut LspState, params: &Value) -> Option<Value> {
    let (uri, line, character) = extract_position(params)?;
    let text = state.documents.get(uri)?.clone();
    let offset = line_col_to_offset(&text, line, character)?;
    let (ws, typed) = state.best_typed(uri)?;
    let file = typed.hir.files().find(|f| f.path == ws.entry_logical)?;
    if file.original().source_text() == text
        && let Some((declaration, reference)) = macros::resolved(&typed.hir, file, offset)
    {
        let name = &declaration.definition.name;
        if typed.hir.is_embedded_stdlib_file(name.span.file)
            || text.get(reference.start..reference.end)? != name.value
        {
            return None;
        }
        let range = span_to_file_range(file.original().source(), reference)?;
        return Some(json!({"range":range, "placeholder":name.value}));
    }
    let (target_id, hit_span) =
        symbol_and_span_under_cursor(&typed, file.id, file.expanded_offset(offset)?)?;
    if !is_renameable(&typed, target_id) {
        return None;
    }
    let name_span = trailing_ident_span(file.source_text(), hit_span);
    let range = span_to_file_range(
        file.original().source(),
        file.authored_source_span(name_span)?,
    )?;
    let placeholder = typed.hir.definition(target_id).name.value.clone();
    Some(json!({ "range": range, "placeholder": placeholder }))
}

pub(crate) fn rename(state: &mut LspState, params: &Value) -> Option<Value> {
    let (uri, line, character) = extract_position(params)?;
    let new_name = params.get("newName")?.as_str()?;
    if new_name.is_empty()
        || !new_name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return None;
    }
    let text = state.documents.get(uri)?.clone();
    let offset = line_col_to_offset(&text, line, character)?;
    let (ws, typed) = state.best_typed(uri)?;
    let file = typed.hir.files().find(|f| f.path == ws.entry_logical)?;
    if file.original().source_text() == text
        && let Some((declaration, reference)) = macros::resolved(&typed.hir, file, offset)
    {
        use lang_syntax::lexer::{Word, is_canonical_word, word_kind};
        let name = &declaration.definition.name;
        if typed.hir.is_embedded_stdlib_file(name.span.file)
            || text.get(reference.start..reference.end)? != name.value
            || word_kind(new_name) != Some(Word::Value)
            || !is_canonical_word(new_name, Word::Value)
        {
            return None;
        }
        let mut changes: BTreeMap<String, Vec<Value>> = BTreeMap::new();
        for (uri, range) in
            macro_locations(state, &ws, &typed, uri, name.span, true, Some(new_name))?
        {
            changes
                .entry(uri)
                .or_default()
                .push(json!({"range":range, "newText":new_name}));
        }
        return (!changes.is_empty()).then(|| json!({"changes": changes}));
    }
    let target_id = symbol_under_cursor(&typed, file.id, file.expanded_offset(offset)?)?;
    if !is_renameable(&typed, target_id) {
        return None;
    }

    let spans = collect_rename_spans(&typed, target_id);
    let mut seen_edits: BTreeSet<(String, usize, usize)> = BTreeSet::new();
    let mut changes: BTreeMap<String, Vec<Value>> = BTreeMap::new();
    append_rename_changes(
        state.workspace_root.as_deref(),
        &ws,
        &typed,
        uri,
        spans,
        new_name,
        &mut seen_edits,
        &mut changes,
    );

    if let Some((def_uri, def_start, def_end)) =
        canonical_def_key(state, &ws, &typed, target_id, uri)
    {
        let loaded_uris: BTreeSet<String> = ws
            .logical_to_uri
            .values()
            .map(|u| canonicalize_uri(u))
            .collect();
        let candidates = state.dep_graph.downstream_candidates(
            state.workspace_root.as_deref(),
            ws.package_dir.as_deref(),
            &state.documents,
            uri,
            &loaded_uris,
        );
        for cand_uri in candidates {
            let Some((cand_ws, cand_typed)) = state.best_typed(&cand_uri) else {
                continue;
            };
            let Some(cand_id) = find_def_by_canonical_key(
                state,
                &cand_ws,
                &cand_typed,
                &cand_uri,
                &def_uri,
                def_start,
                def_end,
            ) else {
                continue;
            };
            let cand_spans = collect_rename_spans(&cand_typed, cand_id);
            append_rename_changes(
                state.workspace_root.as_deref(),
                &cand_ws,
                &cand_typed,
                &cand_uri,
                cand_spans,
                new_name,
                &mut seen_edits,
                &mut changes,
            );
        }
    }
    Some(json!({ "changes": changes }))
}

fn canonical_def_key(
    state: &LspState,
    ws: &WorkspacePackage,
    typed: &TypedProgram,
    target_id: DefinitionId,
    active_uri: &str,
) -> Option<(String, usize, usize)> {
    let def = typed.hir.definition(target_id);
    if def.kind == DefinitionKind::Local
        || def.name.span.file == FileId::BUILTIN
        || typed.hir.is_embedded_stdlib_file(def.name.span.file)
    {
        return None;
    }
    let f = typed.hir.file(def.name.span.file);
    let uri = logical_path_to_uri(state.workspace_root.as_deref(), ws, &f.path, active_uri);
    let authored = f.authored_source_span(def.name.span)?;
    Some((canonicalize_uri(&uri), authored.start, authored.end))
}

fn find_def_by_canonical_key(
    state: &LspState,
    ws: &WorkspacePackage,
    typed: &TypedProgram,
    active_uri: &str,
    target_uri: &str,
    target_start: usize,
    target_end: usize,
) -> Option<DefinitionId> {
    for (id, def) in typed.hir.definitions() {
        if def.name.span.file == FileId::BUILTIN {
            continue;
        }
        let f = typed.hir.file(def.name.span.file);
        let Some(authored) = f.authored_source_span(def.name.span) else {
            continue;
        };
        if authored.start != target_start || authored.end != target_end {
            continue;
        }
        let uri = logical_path_to_uri(state.workspace_root.as_deref(), ws, &f.path, active_uri);
        if canonicalize_uri(&uri) == target_uri {
            return Some(id);
        }
    }
    None
}

fn collect_rename_spans(typed: &TypedProgram, target_id: DefinitionId) -> Vec<Span> {
    let mut ids = vec![target_id];
    let mut idx = 0;
    while let Some(&current) = ids.get(idx) {
        idx += 1;
        let def_file = typed.hir.definition(current).name.span.file;
        if def_file == FileId::BUILTIN || typed.hir.is_embedded_stdlib_file(def_file) {
            continue;
        }
        let file = typed.hir.file(def_file);
        for expr in file.ast.expressions() {
            if let lang_syntax::syntax::Expr::Derive {
                draft,
                shorthand: true,
                ..
            } = &expr.value
            {
                let draft_id = typed.hir.def_by_name_span(draft.span);
                let base_id = typed.hir.resolve(draft.span).and_then(|r| r.definition());
                if let (Some(d), Some(b)) = (draft_id, base_id) {
                    if current == d && !ids.contains(&b) {
                        ids.push(b);
                    } else if current == b && !ids.contains(&d) {
                        ids.push(d);
                    }
                }
            }
        }
    }
    let mut seen: BTreeSet<(u32, usize, usize)> = BTreeSet::new();
    let mut out = Vec::new();
    for id in ids {
        for s in collect_symbol_spans(typed, id, true) {
            if seen.insert((s.file.0, s.start, s.end)) {
                out.push(s);
            }
        }
    }
    out
}

fn is_renameable(typed: &TypedProgram, id: DefinitionId) -> bool {
    let def = typed.hir.definition(id);
    def.name.span.file != FileId::BUILTIN
        && !typed.hir.is_embedded_stdlib_file(def.name.span.file)
        && !matches!(def.kind, DefinitionKind::Primitive(_))
        && typed
            .hir
            .file(def.name.span.file)
            .authored_source_span(def.name.span)
            .is_some()
}

fn symbol_under_cursor(
    typed: &TypedProgram,
    file_id: FileId,
    offset: usize,
) -> Option<DefinitionId> {
    symbol_and_span_under_cursor(typed, file_id, offset).map(|(id, _)| id)
}

fn symbol_and_span_under_cursor(
    typed: &TypedProgram,
    file_id: FileId,
    offset: usize,
) -> Option<(DefinitionId, Span)> {
    for (id, def) in typed.hir.definitions() {
        if def.name.span.file == file_id
            && offset >= def.name.span.start
            && offset <= def.name.span.end
        {
            return Some((id, def.name.span));
        }
    }
    typed
        .hir
        .resolutions()
        .filter(|(span, _)| span.file == file_id && offset >= span.start && offset <= span.end)
        .min_by_key(|(span, _)| span.end.saturating_sub(span.start))
        .and_then(|(span, res)| res.definition().map(|id| (id, *span)))
}

fn collect_symbol_spans(
    typed: &TypedProgram,
    target_id: DefinitionId,
    include_decl: bool,
) -> Vec<Span> {
    let mut seen: BTreeSet<(u32, usize, usize)> = BTreeSet::new();
    let mut out = Vec::new();
    let def = typed.hir.definition(target_id);
    if include_decl && def.name.span.file != FileId::BUILTIN {
        let s = def.name.span;
        if seen.insert((s.file.0, s.start, s.end)) {
            out.push(s);
        }
    }
    for (span, res) in typed.hir.resolutions() {
        if span.file == FileId::BUILTIN || typed.hir.is_embedded_stdlib_file(span.file) {
            continue;
        }
        if res.definition() == Some(target_id) {
            let file = typed.hir.file(span.file);
            let ident_span = trailing_ident_span(file.source_text(), *span);
            if !include_decl && ident_span == def.name.span {
                continue;
            }
            if seen.insert((ident_span.file.0, ident_span.start, ident_span.end)) {
                out.push(ident_span);
            }
        }
    }
    out
}

fn trailing_ident_span(text: &str, span: Span) -> Span {
    if let Some(slice) = text.get(span.start..span.end)
        && let Some(idx) = slice.rfind("::")
    {
        return Span::new(span.file, span.start + idx + 2, span.end);
    }
    span
}

#[allow(clippy::too_many_arguments)]
fn append_rename_changes(
    workspace_root: Option<&std::path::Path>,
    ws: &WorkspacePackage,
    typed: &TypedProgram,
    active_uri: &str,
    spans: Vec<Span>,
    new_name: &str,
    seen: &mut BTreeSet<(String, usize, usize)>,
    changes: &mut BTreeMap<String, Vec<Value>>,
) {
    for span in spans {
        let file = typed.hir.file(span.file);
        if let Some(span) = file.authored_source_span(span)
            && let Some(range) = span_to_file_range(file.original().source(), span)
        {
            let target_uri = logical_path_to_uri(workspace_root, ws, &file.path, active_uri);
            if seen.insert((canonicalize_uri(&target_uri), span.start, span.end)) {
                changes.entry(target_uri).or_default().push(json!({
                    "range": range,
                    "newText": new_name
                }));
            }
        }
    }
}

// Use real file locations even when the request starts in a downstream
// importer. File IDs differ between independently mounted workspaces.
fn macro_locations(
    state: &mut LspState,
    workspace: &WorkspacePackage,
    typed: &TypedProgram,
    uri: &str,
    target: Span,
    include_declaration: bool,
    rename: Option<&str>,
) -> Option<Vec<(String, Value)>> {
    let owner = typed.hir.file(target.file).original();
    let expected = owner.source_text().get(target.start..target.end)?;
    let root = state.workspace_root.clone();
    let owner_uri = logical_path_to_uri(root.as_deref(), workspace, &owner.path, uri);
    let canonical = canonicalize_uri(&owner_uri);
    let mut results = BTreeMap::new();
    let mut collect = |ws: &WorkspacePackage,
                       program: &lang_hir::Program,
                       active: &str,
                       definition: Span|
     -> Option<()> {
        for span in macros::references(program, definition, include_declaration) {
            let file = program
                .files()
                .find(|file| file.id == span.file)?
                .original();
            if let Some(new_name) = rename {
                // Never edit an alias, a synthesized token, or a coincident
                // range which belongs to another spelling.
                if file.source_text().get(span.start..span.end)? != expected {
                    continue;
                }
                if program.is_embedded_stdlib_file(span.file)
                    || macros::conflicts(file, span, new_name)
                {
                    return None;
                }
            }
            let uri = logical_path_to_uri(root.as_deref(), ws, &file.path, active);
            let key = (canonicalize_uri(&uri), span.start, span.end);
            let range = span_to_file_range(file.source(), span)?;
            results.insert(key, (uri, range));
        }
        Some(())
    };
    collect(workspace, &typed.hir, uri, target)?;
    if !typed.hir.is_embedded_stdlib_file(target.file) {
        let loaded = workspace
            .logical_to_uri
            .values()
            .map(|uri| canonicalize_uri(uri))
            .collect();
        let downstream = state.dep_graph.downstream_candidates(
            root.as_deref(),
            workspace.package_dir.as_deref(),
            &state.documents,
            &owner_uri,
            &loaded,
        );
        for active in downstream {
            let Some((ws, candidate)) = state.best_typed(&active) else {
                continue;
            };
            if let Some(file) = candidate.hir.files().find(|file| {
                canonicalize_uri(&logical_path_to_uri(
                    root.as_deref(),
                    &ws,
                    &file.path,
                    &active,
                )) == canonical
            }) {
                let name = Span::new(file.id, target.start, target.end);
                if file.original().source_text().get(name.start..name.end) == Some(expected) {
                    collect(&ws, &candidate.hir, &active, name)?;
                }
            }
        }
    }
    Some(results.into_values().collect())
}
