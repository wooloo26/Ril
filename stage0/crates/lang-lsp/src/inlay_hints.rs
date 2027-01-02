use lang_syntax::syntax::{Expr, Pattern, StmtKind};
use lang_ty::Ty;
use serde_json::{Value, json};

use crate::{
    analysis::LspState,
    protocol::{line_col_to_offset, offset_to_line_col},
};

pub(crate) fn inlay_hints(state: &mut LspState, params: &Value) -> Value {
    if !state.config.inlay_hints {
        return json!([]);
    }
    let Some(uri) = params.pointer("/textDocument/uri").and_then(Value::as_str) else {
        return json!([]);
    };
    let Some(text) = state.documents.get(uri).cloned() else {
        return json!([]);
    };
    let (range_start, range_end) = parse_request_range(&text, params).unwrap_or((0, text.len()));
    let Some((ws, typed, analysis)) = state.best_analysis(uri) else {
        return json!([]);
    };
    let Some(file) = typed.hir.files().find(|f| f.path == ws.entry_logical) else {
        return json!([]);
    };

    if file.original().source_text() != text {
        return json!([]);
    }
    let mut hints = Vec::new();
    let file_in_nogc_context = analysis.as_deref().is_some_and(|a| a.no.is_nogc())
        || file.ast.items.iter().any(|&sid| {
            matches!(
                &file.ast.stmt(sid).value.kind,
                StmtKind::ModuleForbids(forbids) if !forbids.is_empty()
            )
        });

    // 1. Inferred types on unannotated `let` / `var` bindings (skip trivial literal RHS to cut noise).
    for stmt in file.ast.statements() {
        let authored = file.authored_span(stmt.span);
        if authored.end < range_start || authored.start > range_end {
            continue;
        }
        match &stmt.value.kind {
            StmtKind::Binding(binding)
                if binding.ty.is_none()
                    && let Some(val_id) = binding.value =>
            {
                if matches!(file.ast.expr(val_id).value, Expr::Literal(_) | Expr::Unit) {
                    continue;
                }
                if let Pattern::Binding(_, name) = &file.ast.pattern(binding.pattern).value
                    && name.value != "_"
                    && let Some(name_site) = file.authored_source_span(name.span)
                    && let Some(def_id) = typed.hir.resolve(name.span).and_then(|r| r.definition())
                    && let Some(inferred) = typed.bindings.get(&def_id)
                    && !matches!(inferred, Ty::Unknown | Ty::Infer(_) | Ty::Unit)
                {
                    let rendered = inferred.display(&typed.hir).to_string();
                    if rendered.len() <= 48 {
                        let (line, col) = offset_to_line_col(&text, name_site.end);
                        hints.push(json!({
                            "position": { "line": line, "character": col },
                            "label": format!(": {rendered}"),
                            "kind": 1, // Type
                            "paddingLeft": false,
                            "paddingRight": true
                        }));
                    }
                }
            }
            // 2. Implicit `@gc` (in nogc contexts) and `@panic`/`@abort`/`@diverge` behavior tags.
            StmtKind::Function(function) => {
                if let Some(analysis) = analysis.as_deref()
                    && let Some(def_id) = typed
                        .hir
                        .resolve(function.name.span)
                        .and_then(|r| r.definition())
                {
                    let header_end = function
                        .body
                        .map_or(stmt.span.end, |b| file.ast.expr(b).span.start);
                    if let Some(behavior) = analysis.behavior.summaries.get(&def_id)
                        && let Some(header_span) = file.authored_source_span(
                            file.source().span(function.name.span.end, header_end),
                        )
                        && let Some(header) = text.get(header_span.start..header_span.end)
                    {
                        let mut implicit = Vec::new();
                        let fn_forbids_gc = typed.callables.get(&def_id).is_some_and(|c| {
                            c.forbid_behaviors
                                .contains(&lang_syntax::syntax::ForbiddenBehavior::Gc)
                        });
                        if behavior.may_gc
                            && (file_in_nogc_context || fn_forbids_gc)
                            && !crate::hover::header_has_behavior_tag(header, "@gc")
                        {
                            implicit.push("@gc");
                        }
                        for tag in crate::hover::implicit_behavior_tags(behavior) {
                            if !crate::hover::header_has_behavior_tag(header, tag) {
                                implicit.push(tag);
                            }
                        }
                        if !implicit.is_empty()
                            && let Some((rel, label)) =
                                crate::hover::effect_row_insert_offset(header)
                                    .map(|pos| (pos, format!(" {}", implicit.join(" "))))
                                    .or_else(|| {
                                        header
                                            .rfind("->")
                                            .map(|pos| (pos, format!("{} ", implicit.join(" "))))
                                    })
                        {
                            let abs = header_span.start + rel;
                            let (line, col) = offset_to_line_col(&text, abs);
                            hints.push(json!({
                                "position": { "line": line, "character": col },
                                "label": label,
                                "kind": 1, // Type
                                "paddingLeft": false,
                                "paddingRight": false
                            }));
                        }
                    }
                }
            }
            _ => {}
        }
    }

    // 3. Inferred types on unannotated closure parameters + non-pure closure effect/capture tail.
    for expr in file.ast.expressions() {
        let authored = file.authored_span(expr.span);
        if authored.end < range_start || authored.start > range_end {
            continue;
        }
        if let Expr::Closure { params, body, .. } = &expr.value {
            for p in params {
                if p.ty.is_some() {
                    continue;
                }
                if let Some(name) = &p.name
                    && name.value != "_"
                    && let Some(name_site) = file.authored_source_span(name.span)
                    && let Some(def_id) = typed.hir.resolve(name.span).and_then(|r| r.definition())
                    && let Some(inferred) = typed.bindings.get(&def_id)
                    && !matches!(inferred, Ty::Unknown | Ty::Infer(_))
                {
                    let rendered = inferred.display(&typed.hir).to_string();
                    if rendered.len() <= 36 {
                        let (line, col) = offset_to_line_col(&text, name_site.end);
                        hints.push(json!({
                            "position": { "line": line, "character": col },
                            "label": format!(": {rendered}"),
                            "kind": 1, // Type
                            "paddingLeft": false,
                            "paddingRight": false
                        }));
                    }
                }
            }
            if let Some(analysis) = analysis.as_deref()
                && let Some(closure) = analysis
                    .behavior
                    .closures
                    .iter()
                    .find(|c| c.span == expr.span)
            {
                let mut tail_parts = Vec::new();
                for eff in &closure.effect_ops {
                    tail_parts.push(eff.clone());
                }
                for tag in crate::hover::implicit_behavior_tags(&closure.behavior) {
                    tail_parts.push(tag.to_owned());
                }
                if !closure.captures.is_empty() {
                    tail_parts.push(format!("&up({})", closure.captures.join(", ")));
                }
                if !tail_parts.is_empty() {
                    let body_start = file.ast.expr(*body).span.start;
                    if let Some(header) =
                        file.authored_source_span(file.source().span(expr.span.start, body_start))
                        && let Some(head) = text.get(header.start..header.end)
                        && let Some(arrow_rel) = head.rfind("->")
                    {
                        let abs = header.start + arrow_rel;
                        let (line, col) = offset_to_line_col(&text, abs);
                        hints.push(json!({
                            "position": { "line": line, "character": col },
                            "label": format!("{} ", tail_parts.join(" ")),
                            "kind": 1,
                            "paddingLeft": false,
                            "paddingRight": false
                        }));
                    }
                }
            }
        }
    }

    json!(hints)
}

fn parse_request_range(text: &str, params: &Value) -> Option<(usize, usize)> {
    let sl = usize::try_from(params.pointer("/range/start/line")?.as_u64()?).ok()?;
    let sc = usize::try_from(params.pointer("/range/start/character")?.as_u64()?).ok()?;
    let el = usize::try_from(params.pointer("/range/end/line")?.as_u64()?).ok()?;
    let ec = usize::try_from(params.pointer("/range/end/character")?.as_u64()?).ok()?;
    let start = line_col_to_offset(text, sl, sc)?;
    let end = line_col_to_offset(text, el, ec)?;
    Some((start, end))
}
