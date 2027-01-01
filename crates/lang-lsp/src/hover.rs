use lang_access::{
    Analysis,
    behavior::{WitnessStep, is_pure, is_total},
};
use lang_hir::{DefinitionId, DefinitionKind};
use lang_source::span::FileId;
use lang_syntax::syntax::{StmtKind, TypeDefinition};
use lang_ty::{Ty, TypedProgram};
use serde_json::{Value, json};

use crate::{
    analysis::LspState,
    pipeline::{callable_params_for_sig_help, is_ident_byte},
    protocol::{
        authored_range, extract_doc_comment, extract_position, line_col_to_offset,
        span_to_file_range,
    },
};

pub(crate) fn hover(state: &mut LspState, params: &Value) -> Option<Value> {
    let (uri, line, character) = extract_position(params)?;
    let text = state.documents.get(uri)?.clone();
    let offset = line_col_to_offset(&text, line, character)?;
    let (ws, typed, analysis) = state.best_analysis(uri)?;
    let file = typed.hir.files().find(|f| f.path == ws.entry_logical)?;
    let file_id = file.id;
    if file.original().source_text() == text
        && let Some((declaration, reference)) = crate::macros::resolved(&typed.hir, file, offset)
    {
        let source = typed
            .hir
            .file(declaration.definition.name.span.file)
            .original()
            .source_text();
        let mut markdown = format!("```ril\n{}\n```", declaration.signature(source));
        if let Some(documentation) = declaration.documentation(source) {
            markdown.push_str("\n\n");
            markdown.push_str(&documentation);
        }
        if let Some(inputs) = crate::macros::hover_trace(file, reference) {
            markdown.push('\n');
            markdown.push_str(&inputs);
        }
        return Some(json!({
            "contents": { "kind": "markdown", "value": markdown },
            "range": span_to_file_range(file.original().source(), reference),
        }));
    }

    let offset = file.expanded_offset(offset)?;
    // Use the resolved identity even when the cleanup target is inferred from a call.
    for (statement, target) in &typed.defer_targets {
        if statement.file == file_id
            && (statement.start..statement.start + "defer?".len()).contains(&offset)
        {
            let name = &typed.hir.definition(*target).name;
            let declaration = file
                .original()
                .source()
                .location(file.authored_span(name.span).start)?;
            let marker = file
                .source()
                .span(statement.start, statement.start + "defer?".len());
            return Some(json!({
                "contents": { "kind": "markdown", "value": format!(
                    "Cleanup for `{}` (line {}). The whole action is disarmed when this binding is consumed, destructured or returned.",
                    name.value, declaration.line
                ) },
                "range": authored_range(file, marker)
            }));
        }
    }

    // 1. Direct definition under cursor.
    for (def_id, def) in typed.hir.definitions() {
        if def.name.span.file == file_id
            && offset >= def.name.span.start
            && offset <= def.name.span.end
        {
            let markdown = render_definition_hover(&typed, analysis.as_deref(), def_id)?;
            let range = authored_range(file, def.name.span);
            return Some(json!({
                "contents": { "kind": "markdown", "value": markdown },
                "range": range
            }));
        }
    }

    // 2. Resolved identifier reference under cursor (prefer tightest span).
    if let Some((span, res)) = typed
        .hir
        .resolutions()
        .filter(|(span, _)| span.file == file_id && offset >= span.start && offset <= span.end)
        .min_by_key(|(span, _)| span.end.saturating_sub(span.start))
    {
        if let Some(def_id) = res.definition()
            && let Some(mut markdown) = render_definition_hover(&typed, analysis.as_deref(), def_id)
        {
            // If hovering an inline type application (e.g. `Model |> Select<["id"]>`), show
            // the evaluated concrete type from `typed.types` right above the symbol definition.
            if typed.hir.definition(def_id).kind == DefinitionKind::Type
                && let Some((eval_span, eval_ty)) = typed
                    .types
                    .iter()
                    .filter(|(s, ty)| {
                        s.file == file_id
                            && s.start <= span.start
                            && s.end >= span.end
                            && !matches!(ty, Ty::Unknown | Ty::Infer(_) | Ty::TypeFn { .. })
                    })
                    .min_by_key(|(s, _)| s.end.saturating_sub(s.start))
                && *eval_span != *span
            {
                let snippet = file
                    .source_text()
                    .get(eval_span.start..eval_span.end)
                    .map(str::trim)
                    .unwrap_or("");
                let evaluated = eval_ty.display(&typed.hir).to_string();
                if !snippet.is_empty() && snippet != evaluated {
                    markdown = format!("```ril\n{snippet} = {evaluated}\n```\n\n---\n\n{markdown}");
                }
            }
            let range = authored_range(file, *span);
            return Some(json!({
                "contents": { "kind": "markdown", "value": markdown },
                "range": range
            }));
        }
        if let Some(mod_scope) = res.module() {
            let mod_file = typed.hir.file(typed.hir.scope_file(mod_scope));
            let range = authored_range(file, *span);
            return Some(json!({
                "contents": {
                    "kind": "markdown",
                    "value": format!("```ril\nmodule {}\n```", mod_file.path.display())
                },
                "range": range
            }));
        }
    }

    // 2b. Interactive expression hole (`...`) context probe.
    if let Some((hole_span, info)) = typed
        .hole_infos
        .iter()
        .filter(|(s, _)| s.file == file_id && offset >= s.start && offset <= s.end)
        .min_by_key(|(s, _)| s.end.saturating_sub(s.start))
    {
        let expected_str = info.expected.as_ref().map_or_else(
            || "unconstrained".to_owned(),
            |ty| ty.display(&typed.hir).to_string(),
        );
        let access_info = analysis
            .as_deref()
            .and_then(|a| a.hole_contexts.get(hole_span));
        let mut header = format!("... : {expected_str}");
        if let Some(mode) = access_info.and_then(|a| a.return_mode.as_deref()) {
            header = format!("... : {mode} {expected_str}");
        }
        let mut sections = vec![format!("```ril\n{header}\n```")];
        if !info.exit_obligations.is_empty() {
            sections.push(format!(
                "**Exit proof**: `{}`",
                info.exit_obligations.join("`; `")
            ));
        }
        if info.unreachable {
            sections.push("**Known here**: unreachable (contradictory branch)".to_owned());
        } else if !info.known_facts.is_empty() {
            sections.push(format!(
                "**Known here**: `{}`",
                info.known_facts.join("`, `")
            ));
        }
        if !info.locals.is_empty() {
            let mut vars: Vec<String> = info
                .locals
                .iter()
                .map(|(n, ty)| format!("{n}: {}", ty.display(&typed.hir)))
                .collect();
            if info.hidden_locals > 0 {
                vars.push(format!("... (+{} more)", info.hidden_locals));
            }
            sections.push(format!("**In scope**: `{}`", vars.join("`, `")));
        }
        if let Some(acc) = access_info {
            if !acc.pending_linear.is_empty() {
                sections.push(format!(
                    "**Pending linear**: `{}`",
                    acc.pending_linear.join("`, `")
                ));
            }
            if !acc.uninspected_results.is_empty() {
                sections.push(format!(
                    "**Uninspected results**: `{}`",
                    acc.uninspected_results.join("`, `")
                ));
            }
            if acc.in_defer {
                sections.push("**Constraint**: inside `defer` (`@no(ctl, panic)`)".to_owned());
            }
        }
        if !info.enclosing_effects.is_empty() || !info.enclosing_forbids.is_empty() {
            let mut parts = info.enclosing_effects.clone();
            if !info.enclosing_forbids.is_empty() {
                parts.push(format!("@no({})", info.enclosing_forbids.join(", ")));
            }
            sections.push(format!("**Signature**: `{}`", parts.join(" ")));
        }
        let range = authored_range(file, *hole_span);
        return Some(json!({
            "contents": { "kind": "markdown", "value": sections.join("\n\n") },
            "range": range
        }));
    }

    // 3. Fallback: smallest expression span containing the offset in `typed.types`.
    let (span, ty) = typed
        .types
        .iter()
        .filter(|(span, ty)| {
            span.file == file_id
                && !matches!(ty, Ty::Unknown | Ty::Infer(_))
                && offset >= span.start
                && offset <= span.end
        })
        .min_by_key(|(span, _)| span.end.saturating_sub(span.start))?;
    let mut rendered = ty.display(&typed.hir).to_string();
    let closure_fact = analysis
        .as_deref()
        .and_then(|a| a.behavior.closures.iter().find(|c| c.span == *span));
    if let Some(closure) = closure_fact {
        rendered = attach_inline_behavior_tags(&rendered, &closure.behavior);
    }
    let mut markdown = format!("```ril\n{rendered}\n```");
    if let Some(closure) = closure_fact {
        let mut details = Vec::new();
        if !closure.captures.is_empty() {
            details.push(format!("**Captures** `{}`", closure.captures.join("`, `")));
        }
        if !closure.effect_ops.is_empty() {
            details.push(format!("**Effects** `{}`", closure.effect_ops.join("`, `")));
        }
        if !details.is_empty() {
            markdown.push_str("\n\n");
            markdown.push_str(&details.join(" · "));
        }
        if let Some(line) = format_witness_line(&typed, "GC", &closure.witnesses.may_gc) {
            markdown.push_str("\n\n");
            markdown.push_str(&line);
        } else if let Some(line) =
            format_witness_line(&typed, "Alloc", &closure.witnesses.may_alloc)
        {
            markdown.push_str("\n\n");
            markdown.push_str(&line);
        }
        if let Some(line) = format_witness_line(&typed, "Panic", &closure.witnesses.may_panic) {
            markdown.push_str("\n\n");
            markdown.push_str(&line);
        }
    }
    let range = authored_range(file, *span);
    Some(json!({
        "contents": { "kind": "markdown", "value": markdown },
        "range": range
    }))
}

pub(crate) fn render_definition_hover(
    typed: &TypedProgram,
    analysis: Option<&Analysis>,
    id: DefinitionId,
) -> Option<String> {
    let analysis = analysis.filter(|a| !a.tainted_defs.contains(&id));
    let def = typed.hir.definition(id);
    let mut extra_sections = Vec::new();
    let code_block = if let Some(callable) = typed.callables.get(&id) {
        let mut sig = lang_driver::inspect::format_expanded_signature(typed, analysis, id)
            .unwrap_or_else(|| {
                let ty = Ty::Callable(callable.clone())
                    .display(&typed.hir)
                    .to_string();
                format_callable_with_name(&ty, &def.name.value)
            });
        if let Some(analysis) = analysis {
            let summary = analysis.summaries.get(&id).cloned().unwrap_or_default();
            let behavior = analysis
                .behavior
                .summaries
                .get(&id)
                .cloned()
                .unwrap_or_default();
            sig = attach_inline_behavior_tags(&sig, &behavior);
            if is_total(callable, &summary, &behavior) {
                sig = format!("total {sig}");
            } else if is_pure(callable, &summary) {
                sig = format!("pure {sig}");
            }

            let (mut_params, shared_params) =
                lang_driver::inspect::expanded_mut_params(typed, analysis, id);
            let mut meta_parts = Vec::new();
            if !behavior.behavior_inputs.is_empty() {
                let names = lang_driver::inspect::function_param_names(typed, id);
                let mut inputs = std::collections::BTreeMap::new();
                for input in &behavior.behavior_inputs {
                    if input.kinds.is_empty() || input.cleanup_only {
                        continue;
                    }
                    inputs
                        .entry(input.parameter)
                        .or_insert_with(std::collections::BTreeSet::new)
                        .extend(input.kinds.iter().map(|kind| kind.as_str()));
                }
                for (position, kinds) in inputs {
                    let param = names.get(position).and_then(Option::as_ref).map_or_else(
                        || format!("argument {}", position + 1),
                        |n| format!("`{n}`"),
                    );
                    meta_parts.push(format!(
                        "**Depends on {param}** {}",
                        kinds.into_iter().collect::<Vec<_>>().join(", ")
                    ));
                }
            }
            if summary.nonreturning && !matches!(callable.result, Ty::Never) {
                meta_parts.push("**Returns** `never`".to_owned());
            }
            if !mut_params.is_empty() {
                meta_parts.push(format!("**Mutates** `{}`", mut_params.join("`, `")));
            }
            if !shared_params.is_empty() {
                meta_parts.push(format!(
                    "**Retains** `^mut {}`",
                    shared_params.join("`, `^mut ")
                ));
            }
            if !summary.effect_uses.is_empty() {
                let ops: Vec<String> = summary
                    .effect_uses
                    .iter()
                    .map(|eu| {
                        let short_eff = eu.effect.rsplit("::").next().unwrap_or(&eu.effect);
                        match &eu.operation {
                            Some(op) => {
                                let short_op = op.rsplit("::").next().unwrap_or(op);
                                format!("`{short_eff}::{short_op}`")
                            }
                            None => format!("`@{short_eff}`"),
                        }
                    })
                    .collect();
                meta_parts.push(format!("**Effects** {}", ops.join(", ")));
            }
            if !meta_parts.is_empty() {
                extra_sections.push(meta_parts.join(" · "));
            }

            if let Some(witnesses) = analysis.behavior.witnesses.get(&id) {
                if let Some(line) = format_witness_line(typed, "GC", &witnesses.may_gc) {
                    extra_sections.push(line);
                } else if let Some(line) = format_witness_line(typed, "Alloc", &witnesses.may_alloc)
                {
                    extra_sections.push(line);
                }
                if let Some(line) = format_witness_line(typed, "Panic", &witnesses.may_panic) {
                    extra_sections.push(line);
                }
            }
        }
        sig
    } else if let Some(ty) = typed.bindings.get(&id) {
        let kind_prefix = match def.kind {
            DefinitionKind::Constant => "let ",
            DefinitionKind::Local => "",
            _ => "",
        };
        if typed.is_must_consume(ty) {
            extra_sections.push("`must-consume`".into());
        }
        format!(
            "{kind_prefix}{}: {}",
            def.name.value,
            ty.display(&typed.hir)
        )
    } else if def.name.span.file != FileId::BUILTIN
        && let Some(stmt) = def.stmt
    {
        let file = typed.hir.file(def.name.span.file);
        match &file.ast.stmt(stmt).value.kind {
            StmtKind::Function(_) => {
                let span = file.ast.stmt(stmt).span;
                file.source_text()
                    .get(span.start..span.end)
                    .and_then(|s| s.lines().next())
                    .map(|l| l.trim().trim_end_matches('{').trim().to_owned())?
            }
            StmtKind::Type(decl) => {
                let span = file.ast.stmt(stmt).span;
                let snippet = file
                    .source_text()
                    .get(span.start..span.end)
                    .unwrap_or(&def.name.value);
                let lines: Vec<&str> = snippet.lines().take(12).collect();
                let mut text = lines.join("\n");
                if snippet.lines().count() > 12 {
                    text.push_str("\n    ...");
                }
                if matches!(decl.definition, TypeDefinition::Sum(_)) && !text.contains('}') {
                    text.push_str("\n}");
                }
                // For non-generic type aliases, attach the evaluated concrete type when distinct.
                if decl.kind == lang_syntax::syntax::TypeKind::Alias
                    && decl.generics.is_empty()
                    && let TypeDefinition::Data(rhs_id) = decl.definition
                {
                    let rhs_span = file.ast.ty(rhs_id).span;
                    if let Some(eval_ty) = typed.types.get(&rhs_span)
                        && !matches!(eval_ty, Ty::Unknown | Ty::Infer(_) | Ty::TypeFn { .. })
                    {
                        let rendered = eval_ty.display(&typed.hir).to_string();
                        let rhs_src = file
                            .source_text()
                            .get(rhs_span.start..rhs_span.end)
                            .map(str::trim)
                            .unwrap_or("");
                        if rendered != rhs_src {
                            extra_sections.push(format!("**Evaluated** `= {rendered}`"));
                        }
                    }
                }
                text
            }
            StmtKind::Effect {
                rep_vis,
                generics,
                is_ctl,
                ..
            } => {
                let vis = match rep_vis {
                    lang_syntax::syntax::RepVisibility::Transparent => "",
                    lang_syntax::syntax::RepVisibility::Sub => "(sub)",
                    lang_syntax::syntax::RepVisibility::Package => "(pkg)",
                };
                let gens = if generics.is_empty() {
                    String::new()
                } else {
                    let names: Vec<&str> = generics.iter().map(|g| g.name.value.as_str()).collect();
                    format!("<{}>", names.join(", "))
                };
                let ctl = if *is_ctl { " @ctl" } else { "" };
                format!("eff{vis} {}{gens}{ctl}", def.name.value)
            }
            StmtKind::EffectAlias { generics, .. } => {
                let gens = if generics.is_empty() {
                    String::new()
                } else {
                    let names: Vec<&str> = generics.iter().map(|g| g.name.value.as_str()).collect();
                    format!("<{}>", names.join(", "))
                };
                format!("eff {}{gens}", def.name.value)
            }
            StmtKind::Sub { .. } => format!("sub {}", def.name.value),
            StmtKind::ForeignUse {
                target,
                module_override,
                ..
            } => {
                let target_name = target
                    .iter()
                    .map(|s| s.value.as_str())
                    .collect::<Vec<_>>()
                    .join("/");
                if let Some((spec, _)) = module_override {
                    format!("ffi({target_name}: \"{spec}\") {}", def.name.value)
                } else {
                    format!("ffi({target_name}) {}", def.name.value)
                }
            }
            _ => def.name.value.clone(),
        }
    } else {
        match def.kind {
            DefinitionKind::Variant(sum_id) => {
                format!(
                    "{}::{}",
                    typed.hir.definition(sum_id).name.value,
                    def.name.value
                )
            }
            DefinitionKind::Generic => format!("type parameter {}", def.name.value),
            DefinitionKind::Primitive(_) => crate::protocol::builtin_doc(&def.name.value)
                .map_or_else(
                    || format!("primitive {}", def.name.value),
                    |b| b.signature.into(),
                ),
            _ => return None,
        }
    };

    let doc = if def.name.span.file != FileId::BUILTIN {
        let file = typed.hir.file(def.name.span.file);
        let decl_start = if matches!(def.kind, DefinitionKind::Variant(_)) {
            def.name.span.start
        } else {
            def.stmt
                .map_or(def.name.span.start, |s| file.ast.stmt(s).span.start)
        };
        extract_doc_comment(file.source_text(), decl_start)
    } else {
        crate::protocol::builtin_doc(&def.name.value).map(|b| b.doc.to_owned())
    };

    let mut out = format!("```ril\n{code_block}\n```");
    for section in extra_sections {
        out.push_str("\n\n");
        out.push_str(&section);
    }
    if let Some(doc) = doc {
        out.push_str("\n\n");
        out.push_str(&doc);
    }
    Some(out)
}

/// Canonical implicit behavioral tags shown inline on the `@Eff` effect row in hover and inlay hints.
pub(crate) fn implicit_behavior_tags(
    behavior: &lang_access::behavior::BehaviorSummary,
) -> Vec<&'static str> {
    let mut tags = Vec::new();
    if behavior.may_ctl {
        tags.push("@ctl");
    }
    if behavior.may_block {
        tags.push("@block");
    }
    if behavior.may_panic {
        tags.push("@panic");
    }
    if behavior.may_abort {
        tags.push("@abort");
    }
    if behavior.may_diverge {
        tags.push("@diverge");
    }
    tags
}

/// Inserts a function name after the `fn` keyword in a displayed callable signature
/// (preserving leading modifiers such as `with`, `ref`, `mut`, `^mut`, `linear`).
pub(crate) fn format_callable_with_name(ty_display: &str, name: &str) -> String {
    if let Some(rest) = ty_display.strip_prefix("fn") {
        return format!("fn {name}{rest}");
    }
    if let Some(idx) = ty_display.find(" fn(").or_else(|| ty_display.find(" fn<")) {
        let prefix = &ty_display[..idx + 3];
        let rest = &ty_display[idx + 3..];
        return format!("{prefix} {name}{rest}");
    }
    ty_display.to_owned()
}

pub(crate) fn header_has_behavior_tag(header: &str, tag: &str) -> bool {
    header.split_whitespace().any(|tok| tok == tag)
}

/// Appends lightweight `@panic` / `@abort` / `@diverge` tags inline on the `@Eff` effect row
/// (right after explicit `@...` effects and before `&...` state clauses or `->`).
fn attach_inline_behavior_tags(
    sig: &str,
    behavior: &lang_access::behavior::BehaviorSummary,
) -> String {
    let mut tags = Vec::new();
    if behavior.may_gc && !header_has_behavior_tag(sig, "@gc") {
        tags.push("@gc");
    } else if !behavior.may_gc && behavior.may_alloc && !header_has_behavior_tag(sig, "@alloc") {
        tags.push("@alloc");
    }
    for tag in implicit_behavior_tags(behavior) {
        if !header_has_behavior_tag(sig, tag) {
            tags.push(tag);
        }
    }
    if tags.is_empty() {
        return sig.to_owned();
    }
    let Some(insert_at) = effect_row_insert_offset(sig) else {
        return sig.to_owned();
    };
    let (Some(head), Some(tail)) = (sig.get(..insert_at), sig.get(insert_at..)) else {
        return sig.to_owned();
    };
    let mut out = String::with_capacity(sig.len() + 24);
    out.push_str(head);
    for tag in tags {
        out.push(' ');
        out.push_str(tag);
    }
    out.push_str(tail);
    out
}

/// Finds the byte offset immediately after the parameter list and any `@...` effect
/// clauses (before the first top-level `&` state clause or `->`).
pub(crate) fn effect_row_insert_offset(header: &str) -> Option<usize> {
    let bytes = header.as_bytes();
    let open = bytes.iter().position(|&b| b == b'(')?;
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut brace = 0usize;
    let mut close = None;
    for (idx, &b) in bytes.iter().enumerate().skip(open) {
        match b {
            b'(' => paren += 1,
            b')' => {
                paren = paren.saturating_sub(1);
                if paren == 0 && bracket == 0 && brace == 0 {
                    close = Some(idx + 1);
                    break;
                }
            }
            b'[' => bracket += 1,
            b']' => bracket = bracket.saturating_sub(1),
            b'{' => brace += 1,
            b'}' => brace = brace.saturating_sub(1),
            _ => {}
        }
    }
    let after_params = close?;
    let tail = header.get(after_params..)?;
    let tbytes = tail.as_bytes();
    let mut t_paren = 0usize;
    let mut t_angle = 0usize;
    for (i, &b) in tbytes.iter().enumerate() {
        match b {
            b'(' => t_paren += 1,
            b')' => t_paren = t_paren.saturating_sub(1),
            b'<' => t_angle += 1,
            b'>' => t_angle = t_angle.saturating_sub(1),
            b'&' if t_paren == 0 && t_angle == 0 => {
                let pos = tail.get(..i)?.trim_end().len();
                return Some(after_params + pos);
            }
            b'-' if t_paren == 0 && t_angle == 0 && tbytes.get(i + 1) == Some(&b'>') => {
                let pos = tail.get(..i)?.trim_end().len();
                return Some(after_params + pos);
            }
            _ => {}
        }
    }
    None
}

fn format_witness_line(
    typed: &TypedProgram,
    label_kind: &str,
    steps: &[WitnessStep],
) -> Option<String> {
    if steps.is_empty() {
        return None;
    }
    let mut parts = Vec::new();
    for step in steps.iter().take(4) {
        let mut label = String::new();
        if let Some(call) = &step.call {
            label.push('`');
            label.push_str(call);
            label.push('`');
        }
        if let Some(cause) = step.cause {
            if !label.is_empty() {
                label.push_str(" — ");
            }
            label.push_str(cause.as_str());
        }
        if let Some(detail) = &step.detail {
            if !label.is_empty() {
                label.push_str(" (");
                label.push_str(detail);
                label.push(')');
            } else {
                label.push_str(detail);
            }
        }
        if let Some(span) = step.at
            && span.file != FileId::BUILTIN
            && let Some(file) = typed.hir.files().find(|f| f.id == span.file)
            && let Some(loc) = file
                .original()
                .source()
                .location(file.authored_span(span).start)
        {
            let line = loc.line;
            let name = file.path.file_name().map_or_else(
                || file.path.display().to_string(),
                |n| n.to_string_lossy().into_owned(),
            );
            if !label.is_empty() {
                label.push_str(&format!(" ({name}:{line})"));
            } else {
                label.push_str(&format!("{name}:{line}"));
            }
        }
        if !label.is_empty() {
            parts.push(label);
        }
    }
    if parts.is_empty() {
        return None;
    }
    let suffix = if steps.len() > 4 { " → …" } else { "" };
    Some(format!("⚠ **{label_kind}** {}{suffix}", parts.join(" → ")))
}

/// Pipeline-aware `textDocument/signatureHelp`.
///
/// In `Array::map(xs, |)`, `activeParameter` is `1`.
/// In `xs |> Array::map(|)`, parameter 0 (`xs`) is already supplied by `|>`,
/// so `activeParameter` is automatically offset by `+1`!
pub(crate) fn signature_help(state: &mut LspState, params: &Value) -> Option<Value> {
    let (uri, line, character) = extract_position(params)?;
    let text = state.documents.get(uri)?.clone();
    let offset = line_col_to_offset(&text, line, character)?;

    let (open_paren, active_commas) = find_enclosing_call_paren(&text, offset)?;
    let callee_end = open_paren;
    let before_paren = text.get(..callee_end)?.trim_end();
    // Strip trailing `::` for nominal wrap `Type::(...)` / `Type<A>::(...)`.
    let before_wrap = before_paren.strip_suffix("::").unwrap_or(before_paren);
    // Skip optional generic arguments `<...>` before `(` or `::(`.
    let callee_ident_end = strip_trailing_generics(before_wrap);
    let callee_text = before_wrap.get(..callee_ident_end)?;

    // Scan back across `Mod::func` or `func`.
    let bytes = callee_text.as_bytes();
    let mut start = bytes.len();
    while start > 0
        && bytes
            .get(start - 1)
            .copied()
            .is_some_and(|b| is_ident_byte(b) || b == b':')
    {
        start -= 1;
    }
    let callee_path = callee_text.get(start..)?;
    if callee_path.is_empty() {
        return None;
    }

    // Check if this call is the RHS of a pipeline (`|>` or `|> ^`)!
    let before_callee = callee_text.get(..start)?.trim_end();
    let before_marker = before_callee
        .strip_suffix('^')
        .unwrap_or(before_callee)
        .trim_end();
    let is_piped = strip_mode_word(before_marker).trim_end().ends_with("|>");
    let active_param = active_commas + usize::from(is_piped);

    let (ws, typed) = state.best_typed(uri)?;
    let file = typed.hir.files().find(|f| f.path == ws.entry_logical)?;
    let viewer = typed.hir.module_scope(file.id);

    // Resolve callee: prefer HIR resolution at `callee_ident_end - 1`, else resolve by path name.
    let probe_pos = callee_ident_end.saturating_sub(1);
    if file.original().source_text() == text
        && let Some((declaration, _)) = crate::macros::resolved(&typed.hir, file, probe_pos)
    {
        let owner = typed
            .hir
            .file(declaration.definition.name.span.file)
            .original();
        let label = declaration.signature(owner.source_text());
        let parameters = declaration
            .definition
            .parameters
            .iter()
            .map(|parameter| json!({"label":parameter.name.value}))
            .collect::<Vec<_>>();
        let active = active_commas.min(parameters.len().saturating_sub(1));
        return Some(json!({
            "signatures":[{"label":label,"parameters":parameters,"activeParameter":active}],
            "activeSignature":0,"activeParameter":active
        }));
    }
    let probe_pos = file.expanded_offset(probe_pos);
    let def_id = typed
        .hir
        .resolutions()
        .filter(|(span, _)| {
            span.file == file.id
                && probe_pos.is_some_and(|pos| pos >= span.start && pos <= span.end)
        })
        .min_by_key(|(span, _)| span.end.saturating_sub(span.start))
        .and_then(|(_, res)| res.definition())
        .or_else(|| resolve_callee_by_name(&typed.hir, viewer, callee_path))?;

    let (label, param_labels, _ret) = callable_params_for_sig_help(&typed, def_id)?;
    let parameters_json: Vec<Value> = param_labels.iter().map(|p| json!({ "label": p })).collect();
    let clamped_active = if parameters_json.is_empty() {
        0
    } else {
        active_param.min(parameters_json.len() - 1)
    };

    Some(json!({
        "signatures": [{
            "label": label,
            "parameters": parameters_json,
            "activeParameter": clamped_active
        }],
        "activeSignature": 0,
        "activeParameter": clamped_active
    }))
}

fn find_enclosing_call_paren(text: &str, offset: usize) -> Option<(usize, usize)> {
    let bytes = text.get(..offset)?.as_bytes();
    let mut i = bytes.len();
    let mut paren_depth = 0i32;
    let mut bracket_depth = 0i32;
    let mut brace_depth = 0i32;
    let mut commas = 0usize;
    let mut in_string = false;

    while i > 0 {
        i -= 1;
        let Some(&b) = bytes.get(i) else {
            break;
        };
        if in_string {
            if b == b'"' && (i == 0 || bytes.get(i - 1) != Some(&b'\\')) {
                in_string = false;
            }
            continue;
        }
        match b {
            b'"' => in_string = true,
            b')' => paren_depth += 1,
            b'(' => {
                if paren_depth == 0 && bracket_depth == 0 && brace_depth == 0 {
                    return Some((i, commas));
                }
                paren_depth -= 1;
            }
            b']' => bracket_depth += 1,
            b'[' => bracket_depth = (bracket_depth - 1).max(0),
            b'}' => brace_depth += 1,
            b'{' => {
                if brace_depth == 0 {
                    return None;
                }
                brace_depth -= 1;
            }
            b',' if paren_depth == 0 && bracket_depth == 0 && brace_depth == 0 => {
                commas += 1;
            }
            _ => {}
        }
    }
    None
}

fn strip_trailing_generics(s: &str) -> usize {
    let bytes = s.as_bytes();
    if bytes.last() != Some(&b'>') {
        return bytes.len();
    }
    let mut depth = 0i32;
    let mut i = bytes.len();
    while i > 0 {
        i -= 1;
        match bytes.get(i).copied() {
            Some(b'>') => depth += 1,
            Some(b'<') => {
                depth -= 1;
                if depth == 0 {
                    return i;
                }
            }
            Some(b'\n' | b';') => return bytes.len(),
            _ => {}
        }
    }
    bytes.len()
}

fn strip_mode_word(s: &str) -> &str {
    for kw in ["^mut", "mut", "ref"] {
        if let Some(rest) = s.strip_suffix(kw)
            && (rest.is_empty() || rest.ends_with([' ', '\t', '>']))
        {
            return rest;
        }
    }
    s
}

fn resolve_callee_by_name(
    hir: &lang_hir::Program,
    viewer: lang_hir::ScopeId,
    callee_path: &str,
) -> Option<DefinitionId> {
    let resolve_ns = |res: lang_hir::Resolution| -> Option<lang_hir::ScopeId> {
        if let Some(mod_scope) = res.module() {
            return Some(mod_scope);
        }
        let id = res.definition()?;
        match hir.definition(id).kind {
            lang_hir::DefinitionKind::Namespace(s)
            | lang_hir::DefinitionKind::Effect(s)
            | lang_hir::DefinitionKind::Sum(s) => Some(s),
            _ => None,
        }
    };
    let root_entries = [
        hir.scope_entries(viewer)
            .into_iter()
            .filter_map(|(name, res, vis)| {
                hir.is_visible(viewer, viewer, vis).then_some((name, res))
            })
            .collect::<Vec<_>>(),
        hir.visible_prelude_entries(viewer),
    ];
    if callee_path.contains("::") {
        let segments: Vec<&str> = callee_path.split("::").collect();
        let (&member, qual_parts) = segments.split_last()?;
        let (&first_seg, rest_segs) = qual_parts.split_first()?;
        for entries in &root_entries {
            let Some(mut cur_scope) = entries
                .iter()
                .find_map(|(name, res)| (name == first_seg).then(|| resolve_ns(*res)).flatten())
            else {
                continue;
            };
            let mut matched = true;
            for &seg in rest_segs {
                let next = hir
                    .scope_entries(cur_scope)
                    .into_iter()
                    .find_map(|(name, res, _)| (name == seg).then(|| resolve_ns(res)).flatten());
                if let Some(s) = next {
                    cur_scope = s;
                } else {
                    matched = false;
                    break;
                }
            }
            if matched {
                for (m_name, m_res, _) in hir.scope_entries(cur_scope) {
                    if m_name == member
                        && let Some(id) = m_res.definition()
                    {
                        return Some(id);
                    }
                }
            }
        }
        return None;
    }
    for entries in &root_entries {
        for (name, res) in entries {
            if name == callee_path
                && let Some(id) = res.definition()
            {
                return Some(id);
            }
        }
    }
    None
}
