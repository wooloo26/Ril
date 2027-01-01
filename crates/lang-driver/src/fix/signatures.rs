//! Signature synchronization fix synthesis (`@Eff`, `&up`, `-> new(...)`).

use std::collections::BTreeSet;

use lang_access::{Access, InferredReturnMode, InferredSignature};
use lang_hir::{DefinitionId, DefinitionKind, Resolution};
use lang_source::{
    diag::Code,
    fix::{CapabilityDelta, Fix, FixKind, FixSafety, TextEdit},
    span::{FileId, SourceFile, Span},
};
use lang_syntax::syntax::{Ast, ExprId, Function, Mode, StateKind, StmtKind, Visibility};
use lang_ty::{Callable, TypedProgram};

use super::{
    CandidateFix, FixOptions, SkippedFix,
    imports::{file_has_import, import_insert_offset, module_import_path, pascal_case},
};
use crate::PartialAnalysis;

struct SigSyncCtx<'a> {
    partial: &'a PartialAnalysis,
    typed: &'a TypedProgram,
    file_id: FileId,
    def_id: DefinitionId,
    symbol_name: &'a str,
    fun: &'a Function,
    callable: &'a Callable,
    inferred: &'a InferredSignature,
    can_strip: bool,
}

struct ReconciledEffects {
    target_effects: Vec<String>,
    extra_imports: Vec<TextEdit>,
    causal_chain: Vec<String>,
}

struct ReconciledState {
    target_up: Vec<String>,
    target_env: bool,
    target_return: Vec<String>,
}

struct ObligationSpec<'a> {
    effects: &'a [String],
    up_items: &'a [String],
    has_env: bool,
}

/// Phase B1: Synthesizes signature synchronization fixes from `Analysis.fix_meta`.
pub(super) fn synthesize_signature_fixes(
    partial: &PartialAnalysis,
    _options: &FixOptions,
) -> (Vec<CandidateFix>, Vec<SkippedFix>) {
    let mut candidates = Vec::new();
    let mut skipped = Vec::new();
    let (Some(typed), Some(analysis)) = (&partial.typed, &partial.analysis) else {
        return (candidates, skipped);
    };

    // Detect functions whose callers hit E0518/E0520/E0522 requiring `-> new`.
    let need_new_defs = functions_needing_new_return(partial, typed);

    for (&def_id, inferred) in &analysis.fix_meta.inferred_sigs {
        if let Some(cand) = synthesize_function_signature_fix(
            partial,
            typed,
            def_id,
            inferred,
            &need_new_defs,
            &mut skipped,
        ) {
            candidates.push(cand);
        }
    }

    (candidates, skipped)
}

fn synthesize_function_signature_fix(
    partial: &PartialAnalysis,
    typed: &TypedProgram,
    def_id: DefinitionId,
    inferred: &InferredSignature,
    need_new_defs: &BTreeSet<DefinitionId>,
    skipped: &mut Vec<SkippedFix>,
) -> Option<CandidateFix> {
    let def = typed.hir.definition(def_id);
    let file_id = def.name.span.file;
    if typed.hir.is_embedded_stdlib_file(file_id) || typed.hir.file(file_id).is_interface() {
        return None;
    }
    let stmt_id = def.stmt?;
    let file = typed.hir.file(file_id);
    let StmtKind::Function(fun) = &file.ast.stmt(stmt_id).value.kind else {
        return None;
    };
    let body_id = fun.body?;
    let callable = typed.callables.get(&def_id)?;
    if inferred.is_meta {
        return None;
    }

    let symbol_name = def.name.value.clone();
    let vis_str = visibility_str(inferred.visibility);
    let can_strip = !inferred.has_holes && !inferred.has_pruned_meta && !inferred.has_via;
    let mut added: Vec<String> = Vec::new();
    let mut removed: Vec<String> = Vec::new();

    let ctx = SigSyncCtx {
        partial,
        typed,
        file_id,
        def_id,
        symbol_name: &symbol_name,
        fun,
        callable,
        inferred,
        can_strip,
    };

    // 1. Effects reconciliation.
    let effects = reconcile_effects(&ctx, &mut added, &mut removed, skipped);

    // 2. State clauses reconciliation.
    let state = reconcile_state_clauses(fun, inferred, can_strip, &mut added, &mut removed);

    // 2b. `ref fn` / `mut fn` / `^mut fn` declaration prefix reconciliation.
    let mode_label = |m: Mode| match m {
        Mode::Shared => "^mut fn",
        Mode::Mut => "mut fn",
        Mode::Ref => "ref fn",
        _ => "fn",
    };
    let rank = |m: Mode| match m {
        Mode::Shared => 3,
        Mode::Mut => 2,
        Mode::Ref => 1,
        _ => 0,
    };
    let target_write_mode =
        if can_strip || rank(inferred.required_write_mode) > rank(fun.write_mode) {
            inferred.required_write_mode
        } else {
            fun.write_mode
        };
    let write_mode_changed = target_write_mode != fun.write_mode;
    if write_mode_changed {
        if rank(target_write_mode) > rank(fun.write_mode) {
            added.push(mode_label(target_write_mode).to_owned());
        } else {
            removed.push(mode_label(fun.write_mode).to_owned());
        }
    }

    // 3. `-> new` return mode addition (only when needed by a diagnostic / caller).
    let has_arrow = fun.signature.arrow_span.end > fun.signature.arrow_span.start;
    let want_add_new = inferred.return_mode == Some(InferredReturnMode::New)
        && fun.signature.result_mode == Mode::Plain
        && has_arrow
        && need_new_defs.contains(&def_id);
    if want_add_new {
        added.push("-> new".into());
    }

    if added.is_empty() && removed.is_empty() {
        return None;
    }

    // Build exact edits.
    let mut edits = Vec::new();

    if write_mode_changed
        && let Some(wm_edit) =
            build_write_mode_edit(file.source(), &file.ast, stmt_id, fun, target_write_mode)
    {
        edits.push(wm_edit);
    }

    let is_write_mode_tag = |s: &str| matches!(s, "ref fn" | "mut fn" | "^mut fn" | "fn");
    let return_changed = added.iter().any(|s| s.starts_with("new("))
        || removed.iter().any(|s| s.starts_with("new("));
    let obligations_changed = added
        .iter()
        .any(|s| s != "-> new" && !s.starts_with("new(") && !is_write_mode_tag(s))
        || removed
            .iter()
            .any(|s| !s.starts_with("new(") && !is_write_mode_tag(s));
    if obligations_changed {
        let spec = ObligationSpec {
            effects: &effects.target_effects,
            up_items: &state.target_up,
            has_env: state.target_env,
        };
        if let Some(ob_edit) = build_obligation_edit(file.source(), &file.ast, fun, body_id, &spec)
        {
            edits.push(ob_edit);
        } else {
            skipped.push(SkippedFix {
                file: file.path.to_string_lossy().replace('\\', "/"),
                code: "E0612".into(),
                title: format!("Sync signature obligations on `fn {symbol_name}`"),
                safety: FixSafety::Assist,
                reason: "signature obligation span contains inline comments; edit skipped to preserve comments".into(),
                capability_delta: None,
            });
            return None;
        }
    }

    if want_add_new && has_arrow {
        let arrow_span = fun.signature.arrow_span;
        let text = file.source_text();
        let after_arrow = text.get(arrow_span.end..).unwrap_or("");
        let ws = after_arrow.len() - after_arrow.trim_start_matches([' ', '\t']).len();
        let insert_pos = arrow_span.end + ws;
        let replacement = if state.target_return.is_empty() {
            "new ".into()
        } else {
            format!("new({}) ", state.target_return.join(", "))
        };
        edits.push(TextEdit {
            span: Span::new(file_id, insert_pos, insert_pos),
            replacement,
        });
    } else if return_changed && let Some(rm_span) = fun.signature.result_mode_span {
        let replacement = if state.target_return.is_empty() {
            "new".into()
        } else {
            format!("new({})", state.target_return.join(", "))
        };
        edits.push(TextEdit {
            span: rm_span,
            replacement,
        });
    }

    // Signature locations come from the expanded AST. An edit set is atomic:
    // do not offer a partial rewrite if it touches a generated declaration.
    for edit in &mut edits {
        edit.span = file.authored_source_span(edit.span)?;
    }
    edits.extend(effects.extra_imports);
    if edits.is_empty() {
        return None;
    }

    let is_public_or_pkg = !inferred.is_local_where
        && !inferred.is_main
        && matches!(
            inferred.visibility,
            Visibility::Package | Visibility::Public
        );
    let safety = if is_public_or_pkg {
        FixSafety::Contract
    } else {
        FixSafety::Safe
    };

    let delta = CapabilityDelta {
        symbol: symbol_name.clone(),
        visibility: vis_str.to_owned(),
        added: added.clone(),
        removed: removed.clone(),
        causal_chain: effects.causal_chain,
    };
    let summary_parts: Vec<String> = added
        .iter()
        .map(|a| format!("+{a}"))
        .chain(removed.iter().map(|r| format!("-{r}")))
        .collect();
    let code = if added.iter().any(|s| s.starts_with('@')) {
        "E0612"
    } else if !added.is_empty() {
        "E0510"
    } else if removed.iter().any(|s| s.starts_with('@')) {
        "E0626"
    } else {
        "E0529"
    };

    Some(CandidateFix {
        code: code.into(),
        priority: 1,
        fix: Fix {
            id: format!("sync_sig_{symbol_name}"),
            title: format!(
                "Sync signature of `fn {symbol_name}` ({})",
                summary_parts.join(", ")
            ),
            safety,
            kind: FixKind::SignatureSync,
            is_preferred: safety == FixSafety::Safe,
            is_organize_imports: false,
            edits,
            delta: Some(delta),
        },
    })
}

fn reconcile_effects(
    ctx: &SigSyncCtx<'_>,
    added: &mut Vec<String>,
    removed: &mut Vec<String>,
    skipped: &mut Vec<SkippedFix>,
) -> ReconciledEffects {
    let SigSyncCtx {
        partial,
        typed,
        file_id,
        def_id,
        symbol_name,
        fun,
        callable,
        inferred,
        can_strip,
    } = *ctx;
    let file = typed.hir.file(file_id);
    let mut target_effects: Vec<String> = Vec::new();
    let mut extra_imports: Vec<TextEdit> = Vec::new();
    let mut existing_effect_kept: Vec<String> = Vec::new();
    let mut causal_chain: Vec<String> = Vec::new();

    // Keep existing declared effects that are still exercised (or if stripping is forbidden).
    for (idx, decl_eff) in callable.effects.iter().enumerate() {
        let exercised = inferred
            .effects
            .iter()
            .any(|actual| typed.effect_covers(decl_eff, actual));
        let surface = fun
            .signature
            .obligations
            .effect_spans
            .get(idx)
            .and_then(|sp| file.source_text().get(sp.start..sp.end))
            .map(|s| s.trim_start_matches('@').to_owned())
            .unwrap_or_else(|| format_effect_fallback(decl_eff));
        if exercised || !can_strip {
            existing_effect_kept.push(decl_eff.clone());
            target_effects.push(surface);
        } else {
            removed.push(format!("@{surface}"));
        }
    }

    // Add missing inferred effects.
    for eff_label in &inferred.effects {
        if existing_effect_kept
            .iter()
            .any(|d| typed.effect_covers(d, eff_label))
        {
            continue;
        }
        if inferred.is_main && eff_label != "io" {
            skipped.push(SkippedFix {
                file: file.path.to_string_lossy().replace('\\', "/"),
                code: "E0612".into(),
                title: format!("Cannot add user effect `@{eff_label}` to `fn main`"),
                safety: FixSafety::Assist,
                reason: "`fn main` may only declare `@io`; handle user effects with `with`".into(),
                capability_delta: None,
            });
            continue;
        }
        match format_effect_for_scope(typed, def_id, inferred.visibility, eff_label) {
            EffectSpelling::Spelled { surface, import } => {
                added.push(format!("@{surface}"));
                target_effects.push(surface);
                if let Some(chain) = inferred.effect_causes.get(eff_label)
                    && causal_chain.is_empty()
                {
                    causal_chain = chain.clone();
                }
                if let Some(mod_path) = import
                    && !file_has_import(partial, file_id, &mod_path)
                {
                    let insert_at =
                        import_insert_offset(file.original().source(), Some(&typed.hir));
                    extra_imports.push(TextEdit {
                        span: Span::new(file_id, insert_at, insert_at),
                        replacement: format!("use {mod_path}\n"),
                    });
                }
            }
            EffectSpelling::Blocked(reason) => {
                skipped.push(SkippedFix {
                    file: file.path.to_string_lossy().replace('\\', "/"),
                    code: "E0612".into(),
                    title: format!("Sync effect `@{eff_label}` on `fn {symbol_name}`"),
                    safety: FixSafety::Contract,
                    reason,
                    capability_delta: None,
                });
            }
        }
    }

    // Canonical sort of effects: `io` first, then alphabetical, deduplicated.
    target_effects.sort_by(|a, b| (a != "io", a.as_str()).cmp(&(b != "io", b.as_str())));
    target_effects.dedup();

    ReconciledEffects {
        target_effects,
        extra_imports,
        causal_chain,
    }
}

fn reconcile_state_clauses(
    fun: &Function,
    inferred: &InferredSignature,
    can_strip: bool,
    added: &mut Vec<String>,
    removed: &mut Vec<String>,
) -> ReconciledState {
    // `&up(...)` for local where functions.
    let declared_up: Vec<String> = fun
        .signature
        .obligations
        .state
        .iter()
        .filter(|c| c.kind == StateKind::Environment)
        .flat_map(|c| &c.bindings)
        .map(|(st, p)| format_binding_spec(st.variable, st.mode, &p.segments_text()))
        .collect();
    let target_up: Vec<String> = if inferred.is_local_where {
        fn binding_name(spec: &str) -> &str {
            spec.split_whitespace().last().unwrap_or(spec)
        }
        let mut items: Vec<String> = inferred
            .up_captures
            .iter()
            .map(|u| format_binding_spec(u.variable, u.mode, &u.name))
            .collect();
        if !can_strip {
            for existing in &declared_up {
                let existing_name = binding_name(existing);
                if !items.iter().any(|it| binding_name(it) == existing_name) {
                    items.push(existing.clone());
                }
            }
        }
        items.sort();
        items.dedup();
        items
    } else {
        declared_up.clone()
    };
    if target_up != declared_up {
        for item in &target_up {
            if !declared_up.contains(item) {
                added.push(format!("&up({item})"));
            }
        }
        for item in &declared_up {
            if !target_up.contains(item) {
                removed.push(format!("&up({item})"));
            }
        }
    }

    // `-> new(...)` contained provenance sync.
    let declared_return: Vec<String> = fun
        .signature
        .result_contained
        .iter()
        .map(|(st, p)| format_binding_spec(false, st.mode, &p.segments_text()))
        .collect();
    let target_return: Vec<String> = if fun.signature.result_mode == Mode::New {
        let mut items: Vec<String> = inferred
            .return_contained
            .iter()
            .map(|(acc, name)| format_binding_spec(false, access_to_mode(*acc), name))
            .collect();
        if !can_strip {
            for existing in &declared_return {
                if !items.contains(existing) {
                    items.push(existing.clone());
                }
            }
        }
        items.sort();
        items.dedup();
        items
    } else {
        declared_return.clone()
    };
    if target_return != declared_return {
        for item in &target_return {
            if !declared_return.contains(item) {
                added.push(format!("new({item})"));
            }
        }
        for item in &declared_return {
            if !target_return.contains(item) {
                removed.push(format!("new({item})"));
            }
        }
    }

    let declared_env = fun
        .signature
        .obligations
        .state
        .iter()
        .any(|c| c.kind == StateKind::Env);
    let target_env = inferred.needs_capture || (!can_strip && declared_env);
    if target_env && !declared_env {
        added.push("&env".to_owned());
    } else if !target_env && declared_env {
        removed.push("&env".to_owned());
    }

    ReconciledState {
        target_up,
        target_env,
        target_return,
    }
}

fn build_write_mode_edit(
    sf: &SourceFile,
    ast: &Ast,
    stmt_id: lang_syntax::syntax::StmtId,
    fun: &Function,
    target: Mode,
) -> Option<TextEdit> {
    let stmt_start = ast.stmt(stmt_id).span.start;
    let name_start = fun.name.span.start;
    if stmt_start > name_start || name_start > sf.text().len() {
        return None;
    }
    let header = sf.text().get(stmt_start..name_start)?;
    let trimmed = header.trim_end();
    let fn_rel = trimmed.strip_suffix("fn")?.len();
    let fn_pos = stmt_start + fn_rel;
    let before_fn = sf.text().get(stmt_start..fn_pos)?;
    let prefix_start = match fun.write_mode {
        Mode::Shared => {
            let t = before_fn.trim_end();
            let rel = t.strip_suffix("^mut")?.len();
            stmt_start + rel
        }
        Mode::Mut => {
            let t = before_fn.trim_end();
            let rel = t.strip_suffix("mut")?.len();
            stmt_start + rel
        }
        Mode::Ref => {
            let t = before_fn.trim_end();
            let rel = t.strip_suffix("ref")?.len();
            stmt_start + rel
        }
        _ => fn_pos,
    };
    let replacement = match target {
        Mode::Shared => "^mut ",
        Mode::Mut => "mut ",
        Mode::Ref => "ref ",
        _ => "",
    };
    Some(TextEdit {
        span: Span::new(sf.id(), prefix_start, fn_pos),
        replacement: replacement.to_owned(),
    })
}

fn build_obligation_edit(
    sf: &SourceFile,
    ast: &Ast,
    fun: &Function,
    body_id: ExprId,
    spec: &ObligationSpec<'_>,
) -> Option<TextEdit> {
    let start = fun.signature.params_close_span.end;
    let has_arrow = fun.signature.arrow_span.end > fun.signature.arrow_span.start;
    let end = if has_arrow {
        fun.signature.arrow_span.start
    } else {
        ast.expr(body_id).span.start
    };
    if start > end || end > sf.text().len() {
        return None;
    }
    let slice = sf.text().get(start..end)?;
    // Comment safety: never destroy comments embedded between `)` and `->` / `{`.
    if slice.contains("--") {
        return None;
    }
    let mut parts: Vec<String> = Vec::new();
    for eff in spec.effects {
        parts.push(format!("@{eff}"));
    }
    for eff_path in &fun.signature.obligations.effects {
        if let [seg] = eff_path.segments.as_slice()
            && seg.arguments.is_empty()
            && lang_syntax::syntax::ForbiddenBehavior::from_name(&seg.name.value).is_some()
        {
            let tag = format!("@{}", seg.name.value);
            if !parts.contains(&tag) {
                parts.push(tag);
            }
        }
    }
    if !fun.signature.obligations.forbids.is_empty() {
        let forbid_items: Vec<&str> = fun
            .signature
            .obligations
            .forbids
            .iter()
            .filter_map(|p| sf.text().get(p.span.start..p.span.end))
            .collect();
        if !forbid_items.is_empty() {
            parts.push(format!("@no({})", forbid_items.join(", ")));
        }
    }
    if !spec.up_items.is_empty() {
        parts.push(format!("&up({})", spec.up_items.join(", ")));
    }
    if spec.has_env {
        parts.push("&env".to_owned());
    }
    let replacement = if parts.is_empty() {
        " ".to_owned()
    } else {
        format!(" {} ", parts.join(" "))
    };
    if slice == replacement {
        return None;
    }
    Some(TextEdit {
        span: Span::new(sf.id(), start, end),
        replacement,
    })
}

fn functions_needing_new_return(
    partial: &PartialAnalysis,
    typed: &TypedProgram,
) -> BTreeSet<DefinitionId> {
    let mut out = BTreeSet::new();
    for diag in &partial.diagnostics {
        if !matches!(
            diag.code,
            Some(Code::E0510 | Code::E0520 | Code::E0522 | Code::E0544 | Code::E0546 | Code::E0548)
        ) {
            continue;
        }
        let Some(span) = diag.primary else {
            continue;
        };
        // Check if `span` is inside a function body or covers a call to a function.
        for (_, def_id) in typed.hir.references_within(span) {
            if typed.hir.definition(def_id).kind == DefinitionKind::Function {
                out.insert(def_id);
            }
        }
        // Also check enclosing function for E0510/E0544/E0546/E0548.
        if matches!(
            diag.code,
            Some(Code::E0510 | Code::E0544 | Code::E0546 | Code::E0548)
        ) {
            for &def_id in typed.callables.keys() {
                let def = typed.hir.definition(def_id);
                if def.name.span.file == span.file
                    && let Some(stmt) = def.stmt
                {
                    let stmt_span = typed.hir.file(span.file).ast.stmt(stmt).span;
                    if span.start >= stmt_span.start && span.end <= stmt_span.end {
                        out.insert(def_id);
                    }
                }
            }
        }
    }
    out
}

enum EffectSpelling {
    Spelled {
        surface: String,
        import: Option<String>,
    },
    Blocked(String),
}

/// Formats a canonical internal effect label into the shortest valid surface path in `fn_def`'s scope.
fn format_effect_for_scope(
    typed: &TypedProgram,
    fn_def_id: DefinitionId,
    fn_vis: Visibility,
    eff_label: &str,
) -> EffectSpelling {
    if eff_label == "io" {
        return EffectSpelling::Spelled {
            surface: "io".into(),
            import: None,
        };
    }
    if eff_label.contains('#') {
        return EffectSpelling::Blocked(
            "local block effect cannot escape into function signature (E0612)".into(),
        );
    }
    let Some(eff_def_id) = typed.hir.effect_by_label(eff_label) else {
        return EffectSpelling::Blocked(format!("effect `{eff_label}` cannot be resolved"));
    };
    let eff_def = typed.hir.definition(eff_def_id);
    let fn_def = typed.hir.definition(fn_def_id);

    // Visibility check (E0910): public/pkg signature cannot expose a less-visible effect.
    if fn_vis > eff_def.visibility && !matches!(fn_vis, Visibility::Private) {
        return EffectSpelling::Blocked(format!(
            "effect `{}` has `{}` visibility and cannot appear in `{}` signature (E0910)",
            eff_def.name.value,
            visibility_str(eff_def.visibility),
            visibility_str(fn_vis),
        ));
    }

    // 1. Direct or `Super::` chain lookup in scope hierarchy.
    let mut cur_scope = fn_def.scope;
    let mut super_depth = 0usize;
    loop {
        for (name, res, _) in typed.hir.scope_entries(cur_scope) {
            if res == Resolution::Definition(eff_def_id) {
                let prefix = "Super::".repeat(super_depth);
                return EffectSpelling::Spelled {
                    surface: format!("{prefix}{name}"),
                    import: None,
                };
            }
            if let Resolution::Module(mod_scope) | Resolution::TypeAndModule(_, mod_scope) = res {
                for (sub_name, sub_res, _) in typed.hir.scope_entries(mod_scope) {
                    if sub_res == Resolution::Definition(eff_def_id) {
                        let prefix = "Super::".repeat(super_depth);
                        return EffectSpelling::Spelled {
                            surface: format!("{prefix}{name}::{sub_name}"),
                            import: None,
                        };
                    }
                }
            }
        }
        if let Some(parent) = typed.hir.scope_parent(cur_scope) {
            cur_scope = parent;
            super_depth += 1;
        } else {
            break;
        }
    }

    // 2. Check module root scope of the defining file (in case `fn_def` is inside a `where` helper).
    let file_scope = typed.hir.module_scope(fn_def.name.span.file);
    for (name, res, _) in typed.hir.scope_entries(file_scope) {
        if res == Resolution::Definition(eff_def_id) {
            return EffectSpelling::Spelled {
                surface: name,
                import: None,
            };
        }
        if let Resolution::Module(mod_scope) = res {
            for (sub_name, sub_res, _) in typed.hir.scope_entries(mod_scope) {
                if sub_res == Resolution::Definition(eff_def_id) {
                    return EffectSpelling::Spelled {
                        surface: format!("{name}::{sub_name}"),
                        import: None,
                    };
                }
            }
        }
    }

    // 3. Same-package module import synthesis (`use pkg/...` or `use pkg as Name`).
    let eff_file = typed.hir.file(eff_def.name.span.file);
    if typed
        .hir
        .is_visible(eff_def.scope, file_scope, eff_def.visibility)
        && let Some(mod_path) = module_import_path(&typed.hir, &eff_file.path)
        && let Some(mod_ident) = eff_file
            .path
            .file_stem()
            .and_then(std::ffi::OsStr::to_str)
            .map(pascal_case)
    {
        return EffectSpelling::Spelled {
            surface: format!("{mod_ident}::{}", eff_def.name.value),
            import: Some(mod_path),
        };
    }

    EffectSpelling::Blocked(format!(
        "effect `{}` is not reachable or visible from `fn {}`",
        eff_def.name.value, fn_def.name.value
    ))
}

fn format_effect_fallback(label: &str) -> String {
    label.rsplit("::").next().unwrap_or(label).to_owned()
}

fn format_binding_spec(variable: bool, mode: Mode, name: &str) -> String {
    let mut parts = Vec::new();
    if variable {
        parts.push("var");
    }
    if let Some(m) = mode.as_str() {
        parts.push(m);
    }
    parts.push(name);
    parts.join(" ")
}

const fn access_to_mode(access: Access) -> Mode {
    match access {
        Access::Immutable => Mode::Plain,
        Access::Ref => Mode::Ref,
        Access::Mut => Mode::Mut,
        Access::Shared => Mode::Shared,
    }
}

const fn visibility_str(vis: Visibility) -> &'static str {
    match vis {
        Visibility::Private => "private",
        Visibility::Package => "pkg",
        Visibility::Public => "pub",
    }
}

trait PathExt {
    fn segments_text(&self) -> String;
}

impl PathExt for lang_syntax::syntax::Path {
    fn segments_text(&self) -> String {
        self.segments
            .iter()
            .map(|s| s.name.value.as_str())
            .collect::<Vec<_>>()
            .join("::")
    }
}
