mod bounds;
mod control_flow;
mod exprs;
mod match_idioms;
mod proofs;
mod recur;
mod util;

use lang_source::{
    fix::{Fix, FixKind, FixSafety, TextEdit},
    span::{FileId, Span},
};
use lang_syntax::syntax::{Expr, Mode, Pattern, StmtId, StmtKind, TypeDefinition};
use lang_ty::Ty;

use crate::{LintContext, passes::util::TypedEnv, registry};

use match_idioms::{classify_manual_question_mark, is_let_else_fallback_arm_pattern};
use util::{pattern_binds_any_name, unwrap_single_block_expr};

#[derive(Clone, Copy)]
pub(super) struct WalkFlags<'a> {
    pub(super) in_loop: bool,
    in_recur_body_direct: bool,
    in_fallible_fn: bool,
    in_option_fn: bool,
    at_top_level: bool,
    in_meta_context: bool,
    check_explicit_panic: bool,
    pub(super) file_path: &'a str,
    suppress_checked_index_span: Option<Span>,
    pub(super) byte_iter_def: Option<lang_hir::DefinitionId>,
}

impl<'a> WalkFlags<'a> {
    fn clear_suppress(self) -> Self {
        Self {
            suppress_checked_index_span: None,
            in_recur_body_direct: false,
            ..self
        }
    }

    fn reset_fn(self) -> Self {
        Self {
            in_loop: false,
            in_recur_body_direct: false,
            in_fallible_fn: false,
            in_option_fn: false,
            at_top_level: false,
            in_meta_context: false,
            check_explicit_panic: self.check_explicit_panic,
            file_path: self.file_path,
            suppress_checked_index_span: None,
            byte_iter_def: None,
        }
    }
}

pub fn run(ctx: &mut LintContext<'_>) {
    let Some(typed) = ctx.typed else {
        return;
    };
    let file_ids: Vec<FileId> = ctx.target_files.iter().copied().collect();
    for file_id in file_ids {
        let Some(file) = typed.hir.files().find(|f| f.id == file_id) else {
            continue;
        };
        let ast = file.ast.clone();
        let src = ctx.source_text(file_id);
        let env = TypedEnv {
            typed,
            file_id,
            ast: &ast,
            src,
        };
        let file_path = file.path.to_string_lossy().replace('\\', "/");
        if ctx.may_fire(&registry::UNREACHABLE_MATCH_ARM) {
            for &arm_span in &typed.staging.unreachable_match_arms {
                if arm_span.file == file_id && !ctx.is_in_pruned_meta_branch(arm_span) {
                    ctx.report(
                        &registry::UNREACHABLE_MATCH_ARM,
                        arm_span,
                        "unreachable `match` arm is already covered by earlier arms",
                    )
                    .with_help("remove this dead arm or reorder more specific patterns before catch-all arms");
                }
            }
        }
        if ctx.may_fire(&registry::REDUNDANT_LOOP_INVARIANT) {
            for &inv_span in &typed.proofs.redundant_loop_invariants {
                if inv_span.file == file_id && !ctx.is_in_pruned_meta_branch(inv_span) {
                    ctx.report(
                        &registry::REDUNDANT_LOOP_INVARIANT,
                        inv_span,
                        "explicit `recur` loop invariant is already inferred by the proof solver",
                    )
                    .with_help("remove this redundant `where` loop invariant");
                }
            }
        }
        if ctx.may_fire(&registry::REDUNDANT_WHERE_RECUR_MEASURE) {
            for &measure_span in &typed.proofs.redundant_recur_measures {
                if measure_span.file == file_id && !ctx.is_in_pruned_meta_branch(measure_span) {
                    ctx.report(
                        &registry::REDUNDANT_WHERE_RECUR_MEASURE,
                        measure_span,
                        "explicit `where recur(...)` measure is redundant; size-change termination already proves termination",
                    )
                    .with_help("remove this `where recur(...)` clause");
                }
            }
        }
        if ctx.may_fire(&registry::REDUNDANT_WHERE_CLAUSE) {
            for &where_span in &typed.proofs.redundant_where_clauses {
                if where_span.file == file_id && !ctx.is_in_pruned_meta_branch(where_span) {
                    ctx.report(
                        &registry::REDUNDANT_WHERE_CLAUSE,
                        where_span,
                        "`where` precondition is already directly entailed by parameter types or earlier `where` clauses",
                    )
                    .with_help("remove this redundant `where` clause");
                }
            }
        }
        if ctx.may_fire(&registry::REDUNDANT_PRIVATE_POSTCONDITION) {
            for &post_span in &typed.proofs.redundant_private_postconditions {
                if post_span.file == file_id && !ctx.is_in_pruned_meta_branch(post_span) {
                    ctx.report(
                        &registry::REDUNDANT_PRIVATE_POSTCONDITION,
                        post_span,
                        "private `where ->` postcondition is already inferred automatically by the solver",
                    )
                    .with_help("remove this redundant private postcondition");
                }
            }
        }
        let root_flags = WalkFlags {
            in_loop: false,
            in_recur_body_direct: false,
            in_fallible_fn: false,
            in_option_fn: false,
            at_top_level: true,
            in_meta_context: false,
            check_explicit_panic: ctx.may_fire(&registry::EXPLICIT_PANIC)
                && !typed.hir.is_testing_stdlib_file(file_id)
                && !file_path.ends_with("_test.ril")
                && !file_path.starts_with("tests/")
                && !file_path.contains("/tests/"),
            file_path: &file_path,
            suppress_checked_index_span: None,
            byte_iter_def: None,
        };
        for &stmt_id in &ast.items {
            walk_stmt(ctx, env, stmt_id, root_flags);
        }
        bounds::check_large_bounds(ctx, env);
        proofs::check_prefer_type_pipelines(ctx, env);
        proofs::check_nested_angle_generic_args(ctx, env);
        proofs::check_type_level_proof_lints(ctx, env);
    }
}

pub(super) fn walk_stmt(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    stmt_id: StmtId,
    flags: WalkFlags<'_>,
) {
    let TypedEnv {
        typed,
        file_id,
        ast,
        src,
    } = env;
    let spanned = ast.stmt(stmt_id);
    if ctx.is_in_pruned_meta_branch(spanned.span) {
        return;
    }
    let clean_flags = flags.clear_suppress();
    match &spanned.value.kind {
        StmtKind::Function(fun) => {
            let fn_def = typed.hir.def_by_name_span(fun.name.span);
            let fn_callable = fn_def.and_then(|id| typed.callables.get(&id));
            let fn_fallible = fn_callable.is_some_and(|c| c.result.is_result(&typed.hir));
            let fn_option = fn_callable.is_some_and(|c| c.result.is_option(&typed.hir));
            proofs::check_proof_placement(ctx, typed, ast, src, fun);
            proofs::check_prefer_precondition_over_panic_guard(
                ctx,
                env,
                spanned.value.visibility,
                &spanned.value.attrs,
                fun,
                fn_fallible,
                flags.file_path,
            );
            for p in &fun.signature.params {
                if let Some(pat) = p.pattern {
                    exprs::walk_pattern(ctx, env, pat);
                }
            }
            let mut helper_flags = clean_flags.reset_fn();
            helper_flags.check_explicit_panic &=
                !fun.is_meta && !typed.hir.stmt_has_test_attr(file_id, &spanned.value);
            for &h in &fun.helpers {
                walk_stmt(ctx, env, h, helper_flags);
            }
            if let Some(body) = fun.body {
                control_flow::check_needless_return(ctx, file_id, ast, src, body);
                let body_flags = WalkFlags {
                    in_loop: false,
                    in_recur_body_direct: false,
                    in_fallible_fn: fn_fallible,
                    in_option_fn: fn_option,
                    at_top_level: false,
                    in_meta_context: fun.is_meta,
                    check_explicit_panic: helper_flags.check_explicit_panic,
                    file_path: flags.file_path,
                    suppress_checked_index_span: None,
                    byte_iter_def: None,
                };
                exprs::walk_expr(ctx, env, body, body_flags);
            }
        }
        StmtKind::Type(decl) => {
            if let TypeDefinition::Function(params, ret, body) = &decl.definition {
                proofs::check_redundant_type_fn_generic(
                    ctx,
                    env,
                    spanned.value.visibility,
                    params,
                    *ret,
                    *body,
                );
                let simplified = proofs::check_simplify_type_fn(
                    ctx,
                    env,
                    spanned.span,
                    spanned.value.visibility,
                    &spanned.value.attrs,
                    decl,
                    params,
                    *ret,
                    *body,
                );
                if !simplified {
                    let tf_flags = WalkFlags {
                        in_meta_context: true,
                        ..clean_flags.reset_fn()
                    };
                    exprs::walk_expr(ctx, env, *body, tf_flags);
                }
            }
        }
        StmtKind::Effect { operations, .. } => {
            let op_flags = clean_flags.reset_fn();
            for &op in operations {
                walk_stmt(ctx, env, op, op_flags);
            }
        }
        StmtKind::Sub { items, .. } => {
            let sub_flags = WalkFlags {
                at_top_level: true,
                ..clean_flags.reset_fn()
            };
            for &item in items {
                walk_stmt(ctx, env, item, sub_flags);
            }
        }
        StmtKind::Binding(binding) if let Some(val_id) = binding.value => {
            let lang_syntax::syntax::Binding {
                storage,
                pattern,
                ty,
                fallback,
                ..
            } = binding.as_ref();
            let val_id = &val_id;
            exprs::walk_pattern(ctx, env, *pattern);
            // `redundant_local_type_annotation` (Allow/pedantic by default)
            if let Some(ty_id) = ty
                && ctx.may_fire(&registry::REDUNDANT_LOCAL_TYPE_ANNOTATION)
            {
                let ty_span = ast.ty(*ty_id).span;
                if typed.proofs.redundant_local_annotations.contains(&ty_span) {
                    let mut builder = ctx
                        .report(
                            &registry::REDUNDANT_LOCAL_TYPE_ANNOTATION,
                            ty_span,
                            "local type annotation duplicates the inferred initializer type",
                        )
                        .with_help("remove the redundant type annotation");
                    if let Some(del_span) = util::colon_type_removal_span(src, file_id, ty_span) {
                        builder = builder.with_fix(Fix {
                            id: format!(
                                "redundant_local_type_annotation:{}:{}",
                                file_id.0, ty_span.start
                            ),
                            title: "Remove redundant type annotation".to_owned(),
                            safety: FixSafety::Safe,
                            kind: FixKind::Lint,
                            is_preferred: true,
                            is_organize_imports: false,
                            edits: vec![TextEdit::new(del_span, String::new())],
                            delta: None,
                        });
                    }
                    let _ = builder;
                }
            }
            // `zero_binding_let`: non-wildcard irrefutable `let` pattern that introduces no names
            // (exempting unit must-consume linear types consumed by pattern, e.g. `let Token = ...`).
            if fallback.is_none()
                && !matches!(ast.pattern(*pattern).value, Pattern::Wildcard)
                && !pattern_binds_any_name(ast, *pattern)
                && ctx.may_fire(&registry::ZERO_BINDING_LET)
            {
                let val_span = ast.expr(*val_id).span;
                let consumes_linear = typed
                    .types
                    .get(&val_span)
                    .is_some_and(|t| typed.is_must_consume(t));
                if !consumes_linear {
                    ctx.report(
                        &registry::ZERO_BINDING_LET,
                        ast.pattern(*pattern).span,
                        "binding pattern introduces no names",
                    )
                    .with_help("use `let _ = ...` or evaluate the expression directly");
                }
            }
            // `redundant_let_discard`:
            // - `let _ = expr` (non-top-level) where `ty(expr) == Ty::Unit` -> `expr`
            // - `meta let _ = expr` (outside compile-time contexts) where `ty(expr) == () | never` -> `meta expr`
            if matches!(ast.pattern(*pattern).value, Pattern::Wildcard)
                && fallback.is_none()
                && ty.is_none()
                && ctx.may_fire(&registry::REDUNDANT_LET_DISCARD)
            {
                let val_span = ast.expr(*val_id).span;
                let val_ty = typed.types.get(&val_span);
                if binding.is_meta {
                    if !flags.in_meta_context
                        && matches!(val_ty, Some(Ty::Unit | Ty::Never))
                        && let Some(val_txt) = src.get(val_span.start..val_span.end)
                    {
                        let needs_parens = !flags.at_top_level
                            && matches!(
                                ast.expr(*val_id).value,
                                Expr::Binary { .. }
                                    | Expr::Pipeline { .. }
                                    | Expr::If { is_meta: false, .. }
                                    | Expr::Match { is_meta: false, .. }
                                    | Expr::GuardMatch { is_meta: false, .. }
                                    | Expr::Per { is_meta: false, .. }
                                    | Expr::Loop { .. }
                            );
                        let replacement = if needs_parens {
                            format!("meta ({val_txt})")
                        } else {
                            format!("meta {val_txt}")
                        };
                        let fix = Fix {
                            id: format!(
                                "redundant_let_discard:{}:{}",
                                file_id.0, spanned.span.start
                            ),
                            title: "Replace with `meta` expression".to_owned(),
                            safety: FixSafety::Safe,
                            kind: FixKind::Lint,
                            is_preferred: true,
                            is_organize_imports: false,
                            edits: vec![TextEdit::new(spanned.span, replacement)],
                            delta: None,
                        };
                        ctx.report(
                            &registry::REDUNDANT_LET_DISCARD,
                            spanned.span,
                            "redundant `meta let _ =` on a compile-time expression; write `meta ...` directly",
                        )
                        .with_fix(fix);
                    }
                } else if !flags.at_top_level
                    && let Some(Ty::Unit) = val_ty
                    && let Some(val_txt) = src.get(val_span.start..val_span.end)
                {
                    let fix = Fix {
                        id: format!("redundant_let_discard:{}:{}", file_id.0, spanned.span.start),
                        title: "Remove redundant `let _ =`".to_owned(),
                        safety: FixSafety::Safe,
                        kind: FixKind::Lint,
                        is_preferred: true,
                        is_organize_imports: false,
                        edits: vec![TextEdit::new(spanned.span, val_txt.to_owned())],
                        delta: None,
                    };
                    ctx.report(
                        &registry::REDUNDANT_LET_DISCARD,
                        spanned.span,
                        "redundant `let _ =` on an expression of type `()`",
                    )
                    .with_fix(fix);
                }
            }
            // `prefer_let_else`: `let x = match e { Pat(v) -> v; (_ | None | Err(_)) -> <never> }`
            // Skip if `manual_question_mark` already covers this `match`, or if `var` binding (which `let ... else` cannot declare).
            if let Pattern::Binding(bind_storage, bind_name) = &ast.pattern(*pattern).value
                && !storage.variable
                && !bind_storage.variable
                && fallback.is_none()
                && ctx.may_fire(&registry::PREFER_LET_ELSE)
                && let Expr::Match {
                    is_meta: false,
                    mode: Mode::Plain,
                    value: scrutinee,
                    arms,
                } = &ast.expr(*val_id).value
                && arms.len() == 2
                && let (Some((a0_pat, None, a0_body)), Some((a1_pat, None, a1_body))) = (
                    arms.first().and_then(|a| a.as_case()),
                    arms.get(1).and_then(|a| a.as_case()),
                )
                && is_let_else_fallback_arm_pattern(ast, a1_pat)
                && typed.types.get(&ast.expr(a1_body).span) == Some(&Ty::Never)
                && let Expr::Path(p) = &ast.expr(unwrap_single_block_expr(ast, a0_body)).value
                && p.segments.len() == 1
                && classify_manual_question_mark(
                    typed,
                    ast,
                    *scrutinee,
                    arms,
                    clean_flags.in_option_fn,
                )
                .is_none()
            {
                let eff_mode = if bind_storage.mode != Mode::Plain {
                    bind_storage.mode
                } else {
                    storage.mode
                };
                let mut builder = ctx.report(
                    &registry::PREFER_LET_ELSE,
                    spanned.span,
                    "`let x = match ...` with a diverging fallback arm can use `let ... else`",
                );
                if ty.is_none()
                    && let Some(stmt_src) = src.get(spanned.span.start..spanned.span.end)
                    && !stmt_src.contains("--")
                    && let Some(ret_name) = p.segments.first().map(|s| s.name.value.as_str())
                    && let Some(scrut_txt) =
                        src.get(ast.expr(*scrutinee).span.start..ast.expr(*scrutinee).span.end)
                    && let Some(else_txt) =
                        src.get(ast.expr(a1_body).span.start..ast.expr(a1_body).span.end)
                    && let Some(pat_txt) =
                        src.get(ast.pattern(a0_pat).span.start..ast.pattern(a0_pat).span.end)
                    && let Pattern::Constructor(_, Some(pat_args)) = &ast.pattern(a0_pat).value
                    && pat_args.len() == 1
                    && let Some(&arg_pat) = pat_args.first()
                    && let Pattern::Binding(inner_st, inner_bind) = &ast.pattern(arg_pat).value
                    && inner_bind.value == ret_name
                    && !inner_st.variable
                    && (eff_mode == Mode::Plain || inner_st.mode == Mode::Plain)
                {
                    let pat_span = ast.pattern(a0_pat).span;
                    let rel_start = inner_bind.span.start.saturating_sub(pat_span.start);
                    let rel_end = inner_bind.span.end.saturating_sub(pat_span.start);
                    if rel_end <= pat_txt.len() {
                        let mut rewritten_pat = pat_txt.to_owned();
                        let replacement_bind = match eff_mode.as_str() {
                            Some(m) => format!("{m} {}", bind_name.value),
                            None => bind_name.value.clone(),
                        };
                        rewritten_pat.replace_range(rel_start..rel_end, &replacement_bind);
                        let else_block = if matches!(ast.expr(a1_body).value, Expr::Block { .. }) {
                            else_txt.trim().to_owned()
                        } else {
                            format!("{{ {} }}", else_txt.trim())
                        };
                        let repl = format!(
                            "let {rewritten_pat} = {} else {else_block}",
                            scrut_txt.trim()
                        );
                        builder = builder.with_fix(Fix {
                            id: format!("prefer_let_else:{}:{}", file_id.0, spanned.span.start),
                            title: "Rewrite as `let ... else`".to_owned(),
                            safety: FixSafety::Safe,
                            kind: FixKind::Lint,
                            is_preferred: true,
                            is_organize_imports: false,
                            edits: vec![TextEdit::new(spanned.span, repl)],
                            delta: None,
                        });
                    }
                }
                let _ = builder;
            }
            let val_flags = if binding.is_meta {
                WalkFlags {
                    in_meta_context: true,
                    ..clean_flags
                }
            } else {
                clean_flags
            };
            exprs::walk_expr(ctx, env, *val_id, val_flags);
            if let Some(fb) = fallback {
                exprs::walk_expr(ctx, env, *fb, clean_flags);
            }
        }
        StmtKind::Defer { body: e, .. } => {
            exprs::walk_expr(ctx, env, *e, clean_flags);
        }
        StmtKind::With(handlers) => {
            for h in handlers {
                exprs::walk_expr(ctx, env, h.value, clean_flags);
            }
        }
        StmtKind::WithCall { call, .. } => {
            exprs::walk_expr(ctx, env, *call, clean_flags);
        }
        StmtKind::Expr(e) => {
            exprs::walk_expr(ctx, env, *e, clean_flags);
        }
        _ => {}
    }
}
