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
    pub(super) file_path: &'a str,
    suppress_checked_index_span: Option<Span>,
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
            file_path: self.file_path,
            suppress_checked_index_span: None,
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
        let root_flags = WalkFlags {
            in_loop: false,
            in_recur_body_direct: false,
            in_fallible_fn: false,
            in_option_fn: false,
            file_path: &file_path,
            suppress_checked_index_span: None,
        };
        for &stmt_id in &ast.items {
            walk_stmt(ctx, env, stmt_id, root_flags);
        }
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
            proofs::check_redundant_proof_base_types(ctx, env, fun);
            proofs::check_redundant_generic_proof_base_types(ctx, env, &fun.generics);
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
            let helper_flags = clean_flags.reset_fn();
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
                    file_path: flags.file_path,
                    suppress_checked_index_span: None,
                };
                exprs::walk_expr(ctx, env, body, body_flags);
            }
        }
        StmtKind::Type(decl) => {
            proofs::check_redundant_generic_proof_base_types(ctx, env, &decl.generics);
            if let TypeDefinition::Function(params, body) = &decl.definition {
                proofs::check_redundant_generic_proof_base_types(ctx, env, params);
                proofs::check_redundant_type_fn_generic(
                    ctx,
                    env,
                    spanned.value.visibility,
                    params,
                    *body,
                );
            }
        }
        StmtKind::Effect {
            generics,
            operations,
            ..
        } => {
            proofs::check_redundant_generic_proof_base_types(ctx, env, generics);
            let op_flags = clean_flags.reset_fn();
            for &op in operations {
                walk_stmt(ctx, env, op, op_flags);
            }
        }
        StmtKind::Sub { items, .. } => {
            let sub_flags = clean_flags.reset_fn();
            for &item in items {
                walk_stmt(ctx, env, item, sub_flags);
            }
        }
        StmtKind::Binding(binding) if let Some(val_id) = binding.value => {
            let lang_syntax::syntax::Binding {
                pattern,
                ty,
                guards,
                fallback,
                ..
            } = binding.as_ref();
            let val_id = &val_id;
            exprs::walk_pattern(ctx, env, *pattern);
            proofs::check_redundant_binding_proof_base_type(ctx, env, *pattern, *ty, guards);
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
            // `redundant_let_discard`: `let _ = expr` where `ty(expr) == Ty::Unit`.
            if matches!(ast.pattern(*pattern).value, Pattern::Wildcard)
                && fallback.is_none()
                && ctx.may_fire(&registry::REDUNDANT_LET_DISCARD)
            {
                let val_span = ast.expr(*val_id).span;
                if let Some(Ty::Unit) = typed.types.get(&val_span)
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
            // Skip if `manual_question_mark` already covers this `match`.
            if let Pattern::Binding(_, bind_name) = &ast.pattern(*pattern).value
                && fallback.is_none()
                && ctx.may_fire(&registry::PREFER_LET_ELSE)
                && let Expr::Match {
                    is_meta: false,
                    mode: Mode::Plain,
                    value: scrutinee,
                    arms,
                } = &ast.expr(*val_id).value
                && arms.len() == 2
                && let (Some(a0), Some(a1)) = (arms.first(), arms.get(1))
                && a0.guard.is_none()
                && a1.guard.is_none()
                && is_let_else_fallback_arm_pattern(ast, a1.pattern)
                && typed.types.get(&ast.expr(a1.body).span) == Some(&Ty::Never)
                && let Expr::Path(p) = &ast.expr(unwrap_single_block_expr(ast, a0.body)).value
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
                let mut builder = ctx.report(
                    &registry::PREFER_LET_ELSE,
                    spanned.span,
                    "`let x = match ...` with a diverging fallback arm can use `let ... else`",
                );
                if guards.is_empty()
                    && ty.is_none()
                    && let Some(stmt_src) = src.get(spanned.span.start..spanned.span.end)
                    && !stmt_src.contains("--")
                    && let Some(ret_name) = p.segments.first().map(|s| s.name.value.as_str())
                    && let Some(scrut_txt) =
                        src.get(ast.expr(*scrutinee).span.start..ast.expr(*scrutinee).span.end)
                    && let Some(else_txt) =
                        src.get(ast.expr(a1.body).span.start..ast.expr(a1.body).span.end)
                    && let Some(pat_txt) = src
                        .get(ast.pattern(a0.pattern).span.start..ast.pattern(a0.pattern).span.end)
                    && let Pattern::Constructor(_, Some(pat_args)) = &ast.pattern(a0.pattern).value
                    && pat_args.len() == 1
                    && let Some(&arg_pat) = pat_args.first()
                    && let Pattern::Binding(_, inner_bind) = &ast.pattern(arg_pat).value
                    && inner_bind.value == ret_name
                {
                    let pat_span = ast.pattern(a0.pattern).span;
                    let rel_start = inner_bind.span.start.saturating_sub(pat_span.start);
                    let rel_end = inner_bind.span.end.saturating_sub(pat_span.start);
                    if rel_end <= pat_txt.len() {
                        let mut rewritten_pat = pat_txt.to_owned();
                        rewritten_pat.replace_range(rel_start..rel_end, &bind_name.value);
                        let else_block = if matches!(ast.expr(a1.body).value, Expr::Block { .. }) {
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
            exprs::walk_expr(ctx, env, *val_id, clean_flags);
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
        StmtKind::WithExpr { expr, .. } => match &ast.expr(*expr).value {
            Expr::Call { callee, args } => {
                exprs::walk_expr(ctx, env, *callee, clean_flags);
                for arg in args {
                    exprs::walk_expr(ctx, env, arg.value, clean_flags);
                }
            }
            _ => exprs::walk_expr(ctx, env, *expr, clean_flags),
        },
        StmtKind::Expr(e) => {
            exprs::walk_expr(ctx, env, *e, clean_flags);
        }
        _ => {}
    }
}
