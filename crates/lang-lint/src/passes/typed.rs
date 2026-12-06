//! TypedProgram lint pass: type-aware correctness, idiom, and performance rules.

use lang_hir::{DefinitionId, DefinitionKind, Intrinsic};
use lang_sema::ty::{Callable, GenericValue, Ty, TypedProgram};
use lang_source::{
    fix::{Fix, FixKind, FixSafety, TextEdit},
    span::{FileId, Span},
};
use lang_syntax::syntax::{
    Ast, Expr, ExprId, Function, LiteralKind, Mode, Pattern, StmtId, StmtKind, StringPart,
    Transfer, Type, TypeDefinition,
};

use crate::{LintContext, ProofPlacement, registry};

#[derive(Clone, Copy)]
struct WalkFlags<'a> {
    in_loop: bool,
    in_recur_body_direct: bool,
    in_fallible_fn: bool,
    in_option_fn: bool,
    file_path: &'a str,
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
        let file_path = file.path.to_string_lossy().replace('\\', "/");
        if ctx.may_fire(&registry::UNREACHABLE_MATCH_ARM) {
            for &arm_span in &typed.unreachable_match_arms {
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
            walk_stmt(ctx, typed, file_id, &ast, src, stmt_id, root_flags);
        }
        check_prefer_type_pipelines(ctx, typed, file_id, &ast, src);
    }
}

#[allow(clippy::too_many_arguments)]
fn walk_stmt(
    ctx: &mut LintContext<'_>,
    typed: &TypedProgram,
    file_id: FileId,
    ast: &Ast,
    src: &str,
    stmt_id: StmtId,
    flags: WalkFlags<'_>,
) {
    let spanned = ast.stmt(stmt_id);
    if ctx.is_in_pruned_meta_branch(spanned.span) {
        return;
    }
    let clean_flags = flags.clear_suppress();
    match &spanned.value.kind {
        StmtKind::Function(fun) => {
            let fn_def = typed
                .hir
                .definitions()
                .find(|(_, d)| d.name.span == fun.name.span)
                .map(|(id, _)| id);
            let fn_callable = fn_def.and_then(|id| typed.callables.get(&id));
            let fn_fallible = fn_callable.is_some_and(|c| c.result.is_result(&typed.hir));
            let fn_option = fn_callable.is_some_and(|c| c.result.is_option(&typed.hir));
            check_redundant_proof_base_types(
                ctx,
                typed,
                file_id,
                ast,
                src,
                fun,
                fn_callable.map(|v| &**v),
            );
            check_redundant_generic_proof_base_types(ctx, typed, file_id, src, &fun.generics);
            check_proof_placement(ctx, typed, ast, src, fun);
            let helper_flags = clean_flags.reset_fn();
            for &h in &fun.helpers {
                walk_stmt(ctx, typed, file_id, ast, src, h, helper_flags);
            }
            if let Some(body) = fun.body {
                check_needless_return(ctx, file_id, ast, src, body);
                let body_flags = WalkFlags {
                    in_loop: false,
                    in_recur_body_direct: false,
                    in_fallible_fn: fn_fallible,
                    in_option_fn: fn_option,
                    file_path: flags.file_path,
                    suppress_checked_index_span: None,
                };
                walk_expr(ctx, typed, file_id, ast, src, body, body_flags);
            }
        }
        StmtKind::Type(decl) => {
            check_redundant_generic_proof_base_types(ctx, typed, file_id, src, &decl.generics);
            if let TypeDefinition::Function(params, _) = &decl.definition {
                check_redundant_generic_proof_base_types(ctx, typed, file_id, src, params);
            }
        }
        StmtKind::Effect {
            generics,
            operations,
            ..
        } => {
            check_redundant_generic_proof_base_types(ctx, typed, file_id, src, generics);
            let op_flags = clean_flags.reset_fn();
            for &op in operations {
                walk_stmt(ctx, typed, file_id, ast, src, op, op_flags);
            }
        }
        StmtKind::Sub { items, .. } => {
            let sub_flags = clean_flags.reset_fn();
            for &item in items {
                walk_stmt(ctx, typed, file_id, ast, src, item, sub_flags);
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
            check_redundant_binding_proof_base_type(
                ctx, typed, file_id, ast, src, *pattern, *ty, guards,
            );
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
                let _ = (bind_name, scrutinee);
                ctx.report(
                    &registry::PREFER_LET_ELSE,
                    spanned.span,
                    "`let x = match ...` with a diverging fallback arm can use `let ... else`",
                );
            }
            walk_expr(ctx, typed, file_id, ast, src, *val_id, clean_flags);
            if let Some(fb) = fallback {
                walk_expr(ctx, typed, file_id, ast, src, *fb, clean_flags);
            }
        }
        StmtKind::Defer(e) => {
            walk_expr(ctx, typed, file_id, ast, src, *e, clean_flags);
        }
        StmtKind::With(h) => {
            walk_expr(ctx, typed, file_id, ast, src, h.value, clean_flags);
        }
        StmtKind::WithExpr { expr, .. } => match &ast.expr(*expr).value {
            Expr::Call { callee, args } => {
                walk_expr(ctx, typed, file_id, ast, src, *callee, clean_flags);
                for arg in args {
                    walk_expr(ctx, typed, file_id, ast, src, arg.value, clean_flags);
                }
            }
            _ => walk_expr(ctx, typed, file_id, ast, src, *expr, clean_flags),
        },
        StmtKind::Expr(e) => {
            walk_expr(ctx, typed, file_id, ast, src, *e, clean_flags);
        }
        _ => {}
    }
}

fn check_needless_return(
    ctx: &mut LintContext<'_>,
    file_id: FileId,
    ast: &Ast,
    src: &str,
    body_id: ExprId,
) {
    if !ctx.may_fire(&registry::NEEDLESS_RETURN) {
        return;
    }
    let Expr::Block { statements, .. } = &ast.expr(body_id).value else {
        return;
    };
    // CRITICAL Ril exclusion: top-level statement `with ctl` gives `return` special answer semantics!
    let has_with_ctl = statements
        .iter()
        .any(|&s| matches!(&ast.stmt(s).value.kind, StmtKind::With(h) if h.is_ctl));
    if has_with_ctl {
        return;
    }
    let Some(&last_stmt) = statements.last() else {
        return;
    };
    if let StmtKind::Expr(last_expr) = ast.stmt(last_stmt).value.kind
        && let Expr::Transfer {
            kind: Transfer::Return,
            value: Some(val_id),
        } = ast.expr(last_expr).value
    {
        let ret_span = ast.expr(last_expr).span;
        let val_span = ast.expr(val_id).span;
        if let Some(val_txt) = src.get(val_span.start..val_span.end) {
            let fix = Fix {
                id: format!("needless_return:{}:{}", file_id.0, ret_span.start),
                title: "Remove unnecessary `return` keyword".to_owned(),
                safety: FixSafety::Safe,
                kind: FixKind::Lint,
                is_preferred: true,
                is_organize_imports: false,
                edits: vec![TextEdit::new(ret_span, val_txt.to_owned())],
                delta: None,
            };
            ctx.report(
                &registry::NEEDLESS_RETURN,
                ret_span,
                "unnecessary `return` on final expression of function",
            )
            .with_fix(fix);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn walk_expr(
    ctx: &mut LintContext<'_>,
    typed: &TypedProgram,
    file_id: FileId,
    ast: &Ast,
    src: &str,
    expr_id: ExprId,
    flags: WalkFlags<'_>,
) {
    let spanned = ast.expr(expr_id);
    let span = spanned.span;
    if ctx.is_in_pruned_meta_branch(span) {
        return;
    }
    let clean_flags = flags.clear_suppress();

    match &spanned.value {
        Expr::Block {
            statements,
            helpers,
        } => {
            let block_flags = WalkFlags {
                in_recur_body_direct: flags.in_recur_body_direct,
                ..clean_flags
            };
            check_block_statements(
                ctx,
                typed,
                file_id,
                ast,
                src,
                statements,
                block_flags,
                false,
            );
            let helper_flags = clean_flags.reset_fn();
            for &h in helpers {
                walk_stmt(ctx, typed, file_id, ast, src, h, helper_flags);
            }
        }
        Expr::With {
            handlers,
            statements,
            helpers,
        } => {
            let has_ctl = handlers.iter().any(|h| h.is_ctl);
            for h in handlers {
                walk_expr(ctx, typed, file_id, ast, src, h.value, clean_flags);
            }
            check_block_statements(
                ctx,
                typed,
                file_id,
                ast,
                src,
                statements,
                clean_flags,
                has_ctl,
            );
            let helper_flags = clean_flags.reset_fn();
            for &h in helpers {
                walk_stmt(ctx, typed, file_id, ast, src, h, helper_flags);
            }
        }
        Expr::Binary { op, left, right } => {
            let l_span = ast.expr(*left).span;
            let r_span = ast.expr(*right).span;
            let l_txt = src.get(l_span.start..l_span.end).unwrap_or("").trim();
            let r_txt = src.get(r_span.start..r_span.end).unwrap_or("").trim();

            // `redundant_checked_access_fallback`: `xs?[i] ?? fb` / `m?[k] ?? fb` when proved in bounds/present.
            let mut suppress_left_checked = None;
            if op.value == "??"
                && let Expr::Index {
                    base,
                    index,
                    safe: true,
                } = &ast.expr(*left).value
                && typed.proved_checked_ops.contains(&l_span)
                && ctx.may_fire(&registry::REDUNDANT_CHECKED_ACCESS_FALLBACK)
            {
                suppress_left_checked = Some(l_span);
                let base_span = ast.expr(*base).span;
                let idx_span = ast.expr(*index).span;
                let builder = ctx
                    .report(
                        &registry::REDUNDANT_CHECKED_ACCESS_FALLBACK,
                        span,
                        "checked `?[...]` access with `??` fallback is redundant because the access is already statically proved in bounds/present",
                    )
                    .with_help("use direct `[...]` indexing without `??`");
                if let (Some(base_txt), Some(idx_txt)) = (
                    src.get(base_span.start..base_span.end),
                    src.get(idx_span.start..idx_span.end),
                ) {
                    let repl = format!("{base_txt}[{idx_txt}]");
                    let _ = builder.with_fix(Fix {
                        id: format!(
                            "redundant_checked_access_fallback:{}:{}",
                            file_id.0, span.start
                        ),
                        title: format!("Replace with `{repl}`"),
                        safety: FixSafety::Safe,
                        kind: FixKind::Lint,
                        is_preferred: true,
                        is_organize_imports: false,
                        edits: vec![TextEdit::new(span, repl)],
                        delta: None,
                    });
                }
            }

            // `prefer_in_range`: `x >= lo && x < hi` / `x <= hi` -> `in(x, lo..hi)` / `in(x, lo..=hi)`
            if op.value == "&&" && ctx.may_fire(&registry::PREFER_IN_RANGE) {
                check_prefer_in_range(
                    ctx,
                    typed,
                    file_id,
                    ast,
                    src,
                    span,
                    *left,
                    *right,
                    clean_flags.file_path,
                );
            }

            // `self_assignment`: `x = x`
            if op.value == "="
                && l_txt == r_txt
                && is_simple_place(ast, *left)
                && ctx.may_fire(&registry::SELF_ASSIGNMENT)
            {
                ctx.report(
                    &registry::SELF_ASSIGNMENT,
                    span,
                    format!("self-assignment `{l_txt} = {l_txt}` has no effect"),
                );
            }

            // `string_concat_in_loop`: `s = "{s}..."` on outer var str in loop.
            if clean_flags.in_loop
                && op.value == "="
                && matches!(typed.types.get(&l_span), Some(Ty::Str))
                && let Expr::Interpolated(parts) = &ast.expr(*right).value
                && ctx.may_fire(&registry::STRING_CONCAT_IN_LOOP)
            {
                let references_lhs = parts.iter().any(|part| {
                    if let StringPart::Interpolation(e) = part {
                        src.get(ast.expr(*e).span.start..ast.expr(*e).span.end)
                            .map(str::trim)
                            == Some(l_txt)
                    } else {
                        false
                    }
                });
                if references_lhs {
                    ctx.report(
                        &registry::STRING_CONCAT_IN_LOOP,
                        span,
                        "repeated string interpolation onto an outer `var` in a loop is O(n²)",
                    )
                    .with_help(
                        "use `let mut b = String::builder()`, `String::push(mut b, ...)`, and `String::finish(ref b)`",
                    );
                }
            }

            // `self_comparison`: exempt `f64` (and generic/composite types that may contain `f64`)
            // for `==` / `!=` (IEEE-754 NaN test).
            if matches!(op.value.as_str(), "==" | "!=" | "<" | "<=" | ">" | ">=")
                && l_txt == r_txt
                && is_pure_syntactic(ast, *left)
                && ctx.may_fire(&registry::SELF_COMPARISON)
            {
                let is_f64_eq = matches!(op.value.as_str(), "==" | "!=")
                    && typed.types.get(&l_span).is_some_and(may_contain_f64);
                if !is_f64_eq {
                    ctx.report(
                        &registry::SELF_COMPARISON,
                        span,
                        format!(
                            "comparing `{l_txt}` to itself with `{}` is always constant",
                            op.value
                        ),
                    );
                }
            }

            // `erasing_op`: pure `int` `x * 0`, `0 * x`, `0 / x`, `x & 0`, `x ^ x`, `x - x`.
            if matches!(typed.types.get(&l_span), Some(Ty::Int))
                && matches!(typed.types.get(&r_span), Some(Ty::Int))
                && ctx.may_fire(&registry::ERASING_OP)
            {
                let erasing = match op.value.as_str() {
                    "*" | "&" => {
                        (is_zero_int(ast, *right) && is_pure_syntactic(ast, *left))
                            || (is_zero_int(ast, *left) && is_pure_syntactic(ast, *right))
                    }
                    "/" => is_zero_int(ast, *left) && is_pure_syntactic(ast, *right),
                    "^" | "-" => l_txt == r_txt && is_pure_syntactic(ast, *left),
                    _ => false,
                };
                if erasing {
                    ctx.report(
                        &registry::ERASING_OP,
                        span,
                        format!(
                            "integer expression `{l_txt} {} {r_txt}` always evaluates to `0`",
                            op.value
                        ),
                    );
                }
            }

            // `redundant_bool_branch`: `x == true` → `x`, `x == false` → `!x`.
            if op.value == "=="
                && matches!(typed.types.get(&l_span), Some(Ty::Bool))
                && let Expr::Literal(lit) = &ast.expr(*right).value
                && lit.kind == LiteralKind::Bool
                && ctx.may_fire(&registry::REDUNDANT_BOOL_BRANCH)
            {
                let repl = if lit.text == "true" {
                    l_txt.to_owned()
                } else {
                    format!("!{l_txt}")
                };
                let fix = Fix {
                    id: format!("redundant_bool_branch:{}:{}", file_id.0, span.start),
                    title: format!("Simplify to `{repl}`"),
                    safety: FixSafety::Safe,
                    kind: FixKind::Lint,
                    is_preferred: true,
                    is_organize_imports: false,
                    edits: vec![TextEdit::new(span, repl)],
                    delta: None,
                };
                ctx.report(
                    &registry::REDUNDANT_BOOL_BRANCH,
                    span,
                    "redundant comparison with boolean literal",
                )
                .with_fix(fix);
            }

            let left_flags = WalkFlags {
                suppress_checked_index_span: suppress_left_checked,
                ..clean_flags
            };
            walk_expr(ctx, typed, file_id, ast, src, *left, left_flags);
            walk_expr(ctx, typed, file_id, ast, src, *right, clean_flags);
        }
        Expr::If {
            is_meta,
            condition,
            yes,
            no,
        } => {
            if !*is_meta
                && let Some(cond_expr) = condition.as_single_expr()
                && let Some(&always) = typed.proved_conditions.get(&ast.expr(cond_expr).span)
                && ctx.may_fire(&registry::REDUNDANT_BOUNDS_CHECK)
            {
                let cond_span = ast.expr(cond_expr).span;
                let verdict = if always {
                    "always true"
                } else {
                    "always false"
                };
                let help = if always {
                    "this check is already discharged by the proof solver; simplify to the `if` branch body"
                } else {
                    "this check is already proved unreachable; simplify to the `else` branch or remove"
                };
                ctx.report(
                    &registry::REDUNDANT_BOUNDS_CHECK,
                    cond_span,
                    format!("condition is statically proved {verdict}"),
                )
                .with_help(help);
            }
            if !*is_meta {
                // `unreachable_code` on literal `if false`.
                if let Some(c) = condition.as_single_expr()
                    && is_bool_lit(ast, c, false)
                    && ctx.may_fire(&registry::UNREACHABLE_CODE)
                {
                    ctx.report(
                        &registry::UNREACHABLE_CODE,
                        ast.expr(*yes).span,
                        "branch under literal `if false` is unreachable",
                    );
                }

                // `identical_branches` and `redundant_bool_branch` (`if c { true } else { false }`).
                if let Some(no_id) = no {
                    let yes_inner = single_block_expr(ast, *yes);
                    let no_inner = single_block_expr(ast, *no_id);
                    if let (Some(c), Some(yi), Some(ni)) =
                        (condition.as_single_expr(), yes_inner, no_inner)
                    {
                        if is_bool_lit(ast, yi, true)
                            && is_bool_lit(ast, ni, false)
                            && ctx.may_fire(&registry::REDUNDANT_BOOL_BRANCH)
                        {
                            let c_txt = src
                                .get(ast.expr(c).span.start..ast.expr(c).span.end)
                                .unwrap_or("");
                            let fix = Fix {
                                id: format!("redundant_bool_branch:{}:{}", file_id.0, span.start),
                                title: format!("Simplify to `{c_txt}`"),
                                safety: FixSafety::Safe,
                                kind: FixKind::Lint,
                                is_preferred: true,
                                is_organize_imports: false,
                                edits: vec![TextEdit::new(span, c_txt.to_owned())],
                                delta: None,
                            };
                            ctx.report(
                                &registry::REDUNDANT_BOOL_BRANCH,
                                span,
                                "`if c { true } else { false }` can be simplified to `c`",
                            )
                            .with_fix(fix);
                        } else if is_bool_lit(ast, yi, false)
                            && is_bool_lit(ast, ni, true)
                            && ctx.may_fire(&registry::REDUNDANT_BOOL_BRANCH)
                        {
                            let c_txt = src
                                .get(ast.expr(c).span.start..ast.expr(c).span.end)
                                .unwrap_or("");
                            let fix = Fix {
                                id: format!("redundant_bool_branch:{}:{}", file_id.0, span.start),
                                title: format!("Simplify to `!({c_txt})`"),
                                safety: FixSafety::Safe,
                                kind: FixKind::Lint,
                                is_preferred: true,
                                is_organize_imports: false,
                                edits: vec![TextEdit::new(span, format!("!({c_txt})"))],
                                delta: None,
                            };
                            ctx.report(
                                &registry::REDUNDANT_BOOL_BRANCH,
                                span,
                                "`if c { false } else { true }` can be simplified to `!c`",
                            )
                            .with_fix(fix);
                        }
                    }
                    let y_txt = src
                        .get(ast.expr(*yes).span.start..ast.expr(*yes).span.end)
                        .unwrap_or("")
                        .trim();
                    let n_txt = src
                        .get(ast.expr(*no_id).span.start..ast.expr(*no_id).span.end)
                        .unwrap_or("")
                        .trim();
                    if !y_txt.is_empty()
                        && y_txt == n_txt
                        && ctx.may_fire(&registry::IDENTICAL_BRANCHES)
                    {
                        ctx.report(
                            &registry::IDENTICAL_BRANCHES,
                            span,
                            "`if` and `else` branches have identical bodies",
                        );
                    }
                } else if let Some(inner_if) = single_block_expr(ast, *yes)
                    && let Expr::If {
                        is_meta: false,
                        condition: inner_cond,
                        yes: inner_yes,
                        no: None,
                    } = &ast.expr(inner_if).value
                {
                    let has_any_let = condition.has_let() || inner_cond.has_let();
                    let rule = if has_any_let {
                        &registry::COLLAPSIBLE_IF_LET
                    } else {
                        &registry::COLLAPSIBLE_IF
                    };
                    if ctx.may_fire(rule) {
                        let outer_yes_span = ast.expr(*yes).span;
                        let inner_if_span = ast.expr(inner_if).span;
                        let inner_yes_span = ast.expr(*inner_yes).span;
                        let gap_has_comment = src
                            .get(outer_yes_span.start..inner_if_span.start)
                            .is_some_and(|g| g.contains("--"))
                            || src
                                .get(inner_yes_span.end..outer_yes_span.end)
                                .is_some_and(|g| g.contains("--"));
                        let c1_txt = format_condition_for_chain(ast, src, condition);
                        let c2_txt = format_condition_for_chain(ast, src, inner_cond);
                        let msg = if has_any_let {
                            "nested `if` / `if let` statements can be collapsed into a `let`-chain with `&&`"
                        } else {
                            "nested `if` statements can be collapsed with `&&`"
                        };
                        let builder = ctx.report(rule, span, msg).with_help(format!(
                            "collapse into `if {c1_txt} && {c2_txt} {{ ... }}`"
                        ));
                        if !gap_has_comment
                            && let Some(inner_yes_src) =
                                src.get(inner_yes_span.start..inner_yes_span.end)
                        {
                            let repl = format!("if {c1_txt} && {c2_txt} {inner_yes_src}");
                            let _ = builder.with_fix(Fix {
                                id: format!("{}:{}:{}", rule.id, file_id.0, span.start),
                                title: "Collapse nested `if` with `&&`".to_owned(),
                                safety: FixSafety::Safe,
                                kind: FixKind::Lint,
                                is_preferred: true,
                                is_organize_imports: false,
                                edits: vec![TextEdit::new(span, repl)],
                                delta: None,
                            });
                        }
                    }
                }
            }
            for item in &condition.items {
                match item {
                    lang_syntax::syntax::ConditionItem::Expr(c)
                    | lang_syntax::syntax::ConditionItem::Let { value: c, .. } => {
                        walk_expr(ctx, typed, file_id, ast, src, *c, clean_flags);
                    }
                }
            }
            walk_expr(ctx, typed, file_id, ast, src, *yes, clean_flags);
            if let Some(n) = no {
                walk_expr(ctx, typed, file_id, ast, src, *n, clean_flags);
            }
        }
        Expr::RecurLoop {
            inits,
            spec,
            body,
            exit,
        } => {
            check_recur_lints(
                ctx,
                typed,
                ast,
                src,
                clean_flags.file_path,
                span,
                inits,
                spec,
                *body,
                *exit,
            );
            for init in inits {
                walk_expr(ctx, typed, file_id, ast, src, init.value, clean_flags);
            }
            let loop_flags = WalkFlags {
                in_loop: true,
                in_recur_body_direct: true,
                ..clean_flags
            };
            for &h in &spec.helpers {
                walk_stmt(ctx, typed, file_id, ast, src, h, clean_flags.reset_fn());
            }
            walk_expr(ctx, typed, file_id, ast, src, *body, loop_flags);
            check_recur_string_accum(ctx, typed, ast, src, span, inits, *body);
            if let Some(exit) = exit {
                walk_expr(ctx, typed, file_id, ast, src, *exit, clean_flags);
            }
        }
        Expr::RecurJump { args } => {
            for arg in args {
                walk_expr(ctx, typed, file_id, ast, src, arg.value, clean_flags);
            }
        }
        Expr::Match {
            is_meta,
            mode,
            value,
            arms,
        } => {
            if !*is_meta {
                check_match_idioms(
                    ctx,
                    typed,
                    file_id,
                    ast,
                    src,
                    span,
                    *mode,
                    *value,
                    arms,
                    clean_flags,
                );
            }
            walk_expr(ctx, typed, file_id, ast, src, *value, clean_flags);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    for item in &g.items {
                        match item {
                            lang_syntax::syntax::ConditionItem::Expr(c)
                            | lang_syntax::syntax::ConditionItem::Let { value: c, .. } => {
                                walk_expr(ctx, typed, file_id, ast, src, *c, clean_flags);
                            }
                        }
                    }
                }
                walk_expr(ctx, typed, file_id, ast, src, arm.body, clean_flags);
            }
        }
        Expr::GuardMatch { arms, helpers, .. } => {
            for &h in helpers {
                walk_stmt(ctx, typed, file_id, ast, src, h, clean_flags);
            }
            for arm in arms {
                match arm {
                    lang_syntax::syntax::GuardArm::Cond { condition, body } => {
                        for item in &condition.items {
                            match item {
                                lang_syntax::syntax::ConditionItem::Expr(c)
                                | lang_syntax::syntax::ConditionItem::Let { value: c, .. } => {
                                    walk_expr(ctx, typed, file_id, ast, src, *c, clean_flags);
                                }
                            }
                        }
                        walk_expr(ctx, typed, file_id, ast, src, *body, clean_flags);
                    }
                    lang_syntax::syntax::GuardArm::Wildcard(body) => {
                        walk_expr(ctx, typed, file_id, ast, src, *body, clean_flags);
                    }
                }
            }
        }
        Expr::Closure {
            params,
            obligations,
            body,
        } => {
            let empty_obligations = obligations.effects.is_empty()
                && obligations.state.is_empty()
                && !obligations.open_effects
                && !obligations.direct_open_effects
                && !obligations.open_state;

            // `prefer_accessor_shorthand`: `\x -> x.a.b` → `\.a.b`
            if params.len() == 1
                && empty_obligations
                && let Some(p) = params.first()
                && p.mode == Mode::Plain
                && p.ty.is_none()
                && p.default.is_none()
                && !p.is_meta
                && p.guards.is_empty()
                && let Some(p_name) = &p.name
                && ctx.may_fire(&registry::PREFER_ACCESSOR_SHORTHAND)
                && let Some(chain) = extract_accessor_chain(ast, *body, &p_name.value)
            {
                let fix = Fix {
                    id: format!("prefer_accessor_shorthand:{}:{}", file_id.0, span.start),
                    title: format!("Use accessor shorthand `\\{chain}`"),
                    safety: FixSafety::Safe,
                    kind: FixKind::Lint,
                    is_preferred: true,
                    is_organize_imports: false,
                    edits: vec![TextEdit::new(span, format!("\\{chain}"))],
                    delta: None,
                };
                ctx.report(
                    &registry::PREFER_ACCESSOR_SHORTHAND,
                    span,
                    format!("projection closure can use shorthand `\\{chain}`"),
                )
                .with_fix(fix);
            }

            // `redundant_closure`: `\-> f()`, `\x -> f(x)`, `\a, b -> f(a, b)` → `f`
            if empty_obligations
                && ctx.may_fire(&registry::REDUNDANT_CLOSURE)
                && params.iter().all(|p| {
                    p.mode == Mode::Plain
                        && p.ty.is_none()
                        && p.default.is_none()
                        && !p.is_meta
                        && p.guards.is_empty()
                        && p.name.is_some()
                })
                && let Expr::Call { callee, args } = &ast.expr(*body).value
                && args.len() == params.len()
                && params.iter().zip(args.iter()).all(|(param, arg)| {
                    if arg.name.is_none()
                        && arg.mode == Mode::Plain
                        && let Some(p_name) = &param.name
                        && let Expr::Path(arg_p) = &ast.expr(arg.value).value
                    {
                        arg_p.segments.len() == 1
                            && arg_p
                                .segments
                                .first()
                                .is_some_and(|s| s.name.value == p_name.value)
                    } else {
                        false
                    }
                })
                && let Expr::Path(callee_p) = &ast.expr(*callee).value
                && let Some(def_id) = typed
                    .hir
                    .resolve(callee_p.span)
                    .and_then(|r| r.definition())
                && typed.hir.operation_effect(def_id).is_none()
                && let def = typed.hir.definition(def_id)
                && def.kind == DefinitionKind::Function
                && let Some(sig) = typed.callables.get(&def_id)
                && sig.parameters.len() == params.len()
                && sig
                    .parameters
                    .iter()
                    .all(|sp| sp.mode == Mode::Plain && !sp.is_meta && !sp.optional)
                && !fn_is_meta_or_has_proofs(typed, def_id)
            {
                let callee_txt = src
                    .get(callee_p.span.start..callee_p.span.end)
                    .unwrap_or("");
                if !callee_txt.is_empty() {
                    let fix = Fix {
                        id: format!("redundant_closure:{}:{}", file_id.0, span.start),
                        title: format!("Replace closure with `{callee_txt}`"),
                        safety: FixSafety::Safe,
                        kind: FixKind::Lint,
                        is_preferred: true,
                        is_organize_imports: false,
                        edits: vec![TextEdit::new(span, callee_txt.to_owned())],
                        delta: None,
                    };
                    ctx.report(
                        &registry::REDUNDANT_CLOSURE,
                        span,
                        format!("redundant closure can be simplified to `{callee_txt}`"),
                    )
                    .with_fix(fix);
                }
            }

            let (cl_fallible, cl_option) = match typed.types.get(&span) {
                Some(Ty::Callable(c)) => (
                    c.result.is_result(&typed.hir),
                    c.result.is_option(&typed.hir),
                ),
                _ => (false, false),
            };
            let body_flags = WalkFlags {
                in_fallible_fn: cl_fallible,
                in_option_fn: cl_option,
                ..clean_flags
            };
            walk_expr(ctx, typed, file_id, ast, src, *body, body_flags);
        }
        Expr::Call { callee, args } => {
            // `panic_in_fallible_fn`
            if clean_flags.in_fallible_fn
                && ctx.may_fire(&registry::PANIC_IN_FALLIBLE_FN)
                && let Expr::Path(p) = &ast.expr(*callee).value
                && let Some(def_id) = typed.hir.resolve(p.span).and_then(|r| r.definition())
                && typed.hir.intrinsic(def_id) == Some(Intrinsic::Panic)
            {
                ctx.report(
                    &registry::PANIC_IN_FALLIBLE_FN,
                    span,
                    "explicit `panic(...)` inside a fallible `!<T, E>` function",
                )
                .with_help("consider returning `Err(...)` instead");
            }

            // `set_len_via_to_array`: `len(Set::to_array(s))` → `len(s)`
            if args.len() == 1
                && ctx.may_fire(&registry::SET_LEN_VIA_TO_ARRAY)
                && let Expr::Path(outer_p) = &ast.expr(*callee).value
                && let Some(outer_def) =
                    typed.hir.resolve(outer_p.span).and_then(|r| r.definition())
                && typed.hir.intrinsic(outer_def) == Some(Intrinsic::Len)
                && let Some(outer_arg) = args.first()
                && outer_arg.name.is_none()
                && let Expr::Call {
                    callee: inner_callee,
                    args: inner_args,
                } = &ast.expr(outer_arg.value).value
                && inner_args.len() == 1
                && let Some(inner_arg) = inner_args.first()
                && let Expr::Path(inner_p) = &ast.expr(*inner_callee).value
                && let Some(inner_def_id) =
                    typed.hir.resolve(inner_p.span).and_then(|r| r.definition())
                && let inner_def = typed.hir.definition(inner_def_id)
                && inner_def.name.value == "to_array"
                && (typed.hir.primitive_module(inner_def_id) == Some("Set")
                    || typed
                        .hir
                        .file(inner_def.name.span.file)
                        .path
                        .to_string_lossy()
                        .replace('\\', "/")
                        .ends_with("std/set.ril")
                    || typed
                        .types
                        .get(&ast.expr(inner_arg.value).span)
                        .is_some_and(|t| t.is_set(&typed.hir)))
            {
                let callee_txt = src
                    .get(outer_p.span.start..outer_p.span.end)
                    .unwrap_or("len");
                let inner_arg_span = ast.expr(inner_arg.value).span;
                if let Some(arg_txt) = src.get(inner_arg_span.start..inner_arg_span.end) {
                    let repl = match inner_arg.mode.as_str() {
                        Some(mode_str) => format!("{callee_txt}({mode_str} {arg_txt})"),
                        None => format!("{callee_txt}({arg_txt})"),
                    };
                    let fix = Fix {
                        id: format!("set_len_via_to_array:{}:{}", file_id.0, span.start),
                        title: format!("Replace with `{repl}`"),
                        safety: FixSafety::Safe,
                        kind: FixKind::Lint,
                        is_preferred: true,
                        is_organize_imports: false,
                        edits: vec![TextEdit::new(span, repl.clone())],
                        delta: None,
                    };
                    ctx.report(
                        &registry::SET_LEN_VIA_TO_ARRAY,
                        span,
                        format!(
                            "`{callee_txt}(Set::to_array(...))` allocates an intermediate array; use `{repl}` directly"
                        ),
                    )
                    .with_fix(fix);
                }
            }

            walk_expr(ctx, typed, file_id, ast, src, *callee, clean_flags);
            for a in args {
                walk_expr(ctx, typed, file_id, ast, src, a.value, clean_flags);
            }
        }
        Expr::Raw(base) => {
            // `needless_nominal_roundtrip`: `T::(x)::_`
            if ctx.may_fire(&registry::NEEDLESS_NOMINAL_ROUNDTRIP)
                && let Expr::Wrap {
                    path: wrap_p,
                    args: wargs,
                } = &ast.expr(*base).value
                && wargs.len() == 1
                && let Some(warg0) = wargs.first()
            {
                let has_inv = typed
                    .hir
                    .resolve(wrap_p.span)
                    .and_then(|r| r.definition())
                    .is_some_and(|tid| typed.has_type_invariants(tid));
                if !has_inv
                    && let Some(inner_txt) =
                        src.get(ast.expr(warg0.value).span.start..ast.expr(warg0.value).span.end)
                {
                    let fix = Fix {
                        id: format!("needless_nominal_roundtrip:{}:{}", file_id.0, span.start),
                        title: format!("Simplify to `{inner_txt}`"),
                        safety: FixSafety::Safe,
                        kind: FixKind::Lint,
                        is_preferred: true,
                        is_organize_imports: false,
                        edits: vec![TextEdit::new(span, inner_txt.to_owned())],
                        delta: None,
                    };
                    ctx.report(
                        &registry::NEEDLESS_NOMINAL_ROUNDTRIP,
                        span,
                        "unnecessary `T::(x)::_` wrap/unwrap round-trip",
                    )
                    .with_fix(fix);
                }
            }
            walk_expr(ctx, typed, file_id, ast, src, *base, clean_flags);
        }
        Expr::Wrap { path, args } => {
            // `needless_nominal_roundtrip`: `T::(w::_)` where `typeof(w) == T`
            if args.len() == 1
                && ctx.may_fire(&registry::NEEDLESS_NOMINAL_ROUNDTRIP)
                && let Some(arg0) = args.first()
                && let Expr::Raw(inner_expr) = &ast.expr(arg0.value).value
            {
                let w_span = ast.expr(*inner_expr).span;
                if typed.types.get(&span) == typed.types.get(&w_span)
                    && let Some(w_txt) = src.get(w_span.start..w_span.end)
                {
                    let _ = path;
                    let fix = Fix {
                        id: format!("needless_nominal_roundtrip:{}:{}", file_id.0, span.start),
                        title: format!("Simplify to `{w_txt}`"),
                        safety: FixSafety::Safe,
                        kind: FixKind::Lint,
                        is_preferred: true,
                        is_organize_imports: false,
                        edits: vec![TextEdit::new(span, w_txt.to_owned())],
                        delta: None,
                    };
                    ctx.report(
                        &registry::NEEDLESS_NOMINAL_ROUNDTRIP,
                        span,
                        "unnecessary `T::(w::_)` unwrap/rewrap round-trip",
                    )
                    .with_fix(fix);
                }
            }
            for a in args {
                walk_expr(ctx, typed, file_id, ast, src, a.value, clean_flags);
            }
        }
        Expr::Index { base, index, safe } => {
            // `redundant_checked_access`: driven STRICTLY by DBM `proved_checked_ops` (never heuristic!).
            if *safe
                && flags.suppress_checked_index_span != Some(span)
                && typed.proved_checked_ops.contains(&span)
                && ctx.may_fire(&registry::REDUNDANT_CHECKED_ACCESS)
            {
                ctx.report(
                    &registry::REDUNDANT_CHECKED_ACCESS,
                    span,
                    "checked `?[...]` access is already statically proved in bounds by Ril's DBM prover",
                )
                .with_help("direct `[...]` indexing is statically safe here");
            }
            walk_expr(ctx, typed, file_id, ast, src, *base, clean_flags);
            walk_expr(ctx, typed, file_id, ast, src, *index, clean_flags);
        }
        Expr::Unary { value, .. }
        | Expr::Meta(value)
        | Expr::MetaBlock { body: value, .. }
        | Expr::Cast { value, .. }
        | Expr::Member { base: value, .. }
        | Expr::Transfer {
            value: Some(value), ..
        } => {
            walk_expr(ctx, typed, file_id, ast, src, *value, clean_flags);
        }
        Expr::Pipeline { value, target, .. } => {
            walk_expr(ctx, typed, file_id, ast, src, *value, clean_flags);
            walk_expr(ctx, typed, file_id, ast, src, *target, clean_flags);
        }
        Expr::In { value, target, .. } => {
            walk_expr(ctx, typed, file_id, ast, src, *value, clean_flags);
            match target {
                lang_syntax::syntax::InTarget::Range { start, end, .. } => {
                    for &b in start.iter().chain(end) {
                        walk_expr(ctx, typed, file_id, ast, src, b, clean_flags);
                    }
                }
                lang_syntax::syntax::InTarget::Expr(t) => {
                    walk_expr(ctx, typed, file_id, ast, src, *t, clean_flags);
                }
            }
        }
        Expr::Array(items) | Expr::Tuple(items) => {
            for &e in items {
                walk_expr(ctx, typed, file_id, ast, src, e, clean_flags);
            }
        }
        Expr::Map(entries) => {
            for &(k, v) in entries {
                walk_expr(ctx, typed, file_id, ast, src, k, clean_flags);
                walk_expr(ctx, typed, file_id, ast, src, v, clean_flags);
            }
        }
        Expr::Record { fields, .. } => {
            for f in fields {
                if let Some(v) = f.value {
                    walk_expr(ctx, typed, file_id, ast, src, v, clean_flags);
                }
            }
        }
        Expr::Interpolated(parts) => {
            for p in parts {
                if let StringPart::Interpolation(e) = p {
                    walk_expr(ctx, typed, file_id, ast, src, *e, clean_flags);
                }
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn check_block_statements(
    ctx: &mut LintContext<'_>,
    typed: &TypedProgram,
    file_id: FileId,
    ast: &Ast,
    src: &str,
    statements: &[StmtId],
    flags: WalkFlags<'_>,
    enclosing_with_ctl: bool,
) {
    let mut diverged_at: Option<Span> = None;
    let last_idx = statements.len().saturating_sub(1);
    let has_with_ctl = enclosing_with_ctl
        || statements
            .iter()
            .any(|&s| matches!(&ast.stmt(s).value.kind, StmtKind::With(h) if h.is_ctl));
    let child_flags = WalkFlags {
        in_recur_body_direct: false,
        ..flags
    };

    for (idx, &stmt_id) in statements.iter().enumerate() {
        let s_span = ast.stmt(stmt_id).span;
        if let Some(prev_never) = diverged_at {
            if ctx.may_fire(&registry::UNREACHABLE_CODE)
                && !matches!(ast.stmt(stmt_id).value.kind, StmtKind::Expr(e) if matches!(ast.expr(e).value, Expr::Hole))
            {
                ctx.report(
                    &registry::UNREACHABLE_CODE,
                    s_span,
                    "statement is unreachable after diverging expression",
                )
                .with_label(prev_never, "control flow diverges here");
            }
            // Only report the first unreachable statement in the sequence.
            break;
        }

        // `ignored_option_result`: non-tail expression statement of type `?T`.
        if idx < last_idx
            && let StmtKind::Expr(e_id) = ast.stmt(stmt_id).value.kind
            && let e_span = ast.expr(e_id).span
            && let Some(ty) = typed.types.get(&e_span)
            && ty.is_option(&typed.hir)
            && ctx.may_fire(&registry::IGNORED_OPTION_RESULT)
        {
            let insert = Span::new(file_id, e_span.start, e_span.start);
            let fix = Fix {
                id: format!("ignored_option_result:{}:{}", file_id.0, e_span.start),
                title: "Explicitly discard with `let _ = `".to_owned(),
                safety: FixSafety::Unsafe,
                kind: FixKind::Lint,
                is_preferred: false,
                is_organize_imports: false,
                edits: vec![TextEdit::new(insert, "let _ = ")],
                delta: None,
            };
            ctx.report(
                &registry::IGNORED_OPTION_RESULT,
                e_span,
                "optional `?T` value is discarded; bind with `let _ = ...` if intentional",
            )
            .with_fix(fix);
        }

        if let StmtKind::Expr(e_id) = ast.stmt(stmt_id).value.kind {
            check_block_if_stmt(
                ctx,
                typed,
                file_id,
                ast,
                src,
                statements,
                idx,
                e_id,
                flags,
                has_with_ctl,
            );
        }

        walk_stmt(ctx, typed, file_id, ast, src, stmt_id, child_flags);

        if let StmtKind::Expr(e_id) = ast.stmt(stmt_id).value.kind
            && typed.types.get(&ast.expr(e_id).span) == Some(&Ty::Never)
        {
            diverged_at = Some(s_span);
        }
    }
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum ManualQuestionMarkKind {
    Result,
    Option,
}

fn unwrap_refined_ty(mut ty: &Ty) -> &Ty {
    while let Ty::Refined(inner, _) = ty {
        ty = inner;
    }
    ty
}

fn unwrap_single_block_expr(ast: &Ast, id: ExprId) -> ExprId {
    single_block_expr(ast, id).unwrap_or(id)
}

fn is_stdlib_non_test_file(typed: &TypedProgram, file_id: FileId, file_path: &str) -> bool {
    if typed.hir.is_stdlib_file(file_id) {
        return true;
    }
    let under_std = file_path.starts_with("std/") || file_path.contains("/std/");
    let under_std_tests = file_path.starts_with("std/tests/") || file_path.contains("/std/tests/");
    under_std && !under_std_tests
}

fn is_ctor_unit_identity_arm(
    ast: &Ast,
    pat_id: lang_syntax::syntax::PatternId,
    body_id: ExprId,
    ctor_name: &str,
    payload_is_unit: bool,
) -> bool {
    let body = unwrap_single_block_expr(ast, body_id);
    if is_ctor_name_with_single_binding(ast, pat_id, ctor_name, body) {
        return true;
    }
    if !payload_is_unit || !is_unit_expr(ast, body) {
        return false;
    }
    let Pattern::Constructor(p, Some(items)) = &ast.pattern(pat_id).value else {
        return false;
    };
    if !p.segments.last().is_some_and(|s| s.name.value == ctor_name) {
        return false;
    }
    items.is_empty()
        || (items.len() == 1
            && items.first().is_some_and(|&item| {
                matches!(ast.pattern(item).value, Pattern::Unit | Pattern::Wildcard)
            }))
}

fn is_err_return_arm(ast: &Ast, pat_id: lang_syntax::syntax::PatternId, body_id: ExprId) -> bool {
    let Some(err_name) = single_ctor_binding_name(ast, pat_id, "Err") else {
        return false;
    };
    let body = unwrap_single_block_expr(ast, body_id);
    let Expr::Transfer {
        kind: Transfer::Return,
        value: Some(ret_val),
    } = ast.expr(body).value
    else {
        return false;
    };
    let Expr::Call { callee, args } = &ast.expr(ret_val).value else {
        return false;
    };
    is_ctor_path_name(ast, *callee, "Err")
        && args.len() == 1
        && args.first().is_some_and(|a| {
            a.name.is_none() && a.mode == Mode::Plain && is_path_name(ast, a.value, &err_name)
        })
}

fn is_none_return_arm(ast: &Ast, pat_id: lang_syntax::syntax::PatternId, body_id: ExprId) -> bool {
    if !is_ctor_unit_pat(ast, pat_id, "None") {
        return false;
    }
    let body = unwrap_single_block_expr(ast, body_id);
    let Expr::Transfer {
        kind: Transfer::Return,
        value: Some(ret_val),
    } = ast.expr(body).value
    else {
        return false;
    };
    is_ctor_path_name(ast, ret_val, "None")
}

fn classify_manual_question_mark(
    typed: &TypedProgram,
    ast: &Ast,
    scrutinee: ExprId,
    arms: &[lang_syntax::syntax::MatchArm],
    in_option_fn: bool,
) -> Option<ManualQuestionMarkKind> {
    if arms.len() != 2 || arms.iter().any(|a| a.guard.is_some()) {
        return None;
    }
    let (Some(a0), Some(a1)) = (arms.first(), arms.get(1)) else {
        return None;
    };
    let scr_ty = typed.types.get(&ast.expr(scrutinee).span)?;
    if let Some((ok_ty, _)) = scr_ty.as_result(&typed.hir) {
        let ok_is_unit = matches!(unwrap_refined_ty(ok_ty), Ty::Unit);
        let fwd = is_ctor_unit_identity_arm(ast, a0.pattern, a0.body, "Ok", ok_is_unit)
            && is_err_return_arm(ast, a1.pattern, a1.body);
        let rev = is_err_return_arm(ast, a0.pattern, a0.body)
            && is_ctor_unit_identity_arm(ast, a1.pattern, a1.body, "Ok", ok_is_unit);
        if fwd || rev {
            return Some(ManualQuestionMarkKind::Result);
        }
    }
    if in_option_fn && let Some(inner_ty) = scr_ty.as_option(&typed.hir) {
        let inner_is_unit = matches!(unwrap_refined_ty(inner_ty), Ty::Unit);
        let fwd = is_ctor_unit_identity_arm(ast, a0.pattern, a0.body, "Some", inner_is_unit)
            && is_none_return_arm(ast, a1.pattern, a1.body);
        let rev = is_none_return_arm(ast, a0.pattern, a0.body)
            && is_ctor_unit_identity_arm(ast, a1.pattern, a1.body, "Some", inner_is_unit);
        if fwd || rev {
            return Some(ManualQuestionMarkKind::Option);
        }
    }
    None
}

fn is_ctor_unit_pat(ast: &Ast, pat_id: lang_syntax::syntax::PatternId, ctor: &str) -> bool {
    matches!(
        &ast.pattern(pat_id).value,
        Pattern::Constructor(p, None) if p.segments.last().is_some_and(|s| s.name.value == ctor)
    )
}

fn is_err_wildcard_pattern(ast: &Ast, pat_id: lang_syntax::syntax::PatternId) -> bool {
    let Pattern::Constructor(p, Some(items)) = &ast.pattern(pat_id).value else {
        return false;
    };
    p.segments.last().is_some_and(|s| s.name.value == "Err")
        && items.len() == 1
        && items
            .first()
            .is_some_and(|&item| matches!(ast.pattern(item).value, Pattern::Wildcard))
}

fn is_let_else_fallback_arm_pattern(ast: &Ast, pat_id: lang_syntax::syntax::PatternId) -> bool {
    matches!(ast.pattern(pat_id).value, Pattern::Wildcard)
        || is_ctor_unit_pat(ast, pat_id, "None")
        || is_err_wildcard_pattern(ast, pat_id)
}

fn is_ctor_path_name(ast: &Ast, expr_id: ExprId, ctor: &str) -> bool {
    matches!(
        &ast.expr(expr_id).value,
        Expr::Path(p) if p.segments.last().is_some_and(|s| s.name.value == ctor)
            && (p.segments.len() == 1
                || (p.segments.len() == 2
                    && p.segments
                        .first()
                        .is_some_and(|s| matches!(s.name.value.as_str(), "Option" | "Result"))))
    )
}

#[allow(clippy::too_many_arguments)]
fn check_match_idioms(
    ctx: &mut LintContext<'_>,
    typed: &TypedProgram,
    file_id: FileId,
    ast: &Ast,
    src: &str,
    match_span: Span,
    match_mode: Mode,
    scrutinee: ExprId,
    arms: &[lang_syntax::syntax::MatchArm],
    flags: WalkFlags<'_>,
) {
    let scr_span = ast.expr(scrutinee).span;
    let scr_ty = typed.types.get(&scr_span);
    let scr_txt = src.get(scr_span.start..scr_span.end).unwrap_or("");
    let is_std = is_stdlib_non_test_file(typed, file_id, flags.file_path);

    // `match_on_bool`
    if scr_ty == Some(&Ty::Bool)
        && arms.len() == 2
        && arms.iter().all(|a| a.guard.is_none())
        && ctx.may_fire(&registry::MATCH_ON_BOOL)
        && let (Some(a0), Some(a1)) = (arms.first(), arms.get(1))
        && matches!(
            (&ast.pattern(a0.pattern).value, &ast.pattern(a1.pattern).value),
            (Pattern::Literal(l0), Pattern::Literal(l1))
                if l0.kind == LiteralKind::Bool && l1.kind == LiteralKind::Bool
        )
    {
        ctx.report(
            &registry::MATCH_ON_BOOL,
            match_span,
            "`match` on `bool` is clearer as `if / else`",
        );
    }

    // Option match idioms (exempt linear / must-consume types!).
    if arms.len() == 2
        && arms.iter().all(|a| a.guard.is_none())
        && scr_ty.is_some_and(|t| t.is_option(&typed.hir) && !typed.is_must_consume(t))
        && let (Some(a0), Some(a1)) = (arms.first(), arms.get(1))
    {
        // `single_arm_match`
        if is_ctor_name(ast, a0.pattern, "Some")
            && (is_ctor_name(ast, a1.pattern, "None")
                || matches!(ast.pattern(a1.pattern).value, Pattern::Wildcard))
            && is_unit_expr(ast, a1.body)
            && ctx.may_fire(&registry::SINGLE_ARM_MATCH)
        {
            ctx.report(
                &registry::SINGLE_ARM_MATCH,
                match_span,
                "single-action `match` on `?T` can be written with `if let Some(...) = ...`",
            );
        }

        // `manual_fallback` (`Option`): `match opt { Some(v) -> v; (None | _) -> fb }` → `opt ?? fb`
        let opt_fb_body = if is_ctor_name_with_single_binding(
            ast,
            a0.pattern,
            "Some",
            unwrap_single_block_expr(ast, a0.body),
        ) && (is_ctor_unit_pat(ast, a1.pattern, "None")
            || matches!(ast.pattern(a1.pattern).value, Pattern::Wildcard))
        {
            Some(a1.body)
        } else if is_ctor_unit_pat(ast, a0.pattern, "None")
            && is_ctor_name_with_single_binding(
                ast,
                a1.pattern,
                "Some",
                unwrap_single_block_expr(ast, a1.body),
            )
        {
            Some(a0.body)
        } else {
            None
        };
        if let Some(fb_body) = opt_fb_body
            && !contains_control_transfer(ast, fb_body)
            && typed.types.get(&ast.expr(fb_body).span) != Some(&Ty::Never)
            && ctx.may_fire(&registry::MANUAL_FALLBACK)
        {
            let fb_span = ast.expr(fb_body).span;
            if let Some(fb_txt) = src.get(fb_span.start..fb_span.end) {
                let fix = Fix {
                    id: format!("manual_fallback:{}:{}", file_id.0, match_span.start),
                    title: format!("Simplify to `{scr_txt} ?? {fb_txt}`"),
                    safety: FixSafety::Safe,
                    kind: FixKind::Lint,
                    is_preferred: true,
                    is_organize_imports: false,
                    edits: vec![TextEdit::new(match_span, format!("{scr_txt} ?? {fb_txt}"))],
                    delta: None,
                };
                ctx.report(
                    &registry::MANUAL_FALLBACK,
                    match_span,
                    "manual `Option` fallback `match` can use `??`",
                )
                .with_fix(fix);
            }
        }

        // `manual_safe_nav`: `match opt { Some(v) -> Some(v.f); None -> None }`
        let mut fired_safe_nav = false;
        if is_ctor_name(ast, a1.pattern, "None")
            && is_path_name(ast, a1.body, "None")
            && let Some(bound_name) = single_ctor_binding_name(ast, a0.pattern, "Some")
            && let Expr::Call { callee, args } = &ast.expr(a0.body).value
            && is_path_name(ast, *callee, "Some")
            && args.len() == 1
            && let Some(arg0) = args.first()
            && let Expr::Member {
                base,
                member,
                safe: false,
            } = &ast.expr(arg0.value).value
            && is_path_name(ast, *base, &bound_name)
            && let lang_syntax::syntax::Member::Name(field_name) = member
            && !typed
                .types
                .get(&ast.expr(arg0.value).span)
                .is_some_and(|t| t.is_option(&typed.hir))
            && ctx.may_fire(&registry::MANUAL_SAFE_NAV)
        {
            fired_safe_nav = true;
            let repl = format!("{scr_txt}?.{}", field_name.value);
            let fix = Fix {
                id: format!("manual_safe_nav:{}:{}", file_id.0, match_span.start),
                title: format!("Simplify to `{repl}`"),
                safety: FixSafety::Safe,
                kind: FixKind::Lint,
                is_preferred: true,
                is_organize_imports: false,
                edits: vec![TextEdit::new(match_span, repl)],
                delta: None,
            };
            ctx.report(
                &registry::MANUAL_SAFE_NAV,
                match_span,
                "manual `Option` projection can use `?.` safe navigation",
            )
            .with_fix(fix);
        }

        // `manual_option_combinator`: `match opt { Some(v) -> Some(expr); None -> None }`
        if !fired_safe_nav
            && !is_std
            && match_mode == Mode::Plain
            && ctx.may_fire(&registry::MANUAL_OPTION_COMBINATOR)
        {
            let opt_map_pair = if is_ctor_unit_pat(ast, a1.pattern, "None")
                && is_ctor_path_name(ast, unwrap_single_block_expr(ast, a1.body), "None")
            {
                Some(a0)
            } else if is_ctor_unit_pat(ast, a0.pattern, "None")
                && is_ctor_path_name(ast, unwrap_single_block_expr(ast, a0.body), "None")
            {
                Some(a1)
            } else {
                None
            };
            if let Some(some_arm) = opt_map_pair
                && let Some(bound_name) = single_ctor_binding_name(ast, some_arm.pattern, "Some")
                && let Expr::Call { callee, args } =
                    &ast.expr(unwrap_single_block_expr(ast, some_arm.body)).value
                && is_ctor_path_name(ast, *callee, "Some")
                && args.len() == 1
                && let Some(arg0) = args.first()
                && arg0.name.is_none()
                && arg0.mode == Mode::Plain
            {
                let inner = arg0.value;
                let is_bare_v = is_path_name(ast, inner, &bound_name);
                let is_v_field = matches!(
                    &ast.expr(inner).value,
                    Expr::Member {
                        base,
                        member: lang_syntax::syntax::Member::Name(_),
                        safe: false,
                    } if is_path_name(ast, *base, &bound_name)
                );
                if !is_bare_v && !is_v_field && !contains_control_transfer(ast, inner) {
                    let inner_span = ast.expr(inner).span;
                    let inner_txt = src.get(inner_span.start..inner_span.end).unwrap_or("...");
                    ctx.report(
                        &registry::MANUAL_OPTION_COMBINATOR,
                        match_span,
                        "manual `Option` mapping `match` can use `Options::map`",
                    )
                    .with_help(format!(
                        "consider `Options::map({scr_txt}, \\{bound_name} -> {inner_txt})`"
                    ));
                }
            }
        }
    }

    // `manual_fallback` (`Result`): `match r { Ok(v) -> v; (Err(_) | _) -> fb }` → `Results::ok(r) ?? fb`
    if !is_std
        && arms.len() == 2
        && arms.iter().all(|a| a.guard.is_none())
        && scr_ty.is_some_and(|t| t.is_result(&typed.hir) && !typed.is_must_consume(t))
        && ctx.may_fire(&registry::MANUAL_FALLBACK)
        && let (Some(a0), Some(a1)) = (arms.first(), arms.get(1))
    {
        let res_fb_body = if is_ctor_name_with_single_binding(
            ast,
            a0.pattern,
            "Ok",
            unwrap_single_block_expr(ast, a0.body),
        ) && (is_err_wildcard_pattern(ast, a1.pattern)
            || matches!(ast.pattern(a1.pattern).value, Pattern::Wildcard))
        {
            Some(a1.body)
        } else if is_err_wildcard_pattern(ast, a0.pattern)
            && is_ctor_name_with_single_binding(
                ast,
                a1.pattern,
                "Ok",
                unwrap_single_block_expr(ast, a1.body),
            )
        {
            Some(a0.body)
        } else {
            None
        };
        if let Some(fb_body) = res_fb_body
            && !contains_control_transfer(ast, fb_body)
            && typed.types.get(&ast.expr(fb_body).span) != Some(&Ty::Never)
        {
            let fb_span = ast.expr(fb_body).span;
            let fb_txt = src.get(fb_span.start..fb_span.end).unwrap_or("...");
            ctx.report(
                &registry::MANUAL_FALLBACK,
                match_span,
                "manual `Result` fallback `match` can use `Results::ok(...) ?? ...`",
            )
            .with_help(format!("consider `Results::ok({scr_txt}) ?? {fb_txt}`"));
        }
    }

    // `manual_result_combinator`: `match r { Ok(v) -> Ok(expr); Err(e) -> Err(e) }`
    if !is_std
        && match_mode == Mode::Plain
        && arms.len() == 2
        && arms.iter().all(|a| a.guard.is_none())
        && scr_ty.is_some_and(|t| t.is_result(&typed.hir) && !typed.is_must_consume(t))
        && ctx.may_fire(&registry::MANUAL_RESULT_COMBINATOR)
        && let (Some(a0), Some(a1)) = (arms.first(), arms.get(1))
    {
        let ok_arm_opt = if is_ctor_identity_arm(ast, a1.pattern, a1.body, "Err") {
            Some(a0)
        } else if is_ctor_identity_arm(ast, a0.pattern, a0.body, "Err") {
            Some(a1)
        } else {
            None
        };
        if let Some(ok_arm) = ok_arm_opt
            && let Some(bound_name) = single_ctor_binding_name(ast, ok_arm.pattern, "Ok")
            && let Expr::Call { callee, args } =
                &ast.expr(unwrap_single_block_expr(ast, ok_arm.body)).value
            && is_ctor_path_name(ast, *callee, "Ok")
            && args.len() == 1
            && let Some(arg0) = args.first()
            && arg0.name.is_none()
            && arg0.mode == Mode::Plain
        {
            let inner = arg0.value;
            if !is_path_name(ast, inner, &bound_name) && !contains_control_transfer(ast, inner) {
                let inner_span = ast.expr(inner).span;
                let inner_txt = src.get(inner_span.start..inner_span.end).unwrap_or("...");
                let repl = format!("Results::map({scr_txt}, \\{bound_name} -> {inner_txt})");
                ctx.report(
                    &registry::MANUAL_RESULT_COMBINATOR,
                    match_span,
                    "manual `Result` mapping `match` can use `Results::map`",
                )
                .with_help(format!("consider `{repl}`"))
                .with_fix(Fix {
                    id: format!(
                        "manual_result_combinator:{}:{}",
                        file_id.0, match_span.start
                    ),
                    title: format!("Replace with `{repl}`"),
                    safety: FixSafety::Assist,
                    kind: FixKind::Lint,
                    is_preferred: false,
                    is_organize_imports: false,
                    edits: vec![TextEdit::new(match_span, repl)],
                    delta: None,
                });
            }
        }
    }

    // `nested_match_to_tuple` (Pedantic): direct nested `match b` inside arm of `match a`
    if match_mode == Mode::Plain && ctx.may_fire(&registry::NESTED_MATCH_TO_TUPLE) {
        for arm in arms {
            let body = unwrap_single_block_expr(ast, arm.body);
            if let Expr::Match {
                is_meta: false,
                mode: Mode::Plain,
                value: inner_scrut,
                ..
            } = &ast.expr(body).value
                && is_pure_syntactic(ast, *inner_scrut)
            {
                let mut bound = std::collections::HashSet::new();
                collect_pattern_binding_names(ast, arm.pattern, &mut bound);
                let inner_span = ast.expr(*inner_scrut).span;
                let refs_outer_bound =
                    !bound.is_empty() && expr_references_any_name(ast, *inner_scrut, &bound);
                if !refs_outer_bound {
                    let inner_txt = src.get(inner_span.start..inner_span.end).unwrap_or("b");
                    ctx.report(
                        &registry::NESTED_MATCH_TO_TUPLE,
                        ast.expr(body).span,
                        "nested `match` on an independent pure expression can be flattened into a tuple `match`",
                    )
                    .with_help(format!(
                        "flatten to `match ({scr_txt}, {inner_txt}) {{ (PatA, PatB) -> ... }}`"
                    ));
                    break;
                }
            }
        }
    }

    // `manual_question_mark`: `Result` (`Ok(v)/Ok(())/Ok(_)` + `Err(e) -> return Err(e)`)
    // and `Option` (`Some(v) -> v` + `None -> return None`, only in `?T`-returning fns).
    if ctx.may_fire(&registry::MANUAL_QUESTION_MARK)
        && let Some(kind) =
            classify_manual_question_mark(typed, ast, scrutinee, arms, flags.in_option_fn)
    {
        let msg = match kind {
            ManualQuestionMarkKind::Result => "trivial `Result` propagation `match` can use `?`",
            ManualQuestionMarkKind::Option => "trivial `Option` propagation `match` can use `?`",
        };
        ctx.report(&registry::MANUAL_QUESTION_MARK, match_span, msg)
            .with_help(format!("consider replacing with `{scr_txt}?`"));
    }

    // `identical_branches` across adjacent match arms (when neither binds new names).
    if arms.len() >= 2 && ctx.may_fire(&registry::IDENTICAL_BRANCHES) {
        let mut seen: Vec<(Span, &str)> = Vec::new();
        for arm in arms {
            if arm.guard.is_some() || pattern_has_bindings(ast, arm.pattern) {
                continue;
            }
            let b_span = ast.expr(arm.body).span;
            let b_txt = src.get(b_span.start..b_span.end).unwrap_or("").trim();
            if b_txt.is_empty() || b_txt == "()" {
                continue;
            }
            if let Some(&(prev_span, _)) = seen.iter().find(|&&(_, txt)| txt == b_txt) {
                ctx.report(
                    &registry::IDENTICAL_BRANCHES,
                    b_span,
                    "match arm body is identical to an earlier arm (consider merging with `|`)",
                )
                .with_label(prev_span, "identical arm here");
                break;
            }
            seen.push((b_span, b_txt));
        }
    }
}

fn is_simple_place(ast: &Ast, id: ExprId) -> bool {
    match &ast.expr(id).value {
        Expr::Path(_) => true,
        Expr::Member {
            base, safe: false, ..
        } => is_simple_place(ast, *base),
        _ => false,
    }
}

fn is_pure_syntactic(ast: &Ast, id: ExprId) -> bool {
    match &ast.expr(id).value {
        Expr::Path(_) | Expr::Literal(_) | Expr::Unit => true,
        Expr::Member {
            base, safe: false, ..
        } => is_pure_syntactic(ast, *base),
        _ => false,
    }
}

fn is_zero_int(ast: &Ast, id: ExprId) -> bool {
    matches!(&ast.expr(id).value, Expr::Literal(l) if l.kind == LiteralKind::Int && l.text == "0")
}

fn is_one_int(ast: &Ast, id: ExprId) -> bool {
    matches!(&ast.expr(id).value, Expr::Literal(l) if l.kind == LiteralKind::Int && l.text == "1")
}

fn is_bool_lit(ast: &Ast, id: ExprId, expected: bool) -> bool {
    let want = if expected { "true" } else { "false" };
    matches!(&ast.expr(id).value, Expr::Literal(l) if l.kind == LiteralKind::Bool && l.text == want)
}

fn single_block_expr(ast: &Ast, id: ExprId) -> Option<ExprId> {
    match &ast.expr(id).value {
        Expr::Block {
            statements,
            helpers,
        } if helpers.is_empty() && statements.len() == 1 => {
            if let StmtKind::Expr(e) = ast.stmt(*statements.first()?).value.kind {
                Some(e)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn extract_accessor_chain(ast: &Ast, expr_id: ExprId, param_name: &str) -> Option<String> {
    let mut parts = Vec::new();
    let mut cur = expr_id;
    loop {
        match &ast.expr(cur).value {
            Expr::Member { base, member, safe } => {
                let op = if *safe { "?." } else { "." };
                let seg = match member {
                    lang_syntax::syntax::Member::Name(n)
                    | lang_syntax::syntax::Member::Index(n) => {
                        format!("{op}{}", n.value)
                    }
                    lang_syntax::syntax::Member::Computed(_) => return None,
                };
                parts.push(seg);
                cur = *base;
            }
            Expr::Path(p)
                if p.segments.len() == 1
                    && p.segments
                        .first()
                        .is_some_and(|s| s.name.value == param_name) =>
            {
                if parts.is_empty() {
                    return None;
                }
                parts.reverse();
                return Some(parts.concat());
            }
            _ => return None,
        }
    }
}

fn fn_is_meta_or_has_proofs(typed: &TypedProgram, def_id: lang_hir::DefinitionId) -> bool {
    let def = typed.hir.definition(def_id);
    let Some(stmt_id) = def.stmt else {
        return false;
    };
    let ast = &typed.hir.file(def.name.span.file).ast;
    match &ast.stmt(stmt_id).value.kind {
        StmtKind::Function(fun) => {
            fun.is_meta
                || fun.signature.is_ctl
                || !fun.signature.where_proofs.is_empty()
                || fun
                    .signature
                    .params
                    .iter()
                    .any(|p| !p.guards.is_empty() || p.default.is_some())
        }
        _ => true,
    }
}

fn is_ctor_name(ast: &Ast, pat_id: lang_syntax::syntax::PatternId, name: &str) -> bool {
    matches!(
        &ast.pattern(pat_id).value,
        Pattern::Constructor(p, _) if p.segments.last().is_some_and(|s| s.name.value == name)
    )
}

fn single_ctor_binding_name(
    ast: &Ast,
    pat_id: lang_syntax::syntax::PatternId,
    ctor_name: &str,
) -> Option<String> {
    let Pattern::Constructor(p, Some(args)) = &ast.pattern(pat_id).value else {
        return None;
    };
    if !p.segments.last().is_some_and(|s| s.name.value == ctor_name) || args.len() != 1 {
        return None;
    }
    if let Pattern::Binding(_, n) = &ast.pattern(*args.first()?).value {
        Some(n.value.clone())
    } else {
        None
    }
}

fn is_ctor_name_with_single_binding(
    ast: &Ast,
    pat_id: lang_syntax::syntax::PatternId,
    ctor_name: &str,
    body_id: ExprId,
) -> bool {
    let Some(bound) = single_ctor_binding_name(ast, pat_id, ctor_name) else {
        return false;
    };
    is_path_name(ast, body_id, &bound)
}

fn is_path_name(ast: &Ast, expr_id: ExprId, name: &str) -> bool {
    matches!(
        &ast.expr(expr_id).value,
        Expr::Path(p) if p.segments.len() == 1 && p.segments.first().is_some_and(|s| s.name.value == name)
    )
}

fn is_unit_expr(ast: &Ast, id: ExprId) -> bool {
    match &ast.expr(id).value {
        Expr::Unit => true,
        Expr::Block {
            statements,
            helpers,
        } => statements.is_empty() && helpers.is_empty(),
        _ => false,
    }
}

fn contains_control_transfer(ast: &Ast, id: ExprId) -> bool {
    match &ast.expr(id).value {
        Expr::Transfer { .. } | Expr::RecurJump { .. } => true,
        Expr::Unary { op, value } => op.value == "?" || contains_control_transfer(ast, *value),
        Expr::Binary { left, right, .. } => {
            contains_control_transfer(ast, *left) || contains_control_transfer(ast, *right)
        }
        Expr::Pipeline {
            value,
            target,
            propagate,
            ..
        } => {
            *propagate
                || contains_control_transfer(ast, *value)
                || contains_control_transfer(ast, *target)
        }
        Expr::Call { callee, args } => {
            contains_control_transfer(ast, *callee)
                || args.iter().any(|a| contains_control_transfer(ast, a.value))
        }
        Expr::Wrap { args, .. } => args.iter().any(|a| contains_control_transfer(ast, a.value)),
        Expr::Raw(e) | Expr::Cast { value: e, .. } | Expr::Member { base: e, .. } => {
            contains_control_transfer(ast, *e)
        }
        Expr::Index { base, index, .. } => {
            contains_control_transfer(ast, *base) || contains_control_transfer(ast, *index)
        }
        Expr::Range { start, end, .. } => {
            start.is_some_and(|e| contains_control_transfer(ast, e))
                || end.is_some_and(|e| contains_control_transfer(ast, e))
        }
        Expr::In { value, target, .. } => {
            contains_control_transfer(ast, *value)
                || match target {
                    lang_syntax::syntax::InTarget::Range { start, end, .. } => {
                        start.is_some_and(|e| contains_control_transfer(ast, e))
                            || end.is_some_and(|e| contains_control_transfer(ast, e))
                    }
                    lang_syntax::syntax::InTarget::Expr(t) => contains_control_transfer(ast, *t),
                }
        }
        Expr::Array(items) | Expr::Tuple(items) => {
            items.iter().any(|&e| contains_control_transfer(ast, e))
        }
        Expr::Map(entries) => entries
            .iter()
            .any(|&(k, v)| contains_control_transfer(ast, k) || contains_control_transfer(ast, v)),
        Expr::Record { fields, .. } => fields
            .iter()
            .any(|f| f.value.is_some_and(|v| contains_control_transfer(ast, v))),
        Expr::Interpolated(parts) => parts.iter().any(
            |p| matches!(p, StringPart::Interpolation(e) if contains_control_transfer(ast, *e)),
        ),
        Expr::Block { statements, .. } | Expr::With { statements, .. } => {
            statements.iter().any(|&s| match &ast.stmt(s).value.kind {
                StmtKind::Expr(e) | StmtKind::Defer(e) => contains_control_transfer(ast, *e),
                StmtKind::Binding(binding) => {
                    binding
                        .value
                        .is_some_and(|e| contains_control_transfer(ast, e))
                        || binding
                            .fallback
                            .is_some_and(|e| contains_control_transfer(ast, e))
                }
                _ => false,
            })
        }
        Expr::If {
            condition, yes, no, ..
        } => {
            let cond_has = condition.items.iter().any(|item| match item {
                lang_syntax::syntax::ConditionItem::Expr(e)
                | lang_syntax::syntax::ConditionItem::Let { value: e, .. } => {
                    contains_control_transfer(ast, *e)
                }
            });
            cond_has
                || contains_control_transfer(ast, *yes)
                || no.is_some_and(|n| contains_control_transfer(ast, n))
        }
        Expr::Match { value, arms, .. } => {
            contains_control_transfer(ast, *value)
                || arms.iter().any(|a| {
                    a.guard.as_ref().is_some_and(|g| {
                        g.items.iter().any(|item| match item {
                            lang_syntax::syntax::ConditionItem::Expr(e)
                            | lang_syntax::syntax::ConditionItem::Let { value: e, .. } => {
                                contains_control_transfer(ast, *e)
                            }
                        })
                    }) || contains_control_transfer(ast, a.body)
                })
        }
        Expr::GuardMatch { arms, .. } => arms.iter().any(|a| match a {
            lang_syntax::syntax::GuardArm::Cond { condition, body } => {
                condition.items.iter().any(|item| match item {
                    lang_syntax::syntax::ConditionItem::Expr(e)
                    | lang_syntax::syntax::ConditionItem::Let { value: e, .. } => {
                        contains_control_transfer(ast, *e)
                    }
                }) || contains_control_transfer(ast, *body)
            }
            lang_syntax::syntax::GuardArm::Wildcard(body) => contains_control_transfer(ast, *body),
        }),
        _ => false,
    }
}

fn pattern_has_bindings(ast: &Ast, pat_id: lang_syntax::syntax::PatternId) -> bool {
    match &ast.pattern(pat_id).value {
        Pattern::Binding(_, _) | Pattern::TypeBinding(_) => true,
        Pattern::Rest(Some(_)) => true,
        Pattern::Or(ps) | Pattern::Tuple(ps) | Pattern::Wrap(_, ps) => {
            ps.iter().any(|&p| pattern_has_bindings(ast, p))
        }
        Pattern::Constructor(_, Some(ps)) => ps.iter().any(|&p| pattern_has_bindings(ast, p)),
        Pattern::Slice { elements, .. } => elements.iter().any(|&p| pattern_has_bindings(ast, p)),
        Pattern::Record { fields, .. } => !fields.is_empty(),
        _ => false,
    }
}

fn static_proof_uniquely_determines_subject(typed: &TypedProgram, tf_id: DefinitionId) -> bool {
    let def = typed.hir.definition(tf_id);
    let Some(stmt) = def.stmt else {
        return false;
    };
    let def_file = def.name.span.file;
    let Some(file) = typed.hir.files().find(|f| f.id == def_file) else {
        return false;
    };
    let StmtKind::Type(decl) = &file.ast.stmt(stmt).value.kind else {
        return false;
    };
    if let TypeDefinition::Data(ty_id) = &decl.definition
        && decl.kind == lang_syntax::syntax::TypeKind::Alias
        && matches!(
            file.ast.ty(*ty_id).value,
            lang_syntax::syntax::Type::Range { .. }
        )
    {
        return true;
    }
    let TypeDefinition::Function(params, _) = &decl.definition else {
        return false;
    };
    let v = params
        .iter()
        .take_while(|p| {
            p.name
                .value
                .starts_with(|c: char| c.is_ascii_lowercase() || c == '_')
        })
        .count();
    if v == 0 {
        return false;
    }
    let (value_params, type_params) = params.split_at(v);
    let Some((subject, trailing)) = value_params.split_first() else {
        return false;
    };
    if subject.bound.is_empty() {
        return subject
            .guards
            .first()
            .and_then(|g| typed.hir.resolve_static_proof_guard(g))
            .is_some_and(|inner| {
                inner != tf_id && static_proof_uniquely_determines_subject(typed, inner)
            });
    }
    if type_params.is_empty() {
        return true;
    }
    let type_param_ids: std::collections::HashSet<DefinitionId> = type_params
        .iter()
        .filter_map(|tp| {
            typed
                .hir
                .definitions()
                .find(|(_, d)| d.name.span == tp.name.span)
                .map(|(id, _)| id)
        })
        .collect();
    let mut bound_by_trailing: std::collections::HashSet<DefinitionId> =
        std::collections::HashSet::new();
    for tp in trailing {
        for &b in &tp.bound {
            let b_span = file.ast.ty(b).span;
            for (_, rid) in typed.hir.references_within(b_span) {
                if type_param_ids.contains(&rid) {
                    bound_by_trailing.insert(rid);
                }
            }
        }
    }
    for &b in &subject.bound {
        let b_span = file.ast.ty(b).span;
        for (_, rid) in typed.hir.references_within(b_span) {
            if type_param_ids.contains(&rid) && !bound_by_trailing.contains(&rid) {
                return false;
            }
        }
    }
    true
}

fn is_type_first_type_fn(typed: &TypedProgram, path: &lang_syntax::syntax::Path) -> bool {
    let Some(res) = typed.hir.resolve(path.span) else {
        return false;
    };
    let Some(def_id) = res.definition() else {
        return false;
    };
    let def = typed.hir.definition(def_id);
    if def.kind != DefinitionKind::Type {
        return false;
    }
    let Some(stmt) = def.stmt else {
        return false;
    };
    let Some(def_file) = typed.hir.files().find(|f| f.id == def.name.span.file) else {
        return false;
    };
    let StmtKind::Type(decl) = &def_file.ast.stmt(stmt).value.kind else {
        return false;
    };
    let TypeDefinition::Function(params, _) = &decl.definition else {
        return false;
    };
    let Some(first) = params.first() else {
        return false;
    };
    first
        .name
        .value
        .starts_with(|c: char| c.is_ascii_uppercase())
}

fn render_piped_type_call(
    typed: &TypedProgram,
    ast: &Ast,
    src: &str,
    node_value: &Type,
    node_span: Span,
    needs_outer_parens: bool,
) -> Option<String> {
    let Type::Named(path) = node_value else {
        return None;
    };
    if !is_type_first_type_fn(typed, path) {
        return None;
    }
    let seg = path.segments.last()?;
    let (lang_syntax::syntax::GenericArg::Type(first_ty), rest_args) =
        seg.arguments.split_first()?
    else {
        return None;
    };
    let full_src = src.get(node_span.start..node_span.end)?;
    if full_src.contains("--") {
        return None;
    }
    let first_node = ast.ty(*first_ty);
    let lhs_rendered = if let Some(chained) =
        render_piped_type_call(typed, ast, src, &first_node.value, first_node.span, false)
    {
        chained
    } else {
        let first_txt = src.get(first_node.span.start..first_node.span.end)?.trim();
        let needs_lhs_parens = matches!(
            first_node.value,
            Type::Callable(_) | Type::TypeSet(_) | Type::Refined(..)
        ) && !(first_txt.starts_with('(') && first_txt.ends_with(')'));
        if needs_lhs_parens {
            format!("({first_txt})")
        } else {
            first_txt.to_owned()
        }
    };
    let callee_end = seg.name.span.end;
    let callee_txt = src.get(path.span.start..callee_end)?.trim();
    let rhs = if rest_args.is_empty() {
        callee_txt.to_owned()
    } else {
        let mut rendered_rest = Vec::with_capacity(rest_args.len());
        for arg in rest_args {
            let arg_span = match arg {
                lang_syntax::syntax::GenericArg::Type(t) => ast.ty(*t).span,
                lang_syntax::syntax::GenericArg::Value(e) => ast.expr(*e).span,
                lang_syntax::syntax::GenericArg::Effect(_, s) => *s,
                lang_syntax::syntax::GenericArg::Mode(s) => s
                    .mode_span
                    .or(s.slot_path.as_ref().map(|p| p.span))
                    .or(s.mode_path.as_ref().map(|p| p.span))?,
            };
            rendered_rest.push(src.get(arg_span.start..arg_span.end)?.trim().to_owned());
        }
        format!("{callee_txt}<{}>", rendered_rest.join(", "))
    };
    let combined = format!("{lhs_rendered} |> {rhs}");
    if needs_outer_parens {
        Some(format!("({combined})"))
    } else {
        Some(combined)
    }
}

fn check_prefer_type_pipelines(
    ctx: &mut LintContext<'_>,
    typed: &TypedProgram,
    file_id: FileId,
    ast: &Ast,
    src: &str,
) {
    if !ctx.may_fire(&registry::PREFER_TYPE_PIPELINE) {
        return;
    }
    let mut pattern_type_spans: Vec<Span> = Vec::new();
    for pat in ast.patterns() {
        if let Pattern::Type(ty_id) = pat.value {
            pattern_type_spans.push(ast.ty(ty_id).span);
        }
    }
    let mut parent_requires_parens = std::collections::HashSet::new();
    let mut handled_as_nested_lhs = std::collections::HashSet::new();
    for node in ast.types_iter() {
        match &node.value {
            Type::Option(inner)
            | Type::Array(_, inner)
            | Type::Raw(inner)
            | Type::Project { base: inner, .. } => {
                parent_requires_parens.insert(ast.ty(*inner).span);
            }
            Type::Named(path) if is_type_first_type_fn(typed, path) => {
                if let Some(seg) = path.segments.last()
                    && let Some(lang_syntax::syntax::GenericArg::Type(first_ty)) =
                        seg.arguments.first()
                {
                    handled_as_nested_lhs.insert(ast.ty(*first_ty).span);
                }
            }
            _ => {}
        }
    }
    for node in ast.types_iter() {
        if handled_as_nested_lhs.contains(&node.span) || ctx.is_in_pruned_meta_branch(node.span) {
            continue;
        }
        if pattern_type_spans
            .iter()
            .any(|ps| node.span.start >= ps.start && node.span.end <= ps.end)
        {
            continue;
        }
        let needs_outer = parent_requires_parens.contains(&node.span);
        let Some(replacement) =
            render_piped_type_call(typed, ast, src, &node.value, node.span, needs_outer)
        else {
            continue;
        };
        let fix = Fix {
            id: format!("prefer_type_pipeline:{}:{}", file_id.0, node.span.start),
            title: format!("Rewrite as `{replacement}`"),
            safety: FixSafety::Safe,
            kind: FixKind::Lint,
            is_preferred: true,
            is_organize_imports: false,
            edits: vec![TextEdit::new(node.span, replacement.clone())],
            delta: None,
        };
        ctx.report(
            &registry::PREFER_TYPE_PIPELINE,
            node.span,
            format!("prefer pipeline syntax `{replacement}` for type-function application"),
        )
        .with_fix(fix);
    }
}

fn check_redundant_proof_base_types(
    ctx: &mut LintContext<'_>,
    typed: &TypedProgram,
    file_id: FileId,
    ast: &Ast,
    src: &str,
    fun: &Function,
    callable: Option<&Callable>,
) {
    if !ctx.may_fire(&registry::REDUNDANT_PROOF_BASE_TYPE) {
        return;
    }
    for param in &fun.signature.params {
        let Some(first_guard) = param.guards.first() else {
            continue;
        };
        let Some(ty_id) = param.ty else {
            continue;
        };
        let Some(tf_id) = typed.hir.resolve_static_proof_guard(first_guard) else {
            continue;
        };
        if !static_proof_uniquely_determines_subject(typed, tf_id) {
            continue;
        }
        let guard_span = first_guard.span;
        let Some(guard_txt) = src.get(guard_span.start..guard_span.end) else {
            continue;
        };
        if let Some(name) = &param.name {
            let replace_span = Span::new(file_id, name.span.end, guard_span.end);
            let full_span = Span::new(file_id, name.span.start, guard_span.end);
            let fix = Fix {
                id: format!(
                    "redundant_proof_base_type:{}:{}",
                    file_id.0, full_span.start
                ),
                title: format!("Simplify to `{} |> {guard_txt}`", name.value),
                safety: FixSafety::Safe,
                kind: FixKind::Lint,
                is_preferred: true,
                is_organize_imports: false,
                edits: vec![TextEdit::new(replace_span, format!(" |> {guard_txt}"))],
                delta: None,
            };
            ctx.report(
                &registry::REDUNDANT_PROOF_BASE_TYPE,
                full_span,
                format!(
                    "redundant base type before `|> {guard_txt}`; write `{} |> {guard_txt}` directly",
                    name.value
                ),
            )
            .with_fix(fix);
        } else {
            let ty_span = ast.ty(ty_id).span;
            let full_span = Span::new(file_id, ty_span.start, guard_span.end);
            let fix = Fix {
                id: format!(
                    "redundant_proof_base_type:{}:{}",
                    file_id.0, full_span.start
                ),
                title: format!("Simplify to `|> {guard_txt}`"),
                safety: FixSafety::Safe,
                kind: FixKind::Lint,
                is_preferred: true,
                is_organize_imports: false,
                edits: vec![TextEdit::new(full_span, format!("|> {guard_txt}"))],
                delta: None,
            };
            ctx.report(
                &registry::REDUNDANT_PROOF_BASE_TYPE,
                full_span,
                format!(
                    "redundant base type before `|> {guard_txt}`; write `|> {guard_txt}` directly"
                ),
            )
            .with_fix(fix);
        }
    }

    // Check return type (skip `?T |> Proof` and `!<T, E> |> Proof` payload proofs).
    let Some(first_ret_guard) = fun.signature.guards.first() else {
        return;
    };
    let Some(ret_ty_id) = fun.signature.result else {
        return;
    };
    let ret_ty_node = ast.ty(ret_ty_id);
    if matches!(ret_ty_node.value, Type::Option(_) | Type::Result(_, _)) {
        return;
    }
    if callable.is_some_and(|c| c.result.is_option(&typed.hir) || c.result.is_result(&typed.hir)) {
        return;
    }
    let Some(tf_id) = typed.hir.resolve_static_proof_guard(first_ret_guard) else {
        return;
    };
    if !static_proof_uniquely_determines_subject(typed, tf_id) {
        return;
    }
    let guard_span = first_ret_guard.span;
    let Some(guard_txt) = src.get(guard_span.start..guard_span.end) else {
        return;
    };
    let full_span = Span::new(file_id, ret_ty_node.span.start, guard_span.end);
    let fix = Fix {
        id: format!(
            "redundant_proof_base_type:{}:{}",
            file_id.0, full_span.start
        ),
        title: format!("Simplify return type to `|> {guard_txt}`"),
        safety: FixSafety::Safe,
        kind: FixKind::Lint,
        is_preferred: true,
        is_organize_imports: false,
        edits: vec![TextEdit::new(full_span, format!("|> {guard_txt}"))],
        delta: None,
    };
    ctx.report(
        &registry::REDUNDANT_PROOF_BASE_TYPE,
        full_span,
        format!(
            "redundant return base type before `|> {guard_txt}`; write `|> {guard_txt}` directly"
        ),
    )
    .with_fix(fix);
}

#[allow(clippy::too_many_arguments)]
fn check_redundant_binding_proof_base_type(
    ctx: &mut LintContext<'_>,
    typed: &TypedProgram,
    file_id: FileId,
    ast: &Ast,
    src: &str,
    pattern: lang_syntax::syntax::PatternId,
    ty: Option<lang_syntax::syntax::TypeId>,
    guards: &[lang_syntax::syntax::Path],
) {
    if !ctx.may_fire(&registry::REDUNDANT_PROOF_BASE_TYPE) {
        return;
    }
    let (Some(_ty_id), Some(first_guard)) = (ty, guards.first()) else {
        return;
    };
    let Some(tf_id) = typed.hir.resolve_static_proof_guard(first_guard) else {
        return;
    };
    if !static_proof_uniquely_determines_subject(typed, tf_id) {
        return;
    }
    let guard_span = first_guard.span;
    let Some(guard_txt) = src.get(guard_span.start..guard_span.end) else {
        return;
    };
    let pat_span = ast.pattern(pattern).span;
    let pat_txt = src.get(pat_span.start..pat_span.end).unwrap_or("_");
    let replace_span = Span::new(file_id, pat_span.end, guard_span.end);
    let full_span = Span::new(file_id, pat_span.start, guard_span.end);
    let fix = Fix {
        id: format!(
            "redundant_proof_base_type:{}:{}",
            file_id.0, full_span.start
        ),
        title: format!("Simplify to `{pat_txt} |> {guard_txt}`"),
        safety: FixSafety::Safe,
        kind: FixKind::Lint,
        is_preferred: true,
        is_organize_imports: false,
        edits: vec![TextEdit::new(replace_span, format!(" |> {guard_txt}"))],
        delta: None,
    };
    ctx.report(
        &registry::REDUNDANT_PROOF_BASE_TYPE,
        full_span,
        format!(
            "redundant base type before `|> {guard_txt}`; write `{pat_txt} |> {guard_txt}` directly"
        ),
    )
    .with_fix(fix);
}

fn check_redundant_generic_proof_base_types(
    ctx: &mut LintContext<'_>,
    typed: &TypedProgram,
    file_id: FileId,
    src: &str,
    params: &[lang_syntax::syntax::GenericParam],
) {
    if !ctx.may_fire(&registry::REDUNDANT_PROOF_BASE_TYPE) {
        return;
    }
    for param in params {
        // Only value generic parameters (`x: T |> Proof`); type parameters (`T |> Check`)
        // have no base value type to omit.
        if !param
            .name
            .value
            .starts_with(|c: char| c.is_ascii_lowercase() || c == '_')
        {
            continue;
        }
        if param.bound.is_empty() {
            continue;
        }
        let Some(first_guard) = param.guards.first() else {
            continue;
        };
        let Some(tf_id) = typed.hir.resolve_static_proof_guard(first_guard) else {
            continue;
        };
        if !static_proof_uniquely_determines_subject(typed, tf_id) {
            continue;
        }
        let guard_span = first_guard.span;
        let Some(guard_txt) = src.get(guard_span.start..guard_span.end) else {
            continue;
        };
        let replace_span = Span::new(file_id, param.name.span.end, guard_span.end);
        let full_span = Span::new(file_id, param.name.span.start, guard_span.end);
        let fix = Fix {
            id: format!(
                "redundant_proof_base_type:{}:{}",
                file_id.0, full_span.start
            ),
            title: format!("Simplify to `{} |> {guard_txt}`", param.name.value),
            safety: FixSafety::Safe,
            kind: FixKind::Lint,
            is_preferred: true,
            is_organize_imports: false,
            edits: vec![TextEdit::new(replace_span, format!(" |> {guard_txt}"))],
            delta: None,
        };
        ctx.report(
            &registry::REDUNDANT_PROOF_BASE_TYPE,
            full_span,
            format!(
                "redundant base type before `|> {guard_txt}`; write `{} |> {guard_txt}` directly",
                param.name.value
            ),
        )
        .with_fix(fix);
    }
}

fn expr_references_other_param(
    ast: &Ast,
    typed: &TypedProgram,
    expr_id: ExprId,
    param_defs: &std::collections::HashMap<DefinitionId, &str>,
    this_param: DefinitionId,
) -> bool {
    match &ast.expr(expr_id).value {
        Expr::Path(path) => typed
            .hir
            .resolve(path.span)
            .and_then(lang_hir::Resolution::definition)
            .is_some_and(|def| def != this_param && param_defs.contains_key(&def)),
        Expr::Member { base, .. } => {
            expr_references_other_param(ast, typed, *base, param_defs, this_param)
        }
        Expr::Unary { value, .. } => {
            expr_references_other_param(ast, typed, *value, param_defs, this_param)
        }
        _ => false,
    }
}

fn check_proof_placement(
    ctx: &mut LintContext<'_>,
    typed: &TypedProgram,
    ast: &Ast,
    src: &str,
    fun: &Function,
) {
    if !ctx.may_fire(&registry::PROOF_PLACEMENT) {
        return;
    }
    let mode = ctx.config.options.proof_placement;
    if mode == ProofPlacement::Any {
        return;
    }
    let param_defs: std::collections::HashMap<DefinitionId, &str> = fun
        .signature
        .params
        .iter()
        .filter_map(|p| {
            let name = p.name.as_ref()?;
            let def_id = typed
                .hir
                .definitions()
                .find(|(_, d)| d.name.span == name.span)
                .map(|(id, _)| id)?;
            Some((def_id, name.value.as_str()))
        })
        .collect();

    match mode {
        ProofPlacement::Signature => {
            if fun.signature.where_proofs.is_empty() {
                return;
            }
            for wp in &fun.signature.where_proofs {
                if wp.is_exit {
                    continue;
                }
                let lang_syntax::syntax::RefinementPred::Named(path) = &wp.pred else {
                    continue;
                };
                let Some(last_seg) = path.segments.last() else {
                    continue;
                };
                let Some(lang_syntax::syntax::GenericArg::Value(first_arg)) =
                    last_seg.arguments.first()
                else {
                    continue;
                };
                let Expr::Path(arg_path) = &ast.expr(*first_arg).value else {
                    continue;
                };
                let Some(arg_def) = typed
                    .hir
                    .resolve(arg_path.span)
                    .and_then(lang_hir::Resolution::definition)
                else {
                    continue;
                };
                let Some(&param_name) = param_defs.get(&arg_def) else {
                    continue;
                };
                let proof_name = path
                    .segments
                    .iter()
                    .map(|s| s.name.value.as_str())
                    .collect::<Vec<_>>()
                    .join("::");
                let rest_args: Vec<&str> = last_seg
                    .arguments
                    .iter()
                    .skip(1)
                    .filter_map(|arg| match arg {
                        lang_syntax::syntax::GenericArg::Value(e) => {
                            let sp = ast.expr(*e).span;
                            src.get(sp.start..sp.end)
                        }
                        lang_syntax::syntax::GenericArg::Type(t) => {
                            let sp = ast.ty(*t).span;
                            src.get(sp.start..sp.end)
                        }
                        _ => None,
                    })
                    .collect();
                let suggested = if rest_args.is_empty() {
                    format!("{param_name} |> {proof_name}")
                } else {
                    format!("{param_name} |> {proof_name}<{}>", rest_args.join(", "))
                };
                ctx.report(
                    &registry::PROOF_PLACEMENT,
                    wp.span,
                    format!(
                        "precondition on parameter `{param_name}` belongs on the parameter under `proof_placement = \"signature\"`; write `{suggested}`"
                    ),
                );
            }
        }
        ProofPlacement::WhereMulti => {
            for param in &fun.signature.params {
                let Some(name) = &param.name else {
                    continue;
                };
                let Some(this_def) = typed
                    .hir
                    .definitions()
                    .find(|(_, d)| d.name.span == name.span)
                    .map(|(id, _)| id)
                else {
                    continue;
                };
                for guard in &param.guards {
                    let Some(last_seg) = guard.segments.last() else {
                        continue;
                    };
                    let refs_other = last_seg.arguments.iter().any(|arg| match arg {
                        lang_syntax::syntax::GenericArg::Value(expr_id) => {
                            expr_references_other_param(ast, typed, *expr_id, &param_defs, this_def)
                        }
                        _ => false,
                    });
                    if refs_other {
                        let proof_name = guard
                            .segments
                            .iter()
                            .map(|s| s.name.value.as_str())
                            .collect::<Vec<_>>()
                            .join("::");
                        let args_txt: Vec<&str> = last_seg
                            .arguments
                            .iter()
                            .filter_map(|arg| match arg {
                                lang_syntax::syntax::GenericArg::Value(e) => {
                                    let sp = ast.expr(*e).span;
                                    src.get(sp.start..sp.end)
                                }
                                lang_syntax::syntax::GenericArg::Type(t) => {
                                    let sp = ast.ty(*t).span;
                                    src.get(sp.start..sp.end)
                                }
                                _ => None,
                            })
                            .collect();
                        let suggested =
                            format!("{proof_name}<{}, {}>", name.value, args_txt.join(", "));
                        ctx.report(
                            &registry::PROOF_PLACEMENT,
                            guard.span,
                            format!(
                                "multi-parameter proof on `{}` belongs in `where` under `proof_placement = \"where_multi\"`; write `where {suggested}`",
                                name.value
                            ),
                        );
                    }
                }
            }
        }
        ProofPlacement::Any => {}
    }
}

fn is_path_to_def(typed: &TypedProgram, ast: &Ast, id: ExprId, def: DefinitionId) -> bool {
    matches!(
        &ast.expr(id).value,
        Expr::Path(p) if typed.hir.resolve(p.span).and_then(|r| r.definition()) == Some(def)
    )
}

fn is_var_plus_one(typed: &TypedProgram, ast: &Ast, id: ExprId, def: DefinitionId) -> bool {
    matches!(
        &ast.expr(id).value,
        Expr::Binary { op, left, right }
            if op.value == "+"
                && ((is_path_to_def(typed, ast, *left, def) && is_one_int(ast, *right))
                    || (is_one_int(ast, *left) && is_path_to_def(typed, ast, *right, def)))
    )
}

fn is_low_layer_array_stdlib(file_path: &str) -> bool {
    file_path.ends_with("std/core.ril")
        || file_path.ends_with("std/meta.ril")
        || file_path.ends_with("std/proof.ril")
        || file_path.ends_with("std/array.ril")
}

fn is_array_push_callee(typed: &TypedProgram, ast: &Ast, callee: ExprId) -> bool {
    let Expr::Path(p) = &ast.expr(callee).value else {
        return false;
    };
    let Some(def_id) = typed.hir.resolve(p.span).and_then(|r| r.definition()) else {
        return false;
    };
    let def = typed.hir.definition(def_id);
    def.name.value == "push"
        && (typed.hir.primitive_module(def_id) == Some("Array")
            || typed
                .hir
                .file(def.name.span.file)
                .path
                .to_string_lossy()
                .replace('\\', "/")
                .ends_with("std/array.ril"))
}

fn len_of_expr_mode(
    typed: &TypedProgram,
    ast: &Ast,
    src: &str,
    len_expr: ExprId,
    target_expr: ExprId,
) -> Option<Mode> {
    let Expr::Call { callee, args } = &ast.expr(len_expr).value else {
        return None;
    };
    if args.len() != 1 {
        return None;
    }
    let arg0 = args.first()?;
    if arg0.name.is_some() || !matches!(arg0.mode, Mode::Plain | Mode::Ref) {
        return None;
    }
    let Expr::Path(callee_p) = &ast.expr(*callee).value else {
        return None;
    };
    let is_len = typed
        .hir
        .resolve(callee_p.span)
        .and_then(|r| r.definition())
        .is_some_and(|d| typed.hir.intrinsic(d) == Some(Intrinsic::Len));
    if !is_len {
        return None;
    }
    if let (Expr::Path(a_p), Expr::Path(t_p)) =
        (&ast.expr(arg0.value).value, &ast.expr(target_expr).value)
        && let (Some(a_def), Some(t_def)) = (
            typed.hir.resolve(a_p.span).and_then(|r| r.definition()),
            typed.hir.resolve(t_p.span).and_then(|r| r.definition()),
        )
    {
        return (a_def == t_def).then_some(arg0.mode);
    }
    let a_span = ast.expr(arg0.value).span;
    let t_span = ast.expr(target_expr).span;
    let a_txt = src.get(a_span.start..a_span.end).map(str::trim);
    let t_txt = src.get(t_span.start..t_span.end).map(str::trim);
    (a_txt.is_some() && a_txt == t_txt).then_some(arg0.mode)
}

#[allow(clippy::too_many_arguments)]
fn check_recur_lints(
    ctx: &mut LintContext<'_>,
    typed: &TypedProgram,
    ast: &Ast,
    src: &str,
    file_path: &str,
    loop_span: Span,
    inits: &[lang_syntax::syntax::RecurInit],
    spec: &lang_syntax::syntax::LoopSpec,
    body: ExprId,
    exit: Option<ExprId>,
) {
    let want_trivial = ctx.may_fire(&registry::TRIVIAL_NON_RECURRING_LOOP);
    let want_invariant = ctx.may_fire(&registry::RECUR_INVARIANT_SLOT);
    let want_swap = ctx.may_fire(&registry::RECUR_ARG_SWAP);
    let want_missing = ctx.may_fire(&registry::MISSING_RECUR_IN_UNIT_BRANCH);
    let want_single_cursor = ctx.may_fire(&registry::RECUR_SINGLE_CURSOR);
    let want_named_partial = ctx.may_fire(&registry::RECUR_NAMED_PARTIAL_UPDATE);
    let want_array_extend = ctx.may_fire(&registry::MANUAL_ARRAY_EXTEND);
    let want_array_slice = ctx.may_fire(&registry::MANUAL_ARRAY_SLICE);
    if !want_trivial
        && !want_invariant
        && !want_swap
        && !want_missing
        && !want_single_cursor
        && !want_named_partial
        && !want_array_extend
        && !want_array_slice
    {
        return;
    }

    // Collect all `RecurJump` expressions targeting this `RecurLoop` (respecting barriers
    // and pruned `meta if` / `meta match` branches).
    fn collect_jumps<'a>(
        typed: &TypedProgram,
        ast: &'a Ast,
        id: ExprId,
        out: &mut Vec<(Span, &'a [lang_syntax::syntax::RecurArg])>,
    ) {
        let node = ast.expr(id);
        match &node.value {
            Expr::RecurJump { args } => out.push((node.span, args.as_slice())),
            Expr::RecurLoop { exit: Some(e), .. } => {
                collect_jumps(typed, ast, *e, out);
            }
            Expr::RecurLoop { exit: None, .. }
            | Expr::Closure { .. }
            | Expr::Meta(_)
            | Expr::MetaBlock { .. } => {}
            Expr::Block { statements, .. } => {
                for &s in statements {
                    collect_stmt_jumps(typed, ast, s, out);
                }
            }
            Expr::With {
                handlers,
                statements,
                ..
            } => {
                if !handlers.iter().any(|h| h.is_ctl) {
                    for &s in statements {
                        collect_stmt_jumps(typed, ast, s, out);
                    }
                }
            }
            Expr::If {
                is_meta, yes, no, ..
            } => {
                if *is_meta && let Some(&branch) = typed.meta_if_decisions.get(&node.span) {
                    if branch {
                        collect_jumps(typed, ast, *yes, out);
                    } else if let Some(n) = no {
                        collect_jumps(typed, ast, *n, out);
                    }
                    return;
                }
                collect_jumps(typed, ast, *yes, out);
                if let Some(n) = no {
                    collect_jumps(typed, ast, *n, out);
                }
            }
            Expr::Match { is_meta, arms, .. } => {
                if *is_meta
                    && let Some(&chosen) = typed.meta_match_decisions.get(&node.span)
                    && let Some(arm) = arms.get(chosen)
                {
                    collect_jumps(typed, ast, arm.body, out);
                    return;
                }
                for arm in arms {
                    collect_jumps(typed, ast, arm.body, out);
                }
            }
            Expr::GuardMatch { is_meta, arms, .. } => {
                if *is_meta
                    && let Some(&chosen) = typed.meta_match_decisions.get(&node.span)
                    && let Some(arm) = arms.get(chosen)
                {
                    let b = match arm {
                        lang_syntax::syntax::GuardArm::Wildcard(b)
                        | lang_syntax::syntax::GuardArm::Cond { body: b, .. } => *b,
                    };
                    collect_jumps(typed, ast, b, out);
                    return;
                }
                for arm in arms {
                    match arm {
                        lang_syntax::syntax::GuardArm::Wildcard(b)
                        | lang_syntax::syntax::GuardArm::Cond { body: b, .. } => {
                            collect_jumps(typed, ast, *b, out);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    fn collect_stmt_jumps<'a>(
        typed: &TypedProgram,
        ast: &'a Ast,
        id: StmtId,
        out: &mut Vec<(Span, &'a [lang_syntax::syntax::RecurArg])>,
    ) {
        match &ast.stmt(id).value.kind {
            StmtKind::Expr(e) => collect_jumps(typed, ast, *e, out),
            StmtKind::Binding(binding) if let Some(fb) = binding.fallback => {
                collect_jumps(typed, ast, fb, out);
            }
            _ => {}
        }
    }

    let mut jumps = Vec::new();
    collect_jumps(typed, ast, body, &mut jumps);

    // 1. `trivial_non_recurring_loop`
    if want_trivial && jumps.is_empty() {
        ctx.report(
            &registry::TRIVIAL_NON_RECURRING_LOOP,
            loop_span,
            "`recur` loop contains no reachable `recur(...)` jump",
        )
        .with_help("remove the `recur` wrapper or add the missing `recur(...)` jump");
    }

    // Build slot table for `recur_invariant_slot` and `recur_arg_swap`.
    let slot_meta: Vec<Option<(Span, String, lang_hir::DefinitionId)>> = inits
        .iter()
        .map(|init| {
            if matches!(
                ast.expr(init.value).value,
                Expr::Range {
                    start: Some(_),
                    end: Some(_),
                    ..
                }
            ) {
                return None;
            }
            let pat_id = match &ast.pattern(init.pattern).value {
                Pattern::Typed { pattern, .. } => *pattern,
                _ => init.pattern,
            };
            if let Pattern::Binding(_, name) = &ast.pattern(pat_id).value
                && let Some(def) = typed.hir.resolve(name.span).and_then(|r| r.definition())
            {
                return Some((name.span, name.value.clone(), def));
            }
            None
        })
        .collect();

    // 2. `recur_invariant_slot`
    if want_invariant && !jumps.is_empty() {
        for (slot_idx, meta) in slot_meta.iter().enumerate() {
            let Some((name_span, name, slot_def)) = meta else {
                continue;
            };
            if name.starts_with('_') {
                continue;
            }
            let always_unchanged = jumps.iter().all(|(_, args)| {
                let is_named = args.iter().any(|a| a.name.is_some());
                if is_named {
                    match args
                        .iter()
                        .find(|a| a.name.as_ref().is_some_and(|n| n.value == *name))
                    {
                        None => true,
                        Some(arg) => matches!(
                            &ast.expr(arg.value).value,
                            Expr::Path(p)
                                if typed.hir.resolve(p.span).and_then(|r| r.definition()) == Some(*slot_def)
                        ),
                    }
                } else {
                    args.get(slot_idx).is_some_and(|arg| {
                        matches!(
                            &ast.expr(arg.value).value,
                            Expr::Path(p)
                                if typed.hir.resolve(p.span).and_then(|r| r.definition()) == Some(*slot_def)
                        )
                    })
                }
            });
            if always_unchanged {
                ctx.report(
                    &registry::RECUR_INVARIANT_SLOT,
                    *name_span,
                    format!("`recur` state slot `{name}` is passed unchanged on every jump"),
                )
                .with_help(format!("hoist `{name}` to an outer `let` binding"));
            }
        }
    }

    // 3. `recur_arg_swap`
    if want_swap && slot_meta.iter().flatten().count() >= 2 {
        let slot_defs: std::collections::HashSet<lang_hir::DefinitionId> =
            slot_meta.iter().flatten().map(|(_, _, d)| *d).collect();
        for &(jump_span, args) in &jumps {
            if args.iter().any(|a| a.name.is_some()) || args.len() != slot_meta.len() {
                continue;
            }
            let mut seen: std::collections::HashMap<lang_hir::DefinitionId, usize> =
                std::collections::HashMap::new();
            for (idx, arg) in args.iter().enumerate() {
                if let Expr::Path(p) = &ast.expr(arg.value).value
                    && let Some(def) = typed.hir.resolve(p.span).and_then(|r| r.definition())
                    && slot_defs.contains(&def)
                    && seen.insert(def, idx).is_some()
                {
                    ctx.report(
                        &registry::RECUR_ARG_SWAP,
                        jump_span,
                        "positional `recur(...)` passes the same state binding verbatim into multiple distinct slots",
                    )
                    .with_help("verify positional argument order or use named updates `recur(slot: expr)`");
                    break;
                }
            }
        }
    }

    // 4. `missing_recur_in_unit_branch`
    let has_single_cursor = inits.iter().any(|init| {
        matches!(
            ast.expr(init.value).value,
            Expr::Range {
                start: Some(_),
                end: Some(_),
                ..
            }
        ) && matches!(
            match &ast.pattern(init.pattern).value {
                Pattern::Typed { pattern, .. } => &ast.pattern(*pattern).value,
                other => other,
            },
            Pattern::Binding(..)
        )
    });
    if want_missing
        && exit.is_none()
        && !has_single_cursor
        && typed.types.get(&loop_span) == Some(&Ty::Unit)
    {
        fn tail_expr(ast: &Ast, id: ExprId) -> ExprId {
            if let Expr::Block { statements, .. } = &ast.expr(id).value
                && let Some(&last) = statements.last()
                && let StmtKind::Expr(e) = ast.stmt(last).value.kind
            {
                return tail_expr(ast, e);
            }
            id
        }
        fn is_explicit_unit_or_empty(ast: &Ast, id: ExprId) -> bool {
            match &ast.expr(id).value {
                Expr::Unit => true,
                Expr::Block { statements, .. } => {
                    statements.is_empty()
                        || statements.last().is_some_and(|&last| {
                            matches!(
                                ast.stmt(last).value.kind,
                                StmtKind::Expr(e) if matches!(ast.expr(e).value, Expr::Unit)
                            )
                        })
                }
                _ => false,
            }
        }
        fn check_unit_branches(
            ctx: &mut LintContext<'_>,
            typed: &TypedProgram,
            ast: &Ast,
            id: ExprId,
            at_loop_top: bool,
        ) {
            let tail = tail_expr(ast, id);
            let node = ast.expr(tail);
            match &node.value {
                Expr::If {
                    is_meta: false,
                    yes,
                    no,
                    ..
                } => {
                    if let Some(no_id) = no {
                        let yes_ty = typed.types.get(&ast.expr(*yes).span);
                        let no_ty = typed.types.get(&ast.expr(*no_id).span);
                        let yes_recurs = yes_ty == Some(&Ty::Never);
                        let no_recurs = no_ty == Some(&Ty::Never);
                        if yes_recurs
                            && no_ty == Some(&Ty::Unit)
                            && !is_explicit_unit_or_empty(ast, *no_id)
                        {
                            ctx.report(
                                &registry::MISSING_RECUR_IN_UNIT_BRANCH,
                                ast.expr(*no_id).span,
                                "branch in `()`-typed `recur` loop does not call `recur(...)` and silently exits",
                            )
                            .with_help("add `recur(...)` to continue looping or end with explicit `()` to mark an intentional exit");
                        } else if no_recurs
                            && yes_ty == Some(&Ty::Unit)
                            && !is_explicit_unit_or_empty(ast, *yes)
                        {
                            ctx.report(
                                &registry::MISSING_RECUR_IN_UNIT_BRANCH,
                                ast.expr(*yes).span,
                                "branch in `()`-typed `recur` loop does not call `recur(...)` and silently exits",
                            )
                            .with_help("add `recur(...)` to continue looping or end with explicit `()` to mark an intentional exit");
                        } else {
                            check_unit_branches(ctx, typed, ast, *yes, false);
                            check_unit_branches(ctx, typed, ast, *no_id, false);
                        }
                    } else if at_loop_top {
                        // Top-level `if cond { ... }` termination guard: inspect inside `yes`.
                        check_unit_branches(ctx, typed, ast, *yes, false);
                    }
                }
                Expr::Match {
                    is_meta: false,
                    arms,
                    ..
                } => {
                    let any_recurs = arms
                        .iter()
                        .any(|a| typed.types.get(&ast.expr(a.body).span) == Some(&Ty::Never));
                    if any_recurs {
                        for arm in arms {
                            let arm_tail = tail_expr(ast, arm.body);
                            if matches!(
                                ast.expr(arm_tail).value,
                                Expr::If { is_meta: false, .. }
                                    | Expr::Match { is_meta: false, .. }
                                    | Expr::GuardMatch { is_meta: false, .. }
                            ) {
                                check_unit_branches(ctx, typed, ast, arm.body, false);
                                continue;
                            }
                            let arm_span = ast.expr(arm.body).span;
                            if typed.types.get(&arm_span) == Some(&Ty::Unit)
                                && !is_explicit_unit_or_empty(ast, arm.body)
                            {
                                ctx.report(
                                    &registry::MISSING_RECUR_IN_UNIT_BRANCH,
                                    arm_span,
                                    "match arm in `()`-typed `recur` loop does not call `recur(...)` and silently exits",
                                )
                                .with_help("add `recur(...)` to continue looping or end with explicit `()` to mark an intentional exit");
                            }
                        }
                    }
                }
                Expr::GuardMatch {
                    is_meta: false,
                    arms,
                    ..
                } => {
                    let arm_body = |arm: &lang_syntax::syntax::GuardArm| match arm {
                        lang_syntax::syntax::GuardArm::Wildcard(b)
                        | lang_syntax::syntax::GuardArm::Cond { body: b, .. } => *b,
                    };
                    let any_recurs = arms
                        .iter()
                        .any(|a| typed.types.get(&ast.expr(arm_body(a)).span) == Some(&Ty::Never));
                    if any_recurs {
                        for arm in arms {
                            let b = arm_body(arm);
                            let arm_tail = tail_expr(ast, b);
                            if matches!(
                                ast.expr(arm_tail).value,
                                Expr::If { is_meta: false, .. }
                                    | Expr::Match { is_meta: false, .. }
                                    | Expr::GuardMatch { is_meta: false, .. }
                            ) {
                                check_unit_branches(ctx, typed, ast, b, false);
                                continue;
                            }
                            let arm_span = ast.expr(b).span;
                            if typed.types.get(&arm_span) == Some(&Ty::Unit)
                                && !is_explicit_unit_or_empty(ast, b)
                            {
                                ctx.report(
                                    &registry::MISSING_RECUR_IN_UNIT_BRANCH,
                                    arm_span,
                                    "match arm in `()`-typed `recur` loop does not call `recur(...)` and silently exits",
                                )
                                .with_help("add `recur(...)` to continue looping or end with explicit `()` to mark an intentional exit");
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        check_unit_branches(ctx, typed, ast, body, true);
    }

    // 5. `manual_array_extend` & `manual_array_slice`
    let mut reported_array_copy_loop = false;
    if (want_array_extend || want_array_slice)
        && !is_low_layer_array_stdlib(file_path)
        && inits.len() == 1
        && exit.is_none()
        && let Some(init) = inits.first()
        && let Expr::Range {
            start: Some(lo_expr),
            end: Some(hi_expr),
            inclusive: false,
        } = &ast.expr(init.value).value
    {
        let pat_id = match &ast.pattern(init.pattern).value {
            Pattern::Typed { pattern, .. } => *pattern,
            _ => init.pattern,
        };
        let cursor_body = match &ast.pattern(pat_id).value {
            Pattern::Binding(_, cursor_name) => typed
                .hir
                .resolve(cursor_name.span)
                .and_then(|r| r.definition())
                .map(|cdef| (cursor_name.value.as_str(), cdef, None, body)),
            Pattern::RangeBind {
                lo,
                hi,
                inclusive: false,
            } => {
                if let (Some(lo_def), Some(hi_def)) = (
                    typed.hir.resolve(lo.span).and_then(|r| r.definition()),
                    typed.hir.resolve(hi.span).and_then(|r| r.definition()),
                ) && let top = unwrap_single_block_expr(ast, body)
                    && let Expr::If {
                        is_meta: false,
                        condition,
                        yes,
                        no: None,
                    } = &ast.expr(top).value
                    && let Some(cond) = condition.as_single_expr()
                    && let Expr::Binary { op, left, right } = &ast.expr(cond).value
                    && op.value == "<"
                    && is_path_to_def(typed, ast, *left, lo_def)
                    && is_path_to_def(typed, ast, *right, hi_def)
                {
                    Some((lo.value.as_str(), lo_def, Some(hi_def), *yes))
                } else {
                    None
                }
            }
            _ => None,
        };
        if let Some((cursor_name, cursor_def, end_def, eff_body)) = cursor_body
            && let Expr::Block {
                statements,
                helpers,
            } = &ast.expr(eff_body).value
            && helpers.is_empty()
            && statements.len() == 2
            && let (Some(&s0), Some(&s1)) = (statements.first(), statements.get(1))
            && let StmtKind::Expr(push_e) = ast.stmt(s0).value.kind
            && let StmtKind::Expr(jump_e) = ast.stmt(s1).value.kind
            && let Expr::Call {
                callee: push_callee,
                args: push_args,
            } = &ast.expr(push_e).value
            && is_array_push_callee(typed, ast, *push_callee)
            && push_args.len() == 2
            && let (Some(dst_arg), Some(elem_arg)) = (push_args.first(), push_args.get(1))
            && dst_arg.name.is_none()
            && dst_arg.mode == Mode::Mut
            && elem_arg.name.is_none()
            && elem_arg.mode == Mode::Plain
            && let Expr::Index {
                base: src_expr,
                index: idx_expr,
                safe: false,
            } = &ast.expr(elem_arg.value).value
            && is_path_to_def(typed, ast, *idx_expr, cursor_def)
            && let Expr::RecurJump { args: jump_args } = &ast.expr(jump_e).value
            && jump_args.len() == 1
            && let Some(jarg) = jump_args.first()
        {
            let valid_jump = match end_def {
                None => {
                    (jarg.name.is_none()
                        || jarg.name.as_ref().is_some_and(|n| n.value == cursor_name))
                        && is_var_plus_one(typed, ast, jarg.value, cursor_def)
                }
                Some(hi_def) => {
                    if let Some(jname) = &jarg.name {
                        jname.value == cursor_name
                            && is_var_plus_one(typed, ast, jarg.value, cursor_def)
                    } else {
                        matches!(
                            &ast.expr(jarg.value).value,
                            Expr::Range {
                                start: Some(s),
                                end: Some(e),
                                inclusive: false,
                            } if is_var_plus_one(typed, ast, *s, cursor_def)
                                && is_path_to_def(typed, ast, *e, hi_def)
                        )
                    }
                }
            };
            let src_span = ast.expr(*src_expr).span;
            let dst_span = ast.expr(dst_arg.value).span;
            let src_plain_array = typed.types.get(&src_span).is_some_and(|t| {
                matches!(
                    unwrap_refined_ty(t),
                    Ty::Array(elem) if elem.mode.mode == Mode::Plain && !elem.mode.variable
                )
            });
            let dst_plain_array = typed.types.get(&dst_span).is_some_and(|t| {
                matches!(
                    unwrap_refined_ty(t),
                    Ty::Array(elem) if elem.mode.mode == Mode::Plain && !elem.mode.variable
                )
            });
            if valid_jump && src_plain_array && dst_plain_array {
                let dst_txt = src.get(dst_span.start..dst_span.end).unwrap_or("dst");
                let src_txt = src.get(src_span.start..src_span.end).unwrap_or("src");
                let lo_is_zero = is_zero_int(ast, *lo_expr);
                let hi_src_len_mode = len_of_expr_mode(typed, ast, src, *hi_expr, *src_expr);
                if lo_is_zero && let Some(src_mode) = hi_src_len_mode {
                    if want_array_extend {
                        let src_arg = match src_mode.as_str() {
                            Some(m) => format!("{m} {src_txt}"),
                            None => src_txt.to_owned(),
                        };
                        reported_array_copy_loop = true;
                        ctx.report(
                            &registry::MANUAL_ARRAY_EXTEND,
                            loop_span,
                            "manual `recur` loop pushing every element into an array can use `Array::extend`",
                        )
                        .with_help(format!("consider `Array::extend(mut {dst_txt}, {src_arg})`"));
                    }
                } else if want_array_slice {
                    let lo_span = ast.expr(*lo_expr).span;
                    let hi_span = ast.expr(*hi_expr).span;
                    let lo_txt = src.get(lo_span.start..lo_span.end).unwrap_or("lo");
                    let hi_txt = src.get(hi_span.start..hi_span.end).unwrap_or("hi");
                    reported_array_copy_loop = true;
                    ctx.report(
                        &registry::MANUAL_ARRAY_SLICE,
                        loop_span,
                        "manual `recur` loop copying a contiguous subrange can use array slicing",
                    )
                    .with_help(format!(
                        "consider `{src_txt}[{lo_txt}..{hi_txt}]` or `Array::extend(mut {dst_txt}, {src_txt}[{lo_txt}..{hi_txt}])`"
                    ));
                }
            }
        }
    }

    // 6. `recur_single_cursor`
    if want_single_cursor && !reported_array_copy_loop && !jumps.is_empty() && exit.is_none() {
        let top = unwrap_single_block_expr(ast, body);
        if let Expr::If {
            is_meta: false,
            condition,
            yes,
            no,
        } = &ast.expr(top).value
            && let Some(cond) = condition.as_single_expr()
            && let Expr::Binary { op, left, right } = &ast.expr(cond).value
            && (no.is_some() || typed.types.get(&ast.expr(*yes).span) == Some(&Ty::Never))
        {
            for (slot_idx, init) in inits.iter().enumerate() {
                if !matches!(
                    ast.expr(init.value).value,
                    Expr::Range {
                        start: Some(_),
                        end: Some(_),
                        ..
                    }
                ) {
                    continue;
                }
                let pat_id = match &ast.pattern(init.pattern).value {
                    Pattern::Typed { pattern, .. } => *pattern,
                    _ => init.pattern,
                };
                let Pattern::RangeBind { lo, hi, inclusive } = &ast.pattern(pat_id).value else {
                    continue;
                };
                let expected_op = if *inclusive { "<=" } else { "<" };
                if op.value != expected_op {
                    continue;
                }
                let (Some(lo_def), Some(hi_def)) = (
                    typed.hir.resolve(lo.span).and_then(|r| r.definition()),
                    typed.hir.resolve(hi.span).and_then(|r| r.definition()),
                ) else {
                    continue;
                };
                if !is_path_to_def(typed, ast, *left, lo_def)
                    || !is_path_to_def(typed, ast, *right, hi_def)
                {
                    continue;
                }

                // Verify `hi` is never changed on any jump and record excluded jump-end spans.
                let mut excluded_hi_spans: std::collections::HashSet<Span> =
                    std::collections::HashSet::new();
                let mut hi_invariant = true;
                for &(_, args) in &jumps {
                    let is_named = args.iter().any(|a| a.name.is_some());
                    if is_named {
                        if let Some(hi_arg) = args
                            .iter()
                            .find(|a| a.name.as_ref().is_some_and(|n| n.value == hi.value))
                        {
                            if let Expr::Path(p) = &ast.expr(hi_arg.value).value
                                && typed.hir.resolve(p.span).and_then(|r| r.definition())
                                    == Some(hi_def)
                            {
                                excluded_hi_spans.insert(p.span);
                            } else {
                                hi_invariant = false;
                                break;
                            }
                        }
                    } else if let Some(slot_arg) = args.get(slot_idx)
                        && let Expr::Range {
                            start: Some(_),
                            end: Some(end_expr),
                            inclusive: jump_inc,
                        } = &ast.expr(slot_arg.value).value
                        && *jump_inc == *inclusive
                        && let Expr::Path(p) = &ast.expr(*end_expr).value
                        && typed.hir.resolve(p.span).and_then(|r| r.definition()) == Some(hi_def)
                    {
                        excluded_hi_spans.insert(p.span);
                    } else {
                        hi_invariant = false;
                        break;
                    }
                }
                if !hi_invariant {
                    continue;
                }

                // Verify `hi` is never referenced anywhere in `yes`, `no`, `spec.invariants`,
                // or `spec.helpers` (other than the unchanged jump endpoints).
                let yes_refs_hi = typed
                    .hir
                    .references_within(ast.expr(*yes).span)
                    .any(|(sp, def)| def == hi_def && !excluded_hi_spans.contains(&sp));
                let no_refs_hi = no.is_some_and(|n| {
                    typed
                        .hir
                        .references_within(ast.expr(n).span)
                        .any(|(sp, def)| def == hi_def && !excluded_hi_spans.contains(&sp))
                });
                let inv_refs_hi = spec.invariants.iter().any(|wp| {
                    typed
                        .hir
                        .references_within(wp.span)
                        .any(|(_, def)| def == hi_def)
                });
                let helper_refs_hi = spec.helpers.iter().any(|&h| {
                    typed
                        .hir
                        .references_within(ast.stmt(h).span)
                        .any(|(_, def)| def == hi_def)
                });
                if yes_refs_hi || no_refs_hi || inv_refs_hi || helper_refs_hi {
                    continue;
                }

                let dots = if *inclusive { "..=" } else { ".." };
                ctx.report(
                    &registry::RECUR_SINGLE_CURSOR,
                    ast.pattern(init.pattern).span,
                    format!(
                        "two-endpoint range `{}{dots}{}` has invariant upper bound `{}` and can use single-cursor `as {}`",
                        lo.value, hi.value, hi.value, lo.value
                    ),
                )
                .with_help(format!(
                    "rewrite to `recur ... as {}` and remove the outer `if {} {expected_op} {}` guard",
                    lo.value, lo.value, hi.value
                ));
                break;
            }
        }
    }

    // 7. `recur_named_partial_update`
    if want_named_partial && inits.len() >= 3 && !jumps.is_empty() {
        enum SlotIdentity {
            Single(DefinitionId),
            Range {
                lo: DefinitionId,
                hi: DefinitionId,
                inclusive: bool,
            },
            Other,
        }
        let slot_ids: Vec<SlotIdentity> = inits
            .iter()
            .map(|init| {
                let pat_id = match &ast.pattern(init.pattern).value {
                    Pattern::Typed { pattern, .. } => *pattern,
                    _ => init.pattern,
                };
                match &ast.pattern(pat_id).value {
                    Pattern::Binding(_, name) => typed
                        .hir
                        .resolve(name.span)
                        .and_then(|r| r.definition())
                        .map_or(SlotIdentity::Other, SlotIdentity::Single),
                    Pattern::RangeBind { lo, hi, inclusive } => {
                        match (
                            typed.hir.resolve(lo.span).and_then(|r| r.definition()),
                            typed.hir.resolve(hi.span).and_then(|r| r.definition()),
                        ) {
                            (Some(lo_def), Some(hi_def)) => SlotIdentity::Range {
                                lo: lo_def,
                                hi: hi_def,
                                inclusive: *inclusive,
                            },
                            _ => SlotIdentity::Other,
                        }
                    }
                    _ => SlotIdentity::Other,
                }
            })
            .collect();

        for &(jump_span, args) in &jumps {
            if args.iter().any(|a| a.name.is_some()) || args.len() != inits.len() {
                continue;
            }
            let mut unchanged = 0usize;
            let mut changed = 0usize;
            for (slot, arg) in slot_ids.iter().zip(args.iter()) {
                let is_same = match slot {
                    SlotIdentity::Single(def) => is_path_to_def(typed, ast, arg.value, *def),
                    SlotIdentity::Range { lo, hi, inclusive } => matches!(
                        &ast.expr(arg.value).value,
                        Expr::Range {
                            start: Some(s),
                            end: Some(e),
                            inclusive: inc,
                        } if inc == inclusive
                            && is_path_to_def(typed, ast, *s, *lo)
                            && is_path_to_def(typed, ast, *e, *hi)
                    ),
                    SlotIdentity::Other => false,
                };
                if is_same {
                    unchanged += 1;
                } else {
                    changed += 1;
                }
            }
            if unchanged >= 2 && changed >= 1 {
                ctx.report(
                    &registry::RECUR_NAMED_PARTIAL_UPDATE,
                    jump_span,
                    format!(
                        "positional `recur(...)` passes {unchanged} of {} slots unchanged; use named updates `recur(slot: expr)`",
                        inits.len()
                    ),
                )
                .with_help("pass only the changed slots by name, e.g. `recur(slot: next_val)`");
            }
        }
    }
}

fn pattern_binds_any_name(ast: &Ast, pat_id: lang_syntax::syntax::PatternId) -> bool {
    match &ast.pattern(pat_id).value {
        Pattern::Binding(..)
        | Pattern::RangeBind { .. }
        | Pattern::Rest(Some(_))
        | Pattern::TypeBinding(_) => true,
        Pattern::Tuple(ps) | Pattern::Or(ps) | Pattern::Wrap(_, ps) => {
            ps.iter().any(|&p| pattern_binds_any_name(ast, p))
        }
        Pattern::Slice { elements, .. } => elements.iter().any(|&p| pattern_binds_any_name(ast, p)),
        Pattern::Constructor(_, Some(ps)) => ps.iter().any(|&p| pattern_binds_any_name(ast, p)),
        Pattern::Record { fields, .. } => fields
            .iter()
            .any(|f| f.pattern.is_none_or(|p| pattern_binds_any_name(ast, p))),
        Pattern::Subset { binding, .. }
        | Pattern::Typed {
            pattern: binding, ..
        } => pattern_binds_any_name(ast, *binding),
        Pattern::Wildcard
        | Pattern::Unit
        | Pattern::Literal(_)
        | Pattern::Range { .. }
        | Pattern::Constructor(_, None)
        | Pattern::Rest(None)
        | Pattern::Type(_) => false,
    }
}

fn may_contain_f64(ty: &Ty) -> bool {
    match ty {
        Ty::F64 | Ty::Param(_) | Ty::Projection(_, _) | Ty::Infer(_) | Ty::Unknown => true,
        Ty::Domain(members) => members.iter().any(may_contain_f64),
        Ty::Tuple(members) => members.iter().any(|m| may_contain_f64(&m.ty)),
        Ty::Record(fields, _) => fields.values().any(|m| may_contain_f64(&m.ty)),
        Ty::Array(member) => may_contain_f64(&member.ty),
        Ty::Map(k, v) => may_contain_f64(k) || may_contain_f64(&v.ty),
        Ty::Adt(adt) => adt
            .arguments
            .iter()
            .any(|arg| matches!(arg, GenericValue::Type(t) if may_contain_f64(t))),
        Ty::Draft(inner) | Ty::Refined(inner, _) => may_contain_f64(inner),
        Ty::Unit
        | Ty::Bool
        | Ty::Int
        | Ty::Str
        | Ty::Bytes
        | Ty::Never
        | Ty::Literal(_)
        | Ty::Callable(_)
        | Ty::TypeFn { .. }
        | Ty::TypeValue(_) => false,
    }
}

fn is_ctor_identity_arm(
    ast: &Ast,
    pat_id: lang_syntax::syntax::PatternId,
    body_id: ExprId,
    ctor_name: &str,
) -> bool {
    let Some(bound) = single_ctor_binding_name(ast, pat_id, ctor_name) else {
        return false;
    };
    let body = unwrap_single_block_expr(ast, body_id);
    if let Expr::Call { callee, args } = &ast.expr(body).value
        && is_ctor_path_name(ast, *callee, ctor_name)
        && args.len() == 1
        && let Some(arg0) = args.first()
        && arg0.name.is_none()
        && arg0.mode == Mode::Plain
        && is_path_name(ast, arg0.value, &bound)
    {
        return true;
    }
    false
}

fn collect_pattern_binding_names(
    ast: &Ast,
    pat_id: lang_syntax::syntax::PatternId,
    out: &mut std::collections::HashSet<String>,
) {
    match &ast.pattern(pat_id).value {
        Pattern::Binding(_, name) | Pattern::Rest(Some(name)) => {
            if name.value != "_" {
                out.insert(name.value.clone());
            }
        }
        Pattern::RangeBind { lo, hi, .. } => {
            out.insert(lo.value.clone());
            out.insert(hi.value.clone());
        }
        Pattern::Tuple(items)
        | Pattern::Or(items)
        | Pattern::Wrap(_, items)
        | Pattern::Slice {
            elements: items, ..
        } => {
            for &it in items {
                collect_pattern_binding_names(ast, it, out);
            }
        }
        Pattern::Constructor(_, Some(items)) => {
            for &it in items {
                collect_pattern_binding_names(ast, it, out);
            }
        }
        Pattern::Record { fields, .. } => {
            for f in fields {
                if let Some(p) = f.pattern {
                    collect_pattern_binding_names(ast, p, out);
                } else {
                    out.insert(f.name.value.clone());
                }
            }
        }
        Pattern::Subset { binding, .. }
        | Pattern::Typed {
            pattern: binding, ..
        } => collect_pattern_binding_names(ast, *binding, out),
        _ => {}
    }
}

fn expr_references_any_name(
    ast: &Ast,
    expr_id: ExprId,
    names: &std::collections::HashSet<String>,
) -> bool {
    match &ast.expr(expr_id).value {
        Expr::Path(p) => p
            .segments
            .first()
            .is_some_and(|s| p.segments.len() == 1 && names.contains(&s.name.value)),
        Expr::Member { base, .. } | Expr::Raw(base) | Expr::Unary { value: base, .. } => {
            expr_references_any_name(ast, *base, names)
        }
        Expr::Index { base, index, .. } => {
            expr_references_any_name(ast, *base, names)
                || expr_references_any_name(ast, *index, names)
        }
        Expr::Binary { left, right, .. } => {
            expr_references_any_name(ast, *left, names)
                || expr_references_any_name(ast, *right, names)
        }
        Expr::Tuple(items) | Expr::Array(items) => items
            .iter()
            .any(|&it| expr_references_any_name(ast, it, names)),
        _ => false,
    }
}

fn format_condition_for_chain(
    ast: &Ast,
    src: &str,
    cond: &lang_syntax::syntax::Condition,
) -> String {
    if let Some(single) = cond.as_single_expr() {
        let s = ast.expr(single).span;
        let raw = src.get(s.start..s.end).unwrap_or("").trim();
        let needs_parens = matches!(
            &ast.expr(single).value,
            Expr::Binary { op, .. } if op.value == "||"
        );
        if needs_parens {
            format!("({raw})")
        } else {
            raw.to_owned()
        }
    } else {
        src.get(cond.span.start..cond.span.end)
            .unwrap_or("")
            .trim()
            .to_owned()
    }
}

fn needs_range_bound_parens(ast: &Ast, expr_id: ExprId) -> bool {
    match &ast.expr(expr_id).value {
        Expr::Binary { op, .. } => matches!(
            op.value.as_str(),
            "&&" | "||" | "??" | "==" | "!=" | "<" | "<=" | ">" | ">="
        ),
        Expr::If { .. } | Expr::Match { .. } | Expr::GuardMatch { .. } | Expr::Closure { .. } => {
            true
        }
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn check_prefer_in_range(
    ctx: &mut LintContext<'_>,
    typed: &TypedProgram,
    file_id: FileId,
    ast: &Ast,
    src: &str,
    span: Span,
    left: ExprId,
    right: ExprId,
    file_path: &str,
) {
    if file_path.ends_with("std/core.ril") {
        return;
    }
    let Expr::Binary {
        op: lop,
        left: l1,
        right: r1,
    } = &ast.expr(left).value
    else {
        return;
    };
    let Expr::Binary {
        op: rop,
        left: l2,
        right: r2,
    } = &ast.expr(right).value
    else {
        return;
    };

    // Classify each comparison as `(var_expr, is_lower_bound, inclusive, bound_expr)`.
    let classify = |op: &str, a: ExprId, b: ExprId| -> Option<(ExprId, bool, bool, ExprId)> {
        match op {
            ">=" => Some((a, true, true, b)),
            "<=" => {
                // `lo <= x` (lower bound on `b`) OR `x <= hi` (upper bound on `a`)
                // Handled by trying both interpretations below.
                None
            }
            "<" => Some((a, false, false, b)),
            ">" => Some((b, false, false, a)),
            _ => None,
        }
    };
    let candidates = |op: &str, a: ExprId, b: ExprId| -> Vec<(ExprId, bool, bool, ExprId)> {
        match op {
            ">=" => vec![(a, true, true, b), (b, false, true, a)],
            "<=" => vec![(b, true, true, a), (a, false, true, b)],
            "<" => vec![(a, false, false, b)],
            ">" => vec![(b, false, false, a)],
            _ => Vec::new(),
        }
    };
    let _ = classify;

    let c1s = candidates(&lop.value, *l1, *r1);
    let c2s = candidates(&rop.value, *l2, *r2);
    for (v1, is_lo1, inc1, b1) in &c1s {
        for (v2, is_lo2, inc2, b2) in &c2s {
            if is_lo1 == is_lo2 {
                continue;
            }
            let (var_expr, lo_expr, hi_expr, hi_inc) = if *is_lo1 {
                if !*inc1 {
                    continue;
                }
                (*v1, *b1, *b2, *inc2)
            } else {
                if !*inc2 {
                    continue;
                }
                (*v2, *b2, *b1, *inc1)
            };
            let v1_span = ast.expr(*v1).span;
            let v2_span = ast.expr(*v2).span;
            let v1_txt = src.get(v1_span.start..v1_span.end).unwrap_or("").trim();
            let v2_txt = src.get(v2_span.start..v2_span.end).unwrap_or("").trim();
            if v1_txt.is_empty() || v1_txt != v2_txt {
                continue;
            }
            if !is_simple_place(ast, var_expr) || !is_pure_syntactic(ast, var_expr) {
                continue;
            }
            let var_ty = typed.types.get(&v1_span).map(unwrap_refined_ty);
            if !matches!(var_ty, Some(Ty::Int | Ty::F64)) {
                continue;
            }
            let lo_span = ast.expr(lo_expr).span;
            let hi_span = ast.expr(hi_expr).span;
            let Some(lo_raw) = src.get(lo_span.start..lo_span.end).map(str::trim) else {
                continue;
            };
            let Some(hi_raw) = src.get(hi_span.start..hi_span.end).map(str::trim) else {
                continue;
            };
            let lo_txt = if needs_range_bound_parens(ast, lo_expr) {
                format!("({lo_raw})")
            } else {
                lo_raw.to_owned()
            };
            let hi_txt = if needs_range_bound_parens(ast, hi_expr) {
                format!("({hi_raw})")
            } else {
                hi_raw.to_owned()
            };
            let dots = if hi_inc { "..=" } else { ".." };
            let repl = format!("in({v1_txt}, {lo_txt}{dots}{hi_txt})");
            ctx.report(
                &registry::PREFER_IN_RANGE,
                span,
                format!("range comparison can be written as `{repl}`"),
            )
            .with_help(format!("use `{repl}`"))
            .with_fix(Fix {
                id: format!("prefer_in_range:{}:{}", file_id.0, span.start),
                title: format!("Replace with `{repl}`"),
                safety: FixSafety::Safe,
                kind: FixKind::Lint,
                is_preferred: true,
                is_organize_imports: false,
                edits: vec![TextEdit::new(span, repl)],
                delta: None,
            });
            return;
        }
    }
}

fn check_recur_string_accum(
    ctx: &mut LintContext<'_>,
    typed: &TypedProgram,
    ast: &Ast,
    src: &str,
    _loop_span: Span,
    inits: &[lang_syntax::syntax::RecurInit],
    body: ExprId,
) {
    if !ctx.may_fire(&registry::STRING_CONCAT_IN_LOOP) {
        return;
    }
    let mut str_slots: Vec<(usize, String)> = Vec::new();
    for (idx, init) in inits.iter().enumerate() {
        let pat_span = ast.pattern(init.pattern).span;
        let val_span = ast.expr(init.value).span;
        let is_str = typed
            .types
            .get(&val_span)
            .or_else(|| typed.types.get(&pat_span))
            .map(unwrap_refined_ty)
            .is_some_and(|t| matches!(t, Ty::Str));
        if let Pattern::Binding(_, name) = &ast.pattern(init.pattern).value
            && is_str
        {
            str_slots.push((idx, name.value.clone()));
        }
    }
    if str_slots.is_empty() {
        return;
    }
    let mut jumps: Vec<ExprId> = Vec::new();
    collect_direct_recur_jumps(ast, body, &mut jumps);
    for jump_id in jumps {
        let Expr::RecurJump { args } = &ast.expr(jump_id).value else {
            continue;
        };
        for (slot_idx, slot_name) in &str_slots {
            let arg_expr = args
                .iter()
                .find(|a| a.name.as_ref().is_some_and(|n| n.value == *slot_name))
                .or_else(|| args.get(*slot_idx).filter(|a| a.name.is_none()))
                .map(|a| a.value);
            let Some(val_id) = arg_expr else {
                continue;
            };
            if let Expr::Interpolated(parts) = &ast.expr(val_id).value {
                let refs_slot = parts.iter().any(|p| {
                    matches!(
                        p,
                        StringPart::Interpolation(e)
                            if src
                                .get(ast.expr(*e).span.start..ast.expr(*e).span.end)
                                .map(str::trim)
                                == Some(slot_name.as_str())
                    )
                });
                if refs_slot {
                    ctx.report(
                        &registry::STRING_CONCAT_IN_LOOP,
                        ast.expr(val_id).span,
                        format!(
                            "repeated string interpolation on `recur` accumulator `{slot_name}` is O(n²)"
                        ),
                    )
                    .with_help(
                        "use `let mut b = String::builder()`, `String::push(mut b, ...)`, and `String::finish(ref b)`",
                    );
                    return;
                }
            }
        }
    }
}

fn collect_direct_recur_jumps(ast: &Ast, expr_id: ExprId, out: &mut Vec<ExprId>) {
    match &ast.expr(expr_id).value {
        Expr::RecurJump { .. } => out.push(expr_id),
        Expr::RecurLoop { .. } | Expr::Closure { .. } => {}
        Expr::Block { statements, .. } | Expr::With { statements, .. } => {
            for &s in statements {
                match &ast.stmt(s).value.kind {
                    StmtKind::Expr(e) | StmtKind::Defer(e) => {
                        collect_direct_recur_jumps(ast, *e, out);
                    }
                    StmtKind::Binding(binding) => {
                        if let Some(v) = binding.value {
                            collect_direct_recur_jumps(ast, v, out);
                        }
                        if let Some(f) = binding.fallback {
                            collect_direct_recur_jumps(ast, f, out);
                        }
                    }
                    _ => {}
                }
            }
        }
        Expr::If { yes, no, .. } => {
            collect_direct_recur_jumps(ast, *yes, out);
            if let Some(n) = no {
                collect_direct_recur_jumps(ast, *n, out);
            }
        }
        Expr::Match { arms, .. } => {
            for a in arms {
                collect_direct_recur_jumps(ast, a.body, out);
            }
        }
        Expr::GuardMatch { arms, .. } => {
            for a in arms {
                let b = match a {
                    lang_syntax::syntax::GuardArm::Wildcard(b)
                    | lang_syntax::syntax::GuardArm::Cond { body: b, .. } => *b,
                };
                collect_direct_recur_jumps(ast, b, out);
            }
        }
        _ => {}
    }
}

fn expr_ends_with_recur(ast: &Ast, expr_id: ExprId) -> bool {
    match &ast.expr(expr_id).value {
        Expr::RecurJump { .. } => true,
        Expr::Block { statements, .. } => statements.last().is_some_and(|&s| {
            matches!(ast.stmt(s).value.kind, StmtKind::Expr(e) if expr_ends_with_recur(ast, e))
        }),
        _ => false,
    }
}

fn contains_nested_control_flow(ast: &Ast, expr_id: ExprId) -> bool {
    match &ast.expr(expr_id).value {
        Expr::If { .. } | Expr::Match { .. } | Expr::GuardMatch { .. } | Expr::RecurLoop { .. } => {
            true
        }
        Expr::Block { statements, .. } | Expr::With { statements, .. } => {
            statements.iter().any(|&s| match &ast.stmt(s).value.kind {
                StmtKind::Expr(e) | StmtKind::Defer(e) => contains_nested_control_flow(ast, *e),
                StmtKind::Binding(binding) => {
                    binding
                        .value
                        .is_some_and(|v| contains_nested_control_flow(ast, v))
                        || binding
                            .fallback
                            .is_some_and(|f| contains_nested_control_flow(ast, f))
                }
                _ => false,
            })
        }
        _ => false,
    }
}

fn collect_stmts_binding_names(
    ast: &Ast,
    stmts: &[StmtId],
    out: &mut std::collections::HashSet<String>,
) {
    for &s in stmts {
        if let StmtKind::Binding(binding) = &ast.stmt(s).value.kind {
            collect_pattern_binding_names(ast, binding.pattern, out);
        }
    }
}

fn block_has_scoped_effects_or_mut(ast: &Ast, stmts: &[StmtId]) -> bool {
    stmts.iter().any(|&s| match &ast.stmt(s).value.kind {
        StmtKind::Defer(_) | StmtKind::With(_) | StmtKind::WithExpr { .. } => true,
        StmtKind::Binding(binding) => binding.storage.mode != Mode::Plain,
        _ => false,
    })
}

fn extract_block_inner_text(ast: &Ast, src: &str, block_id: ExprId) -> Option<(String, bool)> {
    let Expr::Block {
        statements,
        helpers,
    } = &ast.expr(block_id).value
    else {
        return None;
    };
    if statements.is_empty() || !helpers.is_empty() {
        return None;
    }
    let block_span = ast.expr(block_id).span;
    let first_start = ast.stmt(*statements.first()?).span.start;
    let last_end = ast.stmt(*statements.last()?).span.end;
    let head_comment = src
        .get(block_span.start..first_start)
        .is_some_and(|s| s.contains("--"));
    let tail_comment = src
        .get(last_end..block_span.end)
        .is_some_and(|s| s.contains("--"));
    let inner = src.get(first_start..last_end)?;
    Some((inner.to_owned(), head_comment || tail_comment))
}

fn line_indent_at(src: &str, byte_pos: usize) -> &str {
    let prefix = src.get(..byte_pos).unwrap_or("");
    let line_start = prefix.rfind('\n').map_or(0, |i| i + 1);
    let line_prefix = prefix.get(line_start..).unwrap_or("");
    let ws_len = line_prefix
        .bytes()
        .take_while(|&b| b == b' ' || b == b'\t')
        .count();
    line_prefix.get(..ws_len).unwrap_or("")
}

fn dedent_block_body(inner: &str, target_indent: &str) -> String {
    let lines: Vec<&str> = inner.lines().collect();
    if lines.len() <= 1 {
        return format!("{target_indent}{}", inner.trim());
    }
    let mut out = String::new();
    for (idx, line) in lines.iter().enumerate() {
        if idx > 0 {
            out.push('\n');
        }
        if line.trim().is_empty() {
            continue;
        }
        if idx == 0 {
            out.push_str(target_indent);
            out.push_str(line.trim_start());
        } else if let Some(stripped) = line.strip_prefix("    ") {
            out.push_str(stripped);
        } else {
            out.push_str(target_indent);
            out.push_str(line.trim_start());
        }
    }
    out
}

fn try_simple_negate_cond(
    typed: &TypedProgram,
    ast: &Ast,
    src: &str,
    cond: &lang_syntax::syntax::Condition,
) -> Option<String> {
    let single = cond.as_single_expr()?;
    match &ast.expr(single).value {
        Expr::Unary { op, value } if op.value == "!" => {
            let vspan = ast.expr(*value).span;
            let raw = src.get(vspan.start..vspan.end)?.trim();
            if ast.is_grouped(*value)
                && let Some(inner) = raw.strip_prefix('(').and_then(|s| s.strip_suffix(')'))
            {
                Some(inner.trim().to_owned())
            } else {
                Some(raw.to_owned())
            }
        }
        Expr::Binary { op, left, right } => {
            let lspan = ast.expr(*left).span;
            let rspan = ast.expr(*right).span;
            let is_float = typed.types.get(&lspan).is_some_and(may_contain_f64)
                || typed.types.get(&rspan).is_some_and(may_contain_f64);
            let flipped = match op.value.as_str() {
                "==" if !is_float => "!=",
                "!=" if !is_float => "==",
                "<" if !is_float => ">=",
                "<=" if !is_float => ">",
                ">" if !is_float => "<=",
                ">=" if !is_float => "<",
                _ => return None,
            };
            let ltxt = src.get(lspan.start..lspan.end)?.trim();
            let rtxt = src.get(rspan.start..rspan.end)?.trim();
            Some(format!("{ltxt} {flipped} {rtxt}"))
        }
        Expr::Path(_) | Expr::Call { .. } | Expr::In { .. } => {
            let s = ast.expr(single).span;
            let raw = src.get(s.start..s.end)?.trim();
            Some(format!("!{raw}"))
        }
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn check_block_if_stmt(
    ctx: &mut LintContext<'_>,
    typed: &TypedProgram,
    file_id: FileId,
    ast: &Ast,
    src: &str,
    statements: &[StmtId],
    idx: usize,
    e_id: ExprId,
    flags: WalkFlags<'_>,
    has_with_ctl: bool,
) {
    let Expr::If {
        is_meta: false,
        condition,
        yes,
        no: Some(no_id),
    } = &ast.expr(e_id).value
    else {
        return;
    };
    if matches!(ast.expr(*no_id).value, Expr::If { .. }) {
        return;
    }

    let stmt_span = ast.expr(e_id).span;
    let yes_span = ast.expr(*yes).span;
    let no_span = ast.expr(*no_id).span;
    let yes_diverges = typed.types.get(&yes_span) == Some(&Ty::Never);
    let no_diverges = typed.types.get(&no_span) == Some(&Ty::Never);
    let last_idx = statements.len().saturating_sub(1);
    let is_tail = idx == last_idx;
    let indent = line_indent_at(src, stmt_span.start);

    let mut sibling_names = std::collections::HashSet::new();
    for (i, &s) in statements.iter().enumerate() {
        if i != idx {
            collect_stmts_binding_names(ast, &[s], &mut sibling_names);
        }
    }

    // 1. `prefer_let_else`: statement `if let Pat = expr { ... } else { <never> }`
    // Fixed bug: allow `yes_diverges` when `yes` has >= 2 statements (e.g. ends in `recur(...)`)!
    if let [
        lang_syntax::syntax::ConditionItem::Let {
            mode,
            pattern,
            value,
            ..
        },
    ] = condition.items.as_slice()
        && no_diverges
    {
        let yes_stmts_len = match &ast.expr(*yes).value {
            Expr::Block { statements, .. } => statements.len(),
            _ => 1,
        };
        if (!yes_diverges || yes_stmts_len >= 2) && ctx.may_fire(&registry::PREFER_LET_ELSE) {
            let mut flattened_names = std::collections::HashSet::new();
            collect_pattern_binding_names(ast, *pattern, &mut flattened_names);
            let mut safe_fix = None;
            if is_tail
                && !has_with_ctl
                && let Expr::Block {
                    statements: yes_stmts,
                    helpers: yes_helpers,
                } = &ast.expr(*yes).value
                && yes_helpers.is_empty()
                && !yes_stmts.is_empty()
            {
                collect_stmts_binding_names(ast, yes_stmts, &mut flattened_names);
                let has_collision = flattened_names.iter().any(|n| sibling_names.contains(n));
                let no_header_comment = src
                    .get(yes_span.end..no_span.start)
                    .is_some_and(|g| g.contains("--"));
                if !has_collision
                    && !no_header_comment
                    && let Some((inner_yes, inner_comment)) =
                        extract_block_inner_text(ast, src, *yes)
                    && !inner_comment
                    && let (Some(pat_txt), Some(val_txt), Some(no_txt)) = (
                        src.get(ast.pattern(*pattern).span.start..ast.pattern(*pattern).span.end)
                            .map(str::trim),
                        src.get(ast.expr(*value).span.start..ast.expr(*value).span.end)
                            .map(str::trim),
                        src.get(no_span.start..no_span.end).map(str::trim),
                    )
                {
                    let mode_prefix = mode.as_str().map_or(String::new(), |m| format!("{m} "));
                    let dedented = dedent_block_body(&inner_yes, indent);
                    let repl =
                        format!("let {mode_prefix}{pat_txt} = {val_txt} else {no_txt}\n{dedented}");
                    safe_fix = Some(Fix {
                        id: format!("prefer_let_else:{}:{}", file_id.0, stmt_span.start),
                        title: "Convert `if let ... else` to `let ... else`".to_owned(),
                        safety: FixSafety::Safe,
                        kind: FixKind::Lint,
                        is_preferred: true,
                        is_organize_imports: false,
                        edits: vec![TextEdit::new(stmt_span, repl)],
                        delta: None,
                    });
                }
            }
            let builder = ctx
                .report(
                    &registry::PREFER_LET_ELSE,
                    stmt_span,
                    "`if let ... else` with a diverging `else` branch can use `let ... else`",
                )
                .with_help("rewrite as `let Pat = expr else { diverge }; ...` to reduce nesting");
            if let Some(fix) = safe_fix {
                let _ = builder.with_fix(fix);
            }
        }
        return;
    }

    // 2. `redundant_else_after_diverge`: `if c { return/panic/recur } else { ... }`
    if yes_diverges && ctx.may_fire(&registry::REDUNDANT_ELSE_AFTER_DIVERGE) {
        let no_stmts_len = match &ast.expr(*no_id).value {
            Expr::Block { statements, .. } => statements.len(),
            _ => 1,
        };
        let is_idiomatic_recur_tail = flags.in_recur_body_direct
            && statements.len() == 1
            && expr_ends_with_recur(ast, *yes)
            && no_stmts_len <= 1
            && !no_diverges;
        if !is_idiomatic_recur_tail {
            let mut safe_fix = None;
            if !has_with_ctl
                && let Expr::Block {
                    statements: no_stmts,
                    helpers: no_helpers,
                } = &ast.expr(*no_id).value
                && no_helpers.is_empty()
                && !no_stmts.is_empty()
            {
                let mut no_names = std::collections::HashSet::new();
                collect_stmts_binding_names(ast, no_stmts, &mut no_names);
                let has_collision = no_names.iter().any(|n| sibling_names.contains(n));
                let scope_risk = !is_tail && block_has_scoped_effects_or_mut(ast, no_stmts);
                let gap_comment = src
                    .get(yes_span.end..no_span.start)
                    .is_some_and(|g| g.contains("--"));
                if !has_collision
                    && !scope_risk
                    && !gap_comment
                    && let Some((inner_no, inner_comment)) =
                        extract_block_inner_text(ast, src, *no_id)
                    && !inner_comment
                    && let Some(if_head) = src.get(stmt_span.start..yes_span.end)
                {
                    let dedented = dedent_block_body(&inner_no, indent);
                    let repl = format!("{if_head}\n{dedented}");
                    safe_fix = Some(Fix {
                        id: format!(
                            "redundant_else_after_diverge:{}:{}",
                            file_id.0, no_span.start
                        ),
                        title: "Remove redundant `else` and unindent body".to_owned(),
                        safety: FixSafety::Safe,
                        kind: FixKind::Lint,
                        is_preferred: true,
                        is_organize_imports: false,
                        edits: vec![TextEdit::new(stmt_span, repl)],
                        delta: None,
                    });
                }
            }
            let builder = ctx
                .report(
                    &registry::REDUNDANT_ELSE_AFTER_DIVERGE,
                    no_span,
                    "redundant `else` block after diverging `if` branch",
                )
                .with_help(
                    "remove `else { ... }` and place its statements directly after the `if` block",
                );
            if let Some(fix) = safe_fix {
                let _ = builder.with_fix(fix);
            }
            return;
        }
    }

    // 3. `invert_if_to_early_exit`: long `if c { ... } else { short_diverge }`
    if !condition.has_let()
        && no_diverges
        && !yes_diverges
        && ctx.may_fire(&registry::INVERT_IF_TO_EARLY_EXIT)
    {
        let yes_lines = src
            .get(yes_span.start..yes_span.end)
            .map_or(0, |s| s.lines().count());
        let no_lines = src
            .get(no_span.start..no_span.end)
            .map_or(0, |s| s.lines().count());
        let no_stmts_len = match &ast.expr(*no_id).value {
            Expr::Block { statements, .. } => statements.len(),
            _ => 1,
        };
        let yes_complex = yes_lines >= 6 || contains_nested_control_flow(ast, *yes);
        let no_short =
            no_stmts_len <= 1 && no_lines <= 3 && !contains_nested_control_flow(ast, *no_id);
        let is_recur_guard = flags.in_recur_body_direct
            && statements.len() == 1
            && expr_ends_with_recur(ast, *no_id)
            && yes_lines < 6;
        if yes_complex && no_short && !is_recur_guard {
            let simple_neg = try_simple_negate_cond(typed, ast, src, condition);
            let mut fix_opt = None;
            if !has_with_ctl
                && let Expr::Block {
                    statements: yes_stmts,
                    helpers: yes_helpers,
                } = &ast.expr(*yes).value
                && yes_helpers.is_empty()
                && !yes_stmts.is_empty()
            {
                let mut yes_names = std::collections::HashSet::new();
                collect_stmts_binding_names(ast, yes_stmts, &mut yes_names);
                let has_collision = yes_names.iter().any(|n| sibling_names.contains(n));
                let scope_risk = !is_tail && block_has_scoped_effects_or_mut(ast, yes_stmts);
                let gap_comment = src
                    .get(yes_span.end..no_span.start)
                    .is_some_and(|g| g.contains("--"));
                if !has_collision
                    && !scope_risk
                    && !gap_comment
                    && let Some((inner_yes, inner_comment)) =
                        extract_block_inner_text(ast, src, *yes)
                    && !inner_comment
                    && let Some(no_txt) = src.get(no_span.start..no_span.end).map(str::trim)
                {
                    let (neg_cond, safety) = if let Some(clean_neg) = simple_neg {
                        (clean_neg, FixSafety::Safe)
                    } else {
                        let raw_c = src
                            .get(condition.span.start..condition.span.end)
                            .unwrap_or("")
                            .trim();
                        (format!("!({raw_c})"), FixSafety::Assist)
                    };
                    let dedented = dedent_block_body(&inner_yes, indent);
                    let repl = format!("if {neg_cond} {no_txt}\n{dedented}");
                    fix_opt = Some(Fix {
                        id: format!("invert_if_to_early_exit:{}:{}", file_id.0, stmt_span.start),
                        title: "Invert `if` into early exit and unindent body".to_owned(),
                        safety,
                        kind: FixKind::Lint,
                        is_preferred: safety == FixSafety::Safe,
                        is_organize_imports: false,
                        edits: vec![TextEdit::new(stmt_span, repl)],
                        delta: None,
                    });
                }
            }
            let builder = ctx
                .report(
                    &registry::INVERT_IF_TO_EARLY_EXIT,
                    stmt_span,
                    "long `if` body with short diverging `else` can be inverted into an early exit",
                )
                .with_help(
                    "invert condition to exit early: `if !cond { return/recur ... }; <body...>`",
                );
            if let Some(fix) = fix_opt {
                let _ = builder.with_fix(fix);
            }
        }
    }
}
