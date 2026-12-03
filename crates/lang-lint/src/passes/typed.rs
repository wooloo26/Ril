//! TypedProgram lint pass: type-aware correctness, idiom, and performance rules.

use lang_hir::{DefinitionId, DefinitionKind, Intrinsic};
use lang_sema::ty::{Callable, GenericValue, Ty, TypedProgram};
use lang_source::{
    fix::{Fix, FixKind, FixSafety, TextEdit},
    span::{FileId, Span},
};
use lang_syntax::syntax::{
    Ast, Condition, Expr, ExprId, Function, LiteralKind, Mode, Pattern, StmtId, StmtKind,
    StringPart, Transfer, Type, TypeDefinition,
};

use crate::{LintContext, ProofPlacement, registry};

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
        let src = ctx.source_text(file_id).to_owned();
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
        for &stmt_id in &ast.items {
            walk_stmt(ctx, typed, file_id, &ast, &src, stmt_id, false, false);
        }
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
    in_loop: bool,
    in_fallible_fn: bool,
) {
    let spanned = ast.stmt(stmt_id);
    if ctx.is_in_pruned_meta_branch(spanned.span) {
        return;
    }
    match &spanned.value.kind {
        StmtKind::Function(fun) => {
            let fn_def = typed
                .hir
                .definitions()
                .find(|(_, d)| d.name.span == fun.name.span)
                .map(|(id, _)| id);
            let fn_callable = fn_def.and_then(|id| typed.callables.get(&id));
            let fn_fallible = fn_callable.is_some_and(|c| c.result.is_result(&typed.hir));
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
            for &h in &fun.helpers {
                walk_stmt(ctx, typed, file_id, ast, src, h, false, false);
            }
            if let Some(body) = fun.body {
                check_needless_return(ctx, file_id, ast, src, body);
                walk_expr(ctx, typed, file_id, ast, src, body, false, fn_fallible);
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
            for &op in operations {
                walk_stmt(ctx, typed, file_id, ast, src, op, false, false);
            }
        }
        StmtKind::Sub { items, .. } => {
            for &item in items {
                walk_stmt(ctx, typed, file_id, ast, src, item, false, false);
            }
        }
        StmtKind::Binding {
            pattern,
            ty,
            guards,
            value: Some(val_id),
            fallback,
            ..
        } => {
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
            // `prefer_let_else`: `let x = match e { Pat(v) -> v; _ -> return ... }`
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
                && matches!(ast.pattern(a1.pattern).value, Pattern::Wildcard)
                && typed.types.get(&ast.expr(a1.body).span) == Some(&Ty::Never)
                && let Expr::Path(p) = &ast.expr(a0.body).value
                && p.segments.len() == 1
            {
                let _ = (bind_name, scrutinee);
                ctx.report(
                    &registry::PREFER_LET_ELSE,
                    spanned.span,
                    "`let x = match ...` with a diverging wildcard arm can use `let ... else`",
                );
            }
            walk_expr(
                ctx,
                typed,
                file_id,
                ast,
                src,
                *val_id,
                in_loop,
                in_fallible_fn,
            );
            if let Some(fb) = fallback {
                walk_expr(ctx, typed, file_id, ast, src, *fb, in_loop, in_fallible_fn);
            }
        }
        StmtKind::Defer(e) => {
            walk_expr(ctx, typed, file_id, ast, src, *e, in_loop, in_fallible_fn);
        }
        StmtKind::With(h) => {
            walk_expr(
                ctx,
                typed,
                file_id,
                ast,
                src,
                h.value,
                in_loop,
                in_fallible_fn,
            );
        }
        StmtKind::Expr(e) => {
            walk_expr(ctx, typed, file_id, ast, src, *e, in_loop, in_fallible_fn);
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
    in_loop: bool,
    in_fallible_fn: bool,
) {
    let spanned = ast.expr(expr_id);
    let span = spanned.span;
    if ctx.is_in_pruned_meta_branch(span) {
        return;
    }

    match &spanned.value {
        Expr::Block {
            statements,
            helpers,
        } => {
            check_block_statements(
                ctx,
                typed,
                file_id,
                ast,
                src,
                statements,
                in_loop,
                in_fallible_fn,
            );
            for &h in helpers {
                walk_stmt(ctx, typed, file_id, ast, src, h, false, false);
            }
        }
        Expr::With {
            handlers,
            statements,
            helpers,
        } => {
            for h in handlers {
                walk_expr(
                    ctx,
                    typed,
                    file_id,
                    ast,
                    src,
                    h.value,
                    in_loop,
                    in_fallible_fn,
                );
            }
            check_block_statements(
                ctx,
                typed,
                file_id,
                ast,
                src,
                statements,
                in_loop,
                in_fallible_fn,
            );
            for &h in helpers {
                walk_stmt(ctx, typed, file_id, ast, src, h, false, false);
            }
        }
        Expr::Binary { op, left, right } => {
            let l_span = ast.expr(*left).span;
            let r_span = ast.expr(*right).span;
            let l_txt = src.get(l_span.start..l_span.end).unwrap_or("").trim();
            let r_txt = src.get(r_span.start..r_span.end).unwrap_or("").trim();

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
            if in_loop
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
                        "collect parts into `let mut parts: []str = []` and join with `String::join`",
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

            walk_expr(
                ctx,
                typed,
                file_id,
                ast,
                src,
                *left,
                in_loop,
                in_fallible_fn,
            );
            walk_expr(
                ctx,
                typed,
                file_id,
                ast,
                src,
                *right,
                in_loop,
                in_fallible_fn,
            );
        }
        Expr::If {
            is_meta,
            condition,
            yes,
            no,
        } => {
            if !*is_meta {
                // `unreachable_code` on literal `if false`.
                if let Condition::Expr(c) = condition
                    && is_bool_lit(ast, *c, false)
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
                    if let (Condition::Expr(c), Some(yi), Some(ni)) =
                        (condition, yes_inner, no_inner)
                    {
                        if is_bool_lit(ast, yi, true)
                            && is_bool_lit(ast, ni, false)
                            && ctx.may_fire(&registry::REDUNDANT_BOOL_BRANCH)
                        {
                            let c_txt = src
                                .get(ast.expr(*c).span.start..ast.expr(*c).span.end)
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
                                .get(ast.expr(*c).span.start..ast.expr(*c).span.end)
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
                } else if let Condition::Expr(c1) = condition
                    && let Some(inner_if) = single_block_expr(ast, *yes)
                    && let Expr::If {
                        is_meta: false,
                        condition: Condition::Expr(c2),
                        no: None,
                        ..
                    } = ast.expr(inner_if).value
                    && ctx.may_fire(&registry::COLLAPSIBLE_IF)
                {
                    let _ = (c1, c2);
                    ctx.report(
                        &registry::COLLAPSIBLE_IF,
                        span,
                        "nested `if` statements can be collapsed with `&&`",
                    );
                }
            }
            match condition {
                Condition::Expr(c) => {
                    walk_expr(ctx, typed, file_id, ast, src, *c, in_loop, in_fallible_fn);
                }
                Condition::Binding { value, .. } => {
                    walk_expr(
                        ctx,
                        typed,
                        file_id,
                        ast,
                        src,
                        *value,
                        in_loop,
                        in_fallible_fn,
                    );
                }
            }
            walk_expr(ctx, typed, file_id, ast, src, *yes, in_loop, in_fallible_fn);
            if let Some(n) = no {
                walk_expr(ctx, typed, file_id, ast, src, *n, in_loop, in_fallible_fn);
            }
        }
        Expr::RecurLoop {
            inits,
            spec,
            body,
            exit,
        } => {
            check_recur_lints(ctx, typed, ast, span, inits, *body, *exit);
            for init in inits {
                walk_expr(
                    ctx,
                    typed,
                    file_id,
                    ast,
                    src,
                    init.value,
                    in_loop,
                    in_fallible_fn,
                );
            }
            for &h in &spec.helpers {
                walk_stmt(ctx, typed, file_id, ast, src, h, true, in_fallible_fn);
            }
            walk_expr(ctx, typed, file_id, ast, src, *body, true, in_fallible_fn);
            if let Some(exit) = exit {
                walk_expr(
                    ctx,
                    typed,
                    file_id,
                    ast,
                    src,
                    *exit,
                    in_loop,
                    in_fallible_fn,
                );
            }
        }
        Expr::RecurJump { args } => {
            for arg in args {
                walk_expr(
                    ctx,
                    typed,
                    file_id,
                    ast,
                    src,
                    arg.value,
                    in_loop,
                    in_fallible_fn,
                );
            }
        }
        Expr::Match {
            is_meta,
            value,
            arms,
            ..
        } => {
            if !*is_meta {
                check_match_idioms(ctx, typed, file_id, ast, src, span, *value, arms);
            }
            walk_expr(
                ctx,
                typed,
                file_id,
                ast,
                src,
                *value,
                in_loop,
                in_fallible_fn,
            );
            for arm in arms {
                if let Some(g) = arm.guard {
                    walk_expr(ctx, typed, file_id, ast, src, g, in_loop, in_fallible_fn);
                }
                walk_expr(
                    ctx,
                    typed,
                    file_id,
                    ast,
                    src,
                    arm.body,
                    in_loop,
                    in_fallible_fn,
                );
            }
        }
        Expr::GuardMatch { arms, helpers, .. } => {
            for &h in helpers {
                walk_stmt(ctx, typed, file_id, ast, src, h, in_loop, in_fallible_fn);
            }
            for arm in arms {
                match arm {
                    lang_syntax::syntax::GuardArm::Cond { condition, body } => {
                        walk_expr(
                            ctx,
                            typed,
                            file_id,
                            ast,
                            src,
                            *condition,
                            in_loop,
                            in_fallible_fn,
                        );
                        walk_expr(
                            ctx,
                            typed,
                            file_id,
                            ast,
                            src,
                            *body,
                            in_loop,
                            in_fallible_fn,
                        );
                    }
                    lang_syntax::syntax::GuardArm::Let { value, body, .. } => {
                        walk_expr(
                            ctx,
                            typed,
                            file_id,
                            ast,
                            src,
                            *value,
                            in_loop,
                            in_fallible_fn,
                        );
                        walk_expr(
                            ctx,
                            typed,
                            file_id,
                            ast,
                            src,
                            *body,
                            in_loop,
                            in_fallible_fn,
                        );
                    }
                    lang_syntax::syntax::GuardArm::Else(body) => {
                        walk_expr(
                            ctx,
                            typed,
                            file_id,
                            ast,
                            src,
                            *body,
                            in_loop,
                            in_fallible_fn,
                        );
                    }
                }
            }
        }
        Expr::Closure {
            params,
            obligations,
            body,
        } => {
            // `prefer_accessor_shorthand`: `\x -> x.a.b` → `\.a.b`
            if params.len() == 1
                && obligations.effects.is_empty()
                && obligations.state.is_empty()
                && !obligations.open_effects
                && !obligations.open_state
                && let Some(p) = params.first()
                && p.mode == Mode::Plain
                && p.ty.is_none()
                && p.default.is_none()
                && !p.is_meta
                && let Some(p_name) = &p.name
            {
                if ctx.may_fire(&registry::PREFER_ACCESSOR_SHORTHAND)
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

                // `redundant_closure`: `\x -> f(x)` → `f`
                if ctx.may_fire(&registry::REDUNDANT_CLOSURE)
                    && let Expr::Call { callee, args } = &ast.expr(*body).value
                    && args.len() == 1
                    && let Some(arg0) = args.first()
                    && arg0.name.is_none()
                    && arg0.mode == Mode::Plain
                    && let Expr::Path(arg_p) = &ast.expr(arg0.value).value
                    && arg_p.segments.len() == 1
                    && arg_p
                        .segments
                        .first()
                        .is_some_and(|s| s.name.value == p_name.value)
                    && let Expr::Path(callee_p) = &ast.expr(*callee).value
                    && let Some(def_id) = typed
                        .hir
                        .resolve(callee_p.span)
                        .and_then(|r| r.definition())
                    && let def = typed.hir.definition(def_id)
                    && def.kind == DefinitionKind::Function
                    && let Some(sig) = typed.callables.get(&def_id)
                    && sig.parameters.len() == 1
                    && sig
                        .parameters
                        .first()
                        .is_some_and(|sp| sp.mode == Mode::Plain && !sp.is_meta)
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
            }
            walk_expr(
                ctx,
                typed,
                file_id,
                ast,
                src,
                *body,
                in_loop,
                in_fallible_fn,
            );
        }
        Expr::Call { callee, args } => {
            // `panic_in_fallible_fn`
            if in_fallible_fn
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
            walk_expr(
                ctx,
                typed,
                file_id,
                ast,
                src,
                *callee,
                in_loop,
                in_fallible_fn,
            );
            for a in args {
                walk_expr(
                    ctx,
                    typed,
                    file_id,
                    ast,
                    src,
                    a.value,
                    in_loop,
                    in_fallible_fn,
                );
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
            walk_expr(
                ctx,
                typed,
                file_id,
                ast,
                src,
                *base,
                in_loop,
                in_fallible_fn,
            );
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
                walk_expr(
                    ctx,
                    typed,
                    file_id,
                    ast,
                    src,
                    a.value,
                    in_loop,
                    in_fallible_fn,
                );
            }
        }
        Expr::Index { base, index, safe } => {
            // `redundant_checked_access`: driven STRICTLY by DBM `proved_ops` (never heuristic!).
            if *safe
                && typed.proved_ops.contains(&span)
                && ctx.may_fire(&registry::REDUNDANT_CHECKED_ACCESS)
            {
                ctx.report(
                    &registry::REDUNDANT_CHECKED_ACCESS,
                    span,
                    "checked `?[...]` access is already statically proved in bounds by Ril's DBM prover",
                )
                .with_help("direct `[...]` indexing is statically safe here");
            }
            walk_expr(
                ctx,
                typed,
                file_id,
                ast,
                src,
                *base,
                in_loop,
                in_fallible_fn,
            );
            walk_expr(
                ctx,
                typed,
                file_id,
                ast,
                src,
                *index,
                in_loop,
                in_fallible_fn,
            );
        }
        Expr::Unary { value, .. }
        | Expr::Meta(value)
        | Expr::Cast { value, .. }
        | Expr::Member { base: value, .. }
        | Expr::Transfer {
            value: Some(value), ..
        } => {
            walk_expr(
                ctx,
                typed,
                file_id,
                ast,
                src,
                *value,
                in_loop,
                in_fallible_fn,
            );
        }
        Expr::Pipeline { value, target, .. } => {
            walk_expr(
                ctx,
                typed,
                file_id,
                ast,
                src,
                *value,
                in_loop,
                in_fallible_fn,
            );
            walk_expr(
                ctx,
                typed,
                file_id,
                ast,
                src,
                *target,
                in_loop,
                in_fallible_fn,
            );
        }
        Expr::Array(items) | Expr::Tuple(items) => {
            for &e in items {
                walk_expr(ctx, typed, file_id, ast, src, e, in_loop, in_fallible_fn);
            }
        }
        Expr::Map(entries) => {
            for &(k, v) in entries {
                walk_expr(ctx, typed, file_id, ast, src, k, in_loop, in_fallible_fn);
                walk_expr(ctx, typed, file_id, ast, src, v, in_loop, in_fallible_fn);
            }
        }
        Expr::Record { fields, .. } => {
            for f in fields {
                if let Some(v) = f.value {
                    walk_expr(ctx, typed, file_id, ast, src, v, in_loop, in_fallible_fn);
                }
            }
        }
        Expr::Interpolated(parts) => {
            for p in parts {
                if let StringPart::Interpolation(e) = p {
                    walk_expr(ctx, typed, file_id, ast, src, *e, in_loop, in_fallible_fn);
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
    in_loop: bool,
    in_fallible_fn: bool,
) {
    let mut diverged_at: Option<Span> = None;
    let last_idx = statements.len().saturating_sub(1);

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

        walk_stmt(
            ctx,
            typed,
            file_id,
            ast,
            src,
            stmt_id,
            in_loop,
            in_fallible_fn,
        );

        if let StmtKind::Expr(e_id) = ast.stmt(stmt_id).value.kind
            && typed.types.get(&ast.expr(e_id).span) == Some(&Ty::Never)
        {
            diverged_at = Some(s_span);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn check_match_idioms(
    ctx: &mut LintContext<'_>,
    typed: &TypedProgram,
    file_id: FileId,
    ast: &Ast,
    src: &str,
    match_span: Span,
    scrutinee: ExprId,
    arms: &[lang_syntax::syntax::MatchArm],
) {
    let scr_span = ast.expr(scrutinee).span;
    let scr_ty = typed.types.get(&scr_span);
    let scr_txt = src.get(scr_span.start..scr_span.end).unwrap_or("");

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

    // `single_arm_match` on `?T` (exempt `!<T, E>` and linear types!).
    if arms.len() == 2
        && arms.iter().all(|a| a.guard.is_none())
        && scr_ty.is_some_and(|t| t.is_option(&typed.hir) && !typed.is_must_consume(t))
        && let (Some(a0), Some(a1)) = (arms.first(), arms.get(1))
    {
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

        // `manual_fallback`: `match opt { Some(v) -> v; None -> fb }` → `opt ?? fb`
        if is_ctor_name_with_single_binding(ast, a0.pattern, "Some", a0.body)
            && is_ctor_name(ast, a1.pattern, "None")
            && !contains_control_transfer(ast, a1.body)
            && ctx.may_fire(&registry::MANUAL_FALLBACK)
        {
            let fb_span = ast.expr(a1.body).span;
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
    }

    // `manual_question_mark`: `match e { Ok(v) -> v; Err(err) -> return Err(err) }`
    if arms.len() == 2
        && arms.iter().all(|a| a.guard.is_none())
        && scr_ty.is_some_and(|t| t.is_result(&typed.hir))
        && let (Some(a0), Some(a1)) = (arms.first(), arms.get(1))
        && is_ctor_name_with_single_binding(ast, a0.pattern, "Ok", a0.body)
        && let Some(err_name) = single_ctor_binding_name(ast, a1.pattern, "Err")
        && let Expr::Transfer {
            kind: Transfer::Return,
            value: Some(ret_val),
        } = ast.expr(a1.body).value
        && let Expr::Call { callee, args } = &ast.expr(ret_val).value
        && is_path_name(ast, *callee, "Err")
        && args.len() == 1
        && args
            .first()
            .is_some_and(|a| is_path_name(ast, a.value, &err_name))
        && ctx.may_fire(&registry::MANUAL_QUESTION_MARK)
    {
        ctx.report(
            &registry::MANUAL_QUESTION_MARK,
            match_span,
            "trivial `Result` propagation `match` can use `?`",
        )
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
        Expr::Block { statements, .. } => {
            statements.iter().any(|&s| match ast.stmt(s).value.kind {
                StmtKind::Expr(e) => contains_control_transfer(ast, e),
                StmtKind::Binding { value: Some(e), .. } => contains_control_transfer(ast, e),
                _ => false,
            })
        }
        Expr::If { yes, no, .. } => {
            contains_control_transfer(ast, *yes)
                || no.is_some_and(|n| contains_control_transfer(ast, n))
        }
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

fn check_recur_lints(
    ctx: &mut LintContext<'_>,
    typed: &TypedProgram,
    ast: &Ast,
    loop_span: Span,
    inits: &[lang_syntax::syntax::RecurInit],
    body: ExprId,
    exit: Option<ExprId>,
) {
    let want_trivial = ctx.may_fire(&registry::TRIVIAL_NON_RECURRING_LOOP);
    let want_invariant = ctx.may_fire(&registry::RECUR_INVARIANT_SLOT);
    let want_swap = ctx.may_fire(&registry::RECUR_ARG_SWAP);
    let want_missing = ctx.may_fire(&registry::MISSING_RECUR_IN_UNIT_BRANCH);
    if !want_trivial && !want_invariant && !want_swap && !want_missing {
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
            Expr::RecurLoop { exit: None, .. } | Expr::Closure { .. } | Expr::Meta(_) => {}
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
                        lang_syntax::syntax::GuardArm::Else(b)
                        | lang_syntax::syntax::GuardArm::Let { body: b, .. }
                        | lang_syntax::syntax::GuardArm::Cond { body: b, .. } => *b,
                    };
                    collect_jumps(typed, ast, b, out);
                    return;
                }
                for arm in arms {
                    match arm {
                        lang_syntax::syntax::GuardArm::Else(b)
                        | lang_syntax::syntax::GuardArm::Let { body: b, .. }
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
            StmtKind::Binding {
                fallback: Some(fb), ..
            } => {
                collect_jumps(typed, ast, *fb, out);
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
                        lang_syntax::syntax::GuardArm::Else(b)
                        | lang_syntax::syntax::GuardArm::Let { body: b, .. }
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
        | Ty::TypeValue(_) => false,
    }
}
