use lang_hir::{DefinitionKind, Intrinsic};
use lang_source::{
    fix::{Fix, FixKind, FixSafety, TextEdit},
    span::Span,
};
use lang_syntax::syntax::{
    Argument, Expr, ExprId, LiteralKind, Mode, Pattern, PatternId, StringPart,
};
use lang_ty::Ty;

use crate::{LintContext, passes::util::TypedEnv, registry};

use super::{
    WalkFlags,
    util::{
        extract_accessor_chain, fn_is_meta_or_has_proofs, format_condition_for_chain, is_bool_lit,
        is_pure_syntactic, is_simple_place, is_zero_int, may_contain_f64, needs_range_bound_parens,
        single_block_expr, unwrap_refined_ty,
    },
};

pub(super) fn walk_expr(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    expr_id: ExprId,
    flags: WalkFlags<'_>,
) {
    let TypedEnv {
        typed,
        file_id,
        ast,
        src,
    } = env;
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
            if helpers.is_empty()
                && !clean_flags.in_loop
                && !super::util::is_stdlib_non_test_file(typed, file_id, clean_flags.file_path)
                && ctx.may_fire(&registry::MANUAL_CLONE_VIA_EXTEND)
            {
                check_manual_clone_via_extend(ctx, env, span, statements);
            }
            let block_flags = WalkFlags {
                in_recur_body_direct: flags.in_recur_body_direct,
                ..clean_flags
            };
            super::control_flow::check_block_statements(ctx, env, statements, block_flags, false);
            let helper_flags = clean_flags.reset_fn();
            for &h in helpers {
                super::walk_stmt(ctx, env, h, helper_flags);
            }
        }
        Expr::Derive { base, body, .. } => {
            walk_expr(ctx, env, *base, clean_flags);
            walk_expr(ctx, env, *body, clean_flags);
        }
        Expr::With {
            handlers,
            statements,
            helpers,
        } => {
            let has_ctl = handlers.iter().any(|h| h.is_ctl);
            for h in handlers {
                walk_expr(ctx, env, h.value, clean_flags);
            }
            super::control_flow::check_block_statements(ctx, env, statements, clean_flags, has_ctl);
            let helper_flags = clean_flags.reset_fn();
            for &h in helpers {
                super::walk_stmt(ctx, env, h, helper_flags);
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
                && typed.proofs.proved_checked_ops.contains(&l_span)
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
            // and `x < lo || x >= hi` / `x > hi` -> `!in(x, lo..hi)` / `!in(x, lo..=hi)` (int only).
            if matches!(op.value.as_str(), "&&" | "||") && ctx.may_fire(&registry::PREFER_IN_RANGE)
            {
                check_prefer_in_range(ctx, env, &op.value, *left, *right, clean_flags.file_path);
            }

            // `prefer_char_literal`: `data[i] == 32` -> `data[i] == ' '`
            if matches!(op.value.as_str(), "==" | "!=")
                && ctx.may_fire(&registry::PREFER_CHAR_LITERAL)
            {
                check_prefer_char_literal(ctx, env, *left, *right);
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

            // `array_concat_in_loop`: `xs = Array::concat(xs, ...)` on outer var []T in loop.
            if clean_flags.in_loop
                && op.value == "="
                && matches!(
                    typed.types.get(&l_span).map(unwrap_refined_ty),
                    Some(Ty::Array(..))
                )
                && ctx.may_fire(&registry::ARRAY_CONCAT_IN_LOOP)
                && is_array_concat_of_place(typed, ast, *right, l_txt, src)
            {
                ctx.report(
                    &registry::ARRAY_CONCAT_IN_LOOP,
                    span,
                    "repeated `Array::concat` onto the same array in a loop is O(n²)",
                )
                .with_help("use `let mut` with `Array::push` or `Array::extend` instead");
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

            // `redundant_bool_branch`: `x == true` / `true == x` / `x != false` → `x`,
            // `x == false` / `false == x` / `x != true` → `!x`.
            if matches!(op.value.as_str(), "==" | "!=")
                && ctx.may_fire(&registry::REDUNDANT_BOOL_BRANCH)
            {
                let bool_cmp = if matches!(typed.types.get(&l_span), Some(Ty::Bool))
                    && let Expr::Literal(lit) = &ast.expr(*right).value
                    && lit.kind == LiteralKind::Bool
                {
                    Some((*left, l_txt, lit.text == "true"))
                } else if matches!(typed.types.get(&r_span), Some(Ty::Bool))
                    && let Expr::Literal(lit) = &ast.expr(*left).value
                    && lit.kind == LiteralKind::Bool
                {
                    Some((*right, r_txt, lit.text == "true"))
                } else {
                    None
                };
                if let Some((other_id, other_txt, lit_val)) = bool_cmp
                    && !other_txt.is_empty()
                {
                    let keep_positive = (op.value == "==") == lit_val;
                    let repl = if keep_positive {
                        other_txt.to_owned()
                    } else if matches!(
                        ast.expr(other_id).value,
                        Expr::Binary { .. } | Expr::Unary { .. } | Expr::Pipeline { .. }
                    ) {
                        format!("!({other_txt})")
                    } else {
                        format!("!{other_txt}")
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
            }

            let left_flags = WalkFlags {
                suppress_checked_index_span: suppress_left_checked,
                ..clean_flags
            };
            walk_expr(ctx, env, *left, left_flags);
            walk_expr(ctx, env, *right, clean_flags);
        }
        Expr::If {
            is_meta,
            condition,
            yes,
            no,
        } => {
            if !*is_meta
                && let Some(cond_expr) = condition.as_single_expr()
                && let Some(&always) = typed
                    .proofs
                    .proved_conditions
                    .get(&ast.expr(cond_expr).span)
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
                    lang_syntax::syntax::ConditionItem::Expr(c) => {
                        walk_expr(ctx, env, *c, clean_flags);
                    }
                    lang_syntax::syntax::ConditionItem::Let { pattern, value, .. } => {
                        walk_pattern(ctx, env, *pattern);
                        walk_expr(ctx, env, *value, clean_flags);
                    }
                }
            }
            walk_expr(ctx, env, *yes, clean_flags);
            if let Some(n) = no {
                walk_expr(ctx, env, *n, clean_flags);
            }
        }
        Expr::RecurLoop {
            inits,
            spec,
            body,
            exit,
            ..
        } => {
            super::recur::check_recur_lints(ctx, env, clean_flags.file_path, expr_id);
            for init in inits {
                walk_pattern(ctx, env, init.pattern);
                walk_expr(ctx, env, init.value, clean_flags);
            }
            let loop_flags = WalkFlags {
                in_loop: true,
                in_recur_body_direct: true,
                ..clean_flags
            };
            for &h in &spec.helpers {
                super::walk_stmt(ctx, env, h, clean_flags.reset_fn());
            }
            walk_expr(ctx, env, *body, loop_flags);
            super::recur::check_recur_string_accum(ctx, typed, ast, src, span, inits, *body);
            super::recur::check_recur_array_concat(ctx, typed, ast, src, inits, *body);
            if let Some(exit) = exit {
                walk_expr(ctx, env, *exit, clean_flags);
            }
        }
        Expr::RecurJump { args } => {
            for arg in args {
                walk_expr(ctx, env, arg.value, clean_flags);
            }
        }
        Expr::Match {
            is_meta,
            mode,
            value,
            arms,
        } => {
            if !*is_meta {
                super::match_idioms::check_match_idioms(
                    ctx,
                    env,
                    span,
                    *mode,
                    *value,
                    arms,
                    clean_flags,
                );
            }
            walk_expr(ctx, env, *value, clean_flags);
            for arm in arms {
                walk_pattern(ctx, env, arm.pattern);
                if let Some(g) = &arm.guard {
                    for item in &g.items {
                        match item {
                            lang_syntax::syntax::ConditionItem::Expr(c) => {
                                walk_expr(ctx, env, *c, clean_flags);
                            }
                            lang_syntax::syntax::ConditionItem::Let { pattern, value, .. } => {
                                walk_pattern(ctx, env, *pattern);
                                walk_expr(ctx, env, *value, clean_flags);
                            }
                        }
                    }
                }
                walk_expr(ctx, env, arm.body, clean_flags);
            }
        }
        Expr::GuardMatch { arms, helpers, .. } => {
            for &h in helpers {
                super::walk_stmt(ctx, env, h, clean_flags);
            }
            for arm in arms {
                match arm {
                    lang_syntax::syntax::GuardArm::Cond { condition, body } => {
                        for item in &condition.items {
                            match item {
                                lang_syntax::syntax::ConditionItem::Expr(c) => {
                                    walk_expr(ctx, env, *c, clean_flags);
                                }
                                lang_syntax::syntax::ConditionItem::Let {
                                    pattern, value, ..
                                } => {
                                    walk_pattern(ctx, env, *pattern);
                                    walk_expr(ctx, env, *value, clean_flags);
                                }
                            }
                        }
                        walk_expr(ctx, env, *body, clean_flags);
                    }
                    lang_syntax::syntax::GuardArm::Wildcard(body) => {
                        walk_expr(ctx, env, *body, clean_flags);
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
            for p in params {
                if let Some(pat) = p.pattern {
                    walk_pattern_with_opts(ctx, env, pat, p.ty.is_some());
                }
            }
            let body_flags = WalkFlags {
                in_fallible_fn: cl_fallible,
                in_option_fn: cl_option,
                ..clean_flags
            };
            walk_expr(ctx, env, *body, body_flags);
        }
        Expr::Call { callee, args } => {
            // `redundant_variant_parens`: `V(())` -> `V()`, `V((a, b))` -> `V(a, b)`.
            if ctx.may_fire(&registry::REDUNDANT_VARIANT_PARENS) {
                check_redundant_variant_parens_expr(ctx, env, *callee, args);
            }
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

            walk_expr(ctx, env, *callee, clean_flags);
            for a in args {
                walk_expr(ctx, env, a.value, clean_flags);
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
            walk_expr(ctx, env, *base, clean_flags);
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
                walk_expr(ctx, env, a.value, clean_flags);
            }
        }
        Expr::Index { base, index, safe } => {
            // `redundant_checked_access`: driven STRICTLY by DBM `proved_checked_ops` (never heuristic!).
            if *safe
                && flags.suppress_checked_index_span != Some(span)
                && typed.proofs.proved_checked_ops.contains(&span)
                && ctx.may_fire(&registry::REDUNDANT_CHECKED_ACCESS)
            {
                ctx.report(
                    &registry::REDUNDANT_CHECKED_ACCESS,
                    span,
                    "checked `?[...]` access is already statically proved in bounds by Ril's DBM prover",
                )
                .with_help("direct `[...]` indexing is statically safe here");
            }
            walk_expr(ctx, env, *base, clean_flags);
            walk_expr(ctx, env, *index, clean_flags);
        }
        Expr::Unary { value, .. }
        | Expr::Meta(value)
        | Expr::MetaBlock { body: value, .. }
        | Expr::Cast { value, .. }
        | Expr::Member { base: value, .. }
        | Expr::Transfer {
            value: Some(value), ..
        } => {
            walk_expr(ctx, env, *value, clean_flags);
        }
        Expr::Pipeline { value, target, .. } => {
            walk_expr(ctx, env, *value, clean_flags);
            walk_expr(ctx, env, *target, clean_flags);
        }
        Expr::In { value, target, .. } => {
            walk_expr(ctx, env, *value, clean_flags);
            match target {
                lang_syntax::syntax::InTarget::Range { start, end, .. } => {
                    for &b in start.iter().chain(end) {
                        walk_expr(ctx, env, b, clean_flags);
                    }
                }
                lang_syntax::syntax::InTarget::Expr(t) => {
                    walk_expr(ctx, env, *t, clean_flags);
                }
            }
        }
        Expr::Array(items) | Expr::Tuple(items) => {
            for &e in items {
                walk_expr(ctx, env, e, clean_flags);
            }
        }
        Expr::Map(entries) => {
            for &(k, v) in entries {
                walk_expr(ctx, env, k, clean_flags);
                walk_expr(ctx, env, v, clean_flags);
            }
        }
        Expr::Record { fields, .. } => {
            for f in fields {
                if let Some(v) = f.value {
                    walk_expr(ctx, env, v, clean_flags);
                }
            }
        }
        Expr::Interpolated(parts) => {
            for p in parts {
                if let StringPart::Interpolation(e) = p {
                    walk_expr(ctx, env, *e, clean_flags);
                }
            }
        }
        _ => {}
    }
}

fn rightmost_in_chain(ast: &lang_syntax::syntax::Ast, mut id: ExprId, chain_op: &str) -> ExprId {
    while let Expr::Binary { op, right, .. } = &ast.expr(id).value {
        if op.value == chain_op {
            id = *right;
        } else {
            break;
        }
    }
    id
}

fn is_pure_range_subject(ast: &lang_syntax::syntax::Ast, id: ExprId) -> bool {
    if is_simple_place(ast, id) && is_pure_syntactic(ast, id) {
        return true;
    }
    if let Expr::Binary { op, left, right } = &ast.expr(id).value
        && matches!(op.value.as_str(), "+" | "-")
    {
        return (is_simple_place(ast, *left)
            && matches!(
                &ast.expr(*right).value,
                Expr::Literal(l) if l.kind == LiteralKind::Int
            ))
            || (op.value == "+"
                && is_simple_place(ast, *right)
                && matches!(
                    &ast.expr(*left).value,
                    Expr::Literal(l) if l.kind == LiteralKind::Int
                ));
    }
    false
}

pub(super) fn check_prefer_in_range(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    chain_op: &str,
    left: ExprId,
    right: ExprId,
    file_path: &str,
) {
    let TypedEnv {
        typed,
        file_id,
        ast,
        src,
    } = env;
    if file_path.ends_with("std/core.ril") {
        return;
    }
    let lhs_cmp = rightmost_in_chain(ast, left, chain_op);
    let rhs_cmp = right;
    let Expr::Binary {
        op: lop,
        left: l1,
        right: r1,
    } = &ast.expr(lhs_cmp).value
    else {
        return;
    };
    let Expr::Binary {
        op: rop,
        left: l2,
        right: r2,
    } = &ast.expr(rhs_cmp).value
    else {
        return;
    };

    let negated = chain_op == "||";
    // Each entry: (var, is_lo, inclusive_bound_in_range, bound_expr).
    // For `&&`: `x >= lo` => (x, lo, inc=true), `x < hi` => (x, hi, inc=false), `x <= hi` => (x, hi, inc=true).
    // For `||` (`!in(x, lo..hi)` / `!in(x, lo..=hi)`): `x < lo` => lo, `x >= hi` => hi (exc), `x > hi` => hi (inc).
    let candidates = |op: &str, a: ExprId, b: ExprId| -> Vec<(ExprId, bool, bool, ExprId)> {
        if !negated {
            match op {
                ">=" => vec![(a, true, true, b), (b, false, true, a)],
                "<=" => vec![(b, true, true, a), (a, false, true, b)],
                "<" => vec![(a, false, false, b)],
                ">" => vec![(b, false, false, a)],
                _ => Vec::new(),
            }
        } else {
            match op {
                "<" => vec![(a, true, true, b)],
                ">" => vec![(b, true, true, a), (a, false, true, b)],
                ">=" => vec![(a, false, false, b)],
                "<=" => vec![(b, false, false, a)],
                _ => Vec::new(),
            }
        }
    };

    let lhs_span = ast.expr(lhs_cmp).span;
    let rhs_span = ast.expr(rhs_cmp).span;
    let pair_span = Span::new(file_id, lhs_span.start, rhs_span.end);
    if src
        .get(pair_span.start..pair_span.end)
        .is_some_and(|s| s.contains("--"))
    {
        return;
    }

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
            if !is_pure_range_subject(ast, var_expr) {
                continue;
            }
            let var_ty = typed.types.get(&v1_span).map(unwrap_refined_ty);
            // Negated `||` → `!in(...)` is ONLY sound on `int` (on `f64`, NaN flips truth value).
            if negated {
                if !matches!(var_ty, Some(Ty::Int)) {
                    continue;
                }
            } else if !matches!(var_ty, Some(Ty::Int | Ty::F64)) {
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
            let prefix = if negated { "!" } else { "" };
            let repl = format!("{prefix}in({v1_txt}, {lo_txt}{dots}{hi_txt})");
            ctx.report(
                &registry::PREFER_IN_RANGE,
                pair_span,
                format!("range comparison can be written as `{repl}`"),
            )
            .with_help(format!("use `{repl}`"))
            .with_fix(Fix {
                id: format!("prefer_in_range:{}:{}", file_id.0, pair_span.start),
                title: format!("Replace with `{repl}`"),
                safety: FixSafety::Safe,
                kind: FixKind::Lint,
                is_preferred: true,
                is_organize_imports: false,
                edits: vec![TextEdit::new(pair_span, repl)],
                delta: None,
            });
            return;
        }
    }
}

pub(super) fn is_array_concat_of_place(
    typed: &lang_ty::TypedProgram,
    ast: &lang_syntax::syntax::Ast,
    rhs: ExprId,
    target_txt: &str,
    src: &str,
) -> bool {
    let Expr::Call { callee, args } = &ast.expr(rhs).value else {
        return false;
    };
    if args.len() != 2 {
        return false;
    }
    let Expr::Path(p) = &ast.expr(*callee).value else {
        return false;
    };
    let Some(def_id) = typed.hir.resolve(p.span).and_then(|r| r.definition()) else {
        return false;
    };
    let def = typed.hir.definition(def_id);
    if def.name.value != "concat"
        || !typed
            .hir
            .file(def.name.span.file)
            .path
            .to_string_lossy()
            .replace('\\', "/")
            .ends_with("std/array.ril")
    {
        return false;
    }
    args.first().is_some_and(|a| {
        let sp = ast.expr(a.value).span;
        src.get(sp.start..sp.end).map(str::trim) == Some(target_txt)
    })
}

fn check_manual_clone_via_extend(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    block_span: Span,
    statements: &[lang_syntax::syntax::StmtId],
) {
    let TypedEnv {
        typed,
        file_id,
        ast,
        src,
    } = env;
    if statements.len() != 3 {
        return;
    }
    let (Some(&s0), Some(&s1), Some(&s2)) =
        (statements.first(), statements.get(1), statements.get(2))
    else {
        return;
    };
    let lang_syntax::syntax::StmtKind::Binding(b) = &ast.stmt(s0).value.kind else {
        return;
    };
    if b.storage.mode != Mode::Mut || b.storage.variable {
        return;
    }
    let lang_syntax::syntax::Pattern::Binding(_, tmp_name) = &ast.pattern(b.pattern).value else {
        return;
    };
    let Some(init_id) = b.value else {
        return;
    };
    let Expr::Array(elems) = &ast.expr(init_id).value else {
        return;
    };
    if !elems.is_empty() {
        return;
    }
    let Some(tmp_def) = typed.hir.def_by_name_span(tmp_name.span) else {
        return;
    };
    let lang_syntax::syntax::StmtKind::Expr(call_id) = &ast.stmt(s1).value.kind else {
        return;
    };
    let Expr::Call { callee, args } = &ast.expr(*call_id).value else {
        return;
    };
    if args.len() != 2 {
        return;
    }
    let Expr::Path(cp) = &ast.expr(*callee).value else {
        return;
    };
    let Some(cdef_id) = typed.hir.resolve(cp.span).and_then(|r| r.definition()) else {
        return;
    };
    let cdef = typed.hir.definition(cdef_id);
    if cdef.name.value != "extend"
        || !typed
            .hir
            .file(cdef.name.span.file)
            .path
            .to_string_lossy()
            .replace('\\', "/")
            .ends_with("std/array.ril")
    {
        return;
    }
    let (Some(a0), Some(a1)) = (args.first(), args.get(1)) else {
        return;
    };
    let dst_matches = matches!(
        &ast.expr(a0.value).value,
        Expr::Path(p) if typed.hir.resolve(p.span).and_then(|r| r.definition()) == Some(tmp_def)
    );
    if !dst_matches {
        return;
    }
    let lang_syntax::syntax::StmtKind::Expr(ret_id) = &ast.stmt(s2).value.kind else {
        return;
    };
    let ret_matches = matches!(
        &ast.expr(*ret_id).value,
        Expr::Path(p) if typed.hir.resolve(p.span).and_then(|r| r.definition()) == Some(tmp_def)
    );
    if !ret_matches {
        return;
    }
    let a1_span = ast.expr(a1.value).span;
    let Some(src_expr_txt) = src.get(a1_span.start..a1_span.end).map(str::trim) else {
        return;
    };
    if src
        .get(block_span.start..block_span.end)
        .is_some_and(|s| s.contains("--"))
    {
        return;
    }
    let repl = match a1.mode {
        Mode::Ref => format!("clone(ref {src_expr_txt})"),
        Mode::Plain => format!("clone({src_expr_txt})"),
        _ => return,
    };
    ctx.report(
        &registry::MANUAL_CLONE_VIA_EXTEND,
        block_span,
        format!("manual array copy via `Array::extend` can be written as `{repl}`"),
    )
    .with_help(format!("replace block with `{repl}`"))
    .with_fix(Fix {
        id: format!("manual_clone_via_extend:{}:{}", file_id.0, block_span.start),
        title: format!("Replace with `{repl}`"),
        safety: FixSafety::Safe,
        kind: FixKind::Lint,
        is_preferred: true,
        is_organize_imports: false,
        edits: vec![TextEdit::new(block_span, repl)],
        delta: None,
    });
}

fn is_bytes_indexed_expr(
    typed: &lang_ty::TypedProgram,
    ast: &lang_syntax::syntax::Ast,
    id: ExprId,
) -> bool {
    match &ast.expr(id).value {
        Expr::Index {
            base, safe: false, ..
        } => matches!(
            typed
                .types
                .get(&ast.expr(*base).span)
                .map(unwrap_refined_ty),
            Some(Ty::Bytes)
        ),
        Expr::Path(p) => {
            let Some(def_id) = typed.hir.resolve(p.span).and_then(|r| r.definition()) else {
                return false;
            };
            let def = typed.hir.definition(def_id);
            let Some(stmt_id) = def.stmt else {
                return false;
            };
            if def.name.span.file != p.span.file {
                return false;
            }
            let lang_syntax::syntax::StmtKind::Binding(b) = &ast.stmt(stmt_id).value.kind else {
                return false;
            };
            b.value.is_some_and(|val| match &ast.expr(val).value {
                Expr::Index {
                    base, safe: false, ..
                } => matches!(
                    typed
                        .types
                        .get(&ast.expr(*base).span)
                        .map(unwrap_refined_ty),
                    Some(Ty::Bytes)
                ),
                _ => false,
            })
        }
        _ => false,
    }
}

fn ascii_char_literal(raw_int: &str) -> Option<String> {
    if raw_int.starts_with("0x")
        || raw_int.starts_with("0X")
        || raw_int.starts_with("0b")
        || raw_int.starts_with("0o")
    {
        return None;
    }
    let val: u32 = raw_int.parse().ok()?;
    match val {
        9 => Some("'\\t'".to_owned()),
        10 => Some("'\\n'".to_owned()),
        13 => Some("'\\r'".to_owned()),
        39 => Some("'\\''".to_owned()),
        92 => Some("'\\\\'".to_owned()),
        32..=126 => char::from_u32(val).map(|c| format!("'{c}'")),
        _ => None,
    }
}

fn check_prefer_char_literal(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    left: ExprId,
    right: ExprId,
) {
    let TypedEnv {
        typed,
        file_id,
        ast,
        ..
    } = env;
    let check_pair = |val_id: ExprId, lit_id: ExprId| -> Option<(Span, String, String)> {
        if !is_bytes_indexed_expr(typed, ast, val_id) {
            return None;
        }
        let Expr::Literal(lit) = &ast.expr(lit_id).value else {
            return None;
        };
        if lit.kind != LiteralKind::Int {
            return None;
        }
        let ch = ascii_char_literal(&lit.text)?;
        Some((ast.expr(lit_id).span, lit.text.clone(), ch))
    };
    let found = check_pair(left, right).or_else(|| check_pair(right, left));
    let Some((lit_span, raw, ch)) = found else {
        return;
    };
    ctx.report(
        &registry::PREFER_CHAR_LITERAL,
        lit_span,
        format!("byte comparison with raw ASCII code `{raw}` can use character literal `{ch}`"),
    )
    .with_help(format!("use `{ch}`"))
    .with_fix(Fix {
        id: format!("prefer_char_literal:{}:{}", file_id.0, lit_span.start),
        title: format!("Replace `{raw}` with `{ch}`"),
        safety: FixSafety::Assist,
        kind: FixKind::Lint,
        is_preferred: true,
        is_organize_imports: false,
        edits: vec![TextEdit::new(lit_span, ch)],
        delta: None,
    });
}

fn is_single_param_variant(typed: &lang_ty::TypedProgram, path_span: Span) -> bool {
    let Some(def_id) = typed.hir.resolve(path_span).and_then(|r| r.definition()) else {
        return false;
    };
    if !matches!(
        typed.hir.definition(def_id).kind,
        DefinitionKind::Variant(_)
    ) {
        return false;
    }
    typed
        .callables
        .get(&def_id)
        .is_none_or(|c| c.parameters.len() == 1)
}

fn report_redundant_variant_parens(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    inner_span: Span,
    is_unit: bool,
) {
    let TypedEnv { file_id, src, .. } = env;
    let Some(txt) = src.get(inner_span.start..inner_span.end) else {
        return;
    };
    if !txt.starts_with('(')
        || !txt.ends_with(')')
        || txt.len() < 2
        || txt.contains('\n')
        || txt.contains("--")
    {
        return;
    }
    if is_unit {
        let fix = Fix {
            id: format!(
                "redundant_variant_parens:{}:{}",
                file_id.0, inner_span.start
            ),
            title: "Remove redundant `()`".to_owned(),
            safety: FixSafety::Safe,
            kind: FixKind::Lint,
            is_preferred: true,
            is_organize_imports: false,
            edits: vec![TextEdit::new(inner_span, "")],
            delta: None,
        };
        ctx.report(
            &registry::REDUNDANT_VARIANT_PARENS,
            inner_span,
            "redundant `()` inside variant; omit the inner `()` and write `V()` directly",
        )
        .with_help("write `V()` instead of `V(())`")
        .with_fix(fix);
        return;
    }
    let inner_body = txt.get(1..txt.len().saturating_sub(1)).unwrap_or("");
    let report = ctx
        .report(
            &registry::REDUNDANT_VARIANT_PARENS,
            inner_span,
            "redundant inner parentheses around tuple payload in variant; pass elements directly as `V(a, b)`",
        )
        .with_help("remove the redundant inner parentheses");
    if !inner_body.trim_end().ends_with(',') {
        let fix = Fix {
            id: format!(
                "redundant_variant_parens:{}:{}",
                file_id.0, inner_span.start
            ),
            title: "Remove redundant inner tuple parentheses".to_owned(),
            safety: FixSafety::Safe,
            kind: FixKind::Lint,
            is_preferred: true,
            is_organize_imports: false,
            edits: vec![
                TextEdit::new(
                    Span::new(file_id, inner_span.start, inner_span.start + 1),
                    "",
                ),
                TextEdit::new(Span::new(file_id, inner_span.end - 1, inner_span.end), ""),
            ],
            delta: None,
        };
        let _ = report.with_fix(fix);
    }
}

fn check_redundant_variant_parens_expr(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    callee: ExprId,
    args: &[Argument],
) {
    let TypedEnv { typed, ast, .. } = env;
    let [arg] = args else {
        return;
    };
    if arg.name.is_some()
        || arg.mode != Mode::Plain
        || arg.pipe_span.is_some()
        || ast.is_grouped(arg.value)
    {
        return;
    }
    let Expr::Path(callee_path) = &ast.expr(callee).value else {
        return;
    };
    if !is_single_param_variant(typed, callee_path.span) {
        return;
    }
    let arg_node = ast.expr(arg.value);
    match &arg_node.value {
        Expr::Unit => report_redundant_variant_parens(ctx, env, arg_node.span, true),
        Expr::Tuple(items) if items.len() >= 2 => {
            report_redundant_variant_parens(ctx, env, arg_node.span, false);
        }
        _ => {}
    }
}

fn check_redundant_wildcards(ctx: &mut LintContext<'_>, env: TypedEnv<'_>, items: &[PatternId]) {
    if items.len() < 2 || !ctx.may_fire(&registry::REDUNDANT_WILDCARDS) {
        return;
    }
    let TypedEnv { ast, src, .. } = env;
    let rest_idx = items
        .iter()
        .position(|&id| matches!(ast.pattern(id).value, Pattern::Rest(None)));

    let (lo, hi, message) = if let Some(ri) = rest_idx {
        let mut lo = ri;
        while lo > 0
            && items
                .get(lo - 1)
                .is_some_and(|&id| matches!(ast.pattern(id).value, Pattern::Wildcard))
        {
            lo -= 1;
        }
        let mut hi = ri + 1;
        while items
            .get(hi)
            .is_some_and(|&id| matches!(ast.pattern(id).value, Pattern::Wildcard))
        {
            hi += 1;
        }
        if lo == ri && hi == ri + 1 {
            return;
        }
        (
            lo,
            hi,
            "redundant wildcard '_' adjacent to '..'; collapse to '..'",
        )
    } else {
        let mut best: Option<(usize, usize)> = None;
        let mut idx = 0;
        while idx < items.len() {
            if items
                .get(idx)
                .is_some_and(|&id| matches!(ast.pattern(id).value, Pattern::Wildcard))
            {
                let start = idx;
                while items
                    .get(idx)
                    .is_some_and(|&id| matches!(ast.pattern(id).value, Pattern::Wildcard))
                {
                    idx += 1;
                }
                if idx - start >= 2 && best.is_none_or(|(bs, be)| idx - start > be - bs) {
                    best = Some((start, idx));
                }
            } else {
                idx += 1;
            }
        }
        let Some((lo, hi)) = best else {
            return;
        };
        (lo, hi, "consecutive wildcards can be collapsed to '..'")
    };

    let (Some(&first_id), Some(&last_id)) = (items.get(lo), items.get(hi - 1)) else {
        return;
    };
    let span = ast.pattern(first_id).span.join(ast.pattern(last_id).span);
    let report = ctx.report(&registry::REDUNDANT_WILDCARDS, span, message);
    let has_comment = src
        .get(span.start..span.end)
        .is_some_and(|slice| slice.contains("--"));
    if !has_comment {
        let _ = report.with_fix(Fix {
            id: format!("redundant_wildcards:{}:{}", span.file.0, span.start),
            title: "Collapse wildcards to `..`".to_owned(),
            safety: FixSafety::Safe,
            kind: FixKind::Lint,
            is_preferred: true,
            is_organize_imports: false,
            edits: vec![TextEdit::new(span, "..")],
            delta: None,
        });
    }
}

pub(super) fn walk_pattern(ctx: &mut LintContext<'_>, env: TypedEnv<'_>, pat_id: PatternId) {
    walk_pattern_with_opts(ctx, env, pat_id, true);
}

fn walk_pattern_with_opts(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    pat_id: PatternId,
    allow_tuple_rest: bool,
) {
    let TypedEnv { typed, ast, .. } = env;
    let node = ast.pattern(pat_id);
    if ctx.is_in_pruned_meta_branch(node.span) {
        return;
    }
    match &node.value {
        Pattern::Constructor(path, Some(items)) => {
            if let [only] = items.as_slice()
                && ctx.may_fire(&registry::REDUNDANT_VARIANT_PARENS)
                && is_single_param_variant(typed, path.span)
            {
                let inner = ast.pattern(*only);
                match &inner.value {
                    Pattern::Unit => {
                        report_redundant_variant_parens(ctx, env, inner.span, true);
                    }
                    Pattern::Tuple(elems) if !elems.is_empty() => {
                        report_redundant_variant_parens(ctx, env, inner.span, false);
                    }
                    _ => {}
                }
            }
            check_redundant_wildcards(ctx, env, items);
            for &item in items {
                walk_pattern_with_opts(ctx, env, item, true);
            }
        }
        Pattern::Tuple(items) => {
            if allow_tuple_rest
                && matches!(
                    typed.types.get(&node.span).map(Ty::erased_base),
                    Some(Ty::Tuple(_))
                )
            {
                check_redundant_wildcards(ctx, env, items);
            }
            for &item in items {
                walk_pattern_with_opts(ctx, env, item, allow_tuple_rest);
            }
        }
        Pattern::Wrap(_, items) => {
            check_redundant_wildcards(ctx, env, items);
            for &item in items {
                walk_pattern_with_opts(ctx, env, item, true);
            }
        }
        Pattern::Or(items) => {
            for &item in items {
                walk_pattern_with_opts(ctx, env, item, allow_tuple_rest);
            }
        }
        Pattern::Record { fields, .. } => {
            for f in fields {
                if let Some(p) = f.pattern {
                    walk_pattern_with_opts(ctx, env, p, true);
                }
            }
        }
        Pattern::Slice { elements, .. } => {
            for &elem in elements {
                walk_pattern_with_opts(ctx, env, elem, true);
            }
        }
        Pattern::Subset { binding, .. }
        | Pattern::Typed {
            pattern: binding, ..
        } => {
            walk_pattern_with_opts(ctx, env, *binding, allow_tuple_rest);
        }
        Pattern::Wildcard
        | Pattern::Unit
        | Pattern::Binding(..)
        | Pattern::Literal(_)
        | Pattern::Range { .. }
        | Pattern::RangeBind { .. }
        | Pattern::Rest(_)
        | Pattern::Constructor(_, None)
        | Pattern::Type(_)
        | Pattern::TypeBinding(_) => {}
    }
}
