mod patterns;
mod ranges;

pub(in crate::passes::typed) use patterns::walk_pattern;
use patterns::{check_redundant_variant_parens_expr, walk_pattern_with_opts};
use ranges::{check_manual_clone_via_extend, check_prefer_char_literal};
pub(in crate::passes::typed) use ranges::{check_prefer_in_range, is_array_concat_of_place};

use lang_hir::{DefinitionKind, Intrinsic};
use lang_source::fix::{Fix, FixKind, FixSafety, TextEdit};
use lang_syntax::syntax::{Expr, ExprId, LiteralKind, Mode, StringPart};
use lang_ty::Ty;

use crate::{LintContext, passes::util::TypedEnv, registry};

use super::{
    WalkFlags,
    util::{
        colon_type_removal_span, extract_accessor_chain, format_condition_for_chain, is_bool_lit,
        is_pure_non_panicking_cond, is_pure_syntactic, is_simple_place, is_zero_int,
        may_contain_f64, needs_forwarding_closure, single_block_expr, unwrap_refined_ty,
    },
};

pub(in crate::passes::typed) fn walk_expr(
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

    // Resolve the primitive, including aliases and first-class references.
    // This check also visits handlers whose body runs only when the effect
    // is performed, outside the enclosing function's direct effect row.
    if flags.check_explicit_panic
        && !flags.in_meta_context
        && let Expr::Path(path) | Expr::TailJump { target: path, .. } = &spanned.value
        && let Some(id) = typed.hir.resolve(path.span).and_then(|r| r.definition())
    {
        let test_assertion = typed
            .hir
            .is_testing_stdlib_file(typed.hir.definition(id).name.span.file)
            && ctx
                .analysis
                .and_then(|analysis| analysis.behavior.summaries.get(&id))
                .is_some_and(|summary| summary.may_panic);
        if typed.hir.intrinsic(id) == Some(Intrinsic::Panic) || test_assertion {
            let message = if test_assertion {
                "panicking test helper used outside tests"
            } else {
                "explicit use of the `panic` primitive"
            };
            ctx.report(&registry::EXPLICIT_PANIC, path.span, message)
                .with_help("prove an invariant with a refined type or `where` clause, or return a Result for a failure the caller can handle");
        }
    }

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

            // `prefer_compound_assign`: `x = x <op> e` -> `x <op>= e`
            if op.value == "="
                && is_simple_place(ast, *left)
                && !l_txt.is_empty()
                && ctx.may_fire(&registry::PREFER_COMPOUND_ASSIGN)
                && let Expr::Binary {
                    op: rhs_op,
                    left: bin_l,
                    right: bin_r,
                } = &ast.expr(*right).value
                && matches!(
                    rhs_op.value.as_str(),
                    "+" | "-" | "*" | "/" | "%" | "&" | "|" | "^" | "<<" | ">>"
                )
                && is_simple_place(ast, *bin_l)
            {
                let bin_l_span = ast.expr(*bin_l).span;
                let bin_r_span = ast.expr(*bin_r).span;
                let bin_l_txt = src
                    .get(bin_l_span.start..bin_l_span.end)
                    .unwrap_or("")
                    .trim();
                let bin_r_txt = src
                    .get(bin_r_span.start..bin_r_span.end)
                    .unwrap_or("")
                    .trim();
                if bin_l_txt == l_txt
                    && !bin_r_txt.is_empty()
                    && !src
                        .get(span.start..span.end)
                        .is_some_and(|s| s.contains("--"))
                {
                    let repl = format!("{l_txt} {}= {bin_r_txt}", rhs_op.value);
                    ctx.report(
                        &registry::PREFER_COMPOUND_ASSIGN,
                        span,
                        format!("assignment can use compound operator `{}=`", rhs_op.value),
                    )
                    .with_help(format!("use `{repl}`"))
                    .with_fix(Fix {
                        id: format!("prefer_compound_assign:{}:{}", file_id.0, span.start),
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
                        "use `let mut b = String::Builder::create()`, `String::Builder::push(mut b, ...)`, and `String::Builder::finish(ref b)`",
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
                && let Some(other) = no
                && let Some(guard) = condition.as_single_expr()
                && ctx.may_fire(&registry::SILENT_RANGE_FALLBACK)
            {
                super::bounds::check_fallback(ctx, env, guard, *yes, *other);
            }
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
                let mut builder = ctx
                    .report(
                        &registry::REDUNDANT_BOUNDS_CHECK,
                        cond_span,
                        format!("condition is statically proved {verdict}"),
                    )
                    .with_help(help);
                let chosen = if always { Some(*yes) } else { *no };
                if let Some(chosen_id) = chosen
                    && is_pure_non_panicking_cond(typed, ast, cond_expr)
                    && src
                        .get(span.start..span.end)
                        .is_some_and(|s| !s.contains("--"))
                {
                    let repl_span = if let Some(inner) = single_block_expr(ast, chosen_id) {
                        ast.expr(inner).span
                    } else {
                        ast.expr(chosen_id).span
                    };
                    if let Some(repl) = src.get(repl_span.start..repl_span.end) {
                        builder = builder.with_fix(Fix {
                            id: format!("redundant_bounds_check:{}:{}", file_id.0, span.start),
                            title: if always {
                                "Simplify to `if` branch".to_owned()
                            } else {
                                "Simplify to `else` branch".to_owned()
                            },
                            safety: FixSafety::Safe,
                            kind: FixKind::Lint,
                            is_preferred: true,
                            is_organize_imports: false,
                            edits: vec![TextEdit::new(span, repl.to_owned())],
                            delta: None,
                        });
                    }
                }
                let _ = builder;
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
        Expr::Per {
            is_meta,
            source,
            pattern,
            state,
            spec,
            body,
            exit,
            ..
        } => {
            if !*is_meta {
                super::recur::check_per_lints(ctx, env, clean_flags.file_path, expr_id);
                super::recur::check_direct_iter_alloc(ctx, env, *source, &[*body]);
                super::control_flow::check_redundant_onward(ctx, env, state.is_some(), *body);
                if let Some(st) = state {
                    super::recur::check_per_string_accum(ctx, typed, ast, src, st, *body);
                    super::recur::check_per_array_concat(ctx, typed, ast, src, st, *body);
                }
            }
            walk_pattern(ctx, env, *pattern);
            walk_expr(ctx, env, *source, clean_flags);
            if let Some(st) = state {
                walk_pattern(ctx, env, st.pattern);
                walk_expr(ctx, env, st.value, clean_flags);
            }
            let byte_iter_def = {
                let src_span = ast.expr(*source).span;
                if matches!(
                    typed.types.get(&src_span).map(unwrap_refined_ty),
                    Some(Ty::Bytes)
                ) {
                    let pat_id = match &ast.pattern(*pattern).value {
                        lang_syntax::syntax::Pattern::Typed { pattern, .. } => *pattern,
                        _ => *pattern,
                    };
                    if let lang_syntax::syntax::Pattern::Binding(_, name) =
                        &ast.pattern(pat_id).value
                    {
                        typed.hir.resolve(name.span).and_then(|r| r.definition())
                    } else {
                        None
                    }
                } else {
                    None
                }
            }
            .or(clean_flags.byte_iter_def);
            let loop_flags = if *is_meta {
                clean_flags
            } else {
                WalkFlags {
                    in_loop: true,
                    in_recur_body_direct: false,
                    byte_iter_def,
                    ..clean_flags
                }
            };
            for &h in &spec.helpers {
                super::walk_stmt(ctx, env, h, clean_flags.reset_fn());
            }
            walk_expr(ctx, env, *body, loop_flags);
            if let Some(exit) = exit {
                walk_expr(ctx, env, *exit, clean_flags);
            }
        }
        Expr::Loop {
            inits,
            spec,
            body,
            exit,
            ..
        } => {
            super::recur::check_recur_lints(ctx, env, clean_flags.file_path, expr_id);
            let has_auto_exit = inits.iter().any(|init| {
                matches!(
                    ast.expr(init.value).value,
                    Expr::Range {
                        start: Some(_),
                        end: Some(_),
                        ..
                    }
                )
            });
            if !has_auto_exit || exit.is_some() {
                super::control_flow::check_redundant_leave(ctx, file_id, ast, src, *body);
            }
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
        Expr::ArrayComp {
            pattern,
            source,
            body,
            ..
        } => {
            super::recur::check_direct_iter_alloc(ctx, env, *source, &[*body]);
            walk_pattern(ctx, env, *pattern);
            walk_expr(ctx, env, *source, clean_flags);
            let loop_flags = WalkFlags {
                in_loop: true,
                ..clean_flags
            };
            walk_expr(ctx, env, *body, loop_flags);
        }
        Expr::MapComp {
            pattern,
            source,
            key,
            value,
            ..
        } => {
            super::recur::check_direct_iter_alloc(ctx, env, *source, &[*key, *value]);
            walk_pattern(ctx, env, *pattern);
            walk_expr(ctx, env, *source, clean_flags);
            let loop_flags = WalkFlags {
                in_loop: true,
                ..clean_flags
            };
            walk_expr(ctx, env, *key, loop_flags);
            walk_expr(ctx, env, *value, loop_flags);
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
                if ctx.may_fire(&registry::PREFER_CHAR_LITERAL) {
                    ranges::check_prefer_char_literal_match(
                        ctx,
                        env,
                        *value,
                        arms,
                        clean_flags.byte_iter_def,
                    );
                }
            }
            walk_expr(ctx, env, *value, clean_flags);
            fn walk_match_arms(
                ctx: &mut LintContext<'_>,
                env: TypedEnv<'_>,
                arms: &[lang_syntax::syntax::MatchArm],
                clean_flags: WalkFlags<'_>,
            ) {
                for arm in arms {
                    match arm {
                        lang_syntax::syntax::MatchArm::Case {
                            pattern,
                            guard,
                            body,
                        } => {
                            walk_pattern(ctx, env, *pattern);
                            if let Some(g) = guard {
                                for item in &g.items {
                                    match item {
                                        lang_syntax::syntax::ConditionItem::Expr(c) => {
                                            walk_expr(ctx, env, *c, clean_flags);
                                        }
                                        lang_syntax::syntax::ConditionItem::Let {
                                            pattern,
                                            value,
                                            ..
                                        } => {
                                            walk_pattern(ctx, env, *pattern);
                                            walk_expr(ctx, env, *value, clean_flags);
                                        }
                                    }
                                }
                            }
                            walk_expr(ctx, env, *body, clean_flags);
                        }
                        lang_syntax::syntax::MatchArm::MetaPer {
                            pattern,
                            source,
                            arms,
                            ..
                        } => {
                            walk_expr(ctx, env, *source, clean_flags);
                            walk_pattern(ctx, env, *pattern);
                            walk_match_arms(ctx, env, arms, clean_flags);
                        }
                        lang_syntax::syntax::MatchArm::MetaIf {
                            condition, yes, no, ..
                        } => {
                            for item in &condition.items {
                                match item {
                                    lang_syntax::syntax::ConditionItem::Expr(c) => {
                                        walk_expr(ctx, env, *c, clean_flags);
                                    }
                                    lang_syntax::syntax::ConditionItem::Let {
                                        pattern,
                                        value,
                                        ..
                                    } => {
                                        walk_pattern(ctx, env, *pattern);
                                        walk_expr(ctx, env, *value, clean_flags);
                                    }
                                }
                            }
                            walk_match_arms(ctx, env, yes, clean_flags);
                            walk_match_arms(ctx, env, no, clean_flags);
                        }
                    }
                }
            }
            walk_match_arms(ctx, env, arms, clean_flags);
        }
        Expr::GuardMatch { is_meta, arms } => {
            for arm in arms {
                match arm {
                    lang_syntax::syntax::GuardArm::Cond { condition, body } => {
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
                                "this guard is always satisfied here; replace with `_ -> ...` or simplify the `match`"
                            } else {
                                "this guard is statically proved unreachable; remove this arm"
                            };
                            ctx.report(
                                &registry::REDUNDANT_BOUNDS_CHECK,
                                cond_span,
                                format!("guard condition is statically proved {verdict}"),
                            )
                            .with_help(help);
                        }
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
                && !obligations.open_state;

            // `prefer_accessor_shorthand`: `\x -> x.a.b` / `\ref x -> x.a.b` / `\via x -> x.a.b` → `\.a.b`
            if params.len() == 1
                && empty_obligations
                && let Some(p) = params.first()
                && matches!(p.mode, Mode::Plain | Mode::Ref | Mode::Via)
                && p.ty.is_none()
                && p.default.is_none()
                && !p.is_meta
                && let Some(p_name) = &p.name
                && ctx.may_fire(&registry::PREFER_ACCESSOR_SHORTHAND)
                && let Some(chain) = extract_accessor_chain(ast, *body, &p_name.value)
                && (p.mode != Mode::Ref
                    || typed
                        .types
                        .get(&ast.expr(*body).span)
                        .is_some_and(|t| typed.is_writable(t) == Some(false)))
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
            if matches!(ast.expr(*body).value, Expr::Block { .. }) {
                super::control_flow::check_needless_return(ctx, file_id, ast, src, *body);
            }

            // `redundant_closure`: `\-> f()`, `\x -> f(x)`, `\a, b -> f(a, b)` → `f`
            if empty_obligations
                && ctx.may_fire(&registry::REDUNDANT_CLOSURE)
                && params.iter().all(|p| {
                    p.mode == Mode::Plain
                        && p.ty.is_none()
                        && p.default.is_none()
                        && !p.is_meta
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
                && sig.preconditions.is_empty()
                && !needs_forwarding_closure(
                    typed,
                    def_id,
                    callee_p
                        .segments
                        .last()
                        .is_some_and(|s| !s.arguments.is_empty()),
                )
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

            // `redundant_closure_annotation`: remove redundant `: Type` on closure param
            // (never touches access modes `ref`/`via`/`mut`/`^mut`/`new`).
            if ctx.may_fire(&registry::REDUNDANT_CLOSURE_ANNOTATION) {
                for p in params {
                    if let Some(ty_id) = p.ty {
                        let ty_span = ast.ty(ty_id).span;
                        if typed.proofs.redundant_closure_param_tys.contains(&ty_span) {
                            let mut builder = ctx
                                .report(
                                    &registry::REDUNDANT_CLOSURE_ANNOTATION,
                                    ty_span,
                                    "closure parameter type annotation is redundant; already inferred from expected callback type",
                                )
                                .with_help("remove the `: Type` annotation");
                            if let Some(del_span) = colon_type_removal_span(src, file_id, ty_span) {
                                builder = builder.with_fix(Fix {
                                    id: format!(
                                        "redundant_closure_annotation:{}:{}",
                                        file_id.0, ty_span.start
                                    ),
                                    title: "Remove redundant parameter type annotation".to_owned(),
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
            // `redundant_generic_args`: `<T, ...>` uniquely determined by value args.
            if ctx.may_fire(&registry::REDUNDANT_GENERIC_ARGS)
                && let Expr::Path(p) = &ast.expr(*callee).value
                && let Some(seg) = p.segments.last()
                && !seg.arguments.is_empty()
                && seg.name.span.end < p.span.end
            {
                let gen_span = lang_source::span::Span::new(file_id, seg.name.span.end, p.span.end);
                if typed.proofs.redundant_generic_args.contains(&gen_span) {
                    let mut builder = ctx
                        .report(
                            &registry::REDUNDANT_GENERIC_ARGS,
                            gen_span,
                            "explicit generic type arguments are redundant; inferred from call arguments",
                        )
                        .with_help("remove the explicit `<...>` type arguments");
                    if let Some(gen_txt) = src.get(gen_span.start..gen_span.end)
                        && gen_txt.starts_with('<')
                        && gen_txt.ends_with('>')
                        && !gen_txt.contains("--")
                    {
                        builder = builder.with_fix(Fix {
                            id: format!("redundant_generic_args:{}:{}", file_id.0, gen_span.start),
                            title: "Remove redundant generic type arguments".to_owned(),
                            safety: FixSafety::Safe,
                            kind: FixKind::Lint,
                            is_preferred: true,
                            is_organize_imports: false,
                            edits: vec![TextEdit::new(gen_span, String::new())],
                            delta: None,
                        });
                    }
                    let _ = builder;
                }
            }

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

            // `redundant_meta`: flag redundant `meta` prefix inside arguments to `meta` parameters
            // of runtime functions when outside an outer compile-time context.
            if !clean_flags.in_meta_context
                && ctx.may_fire(&registry::REDUNDANT_META)
                && let Some(callable) = {
                    let from_def = if let Expr::Path(p) = &ast.expr(*callee).value {
                        typed
                            .hir
                            .resolve(p.span)
                            .and_then(|r| r.definition())
                            .and_then(|id| typed.callables.get(&id).map(AsRef::as_ref))
                    } else {
                        None
                    };
                    from_def.or_else(|| match typed.types.get(&ast.expr(*callee).span) {
                        Some(Ty::Callable(c)) => Some(c.as_ref()),
                        _ => None,
                    })
                }
                && callable.parameters.iter().any(|p| p.is_meta)
                && let Some(tokens) = ctx.syntax_files.get(&file_id).map(|s| s.tokens.clone())
            {
                let syntax_env = crate::passes::util::SyntaxEnv {
                    file_id,
                    ast,
                    tokens: &tokens,
                    src,
                };
                for (pos, arg) in args.iter().enumerate() {
                    let param = if let Some(name) = &arg.name {
                        callable
                            .parameters
                            .iter()
                            .find(|p| p.label.as_deref() == Some(name.value.as_str()))
                    } else {
                        callable.parameters.get(pos)
                    };
                    if param.is_some_and(|p| p.is_meta) {
                        crate::passes::syntax::meta::check_redundant_meta_in_expr(
                            ctx, syntax_env, arg.value,
                        );
                    }
                }
            }

            walk_expr(ctx, env, *callee, clean_flags);
            for a in args {
                walk_expr(ctx, env, a.value, clean_flags);
            }
        }
        Expr::Raw { base, safe } => {
            // `needless_nominal_roundtrip`: `T::(x)._`
            if !*safe
                && ctx.may_fire(&registry::NEEDLESS_NOMINAL_ROUNDTRIP)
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
                        "unnecessary `T::(x)._` wrap/unwrap round-trip",
                    )
                    .with_fix(fix);
                }
            }
            walk_expr(ctx, env, *base, clean_flags);
        }
        Expr::Wrap { path, args } => {
            // `needless_nominal_roundtrip`: `T::(w._)` where `typeof(w) == T`
            if args.len() == 1
                && ctx.may_fire(&registry::NEEDLESS_NOMINAL_ROUNDTRIP)
                && let Some(arg0) = args.first()
                && let Expr::Raw {
                    base: inner_expr,
                    safe: false,
                } = &ast.expr(arg0.value).value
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
                        "unnecessary `T::(w._)` unwrap/rewrap round-trip",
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
            // `redundant_slice_bounds`: `xs[0..len(xs)]` -> `xs[..]`, `xs[0..hi]` -> `xs[..hi]`,
            // `xs[lo..len(xs)]` -> `xs[lo..]`, and checked `xs?[0..len(xs)]` -> `xs?[..]`.
            if !(*safe && flags.suppress_checked_index_span == Some(span))
                && ctx.may_fire(&registry::REDUNDANT_SLICE_BOUNDS)
                && matches!(
                    typed
                        .types
                        .get(&ast.expr(*base).span)
                        .map(unwrap_refined_ty),
                    Some(Ty::Array(_) | Ty::Str | Ty::Bytes)
                )
                && let Expr::Range {
                    start,
                    end,
                    inclusive: false,
                } = &ast.expr(*index).value
            {
                let zero_start = start.is_some_and(|s| is_zero_int(ast, s));
                let len_end = end.is_some_and(|e| {
                    super::recur::len_of_expr_mode(typed, ast, src, e, *base).is_some()
                });
                if zero_start || len_end {
                    let idx_span = ast.expr(*index).span;
                    let repl = match (zero_start, len_end, start, end) {
                        (true, true, _, _) => Some("..".to_owned()),
                        (true, false, _, Some(e)) => {
                            let es = ast.expr(*e).span;
                            src.get(es.start..es.end).map(|t| format!("..{t}"))
                        }
                        (true, false, _, None) => Some("..".to_owned()),
                        (false, true, Some(s), _) => {
                            let ss = ast.expr(*s).span;
                            src.get(ss.start..ss.end).map(|t| format!("{t}.."))
                        }
                        (false, true, None, _) => Some("..".to_owned()),
                        (false, false, _, _) => None,
                    };
                    if let Some(repl) = repl {
                        let bracket = if *safe { "?[" } else { "[" };
                        ctx.report(
                            &registry::REDUNDANT_SLICE_BOUNDS,
                            idx_span,
                            format!("redundant slice bound(s); write `{bracket}{repl}]` directly"),
                        )
                        .with_help(format!("simplify slice range to `{repl}`"))
                        .with_fix(Fix {
                            id: format!("redundant_slice_bounds:{}:{}", file_id.0, idx_span.start),
                            title: format!("Simplify slice bounds to `{repl}`"),
                            safety: FixSafety::Safe,
                            kind: FixKind::Lint,
                            is_preferred: true,
                            is_organize_imports: false,
                            edits: vec![TextEdit::new(idx_span, repl)],
                            delta: None,
                        });
                    }
                }
            }
            walk_expr(ctx, env, *base, clean_flags);
            walk_expr(ctx, env, *index, clean_flags);
        }
        Expr::Unary { op, value } => {
            let mut inner_flags = clean_flags;
            if op.value == "^"
                && let Expr::Index {
                    base,
                    index,
                    safe: true,
                } = &ast.expr(*value).value
            {
                let val_span = ast.expr(*value).span;
                if typed.proofs.proved_checked_ops.contains(&val_span)
                    && ctx.may_fire(&registry::REDUNDANT_CHECKED_ACCESS)
                {
                    inner_flags = WalkFlags {
                        suppress_checked_index_span: Some(val_span),
                        ..clean_flags
                    };
                    let base_span = ast.expr(*base).span;
                    let idx_span = ast.expr(*index).span;
                    let mut builder = ctx
                        .report(
                            &registry::REDUNDANT_CHECKED_ACCESS,
                            span,
                            "propagated checked access is already statically proved in bounds/present by Ril's DBM prover",
                        )
                        .with_help("use direct `[...]` indexing without propagation");
                    if src
                        .get(span.start..span.end)
                        .is_some_and(|s| !s.contains("--"))
                        && let (Some(base_txt), Some(idx_txt)) = (
                            src.get(base_span.start..base_span.end),
                            src.get(idx_span.start..idx_span.end),
                        )
                    {
                        let repl = format!("{base_txt}[{idx_txt}]");
                        builder = builder.with_fix(Fix {
                            id: format!("redundant_checked_access:{}:{}", file_id.0, span.start),
                            title: format!("Replace with `{repl}`"),
                            safety: FixSafety::Safe,
                            kind: FixKind::Lint,
                            is_preferred: true,
                            is_organize_imports: false,
                            edits: vec![TextEdit::new(span, repl)],
                            delta: None,
                        });
                    }
                    let _ = builder;
                }
            }
            walk_expr(ctx, env, *value, inner_flags);
        }
        Expr::Cast { value, .. } => {
            let val_span = ast.expr(*value).span;
            if !typed.proofs.cast_relied_on_expected.contains(&span)
                && ctx.may_fire(&registry::REDUNDANT_CAST)
                && let (Some(val_ty), Some(cast_ty)) =
                    (typed.types.get(&val_span), typed.types.get(&span))
                && !matches!(cast_ty, Ty::Unknown | Ty::Never)
                && val_ty == cast_ty
            {
                let mut builder = ctx
                    .report(
                        &registry::REDUNDANT_CAST,
                        span,
                        "redundant `as` cast; expression already has the target type",
                    )
                    .with_help("remove the `as ...` cast");
                if src
                    .get(span.start..span.end)
                    .is_some_and(|s| !s.contains("--"))
                    && let Some(val_txt) = src.get(val_span.start..val_span.end)
                {
                    builder = builder.with_fix(Fix {
                        id: format!("redundant_cast:{}:{}", file_id.0, span.start),
                        title: "Remove redundant `as` cast".to_owned(),
                        safety: FixSafety::Safe,
                        kind: FixKind::Lint,
                        is_preferred: true,
                        is_organize_imports: false,
                        edits: vec![TextEdit::new(span, val_txt.to_owned())],
                        delta: None,
                    });
                }
                let _ = builder;
            }
            walk_expr(ctx, env, *value, clean_flags);
        }
        Expr::Meta(value) => {
            let meta_flags = WalkFlags {
                in_meta_context: true,
                ..clean_flags
            };
            walk_expr(ctx, env, *value, meta_flags);
        }
        Expr::Member { base: value, .. }
        | Expr::Transfer {
            value: Some(value), ..
        } => {
            walk_expr(ctx, env, *value, clean_flags);
        }
        Expr::TailJump { args, .. } => {
            for arg in args {
                walk_expr(ctx, env, arg.value, clean_flags);
            }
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
                if let Some(v) = f.explicit_value() {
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
