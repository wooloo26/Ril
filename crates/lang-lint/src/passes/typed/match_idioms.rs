use lang_source::{
    fix::{Fix, FixKind, FixSafety, TextEdit},
    span::Span,
};
use lang_syntax::syntax::{Ast, Expr, ExprId, LiteralKind, Mode, Pattern, Transfer};
use lang_ty::{Ty, TypedProgram};

use crate::{LintContext, passes::util::TypedEnv, registry};

use super::{
    WalkFlags,
    util::{
        collect_pattern_binding_names, contains_control_transfer, expr_references_any_name,
        is_ctor_identity_arm, is_ctor_name, is_ctor_name_with_single_binding, is_path_name,
        is_pure_syntactic, is_stdlib_non_test_file, is_unit_expr, pattern_has_bindings,
        single_ctor_binding_name, unwrap_refined_ty, unwrap_single_block_expr,
    },
};

#[derive(Clone, Copy, Eq, PartialEq)]
pub(super) enum ManualPropagationKind {
    Result,
    Option,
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
                matches!(
                    ast.pattern(item).value,
                    Pattern::Unit | Pattern::Wildcard | Pattern::Rest(None)
                )
            }))
}

fn is_err_return_arm(
    typed: &TypedProgram,
    ast: &Ast,
    pat_id: lang_syntax::syntax::PatternId,
    body_id: ExprId,
    source_error: &Ty,
) -> bool {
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
    let [argument] = args.as_slice() else {
        return false;
    };
    if !is_ctor_path_name(ast, *callee, "Err")
        || argument.name.is_some()
        || argument.mode != Mode::Plain
    {
        return false;
    }
    let Some((_, target_error)) = typed
        .types
        .get(&ast.expr(ret_val).span)
        .and_then(|ty| ty.as_result(&typed.hir))
    else {
        return false;
    };
    let expression = ast.expr(argument.value);
    if let Expr::Cast { value, .. } = expression.value {
        // A checked cast between different sums witnesses the same inclusion
        // used by propagation. A helper call or a new payload has no such proof.
        let (Ty::Adt(source), Ty::Adt(target)) = (source_error, target_error) else {
            return false;
        };
        return source.kind == lang_ty::AdtKind::Sum
            && target.kind == lang_ty::AdtKind::Sum
            && source.definition != target.definition
            && typed.types.get(&expression.span) == Some(target_error)
            && typed.types.get(&ast.expr(value).span) == Some(source_error)
            && is_path_name(ast, value, &err_name);
    }
    source_error == target_error && is_path_name(ast, argument.value, &err_name)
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

pub(super) fn classify_manual_propagation(
    typed: &TypedProgram,
    ast: &Ast,
    scrutinee: ExprId,
    arms: &[lang_syntax::syntax::MatchArm],
    in_option_fn: bool,
) -> Option<ManualPropagationKind> {
    if arms.len() != 2 {
        return None;
    }
    let (Some((a0_pat, None, a0_body)), Some((a1_pat, None, a1_body))) = (
        arms.first().and_then(|a| a.as_case()),
        arms.get(1).and_then(|a| a.as_case()),
    ) else {
        return None;
    };
    let scr_ty = typed.types.get(&ast.expr(scrutinee).span)?;
    if let Some((ok_ty, error_ty)) = scr_ty.as_result(&typed.hir) {
        let ok_is_unit = matches!(unwrap_refined_ty(ok_ty), Ty::Unit);
        let fwd = is_ctor_unit_identity_arm(ast, a0_pat, a0_body, "Ok", ok_is_unit)
            && is_err_return_arm(typed, ast, a1_pat, a1_body, error_ty);
        let rev = is_err_return_arm(typed, ast, a0_pat, a0_body, error_ty)
            && is_ctor_unit_identity_arm(ast, a1_pat, a1_body, "Ok", ok_is_unit);
        if fwd || rev {
            return Some(ManualPropagationKind::Result);
        }
    }
    if in_option_fn && let Some(inner_ty) = scr_ty.as_option(&typed.hir) {
        let inner_is_unit = matches!(unwrap_refined_ty(inner_ty), Ty::Unit);
        let fwd = is_ctor_unit_identity_arm(ast, a0_pat, a0_body, "Some", inner_is_unit)
            && is_none_return_arm(ast, a1_pat, a1_body);
        let rev = is_none_return_arm(ast, a0_pat, a0_body)
            && is_ctor_unit_identity_arm(ast, a1_pat, a1_body, "Some", inner_is_unit);
        if fwd || rev {
            return Some(ManualPropagationKind::Option);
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
        && items.first().is_some_and(|&item| {
            matches!(
                ast.pattern(item).value,
                Pattern::Wildcard | Pattern::Rest(None)
            )
        })
}

pub(super) fn is_let_else_fallback_arm_pattern(
    ast: &Ast,
    pat_id: lang_syntax::syntax::PatternId,
) -> bool {
    matches!(ast.pattern(pat_id).value, Pattern::Wildcard)
        || is_ctor_unit_pat(ast, pat_id, "None")
        || is_err_wildcard_pattern(ast, pat_id)
}

pub(super) fn is_ctor_path_name(ast: &Ast, expr_id: ExprId, ctor: &str) -> bool {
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

pub(super) fn check_match_idioms(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    match_span: Span,
    match_mode: Mode,
    scrutinee: ExprId,
    arms: &[lang_syntax::syntax::MatchArm],
    flags: WalkFlags<'_>,
) {
    let TypedEnv {
        typed,
        file_id,
        ast,
        src,
    } = env;
    let scr_span = ast.expr(scrutinee).span;
    let scr_ty = typed.types.get(&scr_span);
    let scr_txt = src.get(scr_span.start..scr_span.end).unwrap_or("");
    let is_std = is_stdlib_non_test_file(typed, file_id, flags.file_path);

    // Match idioms only apply to plain static case lists (skip matches using `meta recur` / `meta if`).
    let Some(plain_cases) = arms.iter().map(|a| a.as_case()).collect::<Option<Vec<_>>>() else {
        return;
    };

    // `match_on_bool`
    if scr_ty == Some(&Ty::Bool)
        && plain_cases.len() == 2
        && plain_cases.iter().all(|(_, g, _)| g.is_none())
        && ctx.may_fire(&registry::MATCH_ON_BOOL)
        && let (Some(&(a0_pat, _, _)), Some(&(a1_pat, _, _))) =
            (plain_cases.first(), plain_cases.get(1))
        && matches!(
            (&ast.pattern(a0_pat).value, &ast.pattern(a1_pat).value),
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
    if plain_cases.len() == 2
        && plain_cases.iter().all(|(_, g, _)| g.is_none())
        && scr_ty.is_some_and(|t| t.is_option(&typed.hir) && !typed.is_must_consume(t))
        && let (Some(&(a0_pat, _, a0_body)), Some(&(a1_pat, _, a1_body))) =
            (plain_cases.first(), plain_cases.get(1))
    {
        // `single_arm_match`
        if is_ctor_name(ast, a0_pat, "Some")
            && (is_ctor_name(ast, a1_pat, "None")
                || matches!(ast.pattern(a1_pat).value, Pattern::Wildcard))
            && is_unit_expr(ast, a1_body)
            && ctx.may_fire(&registry::SINGLE_ARM_MATCH)
        {
            let mode = match_mode
                .as_str()
                .map_or_else(String::new, |m| format!("{m} "));
            ctx.report(
                &registry::SINGLE_ARM_MATCH,
                match_span,
                format!("single-action `match` on `?T` can be written with `if let {mode}Some(...) = ...`"),
            );
        }

        // `manual_fallback` (`Option`): `match opt { Some(v) -> v; (None | _) -> fb }` → `opt ?? fb`
        let opt_fb_body = if is_ctor_name_with_single_binding(
            ast,
            a0_pat,
            "Some",
            unwrap_single_block_expr(ast, a0_body),
        ) && (is_ctor_unit_pat(ast, a1_pat, "None")
            || matches!(ast.pattern(a1_pat).value, Pattern::Wildcard))
        {
            Some(a1_body)
        } else if is_ctor_unit_pat(ast, a0_pat, "None")
            && is_ctor_name_with_single_binding(
                ast,
                a1_pat,
                "Some",
                unwrap_single_block_expr(ast, a1_body),
            )
        {
            Some(a0_body)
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

        // `manual_safe_nav`: `match opt { Some(v) -> Some(v.f); None -> None }` (either arm order)
        let mut fired_safe_nav = false;
        let safe_nav_pair = if is_ctor_unit_pat(ast, a1_pat, "None")
            && is_ctor_path_name(ast, unwrap_single_block_expr(ast, a1_body), "None")
        {
            Some((a0_pat, a0_body))
        } else if is_ctor_unit_pat(ast, a0_pat, "None")
            && is_ctor_path_name(ast, unwrap_single_block_expr(ast, a0_body), "None")
        {
            Some((a1_pat, a1_body))
        } else {
            None
        };
        if let Some((some_pat, some_body)) = safe_nav_pair
            && let Some(bound_name) = single_ctor_binding_name(ast, some_pat, "Some")
            && let Expr::Call { callee, args } =
                &ast.expr(unwrap_single_block_expr(ast, some_body)).value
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

        // `match opt { Some(_) -> true; None -> false }` → `opt != None` (and flipped → `opt == None`)
        if !fired_safe_nav
            && match_mode == Mode::Plain
            && scr_ty.is_some_and(|t| !ty_contains_callable(t))
            && ctx.may_fire(&registry::REDUNDANT_BOOL_BRANCH)
        {
            let some_wild = |pat: lang_syntax::syntax::PatternId| {
                matches!(
                    &ast.pattern(pat).value,
                    Pattern::Constructor(p, Some(args))
                        if p.segments.last().is_some_and(|s| s.name.value == "Some")
                            && args.len() == 1
                            && args
                                .first()
                                .is_some_and(|&a| matches!(ast.pattern(a).value, Pattern::Wildcard))
                )
            };
            let bool_lit =
                |expr_id: ExprId| match &ast.expr(unwrap_single_block_expr(ast, expr_id)).value {
                    Expr::Literal(lit) if lit.kind == lang_syntax::syntax::LiteralKind::Bool => {
                        Some(lit.text == "true")
                    }
                    _ => None,
                };
            let is_some_check = if some_wild(a0_pat) && is_ctor_unit_pat(ast, a1_pat, "None") {
                match (bool_lit(a0_body), bool_lit(a1_body)) {
                    (Some(true), Some(false)) => Some(true),
                    (Some(false), Some(true)) => Some(false),
                    _ => None,
                }
            } else if is_ctor_unit_pat(ast, a0_pat, "None") && some_wild(a1_pat) {
                match (bool_lit(a0_body), bool_lit(a1_body)) {
                    (Some(false), Some(true)) => Some(true),
                    (Some(true), Some(false)) => Some(false),
                    _ => None,
                }
            } else {
                None
            };
            if let Some(check_some) = is_some_check {
                let op = if check_some { "!=" } else { "==" };
                let repl = format!("{scr_txt} {op} None");
                ctx.report(
                    &registry::REDUNDANT_BOOL_BRANCH,
                    match_span,
                    format!("`Option` boolean `match` can be written as `{repl}`"),
                )
                .with_fix(Fix {
                    id: format!("redundant_bool_branch:{}:{}", file_id.0, match_span.start),
                    title: format!("Simplify to `{repl}`"),
                    safety: FixSafety::Safe,
                    kind: FixKind::Lint,
                    is_preferred: true,
                    is_organize_imports: false,
                    edits: vec![TextEdit::new(match_span, repl)],
                    delta: None,
                });
            }
        }

        // `match opt { Some(v) -> Ok(v); None -> Err(pure_e) }` → `Option::to_result(opt, pure_e)`
        let mut fired_opt_combinator = false;
        if !fired_safe_nav
            && !is_std
            && matches!(match_mode, Mode::Plain | Mode::Via)
            && ctx.may_fire(&registry::MANUAL_OPTION_COMBINATOR)
        {
            let ok_or_pair = if is_ctor_unit_pat(ast, a1_pat, "None") {
                Some((a0_pat, a0_body, a1_body))
            } else if is_ctor_unit_pat(ast, a0_pat, "None") {
                Some((a1_pat, a1_body, a0_body))
            } else {
                None
            };
            if let Some((some_pat, some_body, none_body)) = ok_or_pair
                && let Some(bound_name) = single_ctor_binding_name(ast, some_pat, "Some")
                && let Expr::Call {
                    callee: ok_c,
                    args: ok_a,
                } = &ast.expr(unwrap_single_block_expr(ast, some_body)).value
                && is_ctor_path_name(ast, *ok_c, "Ok")
                && ok_a.len() == 1
                && let Some(ok_arg) = ok_a.first()
                && ok_arg.name.is_none()
                && ok_arg.mode == Mode::Plain
                && is_path_name(ast, ok_arg.value, &bound_name)
                && let Expr::Call {
                    callee: err_c,
                    args: err_a,
                } = &ast.expr(unwrap_single_block_expr(ast, none_body)).value
                && is_ctor_path_name(ast, *err_c, "Err")
                && err_a.len() == 1
                && let Some(err_arg) = err_a.first()
                && err_arg.name.is_none()
                && err_arg.mode == Mode::Plain
                && is_non_allocating_pure_expr(ast, err_arg.value)
            {
                let err_span = ast.expr(err_arg.value).span;
                let err_txt = src.get(err_span.start..err_span.end).unwrap_or("...");
                let repl = format!("Option::to_result({scr_txt}, {err_txt})");
                let mut report = ctx
                    .report(
                        &registry::MANUAL_OPTION_COMBINATOR,
                        match_span,
                        "manual `Option` to `Result` `match` can use `Option::to_result`",
                    )
                    .with_help(format!("consider `{repl}`"));
                let match_src = src.get(match_span.start..match_span.end).unwrap_or("");
                if !match_src.contains("--") {
                    report = report.with_fix(Fix {
                        id: format!(
                            "manual_option_combinator:{}:{}",
                            file_id.0, match_span.start
                        ),
                        title: format!("Replace with `{repl}`"),
                        safety: FixSafety::Safe,
                        kind: FixKind::Lint,
                        is_preferred: true,
                        is_organize_imports: false,
                        edits: vec![TextEdit::new(match_span, repl)],
                        delta: None,
                    });
                }
                let _ = report;
                fired_opt_combinator = true;
            }
        }

        // `manual_option_combinator`:
        // - `match [via] opt { Some(v) -> Some(expr); None -> None }` -> `Option::map`
        // - `match [via] opt { Some(v) -> f(v); None -> None }` (single call returning `?U`) -> `Option::and_then`
        if !fired_safe_nav
            && !fired_opt_combinator
            && !is_std
            && matches!(match_mode, Mode::Plain | Mode::Via)
            && ctx.may_fire(&registry::MANUAL_OPTION_COMBINATOR)
        {
            let opt_map_pair = if is_ctor_unit_pat(ast, a1_pat, "None")
                && is_ctor_path_name(ast, unwrap_single_block_expr(ast, a1_body), "None")
            {
                Some((a0_pat, a0_body))
            } else if is_ctor_unit_pat(ast, a0_pat, "None")
                && is_ctor_path_name(ast, unwrap_single_block_expr(ast, a0_body), "None")
            {
                Some((a1_pat, a1_body))
            } else {
                None
            };
            if let Some((some_pat, some_body)) = opt_map_pair
                && let Some(bound_name) = single_ctor_binding_name(ast, some_pat, "Some")
            {
                let some_body_expr = unwrap_single_block_expr(ast, some_body);
                if let Expr::Call { callee, args } = &ast.expr(some_body_expr).value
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
                        let cb_param = if match_mode == Mode::Via {
                            format!("via {bound_name}")
                        } else {
                            bound_name.clone()
                        };
                        ctx.report(
                            &registry::MANUAL_OPTION_COMBINATOR,
                            match_span,
                            "manual `Option` mapping `match` can use `Option::map`",
                        )
                        .with_help(format!(
                            "consider `Option::map({scr_txt}, \\{cb_param} -> {inner_txt})`"
                        ));
                    }
                } else if let Expr::Call { callee, .. } = &ast.expr(some_body_expr).value
                    && !is_ctor_path_name(ast, *callee, "Some")
                    && !contains_control_transfer(ast, some_body_expr)
                    && typed
                        .types
                        .get(&ast.expr(some_body_expr).span)
                        .is_some_and(|t| t.is_option(&typed.hir))
                {
                    let body_span = ast.expr(some_body_expr).span;
                    let body_txt = src.get(body_span.start..body_span.end).unwrap_or("...");
                    let cb_param = if match_mode == Mode::Via {
                        format!("via {bound_name}")
                    } else {
                        bound_name.clone()
                    };
                    ctx.report(
                        &registry::MANUAL_OPTION_COMBINATOR,
                        match_span,
                        "manual `Option` chaining `match` can use `Option::and_then`",
                    )
                    .with_help(format!(
                        "consider `Option::and_then({scr_txt}, \\{cb_param} -> {body_txt})`"
                    ));
                }
            }
        }
    }

    // `manual_fallback` (`Result`): `match r { Ok(v) -> v; (Err(_) | _) -> fb }` → `Results::ok(r) ?? fb`
    if !is_std
        && plain_cases.len() == 2
        && plain_cases.iter().all(|(_, g, _)| g.is_none())
        && scr_ty.is_some_and(|t| t.is_result(&typed.hir) && !typed.is_must_consume(t))
        && ctx.may_fire(&registry::MANUAL_FALLBACK)
        && let (Some(&(a0_pat, _, a0_body)), Some(&(a1_pat, _, a1_body))) =
            (plain_cases.first(), plain_cases.get(1))
    {
        let res_fb_body = if is_ctor_name_with_single_binding(
            ast,
            a0_pat,
            "Ok",
            unwrap_single_block_expr(ast, a0_body),
        ) && (is_err_wildcard_pattern(ast, a1_pat)
            || matches!(ast.pattern(a1_pat).value, Pattern::Wildcard))
        {
            Some(a1_body)
        } else if is_err_wildcard_pattern(ast, a0_pat)
            && is_ctor_name_with_single_binding(
                ast,
                a1_pat,
                "Ok",
                unwrap_single_block_expr(ast, a1_body),
            )
        {
            Some(a0_body)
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
                "manual `Result` fallback `match` can use `Result::to_option(...) ?? ...`",
            )
            .with_help(format!(
                "consider `Result::to_option({scr_txt}) ?? {fb_txt}`"
            ));
        }
    }

    // `manual_result_combinator`:
    // - `match [via] r { Ok(v) -> Ok(expr); Err(e) -> Err(e) }` -> `Result::map`
    // - `match [via] r { Ok(v) -> f(v); Err(e) -> Err(e) }` -> `Result::and_then`
    // - `match [via] r { Ok(v) -> Ok(v); Err(e) -> Err(expr) }` -> `Result::map_error`
    // - `match [via] r { Ok(v) -> Some(v); Err(_) | _ -> None }` -> `Result::to_option`
    // - `match [via] r { Ok(_) | _ -> None; Err(e) -> Some(e) }` -> `Result::error`
    if !is_std
        && matches!(match_mode, Mode::Plain | Mode::Via)
        && plain_cases.len() == 2
        && plain_cases.iter().all(|(_, g, _)| g.is_none())
        && scr_ty.is_some_and(|t| t.is_result(&typed.hir) && !typed.is_must_consume(t))
        && ctx.may_fire(&registry::MANUAL_RESULT_COMBINATOR)
        && let (Some(&(a0_pat, _, a0_body)), Some(&(a1_pat, _, a1_body))) =
            (plain_cases.first(), plain_cases.get(1))
    {
        let mut fired_res = false;
        let ok_arm_opt = if is_ctor_identity_arm(ast, a1_pat, a1_body, "Err") {
            Some((a0_pat, a0_body))
        } else if is_ctor_identity_arm(ast, a0_pat, a0_body, "Err") {
            Some((a1_pat, a1_body))
        } else {
            None
        };
        if let Some((ok_pat, ok_body)) = ok_arm_opt
            && let Some(bound_name) = single_ctor_binding_name(ast, ok_pat, "Ok")
        {
            let ok_body_expr = unwrap_single_block_expr(ast, ok_body);
            if let Expr::Call { callee, args } = &ast.expr(ok_body_expr).value
                && is_ctor_path_name(ast, *callee, "Ok")
                && args.len() == 1
                && let Some(arg0) = args.first()
                && arg0.name.is_none()
                && arg0.mode == Mode::Plain
            {
                let inner = arg0.value;
                if !is_path_name(ast, inner, &bound_name) && !contains_control_transfer(ast, inner)
                {
                    let inner_span = ast.expr(inner).span;
                    let inner_txt = src.get(inner_span.start..inner_span.end).unwrap_or("...");
                    let cb_param = if match_mode == Mode::Via {
                        format!("via {bound_name}")
                    } else {
                        bound_name.clone()
                    };
                    let repl = format!("Result::map({scr_txt}, \\{cb_param} -> {inner_txt})");
                    ctx.report(
                        &registry::MANUAL_RESULT_COMBINATOR,
                        match_span,
                        "manual `Result` mapping `match` can use `Result::map`",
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
                    fired_res = true;
                }
            } else if let Expr::Call { callee, .. } = &ast.expr(ok_body_expr).value
                && !is_ctor_path_name(ast, *callee, "Ok")
                && !contains_control_transfer(ast, ok_body_expr)
                && typed
                    .types
                    .get(&ast.expr(ok_body_expr).span)
                    .is_some_and(|t| t.is_result(&typed.hir))
            {
                let body_span = ast.expr(ok_body_expr).span;
                let body_txt = src.get(body_span.start..body_span.end).unwrap_or("...");
                let cb_param = if match_mode == Mode::Via {
                    format!("via {bound_name}")
                } else {
                    bound_name.clone()
                };
                ctx.report(
                    &registry::MANUAL_RESULT_COMBINATOR,
                    match_span,
                    "manual `Result` chaining `match` can use `Result::and_then`",
                )
                .with_help(format!(
                    "consider `Result::and_then({scr_txt}, \\{cb_param} -> {body_txt})`"
                ));
                fired_res = true;
            }
        }

        if !fired_res {
            let err_arm_opt = if is_ctor_identity_arm(ast, a0_pat, a0_body, "Ok") {
                Some((a1_pat, a1_body))
            } else if is_ctor_identity_arm(ast, a1_pat, a1_body, "Ok") {
                Some((a0_pat, a0_body))
            } else {
                None
            };
            if let Some((err_pat, err_body)) = err_arm_opt
                && let Some(bound_name) = single_ctor_binding_name(ast, err_pat, "Err")
                && let Expr::Call { callee, args } =
                    &ast.expr(unwrap_single_block_expr(ast, err_body)).value
                && is_ctor_path_name(ast, *callee, "Err")
                && args.len() == 1
                && let Some(arg0) = args.first()
                && arg0.name.is_none()
                && arg0.mode == Mode::Plain
            {
                let inner = arg0.value;
                if !is_path_name(ast, inner, &bound_name) && !contains_control_transfer(ast, inner)
                {
                    let inner_span = ast.expr(inner).span;
                    let inner_txt = src.get(inner_span.start..inner_span.end).unwrap_or("...");
                    let cb_param = if match_mode == Mode::Via {
                        format!("via {bound_name}")
                    } else {
                        bound_name.clone()
                    };
                    let repl = format!("Result::map_error({scr_txt}, \\{cb_param} -> {inner_txt})");
                    ctx.report(
                        &registry::MANUAL_RESULT_COMBINATOR,
                        match_span,
                        "manual `Result` error-mapping `match` can use `Result::map_error`",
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
                    fired_res = true;
                }
            }
        }

        if !fired_res {
            let is_some_of = |pat: lang_syntax::syntax::PatternId, body: ExprId, ctor: &str| {
                let Some(bound) = single_ctor_binding_name(ast, pat, ctor) else {
                    return false;
                };
                matches!(
                    &ast.expr(unwrap_single_block_expr(ast, body)).value,
                    Expr::Call { callee, args }
                        if is_ctor_path_name(ast, *callee, "Some")
                            && args.len() == 1
                            && args.first().is_some_and(|a| {
                                a.name.is_none()
                                    && a.mode == Mode::Plain
                                    && is_path_name(ast, a.value, &bound)
                            })
                )
            };
            let is_wildcard_none = |pat: lang_syntax::syntax::PatternId,
                                    body: ExprId,
                                    ctor: &str| {
                let pat_matches = match &ast.pattern(pat).value {
                    Pattern::Wildcard => true,
                    Pattern::Constructor(p, Some(inner))
                        if p.segments.last().is_some_and(|s| s.name.value == ctor) =>
                    {
                        matches!(
                            inner.as_slice(),
                            [single] if matches!(ast.pattern(*single).value, Pattern::Wildcard)
                        )
                    }
                    _ => false,
                };
                pat_matches && is_ctor_path_name(ast, unwrap_single_block_expr(ast, body), "None")
            };
            let opt_helper = if (is_some_of(a0_pat, a0_body, "Ok")
                && is_wildcard_none(a1_pat, a1_body, "Err"))
                || (is_some_of(a1_pat, a1_body, "Ok") && is_wildcard_none(a0_pat, a0_body, "Err"))
            {
                Some("Result::to_option")
            } else if (is_some_of(a0_pat, a0_body, "Err")
                && is_wildcard_none(a1_pat, a1_body, "Ok"))
                || (is_some_of(a1_pat, a1_body, "Err") && is_wildcard_none(a0_pat, a0_body, "Ok"))
            {
                Some("Result::error")
            } else {
                None
            };
            if let Some(helper) = opt_helper {
                let repl = format!("{helper}({scr_txt})");
                let mut report = ctx
                    .report(
                        &registry::MANUAL_RESULT_COMBINATOR,
                        match_span,
                        format!("manual `Result` to `Option` `match` can use `{helper}`"),
                    )
                    .with_help(format!("consider `{repl}`"));
                let match_src = src.get(match_span.start..match_span.end).unwrap_or("");
                if !match_src.contains("--") {
                    report = report.with_fix(Fix {
                        id: format!(
                            "manual_result_combinator:{}:{}",
                            file_id.0, match_span.start
                        ),
                        title: format!("Replace with `{repl}`"),
                        safety: FixSafety::Safe,
                        kind: FixKind::Lint,
                        is_preferred: true,
                        is_organize_imports: false,
                        edits: vec![TextEdit::new(match_span, repl)],
                        delta: None,
                    });
                }
                let _ = report;
            }
        }
    }

    // `nested_match_to_tuple` (Pedantic): direct nested `match b` inside arm of `match a`
    if match_mode == Mode::Plain && ctx.may_fire(&registry::NESTED_MATCH_TO_TUPLE) {
        for &(arm_pat, _, arm_body) in &plain_cases {
            let body = unwrap_single_block_expr(ast, arm_body);
            if let Expr::Match {
                is_meta: false,
                mode: Mode::Plain,
                value: inner_scrut,
                ..
            } = &ast.expr(body).value
                && is_pure_syntactic(ast, *inner_scrut)
            {
                let mut bound = std::collections::HashSet::new();
                collect_pattern_binding_names(ast, arm_pat, &mut bound);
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

    // `manual_propagation`: `Result` (`Ok(v)/Ok(())/Ok(_)` + `Err(e) -> return Err(e)`)
    // and `Option` (`Some(v) -> v` + `None -> return None`, only in `?T`-returning fns).
    if match_mode == Mode::Plain
        && ctx.may_fire(&registry::MANUAL_PROPAGATION)
        && let Some(kind) =
            classify_manual_propagation(typed, ast, scrutinee, arms, flags.in_option_fn)
    {
        let msg = match kind {
            ManualPropagationKind::Result => {
                "trivial `Result` propagation `match` can use prefix `^`"
            }
            ManualPropagationKind::Option => {
                "trivial `Option` propagation `match` can use prefix `^`"
            }
        };
        // `^` consumes the whole postfix chain. Keep any projection, call
        // or index on the matched payload outside the suggested operand.
        let mut replacement = if ast.is_grouped(scrutinee)
            || matches!(
                ast.expr(scrutinee).value,
                Expr::Path(_)
                    | Expr::Call { .. }
                    | Expr::Member { .. }
                    | Expr::Raw { .. }
                    | Expr::Index { .. }
                    | Expr::Unary { .. }
                    | Expr::Meta(_)
            ) {
            format!("^{scr_txt}")
        } else {
            format!("^({scr_txt})")
        };
        if flags.postfix_base {
            replacement = format!("({replacement})");
        }
        let finding = ctx
            .report(&registry::MANUAL_PROPAGATION, match_span, msg)
            .with_help(format!("consider replacing with `{replacement}`"));
        let payload = scr_ty.and_then(|ty| match kind {
            ManualPropagationKind::Result if flags.in_fallible_fn => {
                ty.as_result(&typed.hir).map(|(value, _)| value)
            }
            ManualPropagationKind::Option if flags.in_option_fn => ty.as_option(&typed.hir),
            _ => None,
        });
        if !flags.in_meta_context
            && let (Some(source), Some(payload)) = (scr_ty, payload)
            && typed.types.get(&match_span) == Some(payload)
            && typed.is_writable(source) == Some(false)
            && !typed.is_must_consume(source)
            && plain_cases.iter().all(|(pattern, _, _)| {
                !matches!(&ast.pattern(*pattern).value,
                    Pattern::Constructor(_, Some(items)) if items.iter().any(|item|
                        matches!(&ast.pattern(*item).value, Pattern::Binding(storage, _) if !storage.is_plain())))
            })
            && src.get(match_span.start..match_span.end).is_some_and(|text| !text.contains("--"))
        {
            finding.with_fix(Fix {
                id: format!("manual_propagation:{}:{}", file_id.0, match_span.start),
                title: "Propagate with `^`".into(),
                safety: FixSafety::Safe,
                kind: FixKind::Lint,
                is_preferred: true,
                is_organize_imports: false,
                edits: vec![TextEdit::new(match_span, replacement)],
                delta: None,
            });
        }
    }

    // `match v { UnitCtor -> true; _ -> false }` → `v == UnitCtor` (and flipped → `v != UnitCtor`)
    if match_mode == Mode::Plain
        && plain_cases.len() == 2
        && plain_cases.iter().all(|(_, g, _)| g.is_none())
        && scr_ty.is_some_and(|t| {
            matches!(t.erased_base(), Ty::Adt(_))
                && !t.is_option(&typed.hir)
                && !typed.is_must_consume(t)
                && !ty_contains_callable(t)
        })
        && ctx.may_fire(&registry::REDUNDANT_BOOL_BRANCH)
        && let (Some(&(a0_pat, _, a0_body)), Some(&(a1_pat, _, a1_body))) =
            (plain_cases.first(), plain_cases.get(1))
        && matches!(ast.pattern(a1_pat).value, Pattern::Wildcard)
        && let Pattern::Constructor(ctor_p, None) = &ast.pattern(a0_pat).value
    {
        let bool_lit =
            |expr_id: ExprId| match &ast.expr(unwrap_single_block_expr(ast, expr_id)).value {
                Expr::Literal(lit) if lit.kind == lang_syntax::syntax::LiteralKind::Bool => {
                    Some(lit.text == "true")
                }
                _ => None,
            };
        let eq_op = match (bool_lit(a0_body), bool_lit(a1_body)) {
            (Some(true), Some(false)) => Some("=="),
            (Some(false), Some(true)) => Some("!="),
            _ => None,
        };
        if let Some(op) = eq_op
            && let Some(ctor_txt) = src.get(ctor_p.span.start..ctor_p.span.end)
        {
            let repl = format!("{scr_txt} {op} {ctor_txt}");
            ctx.report(
                &registry::REDUNDANT_BOOL_BRANCH,
                match_span,
                format!("unit-variant boolean `match` can be written as `{repl}`"),
            )
            .with_fix(Fix {
                id: format!("redundant_bool_branch:{}:{}", file_id.0, match_span.start),
                title: format!("Simplify to `{repl}`"),
                safety: FixSafety::Safe,
                kind: FixKind::Lint,
                is_preferred: true,
                is_organize_imports: false,
                edits: vec![TextEdit::new(match_span, repl)],
                delta: None,
            });
        }
    }

    // `identical_branches` across adjacent match arms (when neither binds new names).
    if plain_cases.len() >= 2 && ctx.may_fire(&registry::IDENTICAL_BRANCHES) {
        let mut seen: Vec<(Span, &str)> = Vec::new();
        for &(arm_pat, arm_guard, arm_body) in &plain_cases {
            if arm_guard.is_some() || pattern_has_bindings(ast, arm_pat) {
                continue;
            }
            let b_span = ast.expr(arm_body).span;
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

fn ty_contains_callable(ty: &Ty) -> bool {
    match ty {
        Ty::Callable(_) => true,
        Ty::Refined(inner, _) => ty_contains_callable(inner),
        Ty::Array(m) => ty_contains_callable(&m.ty),
        Ty::Map(k, v) => ty_contains_callable(k) || ty_contains_callable(&v.ty),
        Ty::Set(e) => ty_contains_callable(e),
        Ty::Tuple(items) => items.iter().any(|m| ty_contains_callable(&m.ty)),
        Ty::Record(fields, _) => fields.values().any(|m| ty_contains_callable(&m.ty)),
        Ty::Adt(adt) => adt.arguments.iter().any(|arg| match arg {
            lang_ty::GenericValue::Type(t) => ty_contains_callable(t),
            _ => false,
        }),
        _ => false,
    }
}

fn is_non_allocating_pure_expr(ast: &Ast, expr_id: ExprId) -> bool {
    match &ast.expr(expr_id).value {
        Expr::Literal(_) | Expr::Unit | Expr::Path(_) => true,
        Expr::Unary { op, value } if matches!(op.value.as_str(), "-" | "!" | "~") => {
            is_non_allocating_pure_expr(ast, *value)
        }
        _ => false,
    }
}
