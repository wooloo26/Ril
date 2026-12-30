use lang_source::span::Span;
use lang_syntax::syntax::{
    Ast, Expr, ExprId, GuardArm, MatchArm, Mode, Pattern, StmtKind, StringPart, Transfer,
};
use lang_ty::{Ty, TypedProgram};

use crate::{
    LintContext,
    passes::util::{TypedEnv, collect_direct_recur_jumps},
    registry,
};

use super::super::util::{is_zero_int, unwrap_refined_ty, unwrap_single_block_expr};
use super::{
    RecurLoopCtx, is_array_push_callee, is_low_layer_array_stdlib, is_path_to_def, is_var_plus_one,
    len_of_expr_mode,
};

pub(super) fn check_manual_array_extend_for(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    file_path: &str,
    expr_id: ExprId,
) -> bool {
    let TypedEnv {
        typed, ast, src, ..
    } = env;
    if is_low_layer_array_stdlib(file_path) {
        return false;
    }
    let spanned = ast.expr(expr_id);
    let loop_span = spanned.span;
    let Expr::For {
        is_meta: false,
        source,
        mode: Mode::Plain,
        pattern,
        state: None,
        spec,
        body,
        exit: None,
        ..
    } = &spanned.value
    else {
        return false;
    };
    if !spec.invariants.is_empty() || !spec.helpers.is_empty() {
        return false;
    }
    let pat_id = match &ast.pattern(*pattern).value {
        Pattern::Typed { pattern, .. } => *pattern,
        _ => *pattern,
    };
    if let Pattern::Binding(st, elem_name) = &ast.pattern(pat_id).value
        && st.mode == Mode::Plain
        && let Some(elem_def) = typed
            .hir
            .resolve(elem_name.span)
            .and_then(|r| r.definition())
        && let push_e = unwrap_single_block_expr(ast, *body)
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
        && is_path_to_def(typed, ast, elem_arg.value, elem_def)
    {
        let src_span = ast.expr(*source).span;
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
        let src_txt = src.get(src_span.start..src_span.end).unwrap_or("src");
        let dst_txt = src.get(dst_span.start..dst_span.end).unwrap_or("dst");
        if src_plain_array && dst_plain_array && src_txt.trim() != dst_txt.trim() {
            ctx.report(
                &registry::MANUAL_ARRAY_EXTEND,
                loop_span,
                format!(
                    "`for` loop appending every element of `{src_txt}` into `{dst_txt}` can use `Array::extend`"
                ),
            )
            .with_help(format!("use `Array::extend(mut {dst_txt}, {src_txt})`"));
            return true;
        }
    }
    false
}

pub(super) fn check_manual_array_copy_for(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    file_path: &str,
    expr_id: ExprId,
    want_array_extend: bool,
    want_array_slice: bool,
) -> bool {
    let TypedEnv {
        typed, ast, src, ..
    } = env;
    if is_low_layer_array_stdlib(file_path) {
        return false;
    }
    let spanned = ast.expr(expr_id);
    let loop_span = spanned.span;
    let Expr::For {
        is_meta: false,
        source,
        mode: Mode::Plain,
        pattern,
        state: None,
        spec,
        body,
        exit: None,
        ..
    } = &spanned.value
    else {
        return false;
    };
    if !spec.invariants.is_empty() || !spec.helpers.is_empty() {
        return false;
    }
    let Expr::Range {
        start: Some(lo_expr),
        end: Some(hi_expr),
        inclusive: false,
    } = &ast.expr(*source).value
    else {
        return false;
    };
    let pat_id = match &ast.pattern(*pattern).value {
        Pattern::Typed { pattern, .. } => *pattern,
        _ => *pattern,
    };
    let Pattern::Binding(st, idx_name) = &ast.pattern(pat_id).value else {
        return false;
    };
    if st.mode != Mode::Plain {
        return false;
    }
    let Some(idx_def) = typed
        .hir
        .resolve(idx_name.span)
        .and_then(|r| r.definition())
    else {
        return false;
    };
    let push_e = unwrap_single_block_expr(ast, *body);
    let Expr::Call {
        callee: push_callee,
        args: push_args,
    } = &ast.expr(push_e).value
    else {
        return false;
    };
    if !is_array_push_callee(typed, ast, *push_callee) || push_args.len() != 2 {
        return false;
    }
    let (Some(dst_arg), Some(elem_arg)) = (push_args.first(), push_args.get(1)) else {
        return false;
    };
    if dst_arg.name.is_none()
        && dst_arg.mode == Mode::Mut
        && elem_arg.name.is_none()
        && elem_arg.mode == Mode::Plain
        && let Expr::Index {
            base: src_expr,
            index: idx_expr,
            safe: false,
        } = &ast.expr(elem_arg.value).value
        && is_path_to_def(typed, ast, *idx_expr, idx_def)
    {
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
        if src_plain_array && dst_plain_array {
            let dst_txt = src.get(dst_span.start..dst_span.end).unwrap_or("dst");
            let src_txt = src.get(src_span.start..src_span.end).unwrap_or("src");
            if dst_txt.trim() == src_txt.trim() {
                return false;
            }
            let lo_is_zero = is_zero_int(ast, *lo_expr);
            let hi_src_len_mode = len_of_expr_mode(typed, ast, src, *hi_expr, *src_expr);
            if lo_is_zero && let Some(src_mode) = hi_src_len_mode {
                if want_array_extend {
                    let src_arg = match src_mode.as_str() {
                        Some(m) => format!("{m} {src_txt}"),
                        None => src_txt.to_owned(),
                    };
                    ctx.report(
                        &registry::MANUAL_ARRAY_EXTEND,
                        loop_span,
                        "manual `for` loop pushing every element into an array can use `Array::extend`",
                    )
                    .with_help(format!("consider `Array::extend(mut {dst_txt}, {src_arg})`"));
                    return true;
                }
            } else if want_array_slice {
                let lo_span = ast.expr(*lo_expr).span;
                let hi_span = ast.expr(*hi_expr).span;
                let lo_txt = src.get(lo_span.start..lo_span.end).unwrap_or("lo");
                let hi_txt = src.get(hi_span.start..hi_span.end).unwrap_or("hi");
                ctx.report(
                    &registry::MANUAL_ARRAY_SLICE,
                    loop_span,
                    "manual `for` loop copying a contiguous subrange can use array slicing",
                )
                .with_help(format!(
                    "consider `{src_txt}[{lo_txt}..{hi_txt}]` or `Array::extend(mut {dst_txt}, {src_txt}[{lo_txt}..{hi_txt}])`"
                ));
                return true;
            }
        }
    }
    false
}

pub(super) fn check_manual_array_copy_loop(
    ctx: &mut LintContext<'_>,
    loop_ctx: &RecurLoopCtx<'_>,
    want_array_extend: bool,
    want_array_slice: bool,
) -> bool {
    let RecurLoopCtx {
        env: TypedEnv {
            typed, ast, src, ..
        },
        file_path,
        loop_span,
        inits,
        body,
        exit,
        ..
    } = *loop_ctx;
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
                ) {
                    Some((lo.value.as_str(), lo_def, Some(hi_def), body))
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
    reported_array_copy_loop
}

pub(in crate::passes::typed) fn check_recur_string_accum(
    ctx: &mut LintContext<'_>,
    typed: &TypedProgram,
    ast: &Ast,
    src: &str,
    _loop_span: Span,
    inits: &[lang_syntax::syntax::LoopInit],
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
                        "use `let mut b = String::Builder::create()`, `String::Builder::push(mut b, ...)`, and `String::Builder::finish(ref b)`",
                    );
                    return;
                }
            }
        }
    }
}

pub(in crate::passes::typed) fn check_recur_array_concat(
    ctx: &mut LintContext<'_>,
    typed: &TypedProgram,
    ast: &Ast,
    src: &str,
    inits: &[lang_syntax::syntax::LoopInit],
    body: ExprId,
) {
    if !ctx.may_fire(&registry::ARRAY_CONCAT_IN_LOOP) {
        return;
    }
    let mut arr_slots: Vec<(usize, String)> = Vec::new();
    for (idx, init) in inits.iter().enumerate() {
        let pat_span = ast.pattern(init.pattern).span;
        let val_span = ast.expr(init.value).span;
        let is_arr = typed
            .types
            .get(&val_span)
            .or_else(|| typed.types.get(&pat_span))
            .map(unwrap_refined_ty)
            .is_some_and(|t| matches!(t, Ty::Array(..)));
        if let Pattern::Binding(_, name) = &ast.pattern(init.pattern).value
            && is_arr
        {
            arr_slots.push((idx, name.value.clone()));
        }
    }
    if arr_slots.is_empty() {
        return;
    }
    let mut jumps: Vec<ExprId> = Vec::new();
    collect_direct_recur_jumps(ast, body, &mut jumps);
    for jump_id in jumps {
        let Expr::RecurJump { args } = &ast.expr(jump_id).value else {
            continue;
        };
        for (slot_idx, slot_name) in &arr_slots {
            let arg_expr = args
                .iter()
                .find(|a| a.name.as_ref().is_some_and(|n| n.value == *slot_name))
                .or_else(|| args.get(*slot_idx).filter(|a| a.name.is_none()))
                .map(|a| a.value);
            let Some(val_id) = arg_expr else {
                continue;
            };
            if crate::passes::typed::exprs::is_array_concat_of_place(
                typed, ast, val_id, slot_name, src,
            ) {
                ctx.report(
                    &registry::ARRAY_CONCAT_IN_LOOP,
                    ast.expr(val_id).span,
                    format!(
                        "repeated `Array::concat` on `recur` accumulator `{slot_name}` is O(n²)"
                    ),
                )
                .with_help("use `let mut` with `Array::push` or `Array::extend` instead");
                return;
            }
        }
    }
}

fn collect_for_step_exprs(ast: &Ast, expr_id: ExprId, out: &mut Vec<ExprId>) {
    fn collect_direct_continues(ast: &Ast, expr_id: ExprId, out: &mut Vec<ExprId>) {
        match &ast.expr(expr_id).value {
            Expr::Transfer {
                kind: Transfer::Continue,
                value: Some(v),
            } => out.push(*v),
            Expr::For { .. } | Expr::Loop { .. } | Expr::Closure { .. } => {}
            Expr::Block { statements, .. } => {
                for &s in statements {
                    match &ast.stmt(s).value.kind {
                        StmtKind::Expr(e) => collect_direct_continues(ast, *e, out),
                        StmtKind::Binding(b) => {
                            if let Some(v) = b.value {
                                collect_direct_continues(ast, v, out);
                            }
                            if let Some(fb) = b.fallback {
                                collect_direct_continues(ast, fb, out);
                            }
                        }
                        _ => {}
                    }
                }
            }
            Expr::If { yes, no, .. } => {
                collect_direct_continues(ast, *yes, out);
                if let Some(n) = no {
                    collect_direct_continues(ast, *n, out);
                }
            }
            Expr::Match { arms, .. } => {
                for arm in arms {
                    if let MatchArm::Case { body, .. } = arm {
                        collect_direct_continues(ast, *body, out);
                    }
                }
            }
            Expr::GuardMatch { arms, .. } => {
                for arm in arms {
                    match arm {
                        GuardArm::Cond { body, .. } | GuardArm::Wildcard(body) => {
                            collect_direct_continues(ast, *body, out);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    fn collect_tails(ast: &Ast, expr_id: ExprId, out: &mut Vec<ExprId>) {
        match &ast.expr(expr_id).value {
            Expr::Block { statements, .. } => {
                if let Some(&last) = statements.last()
                    && let StmtKind::Expr(tail) = ast.stmt(last).value.kind
                {
                    collect_tails(ast, tail, out);
                }
            }
            Expr::If { yes, no, .. } => {
                collect_tails(ast, *yes, out);
                if let Some(n) = no {
                    collect_tails(ast, *n, out);
                }
            }
            Expr::Match { arms, .. } => {
                for arm in arms {
                    if let MatchArm::Case { body, .. } = arm {
                        collect_tails(ast, *body, out);
                    }
                }
            }
            Expr::GuardMatch { arms, .. } => {
                for arm in arms {
                    match arm {
                        GuardArm::Cond { body, .. } | GuardArm::Wildcard(body) => {
                            collect_tails(ast, *body, out);
                        }
                    }
                }
            }
            Expr::Transfer { .. } => {}
            _ => out.push(expr_id),
        }
    }

    collect_tails(ast, expr_id, out);
    collect_direct_continues(ast, expr_id, out);
}

pub(in crate::passes::typed) fn check_for_string_accum(
    ctx: &mut LintContext<'_>,
    typed: &TypedProgram,
    ast: &Ast,
    src: &str,
    state: &lang_syntax::syntax::LoopInit,
    body: ExprId,
) {
    if !ctx.may_fire(&registry::STRING_CONCAT_IN_LOOP) {
        return;
    }
    let pat_id = match &ast.pattern(state.pattern).value {
        Pattern::Typed { pattern, .. } => *pattern,
        _ => state.pattern,
    };
    let Pattern::Binding(_, name) = &ast.pattern(pat_id).value else {
        return;
    };
    let val_span = ast.expr(state.value).span;
    let pat_span = ast.pattern(state.pattern).span;
    let is_str = typed
        .types
        .get(&val_span)
        .or_else(|| typed.types.get(&pat_span))
        .map(unwrap_refined_ty)
        .is_some_and(|t| matches!(t, Ty::Str));
    if !is_str {
        return;
    }
    let slot_name = name.value.as_str();
    let mut step_exprs = Vec::new();
    collect_for_step_exprs(ast, body, &mut step_exprs);
    for val_id in step_exprs {
        if let Expr::Interpolated(parts) = &ast.expr(val_id).value {
            let refs_slot = parts.iter().any(|p| {
                matches!(
                    p,
                    StringPart::Interpolation(e)
                        if src
                            .get(ast.expr(*e).span.start..ast.expr(*e).span.end)
                            .map(str::trim)
                            == Some(slot_name)
                )
            });
            if refs_slot {
                ctx.report(
                    &registry::STRING_CONCAT_IN_LOOP,
                    ast.expr(val_id).span,
                    format!(
                        "repeated string interpolation on `for` accumulator `{slot_name}` is O(n²)"
                    ),
                )
                .with_help(
                    "use `let mut b = String::Builder::create()`, `String::Builder::push(mut b, ...)`, and `String::Builder::finish(ref b)`",
                );
                return;
            }
        }
    }
}

pub(in crate::passes::typed) fn check_for_array_concat(
    ctx: &mut LintContext<'_>,
    typed: &TypedProgram,
    ast: &Ast,
    src: &str,
    state: &lang_syntax::syntax::LoopInit,
    body: ExprId,
) {
    if !ctx.may_fire(&registry::ARRAY_CONCAT_IN_LOOP) {
        return;
    }
    let pat_id = match &ast.pattern(state.pattern).value {
        Pattern::Typed { pattern, .. } => *pattern,
        _ => state.pattern,
    };
    let Pattern::Binding(_, name) = &ast.pattern(pat_id).value else {
        return;
    };
    let val_span = ast.expr(state.value).span;
    let pat_span = ast.pattern(state.pattern).span;
    let is_arr = typed
        .types
        .get(&val_span)
        .or_else(|| typed.types.get(&pat_span))
        .map(unwrap_refined_ty)
        .is_some_and(|t| matches!(t, Ty::Array(..)));
    if !is_arr {
        return;
    }
    let slot_name = name.value.as_str();
    let mut step_exprs = Vec::new();
    collect_for_step_exprs(ast, body, &mut step_exprs);
    for val_id in step_exprs {
        if crate::passes::typed::exprs::is_array_concat_of_place(typed, ast, val_id, slot_name, src)
        {
            ctx.report(
                &registry::ARRAY_CONCAT_IN_LOOP,
                ast.expr(val_id).span,
                format!("repeated `Array::concat` on `for` accumulator `{slot_name}` is O(n²)"),
            )
            .with_help("use `let mut` with `Array::push` or `Array::extend` instead");
            return;
        }
    }
}
