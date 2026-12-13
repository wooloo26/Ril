use lang_hir::{DefinitionId, Intrinsic};
use lang_source::{
    fix::{Fix, FixKind, FixSafety, TextEdit},
    span::Span,
};
use lang_syntax::syntax::{Ast, Expr, ExprId, Mode, Pattern, StmtId, StmtKind, StringPart};
use lang_ty::{Ty, TypedProgram};

use crate::{
    LintContext,
    passes::util::{TypedEnv, collect_direct_recur_jumps},
    registry,
};

use super::util::{is_one_int, is_zero_int, unwrap_refined_ty, unwrap_single_block_expr};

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

pub(super) fn check_recur_lints(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    file_path: &str,
    expr_id: ExprId,
) {
    let TypedEnv {
        typed,
        file_id,
        ast,
        src,
    } = env;
    let spanned = ast.expr(expr_id);
    let loop_span = spanned.span;
    let Expr::RecurLoop {
        inits,
        spec,
        body,
        exit,
        ..
    } = &spanned.value
    else {
        return;
    };
    let body = *body;
    let exit = *exit;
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
            Expr::Derive { base, body, .. } => {
                collect_jumps(typed, ast, *base, out);
                collect_jumps(typed, ast, *body, out);
            }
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
                if *is_meta && let Some(&branch) = typed.staging.meta_if_decisions.get(&node.span) {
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
                    && let Some(&chosen) = typed.staging.meta_match_decisions.get(&node.span)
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
                    && let Some(&chosen) = typed.staging.meta_match_decisions.get(&node.span)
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
        enum SingleCursorBody {
            /// Single `if lo < hi { yes } [else { no }]`
            TopIf {
                cond: ExprId,
                yes: ExprId,
                no: Option<ExprId>,
                outer_span: Span,
                can_fix: bool,
            },
            /// Two-statement block `[if lo < hi { <never> }; exit_expr]`
            IfThenExit { cond: ExprId },
            /// Early-exit guard `[if lo >= hi { return/exit }; rest...]`
            EarlyExit { cond_op_negated: bool, cond: ExprId },
        }

        let body_shape = match &ast.expr(body).value {
            Expr::Block {
                statements,
                helpers,
            } if helpers.is_empty() && statements.len() == 2 => {
                if let (Some(&s0), Some(&s1)) = (statements.first(), statements.get(1))
                    && let StmtKind::Expr(e0) = ast.stmt(s0).value.kind
                    && let StmtKind::Expr(_) = ast.stmt(s1).value.kind
                    && let Expr::If {
                        is_meta: false,
                        condition,
                        yes,
                        no: None,
                    } = &ast.expr(e0).value
                    && let Some(cond) = condition.as_single_expr()
                {
                    if typed.types.get(&ast.expr(*yes).span) == Some(&Ty::Never) {
                        Some(SingleCursorBody::IfThenExit { cond })
                    } else {
                        None
                    }
                } else {
                    None
                }
            }
            Expr::Block {
                statements,
                helpers,
            } if helpers.is_empty() && statements.len() >= 2 => {
                if let Some(&s0) = statements.first()
                    && let StmtKind::Expr(e0) = ast.stmt(s0).value.kind
                    && let Expr::If {
                        is_meta: false,
                        condition,
                        yes,
                        no: None,
                    } = &ast.expr(e0).value
                    && let Some(cond) = condition.as_single_expr()
                    && typed.types.get(&ast.expr(*yes).span) == Some(&Ty::Never)
                {
                    Some(SingleCursorBody::EarlyExit {
                        cond_op_negated: true,
                        cond,
                    })
                } else {
                    None
                }
            }
            _ => None,
        }
        .or_else(|| {
            let top = unwrap_single_block_expr(ast, body);
            if let Expr::If {
                is_meta: false,
                condition,
                yes,
                no,
            } = &ast.expr(top).value
                && let Some(cond) = condition.as_single_expr()
                && (no.is_some()
                    || matches!(
                        typed.types.get(&ast.expr(*yes).span),
                        Some(Ty::Never | Ty::Unit)
                    ))
            {
                Some(SingleCursorBody::TopIf {
                    cond,
                    yes: *yes,
                    no: *no,
                    outer_span: ast.expr(body).span,
                    can_fix: no.is_some()
                        || typed.types.get(&ast.expr(*yes).span) == Some(&Ty::Never),
                })
            } else {
                None
            }
        });

        if let Some(shape) = body_shape {
            let (cond_expr, negated_guard) = match &shape {
                SingleCursorBody::TopIf { cond, .. }
                | SingleCursorBody::IfThenExit { cond, .. } => (*cond, false),
                SingleCursorBody::EarlyExit {
                    cond,
                    cond_op_negated,
                } => (*cond, *cond_op_negated),
            };
            let (cmp_op, cmp_left, cmp_right) = match &ast.expr(cond_expr).value {
                Expr::Binary { op, left, right } => {
                    (Some(op.value.as_str()), Some(*left), Some(*right))
                }
                _ => (None, None, None),
            };

            if let (Some(op_str), Some(left), Some(right)) = (cmp_op, cmp_left, cmp_right) {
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
                    let Pattern::RangeBind { lo, hi, inclusive } = &ast.pattern(pat_id).value
                    else {
                        continue;
                    };
                    let expected_op = match (negated_guard, *inclusive) {
                        (false, true) => "<=",
                        (false, false) => "<",
                        (true, true) => ">",
                        (true, false) => ">=",
                    };
                    if op_str != expected_op {
                        continue;
                    }
                    let (Some(lo_def), Some(hi_def)) = (
                        typed.hir.resolve(lo.span).and_then(|r| r.definition()),
                        typed.hir.resolve(hi.span).and_then(|r| r.definition()),
                    ) else {
                        continue;
                    };
                    if !is_path_to_def(typed, ast, left, lo_def)
                        || !is_path_to_def(typed, ast, right, hi_def)
                    {
                        continue;
                    }

                    // Verify `hi` is never changed on any jump and record excluded jump-end spans.
                    let mut excluded_hi_spans: std::collections::HashSet<Span> =
                        std::collections::HashSet::new();
                    let mut jump_edits: Vec<(Span, String)> = Vec::new();
                    let mut hi_invariant = true;
                    let mut all_jumps_fixable = true;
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
                                    all_jumps_fixable = false;
                                } else {
                                    hi_invariant = false;
                                    break;
                                }
                            }
                        } else if let Some(slot_arg) = args.get(slot_idx)
                            && let Expr::Range {
                                start: Some(start_expr),
                                end: Some(end_expr),
                                inclusive: jump_inc,
                            } = &ast.expr(slot_arg.value).value
                            && *jump_inc == *inclusive
                            && let Expr::Path(p) = &ast.expr(*end_expr).value
                            && typed.hir.resolve(p.span).and_then(|r| r.definition())
                                == Some(hi_def)
                        {
                            excluded_hi_spans.insert(p.span);
                            let arg_span = ast.expr(slot_arg.value).span;
                            let start_span = ast.expr(*start_expr).span;
                            if let Some(start_txt) =
                                src.get(start_span.start..start_span.end).map(str::trim)
                            {
                                let cleaned = start_txt
                                    .strip_prefix('(')
                                    .and_then(|s| s.strip_suffix(')'))
                                    .filter(|inner| !inner.contains('(') && !inner.contains(')'))
                                    .unwrap_or(start_txt);
                                jump_edits.push((arg_span, cleaned.to_owned()));
                            } else {
                                all_jumps_fixable = false;
                            }
                        } else {
                            hi_invariant = false;
                            break;
                        }
                    }
                    if !hi_invariant {
                        continue;
                    }

                    // Verify `hi` is never referenced anywhere in body/spec outside excluded spans.
                    let cond_hi_span = ast.expr(right).span;
                    excluded_hi_spans.insert(cond_hi_span);
                    let body_refs_hi = typed
                        .hir
                        .references_within(ast.expr(body).span)
                        .any(|(sp, def)| def == hi_def && !excluded_hi_spans.contains(&sp));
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
                    if body_refs_hi || inv_refs_hi || helper_refs_hi {
                        continue;
                    }

                    let dots = if *inclusive { "..=" } else { ".." };
                    let mut builder = ctx
                        .report(
                            &registry::RECUR_SINGLE_CURSOR,
                            ast.pattern(init.pattern).span,
                            format!(
                                "two-endpoint range `{}{dots}{}` has invariant upper bound `{}` and can use single-cursor `as {}`",
                                lo.value, hi.value, hi.value, lo.value
                            ),
                        )
                        .with_help(format!(
                            "rewrite to `recur ... as {}` and remove the outer guard on `{}`",
                            lo.value, hi.value
                        ));

                    // Safe autofix for clean TopIf form without comments in stripped region
                    if all_jumps_fixable
                        && let SingleCursorBody::TopIf {
                            yes,
                            no,
                            outer_span,
                            can_fix: true,
                            ..
                        } = &shape
                        && let Some(full_loop_txt) = src.get(outer_span.start..outer_span.end)
                        && !full_loop_txt.contains("--")
                        && let Some(yes_txt) =
                            src.get(ast.expr(*yes).span.start..ast.expr(*yes).span.end)
                    {
                        // Rewrite jumps inside `yes_txt` relative to yes_span.start
                        let yes_span = ast.expr(*yes).span;
                        let mut rewritten_yes = yes_txt.to_owned();
                        let mut rel_edits: Vec<(usize, usize, String)> = jump_edits
                            .iter()
                            .filter(|(sp, _)| sp.start >= yes_span.start && sp.end <= yes_span.end)
                            .map(|(sp, repl)| {
                                (
                                    sp.start - yes_span.start,
                                    sp.end - yes_span.start,
                                    repl.clone(),
                                )
                            })
                            .collect();
                        rel_edits.sort_by_key(|b| std::cmp::Reverse((b.0, b.1)));
                        for (s, e, r) in rel_edits {
                            if e <= rewritten_yes.len() {
                                rewritten_yes.replace_range(s..e, &r);
                            }
                        }
                        let new_body = if let Some(no_id) = no
                            && let Some(no_txt) =
                                src.get(ast.expr(*no_id).span.start..ast.expr(*no_id).span.end)
                        {
                            format!("{rewritten_yes} else {no_txt}")
                        } else {
                            rewritten_yes
                        };
                        let pat_span = ast.pattern(pat_id).span;
                        builder = builder.with_fix(Fix {
                            id: format!("recur_single_cursor:{}:{}", file_id.0, pat_span.start),
                            title: format!("Rewrite to single-cursor `as {}`", lo.value),
                            safety: FixSafety::Safe,
                            kind: FixKind::Lint,
                            is_preferred: true,
                            is_organize_imports: false,
                            edits: vec![
                                TextEdit::new(pat_span, lo.value.clone()),
                                TextEdit::new(*outer_span, new_body),
                            ],
                            delta: None,
                        });
                    }
                    let _ = builder;
                    break;
                }
            }
        }
    }

    // 7. `recur_named_partial_update`
    if want_named_partial && inits.len() >= 3 && !jumps.is_empty() {
        enum SlotIdentity {
            Single(DefinitionId, String),
            Range {
                lo: DefinitionId,
                lo_name: String,
                hi: DefinitionId,
                hi_name: String,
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
                        .map_or(SlotIdentity::Other, |d| {
                            SlotIdentity::Single(d, name.value.clone())
                        }),
                    Pattern::RangeBind { lo, hi, inclusive } => {
                        match (
                            typed.hir.resolve(lo.span).and_then(|r| r.definition()),
                            typed.hir.resolve(hi.span).and_then(|r| r.definition()),
                        ) {
                            (Some(lo_def), Some(hi_def)) => SlotIdentity::Range {
                                lo: lo_def,
                                lo_name: lo.value.clone(),
                                hi: hi_def,
                                hi_name: hi.value.clone(),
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
            let mut named_parts: Vec<String> = Vec::new();
            let mut can_fix = src
                .get(jump_span.start..jump_span.end)
                .is_some_and(|s| !s.contains("--"));
            for (slot, arg) in slot_ids.iter().zip(args.iter()) {
                let is_same = match slot {
                    SlotIdentity::Single(def, _) => is_path_to_def(typed, ast, arg.value, *def),
                    SlotIdentity::Range {
                        lo, hi, inclusive, ..
                    } => matches!(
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
                    match slot {
                        SlotIdentity::Single(_, name) => {
                            let arg_span = ast.expr(arg.value).span;
                            if let Some(arg_txt) =
                                src.get(arg_span.start..arg_span.end).map(str::trim)
                            {
                                let mode_prefix = match arg.mode {
                                    Mode::Mut => "mut ",
                                    Mode::Ref => "ref ",
                                    Mode::Shared => "^mut ",
                                    _ => "",
                                };
                                named_parts.push(format!("{name}: {mode_prefix}{arg_txt}"));
                            } else {
                                can_fix = false;
                            }
                        }
                        SlotIdentity::Range {
                            lo,
                            lo_name,
                            hi,
                            hi_name,
                            ..
                        } => {
                            if let Expr::Range {
                                start: Some(s),
                                end: Some(e),
                                ..
                            } = &ast.expr(arg.value).value
                            {
                                if !is_path_to_def(typed, ast, *s, *lo) {
                                    if let Some(s_txt) = src
                                        .get(ast.expr(*s).span.start..ast.expr(*s).span.end)
                                        .map(str::trim)
                                    {
                                        let cleaned = s_txt
                                            .strip_prefix('(')
                                            .and_then(|x| x.strip_suffix(')'))
                                            .filter(|x| !x.contains('(') && !x.contains(')'))
                                            .unwrap_or(s_txt);
                                        named_parts.push(format!("{lo_name}: {cleaned}"));
                                    } else {
                                        can_fix = false;
                                    }
                                }
                                if !is_path_to_def(typed, ast, *e, *hi) {
                                    if let Some(e_txt) = src
                                        .get(ast.expr(*e).span.start..ast.expr(*e).span.end)
                                        .map(str::trim)
                                    {
                                        let cleaned = e_txt
                                            .strip_prefix('(')
                                            .and_then(|x| x.strip_suffix(')'))
                                            .filter(|x| !x.contains('(') && !x.contains(')'))
                                            .unwrap_or(e_txt);
                                        named_parts.push(format!("{hi_name}: {cleaned}"));
                                    } else {
                                        can_fix = false;
                                    }
                                }
                            } else {
                                can_fix = false;
                            }
                        }
                        SlotIdentity::Other => {
                            can_fix = false;
                        }
                    }
                }
            }
            if unchanged >= 2 && changed >= 1 {
                let mut builder = ctx
                    .report(
                        &registry::RECUR_NAMED_PARTIAL_UPDATE,
                        jump_span,
                        format!(
                            "positional `recur(...)` passes {unchanged} of {} slots unchanged; use named updates `recur(slot: expr)`",
                            inits.len()
                        ),
                    )
                    .with_help("pass only the changed slots by name, e.g. `recur(slot: next_val)`");
                if can_fix && !named_parts.is_empty() {
                    let repl = format!("recur({})", named_parts.join(", "));
                    builder = builder.with_fix(Fix {
                        id: format!(
                            "recur_named_partial_update:{}:{}",
                            file_id.0, jump_span.start
                        ),
                        title: format!("Rewrite to `{repl}`"),
                        safety: FixSafety::Safe,
                        kind: FixKind::Lint,
                        is_preferred: true,
                        is_organize_imports: false,
                        edits: vec![TextEdit::new(jump_span, repl)],
                        delta: None,
                    });
                }
                let _ = builder;
            }
        }
    }
}

pub(super) fn check_recur_string_accum(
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

pub(super) fn check_recur_array_concat(
    ctx: &mut LintContext<'_>,
    typed: &TypedProgram,
    ast: &Ast,
    src: &str,
    inits: &[lang_syntax::syntax::RecurInit],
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
            if super::exprs::is_array_concat_of_place(typed, ast, val_id, slot_name, src) {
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

pub(super) fn expr_ends_with_recur(ast: &Ast, expr_id: ExprId) -> bool {
    match &ast.expr(expr_id).value {
        Expr::RecurJump { .. } => true,
        Expr::Block { statements, .. } => statements.last().is_some_and(|&s| {
            matches!(ast.stmt(s).value.kind, StmtKind::Expr(e) if expr_ends_with_recur(ast, e))
        }),
        _ => false,
    }
}

pub(super) fn contains_nested_control_flow(ast: &Ast, expr_id: ExprId) -> bool {
    match &ast.expr(expr_id).value {
        Expr::If { .. } | Expr::Match { .. } | Expr::GuardMatch { .. } | Expr::RecurLoop { .. } => {
            true
        }
        Expr::Derive { base, body, .. } => {
            contains_nested_control_flow(ast, *base) || contains_nested_control_flow(ast, *body)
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
