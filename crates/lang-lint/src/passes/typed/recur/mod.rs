mod array_and_accum;
mod idioms;
mod prefer_in;
mod single_cursor;

pub(in crate::passes::typed) use array_and_accum::{
    check_per_array_concat, check_per_string_accum, check_recur_array_concat,
    check_recur_string_accum,
};
pub(in crate::passes::typed) use idioms::{
    check_block_comprehension_and_iter_alloc, check_direct_iter_alloc,
};

use lang_hir::{DefinitionId, Intrinsic};
use lang_source::{
    fix::{Fix, FixKind, FixSafety, TextEdit},
    span::Span,
};
use lang_syntax::syntax::{Ast, Expr, ExprId, Mode, Pattern, StmtId, StmtKind};
use lang_ty::{Ty, TypedProgram};

use crate::{LintContext, passes::util::TypedEnv, registry};

use super::util::is_one_int;

pub(in crate::passes::typed) fn is_path_to_def(
    typed: &TypedProgram,
    ast: &Ast,
    id: ExprId,
    def: DefinitionId,
) -> bool {
    matches!(
        &ast.expr(id).value,
        Expr::Path(p) if typed.hir.resolve(p.span).and_then(|r| r.definition()) == Some(def)
    )
}

pub(super) fn is_var_plus_one(
    typed: &TypedProgram,
    ast: &Ast,
    id: ExprId,
    def: DefinitionId,
) -> bool {
    matches!(
        &ast.expr(id).value,
        Expr::Binary { op, left, right }
            if op.value == "+"
                && ((is_path_to_def(typed, ast, *left, def) && is_one_int(ast, *right))
                    || (is_one_int(ast, *left) && is_path_to_def(typed, ast, *right, def)))
    )
}

pub(super) fn is_low_layer_array_stdlib(file_path: &str) -> bool {
    file_path.ends_with("std/core.ril")
        || file_path.ends_with("std/meta.ril")
        || file_path.ends_with("std/array.ril")
}

pub(in crate::passes::typed) fn is_array_push_callee(
    typed: &TypedProgram,
    ast: &Ast,
    callee: ExprId,
) -> bool {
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

pub(in crate::passes::typed) fn len_of_expr_mode(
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

pub(in crate::passes::typed) fn check_per_lints(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    file_path: &str,
    expr_id: ExprId,
) {
    let want_array_extend = ctx.may_fire(&registry::MANUAL_ARRAY_EXTEND);
    let want_array_slice = ctx.may_fire(&registry::MANUAL_ARRAY_SLICE);
    let want_prefer_per = ctx.may_fire(&registry::PREFER_PER);
    if !want_array_extend && !want_array_slice && !want_prefer_per {
        return;
    }
    let mut reported = if want_array_extend {
        array_and_accum::check_manual_array_extend_per(ctx, env, file_path, expr_id)
    } else {
        false
    };
    if !reported && (want_array_extend || want_array_slice) {
        reported = array_and_accum::check_manual_array_copy_per(
            ctx,
            env,
            file_path,
            expr_id,
            want_array_extend,
            want_array_slice,
        );
    }
    if want_prefer_per && !reported {
        prefer_in::check_prefer_per_on_per(ctx, env, expr_id);
    }
}

pub(in crate::passes::typed) fn check_recur_lints(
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
    let Expr::Loop {
        allow_diverge,
        inits,
        spec,
        body,
        exit,
    } = &spanned.value
    else {
        return;
    };
    let allow_diverge = *allow_diverge;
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
    let want_prefer_per = ctx.may_fire(&registry::PREFER_PER);
    let want_redundant_diverge = ctx.may_fire(&registry::REDUNDANT_LOOP_DIVERGE);
    if !want_trivial
        && !want_invariant
        && !want_swap
        && !want_missing
        && !want_single_cursor
        && !want_named_partial
        && !want_array_extend
        && !want_array_slice
        && !want_prefer_per
        && !want_redundant_diverge
    {
        return;
    }

    // Collect all `RecurJump` expressions targeting this `Loop` (respecting barriers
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
            Expr::Loop { exit: Some(e), .. } | Expr::Per { exit: Some(e), .. } => {
                collect_jumps(typed, ast, *e, out);
            }
            Expr::Loop { exit: None, .. }
            | Expr::Per { exit: None, .. }
            | Expr::Closure { .. }
            | Expr::Meta(_) => {}
            Expr::Derive { base, body, .. } => {
                collect_jumps(typed, ast, *base, out);
                collect_jumps(typed, ast, *body, out);
            }
            Expr::Block { statements, .. } => {
                for &s in statements {
                    collect_stmt_jumps(typed, ast, s, out);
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
                    && let Some((_, _, body)) = arm.as_case()
                {
                    collect_jumps(typed, ast, body, out);
                    return;
                }
                for arm in arms {
                    arm.for_each_case(&mut |_, _, body| collect_jumps(typed, ast, body, out));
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

    let state_inits = inits.as_slice();

    // 1. `trivial_non_recurring_loop`
    if want_trivial && jumps.is_empty() {
        ctx.report(
            &registry::TRIVIAL_NON_RECURRING_LOOP,
            loop_span,
            "`loop` contains no reachable `recur(...)` jump",
        )
        .with_help("remove the `loop` wrapper or add the missing `recur(...)` jump");
    }

    // 1b. `redundant_loop_diverge`
    if want_redundant_diverge
        && allow_diverge
        && typed.proofs.proved_terminating_loops.contains(&loop_span)
        && !typed.proofs.zero_jump_loops.contains(&loop_span)
    {
        let diverge_info = src
            .get(loop_span.start..loop_span.end)
            .and_then(|loop_src| {
                let after_loop = loop_src.strip_prefix("loop")?;
                let ws_len =
                    after_loop.len() - after_loop.trim_start_matches([' ', '\t', '\n', '\r']).len();
                let rest = &after_loop[ws_len..];
                if !rest.starts_with("@diverge") {
                    return None;
                }
                let diverge_start = loop_span.start + "loop".len() + ws_len;
                let diverge_end = diverge_start + "@diverge".len();
                let del_span = if src.as_bytes().get(diverge_end) == Some(&b' ') {
                    Span::new(file_id, diverge_start, diverge_end + 1)
                } else if ws_len > 0 {
                    Span::new(file_id, loop_span.start + "loop".len(), diverge_end)
                } else {
                    Span::new(file_id, diverge_start, diverge_end)
                };
                Some((Span::new(file_id, diverge_start, diverge_end), del_span))
            });
        let report_span = diverge_info.map_or(loop_span, |(s, _)| s);
        let mut builder = ctx
            .report(
                &registry::REDUNDANT_LOOP_DIVERGE,
                report_span,
                "`@diverge` is unnecessary because this `loop` is already statically proved to terminate",
            )
            .with_help("remove `@diverge`");
        if let Some((_, del_span)) = diverge_info {
            builder = builder.with_fix(Fix {
                id: format!("redundant_loop_diverge:{}:{}", file_id.0, report_span.start),
                title: "Remove redundant `@diverge`".to_owned(),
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

    // Build slot table for `recur_invariant_slot` and `recur_arg_swap`.
    let slot_meta: Vec<Option<(Span, String, lang_hir::DefinitionId)>> = state_inits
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
    let has_range_cursor = inits.iter().any(|init| {
        matches!(
            ast.expr(init.value).value,
            Expr::Range {
                start: Some(_),
                end: Some(_),
                ..
            }
        )
    });
    if want_missing
        && exit.is_none()
        && !has_range_cursor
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
                    let any_recurs = arms.iter().any(|a| {
                        a.any_case(&mut |_, _, body| {
                            typed.types.get(&ast.expr(body).span) == Some(&Ty::Never)
                        })
                    });
                    if any_recurs {
                        for arm in arms {
                            arm.for_each_case(&mut |_, _, body| {
                                let arm_tail = tail_expr(ast, body);
                                if matches!(
                                    ast.expr(arm_tail).value,
                                    Expr::If { is_meta: false, .. }
                                        | Expr::Match { is_meta: false, .. }
                                        | Expr::GuardMatch { is_meta: false, .. }
                                ) {
                                    check_unit_branches(ctx, typed, ast, body, false);
                                    return;
                                }
                                let arm_span = ast.expr(body).span;
                                if typed.types.get(&arm_span) == Some(&Ty::Unit)
                                    && !is_explicit_unit_or_empty(ast, body)
                                {
                                    ctx.report(
                                        &registry::MISSING_RECUR_IN_UNIT_BRANCH,
                                        arm_span,
                                        "match arm in `()`-typed `recur` loop does not call `recur(...)` and silently exits",
                                    )
                                    .with_help("add `recur(...)` to continue looping or end with explicit `()` to mark an intentional exit");
                                }
                            });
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

    let loop_ctx = RecurLoopCtx {
        env,
        file_path,
        loop_span,
        inits,
        spec,
        body,
        exit,
        jumps: &jumps,
    };
    let reported_array_copy_loop = array_and_accum::check_manual_array_copy_loop(
        ctx,
        &loop_ctx,
        want_array_extend,
        want_array_slice,
    );
    if want_single_cursor && !reported_array_copy_loop {
        single_cursor::check_recur_single_cursor(ctx, &loop_ctx);
    }
    if want_prefer_per && !reported_array_copy_loop {
        prefer_in::check_prefer_per_on_loop(ctx, &loop_ctx, allow_diverge);
    }

    // 7. `recur_named_partial_update`
    if want_named_partial && state_inits.len() >= 3 && !jumps.is_empty() {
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
        let slot_ids: Vec<SlotIdentity> = state_inits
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
            if args.iter().any(|a| a.name.is_some()) || args.len() != state_inits.len() {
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
                            state_inits.len()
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

pub(super) struct RecurLoopCtx<'a> {
    pub(super) env: TypedEnv<'a>,
    pub(super) file_path: &'a str,
    pub(super) loop_span: Span,
    pub(super) inits: &'a [lang_syntax::syntax::LoopInit],
    pub(super) spec: &'a lang_syntax::syntax::LoopSpec,
    pub(super) body: ExprId,
    pub(super) exit: Option<ExprId>,
    pub(super) jumps: &'a [(Span, &'a [lang_syntax::syntax::RecurArg])],
}

pub(in crate::passes::typed) fn expr_ends_with_recur(ast: &Ast, expr_id: ExprId) -> bool {
    match &ast.expr(expr_id).value {
        Expr::RecurJump { .. } => true,
        Expr::Block { statements, .. } => statements.last().is_some_and(|&s| {
            matches!(ast.stmt(s).value.kind, StmtKind::Expr(e) if expr_ends_with_recur(ast, e))
        }),
        _ => false,
    }
}

pub(in crate::passes::typed) fn contains_nested_control_flow(ast: &Ast, expr_id: ExprId) -> bool {
    match &ast.expr(expr_id).value {
        Expr::If { .. }
        | Expr::Match { .. }
        | Expr::GuardMatch { .. }
        | Expr::Per { .. }
        | Expr::Loop { .. } => true,
        Expr::Derive { base, body, .. } => {
            contains_nested_control_flow(ast, *base) || contains_nested_control_flow(ast, *body)
        }
        Expr::Block { statements, .. } => {
            statements.iter().any(|&s| match &ast.stmt(s).value.kind {
                StmtKind::Expr(e) | StmtKind::Defer { body: e, .. } => {
                    contains_nested_control_flow(ast, *e)
                }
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
