use lang_source::{
    fix::{Fix, FixKind, FixSafety, TextEdit},
    span::{FileId, Span},
};
use lang_syntax::syntax::{Ast, Expr, ExprId, Mode, StmtId, StmtKind, Transfer};
use lang_ty::{Ty, TypedProgram};

use crate::{
    LintContext,
    passes::util::{TypedEnv, line_indent_at},
    registry,
};

use super::{
    WalkFlags,
    recur::{contains_nested_control_flow, expr_ends_with_recur},
    util::{collect_pattern_binding_names, may_contain_f64},
};

pub(super) fn check_needless_return(
    ctx: &mut LintContext<'_>,
    file_id: FileId,
    ast: &Ast,
    src: &str,
    body_id: ExprId,
) {
    if !ctx.may_fire(&registry::NEEDLESS_RETURN) {
        return;
    }
    check_needless_return_expr(ctx, file_id, ast, src, body_id);
}

fn check_needless_return_expr(
    ctx: &mut LintContext<'_>,
    file_id: FileId,
    ast: &Ast,
    src: &str,
    expr_id: ExprId,
) {
    match &ast.expr(expr_id).value {
        Expr::Block { statements, .. } => {
            // CRITICAL Ril exclusion: statement `with ctl` gives `return` special answer semantics!
            let has_with_ctl = statements.iter().any(|&s| {
                matches!(&ast.stmt(s).value.kind, StmtKind::With(hs) if hs.iter().any(|h| h.is_ctl))
            });
            if has_with_ctl {
                return;
            }
            if let Some(&last_stmt) = statements.last()
                && let StmtKind::Expr(last_expr) = ast.stmt(last_stmt).value.kind
            {
                check_needless_return_expr(ctx, file_id, ast, src, last_expr);
            }
        }
        Expr::Transfer {
            kind: Transfer::Return,
            value: Some(val_id),
        } => {
            let ret_span = ast.expr(expr_id).span;
            let val_span = ast.expr(*val_id).span;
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
        Expr::If {
            yes,
            no: Some(no_expr),
            ..
        } => {
            // Avoid colliding with `redundant_else_after_diverge` on early-return
            // guards like `if cond { return a } else { let y = ...; y }`:
            // only flag `yes`'s `return` when `no` also ends in a tail `return`
            // (or when `yes` doesn't directly diverge via `return`).
            let yes_direct_return = expr_ends_in_return(ast, *yes);
            let no_direct_return = expr_ends_in_return(ast, *no_expr);
            if !yes_direct_return || no_direct_return {
                check_needless_return_expr(ctx, file_id, ast, src, *yes);
            }
            check_needless_return_expr(ctx, file_id, ast, src, *no_expr);
        }
        Expr::Match { arms, .. } => {
            for arm in arms {
                arm.for_each_case(&mut |_, _, arm_body| {
                    check_needless_return_expr(ctx, file_id, ast, src, arm_body);
                });
            }
        }
        Expr::GuardMatch { arms, .. } => {
            for arm in arms {
                let arm_body = match arm {
                    lang_syntax::syntax::GuardArm::Wildcard(b)
                    | lang_syntax::syntax::GuardArm::Cond { body: b, .. } => *b,
                };
                check_needless_return_expr(ctx, file_id, ast, src, arm_body);
            }
        }
        Expr::For {
            exit: Some(exit_expr),
            ..
        }
        | Expr::Loop {
            exit: Some(exit_expr),
            ..
        } => {
            check_needless_return_expr(ctx, file_id, ast, src, *exit_expr);
        }
        _ => {}
    }
}

pub(super) fn check_redundant_break(
    ctx: &mut LintContext<'_>,
    file_id: FileId,
    ast: &Ast,
    src: &str,
    body_id: ExprId,
) {
    if !ctx.may_fire(&registry::REDUNDANT_BREAK) {
        return;
    }
    check_redundant_tail_transfer_value(ctx, file_id, ast, src, body_id, Transfer::Break);
}

pub(super) fn check_redundant_continue(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    is_fold: bool,
    body_id: ExprId,
) {
    if !ctx.may_fire(&registry::REDUNDANT_CONTINUE) {
        return;
    }
    if is_fold {
        check_redundant_tail_transfer_value(
            ctx,
            env.file_id,
            env.ast,
            env.src,
            body_id,
            Transfer::Continue,
        );
    } else {
        check_redundant_unit_continue_expr(ctx, env, body_id);
    }
}

fn check_redundant_tail_transfer_value(
    ctx: &mut LintContext<'_>,
    file_id: FileId,
    ast: &Ast,
    src: &str,
    expr_id: ExprId,
    target_kind: Transfer,
) {
    match &ast.expr(expr_id).value {
        Expr::Block { statements, .. } => {
            let has_with_ctl = statements.iter().any(|&s| {
                matches!(&ast.stmt(s).value.kind, StmtKind::With(hs) if hs.iter().any(|h| h.is_ctl))
            });
            if has_with_ctl {
                return;
            }
            if let Some(&last_stmt) = statements.last()
                && let StmtKind::Expr(last_expr) = ast.stmt(last_stmt).value.kind
            {
                check_redundant_tail_transfer_value(ctx, file_id, ast, src, last_expr, target_kind);
            }
        }
        Expr::Transfer {
            kind,
            value: Some(val_id),
        } if *kind == target_kind => {
            let tr_span = ast.expr(expr_id).span;
            let val_span = ast.expr(*val_id).span;
            if let Some(val_txt) = src.get(val_span.start..val_span.end) {
                let (rule, kw, msg) = match target_kind {
                    Transfer::Break => (
                        &registry::REDUNDANT_BREAK,
                        "break",
                        "unnecessary `break` on final tail expression of `loop`",
                    ),
                    Transfer::Continue => (
                        &registry::REDUNDANT_CONTINUE,
                        "continue",
                        "unnecessary `continue` on final tail expression of fold `for`",
                    ),
                    Transfer::Return => return,
                };
                let fix = Fix {
                    id: format!("{}:{}:{}", rule.id, file_id.0, tr_span.start),
                    title: format!("Remove unnecessary `{kw}` keyword"),
                    safety: FixSafety::Safe,
                    kind: FixKind::Lint,
                    is_preferred: true,
                    is_organize_imports: false,
                    edits: vec![TextEdit::new(tr_span, val_txt.to_owned())],
                    delta: None,
                };
                ctx.report(rule, tr_span, msg).with_fix(fix);
            }
        }
        Expr::If {
            yes,
            no: Some(no_expr),
            ..
        } => {
            let yes_direct = expr_ends_in_transfer(ast, *yes, target_kind);
            let no_direct = expr_ends_in_transfer(ast, *no_expr, target_kind);
            if !yes_direct || no_direct {
                check_redundant_tail_transfer_value(ctx, file_id, ast, src, *yes, target_kind);
            }
            check_redundant_tail_transfer_value(ctx, file_id, ast, src, *no_expr, target_kind);
        }
        Expr::Match { arms, .. } => {
            for arm in arms {
                arm.for_each_case(&mut |_, _, arm_body| {
                    check_redundant_tail_transfer_value(
                        ctx,
                        file_id,
                        ast,
                        src,
                        arm_body,
                        target_kind,
                    );
                });
            }
        }
        Expr::GuardMatch { arms, .. } => {
            for arm in arms {
                let arm_body = match arm {
                    lang_syntax::syntax::GuardArm::Wildcard(b)
                    | lang_syntax::syntax::GuardArm::Cond { body: b, .. } => *b,
                };
                check_redundant_tail_transfer_value(ctx, file_id, ast, src, arm_body, target_kind);
            }
        }
        _ => {}
    }
}

fn check_redundant_unit_continue_expr(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    expr_id: ExprId,
) {
    let TypedEnv {
        typed,
        file_id,
        ast,
        src,
    } = env;
    match &ast.expr(expr_id).value {
        Expr::Block {
            statements,
            helpers,
        } => {
            let has_with_ctl = statements.iter().any(|&s| {
                matches!(&ast.stmt(s).value.kind, StmtKind::With(hs) if hs.iter().any(|h| h.is_ctl))
            });
            if has_with_ctl {
                return;
            }
            let Some((&last_stmt, prefix)) = statements.split_last() else {
                return;
            };
            let StmtKind::Expr(last_expr) = ast.stmt(last_stmt).value.kind else {
                return;
            };
            if matches!(
                ast.expr(last_expr).value,
                Expr::Transfer {
                    kind: Transfer::Continue,
                    value: None
                }
            ) {
                let safe_to_remove = helpers.is_empty()
                    && !prefix.is_empty()
                    && prefix
                        .last()
                        .is_some_and(|&prev| match ast.stmt(prev).value.kind {
                            StmtKind::Expr(pe) => {
                                typed.types.get(&ast.expr(pe).span) == Some(&Ty::Unit)
                            }
                            _ => true,
                        });
                if safe_to_remove {
                    let stmt_span = ast.stmt(last_stmt).span;
                    let mut del_start = stmt_span.start;
                    let bytes = src.as_bytes();
                    while del_start > 0 && matches!(bytes.get(del_start - 1), Some(b' ' | b'\t')) {
                        del_start -= 1;
                    }
                    if del_start > 0 && matches!(bytes.get(del_start - 1), Some(b'\n' | b';')) {
                        del_start -= 1;
                    }
                    let del_span = Span::new(file_id, del_start, stmt_span.end);
                    let mut builder = ctx.report(
                        &registry::REDUNDANT_CONTINUE,
                        stmt_span,
                        "unnecessary trailing `continue` at end of `for` body",
                    );
                    if src
                        .get(del_span.start..del_span.end)
                        .is_some_and(|s| !s.contains("--"))
                    {
                        builder = builder.with_fix(Fix {
                            id: format!("redundant_continue:{}:{}", file_id.0, stmt_span.start),
                            title: "Remove unnecessary trailing `continue`".to_owned(),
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
            } else {
                check_redundant_unit_continue_expr(ctx, env, last_expr);
            }
        }
        Expr::If { yes, no, .. } => {
            check_redundant_unit_continue_expr(ctx, env, *yes);
            if let Some(no_expr) = no {
                check_redundant_unit_continue_expr(ctx, env, *no_expr);
            }
        }
        Expr::Match { arms, .. } => {
            for arm in arms {
                arm.for_each_case(&mut |_, _, arm_body| {
                    check_redundant_unit_continue_expr(ctx, env, arm_body);
                });
            }
        }
        Expr::GuardMatch { arms, .. } => {
            for arm in arms {
                let arm_body = match arm {
                    lang_syntax::syntax::GuardArm::Wildcard(b)
                    | lang_syntax::syntax::GuardArm::Cond { body: b, .. } => *b,
                };
                check_redundant_unit_continue_expr(ctx, env, arm_body);
            }
        }
        _ => {}
    }
}

fn expr_ends_in_transfer(ast: &Ast, expr_id: ExprId, target_kind: Transfer) -> bool {
    match &ast.expr(expr_id).value {
        Expr::Transfer { kind, .. } => *kind == target_kind,
        Expr::Block { statements, .. } => {
            let has_with_ctl = statements.iter().any(|&s| {
                matches!(&ast.stmt(s).value.kind, StmtKind::With(hs) if hs.iter().any(|h| h.is_ctl))
            });
            !has_with_ctl
                && statements.last().is_some_and(|&s| {
                    matches!(ast.stmt(s).value.kind, StmtKind::Expr(e) if expr_ends_in_transfer(ast, e, target_kind))
                })
        }
        Expr::If {
            yes,
            no: Some(no_expr),
            ..
        } => {
            expr_ends_in_transfer(ast, *yes, target_kind)
                && expr_ends_in_transfer(ast, *no_expr, target_kind)
        }
        Expr::Match { arms, .. } => {
            let mut has_case = false;
            let mut all_match = true;
            for arm in arms {
                arm.for_each_case(&mut |_, _, arm_body| {
                    has_case = true;
                    all_match &= expr_ends_in_transfer(ast, arm_body, target_kind);
                });
            }
            has_case && all_match
        }
        Expr::GuardMatch { arms, .. } => {
            !arms.is_empty()
                && arms.iter().all(|arm| {
                    let b = match arm {
                        lang_syntax::syntax::GuardArm::Wildcard(b)
                        | lang_syntax::syntax::GuardArm::Cond { body: b, .. } => *b,
                    };
                    expr_ends_in_transfer(ast, b, target_kind)
                })
        }
        _ => false,
    }
}

fn expr_ends_in_return(ast: &Ast, expr_id: ExprId) -> bool {
    match &ast.expr(expr_id).value {
        Expr::Transfer {
            kind: Transfer::Return,
            ..
        } => true,
        Expr::Block { statements, .. } => {
            let has_with_ctl = statements.iter().any(|&s| {
                matches!(&ast.stmt(s).value.kind, StmtKind::With(hs) if hs.iter().any(|h| h.is_ctl))
            });
            !has_with_ctl
                && statements.last().is_some_and(|&s| {
                    matches!(ast.stmt(s).value.kind, StmtKind::Expr(e) if expr_ends_in_return(ast, e))
                })
        }
        Expr::If {
            yes,
            no: Some(no_expr),
            ..
        } => expr_ends_in_return(ast, *yes) && expr_ends_in_return(ast, *no_expr),
        Expr::Match { arms, .. } => {
            let mut has_case = false;
            let mut all_return = true;
            for arm in arms {
                arm.for_each_case(&mut |_, _, arm_body| {
                    has_case = true;
                    all_return &= expr_ends_in_return(ast, arm_body);
                });
            }
            has_case && all_return
        }
        Expr::GuardMatch { arms, .. } => {
            !arms.is_empty()
                && arms.iter().all(|arm| {
                    let b = match arm {
                        lang_syntax::syntax::GuardArm::Wildcard(b)
                        | lang_syntax::syntax::GuardArm::Cond { body: b, .. } => *b,
                    };
                    expr_ends_in_return(ast, b)
                })
        }
        _ => false,
    }
}

pub(super) fn check_block_statements(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    statements: &[StmtId],
    flags: WalkFlags<'_>,
    enclosing_with_ctl: bool,
) {
    let TypedEnv {
        typed,
        file_id,
        ast,
        src: _,
    } = env;
    let mut diverged_at: Option<Span> = None;
    let last_idx = statements.len().saturating_sub(1);
    let has_with_ctl = enclosing_with_ctl
        || statements.iter().any(|&s| {
            matches!(&ast.stmt(s).value.kind, StmtKind::With(hs) if hs.iter().any(|h| h.is_ctl))
        });
    let child_flags = WalkFlags {
        in_recur_body_direct: false,
        ..flags
    };
    super::recur::check_block_comprehension_and_iter_alloc(ctx, env, statements);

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
            check_block_if_stmt(ctx, env, statements, idx, e_id, flags, has_with_ctl);
        }

        super::walk_stmt(ctx, env, stmt_id, child_flags);

        if let StmtKind::Expr(e_id) = ast.stmt(stmt_id).value.kind
            && typed.types.get(&ast.expr(e_id).span) == Some(&Ty::Never)
        {
            diverged_at = Some(s_span);
        }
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
        StmtKind::Defer { .. } | StmtKind::With(_) | StmtKind::WithCall { .. } => true,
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

pub(super) fn check_block_if_stmt(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    statements: &[StmtId],
    idx: usize,
    e_id: ExprId,
    flags: WalkFlags<'_>,
    has_with_ctl: bool,
) {
    let TypedEnv {
        typed,
        file_id,
        ast,
        src,
    } = env;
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
