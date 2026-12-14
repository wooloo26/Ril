use lang_source::{
    fix::{Fix, FixKind, FixSafety, TextEdit},
    span::Span,
};
use lang_syntax::syntax::{Expr, ExprId, Pattern, StmtKind};
use lang_ty::Ty;

use crate::{LintContext, passes::util::TypedEnv, registry};

use super::super::util::unwrap_single_block_expr;
use super::{RecurLoopCtx, is_path_to_def};

pub(super) fn check_recur_single_cursor(ctx: &mut LintContext<'_>, loop_ctx: &RecurLoopCtx<'_>) {
    let RecurLoopCtx {
        env:
            TypedEnv {
                typed,
                file_id,
                ast,
                src,
            },
        loop_span: _,
        inits,
        spec,
        body,
        exit,
        jumps,
        ..
    } = *loop_ctx;
    let want_single_cursor = true;
    let reported_array_copy_loop = false;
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
                    for &(_, args) in jumps {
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
}
