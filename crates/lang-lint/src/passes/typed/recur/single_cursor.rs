use lang_source::{
    fix::{Fix, FixKind, FixSafety, TextEdit},
    span::Span,
};
use lang_syntax::syntax::{Expr, Pattern};

use crate::{LintContext, passes::util::TypedEnv, registry};

use super::RecurLoopCtx;

pub(super) fn check_recur_single_cursor(ctx: &mut LintContext<'_>, loop_ctx: &RecurLoopCtx<'_>) {
    let RecurLoopCtx {
        env:
            TypedEnv {
                typed,
                file_id,
                ast,
                src,
            },
        inits,
        spec,
        body,
        exit,
        jumps,
        ..
    } = *loop_ctx;
    if jumps.is_empty() {
        return;
    }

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
        let Some(hi_def) = typed.hir.resolve(hi.span).and_then(|r| r.definition()) else {
            continue;
        };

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
                        && typed.hir.resolve(p.span).and_then(|r| r.definition()) == Some(hi_def)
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
                && typed.hir.resolve(p.span).and_then(|r| r.definition()) == Some(hi_def)
            {
                excluded_hi_spans.insert(p.span);
                let arg_span = ast.expr(slot_arg.value).span;
                let start_span = ast.expr(*start_expr).span;
                if let Some(start_txt) = src.get(start_span.start..start_span.end).map(str::trim) {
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

        // Verify `hi` is never referenced anywhere in body/exit/spec outside excluded jump-end spans.
        let body_refs_hi = typed
            .hir
            .references_within(ast.expr(body).span)
            .any(|(sp, def)| def == hi_def && !excluded_hi_spans.contains(&sp));
        let exit_refs_hi = exit.is_some_and(|e| {
            typed
                .hir
                .references_within(ast.expr(e).span)
                .any(|(_, def)| def == hi_def)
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
        if body_refs_hi || exit_refs_hi || inv_refs_hi || helper_refs_hi {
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
            .with_help(format!("rewrite to `loop ... as {}`", lo.value));

        if all_jumps_fixable {
            let pat_span = ast.pattern(pat_id).span;
            let mut edits = vec![TextEdit::new(pat_span, lo.value.clone())];
            for (sp, repl) in jump_edits {
                edits.push(TextEdit::new(sp, repl));
            }
            builder = builder.with_fix(Fix {
                id: format!("recur_single_cursor:{}:{}", file_id.0, pat_span.start),
                title: format!("Rewrite to single-cursor `as {}`", lo.value),
                safety: FixSafety::Safe,
                kind: FixKind::Lint,
                is_preferred: true,
                is_organize_imports: false,
                edits,
                delta: None,
            });
        }
        let _ = builder;
        break;
    }
}
