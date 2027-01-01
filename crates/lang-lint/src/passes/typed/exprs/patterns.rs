use lang_hir::DefinitionKind;
use lang_source::{
    fix::{Fix, FixKind, FixSafety, TextEdit},
    span::Span,
};
use lang_syntax::syntax::{Argument, Expr, ExprId, Mode, Pattern, PatternId};
use lang_ty::Ty;

use crate::{LintContext, passes::util::TypedEnv, registry};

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

pub(super) fn check_redundant_variant_parens_expr(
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

pub(in crate::passes::typed) fn walk_pattern(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    pat_id: PatternId,
) {
    walk_pattern_with_opts(ctx, env, pat_id, true);
}

pub(super) fn walk_pattern_with_opts(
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
        Pattern::DynamicConstructor { payload, .. } => {
            if let Some(p) = payload {
                walk_pattern_with_opts(ctx, env, *p, true);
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
        Pattern::Macro(_)
        | Pattern::Wildcard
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
