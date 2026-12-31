use lang_source::span::Span;
use lang_syntax::syntax::{Ast, Expr, ExprId, StmtKind};

use crate::{LintContext, registry};

pub(super) fn check_deep_nesting_expr(
    ctx: &mut LintContext<'_>,
    ast: &Ast,
    expr_id: ExprId,
    depth: usize,
    stack: &mut Vec<&'static str>,
) {
    let node = ast.expr(expr_id);
    let span = node.span;
    let max_nesting = ctx.config.options.max_nesting;
    match &node.value {
        Expr::If {
            condition, yes, no, ..
        } => {
            for item in &condition.items {
                match item {
                    lang_syntax::syntax::ConditionItem::Expr(e)
                    | lang_syntax::syntax::ConditionItem::Let { value: e, .. } => {
                        check_deep_nesting_expr(ctx, ast, *e, depth, stack);
                    }
                }
            }
            let next = depth + 1;
            stack.push(if condition.has_let() { "if let" } else { "if" });
            if next > max_nesting {
                report_deep_nesting(ctx, ast, expr_id, next, stack);
                stack.pop();
                return;
            }
            check_deep_nesting_expr(ctx, ast, *yes, next, stack);
            if let Some(n) = no {
                check_deep_nesting_expr(ctx, ast, *n, next, stack);
            }
            stack.pop();
        }
        Expr::Per {
            source,
            state,
            body,
            exit,
            ..
        } => {
            check_deep_nesting_expr(ctx, ast, *source, depth, stack);
            if let Some(st) = state {
                check_deep_nesting_expr(ctx, ast, st.value, depth, stack);
            }
            let next = depth + 1;
            stack.push("per");
            if next > max_nesting {
                report_deep_nesting(ctx, ast, expr_id, next, stack);
                stack.pop();
                return;
            }
            check_deep_nesting_expr(ctx, ast, *body, next, stack);
            if let Some(e) = exit {
                check_deep_nesting_expr(ctx, ast, *e, next, stack);
            }
            stack.pop();
        }
        Expr::Loop {
            inits, body, exit, ..
        } => {
            for init in inits {
                check_deep_nesting_expr(ctx, ast, init.value, depth, stack);
            }
            let next = depth + 1;
            stack.push("loop");
            if next > max_nesting {
                report_deep_nesting(ctx, ast, expr_id, next, stack);
                stack.pop();
                return;
            }
            check_deep_nesting_expr(ctx, ast, *body, next, stack);
            if let Some(e) = exit {
                check_deep_nesting_expr(ctx, ast, *e, next, stack);
            }
            stack.pop();
        }
        Expr::Match { value, arms, .. } => {
            check_deep_nesting_expr(ctx, ast, *value, depth, stack);
            let next = depth + 1;
            stack.push("match");
            if next > max_nesting {
                report_deep_nesting(ctx, ast, expr_id, next, stack);
                stack.pop();
                return;
            }
            for arm in arms {
                arm.for_each_expr(&mut |e| check_deep_nesting_expr(ctx, ast, e, next, stack));
            }
            stack.pop();
        }
        Expr::GuardMatch { arms, .. } => {
            let next = depth + 1;
            stack.push("match");
            if next > max_nesting {
                report_deep_nesting(ctx, ast, expr_id, next, stack);
                stack.pop();
                return;
            }
            for arm in arms {
                match arm {
                    lang_syntax::syntax::GuardArm::Cond { condition, body } => {
                        for item in &condition.items {
                            match item {
                                lang_syntax::syntax::ConditionItem::Expr(e)
                                | lang_syntax::syntax::ConditionItem::Let { value: e, .. } => {
                                    check_deep_nesting_expr(ctx, ast, *e, next, stack);
                                }
                            }
                        }
                        check_deep_nesting_expr(ctx, ast, *body, next, stack);
                    }
                    lang_syntax::syntax::GuardArm::Wildcard(body) => {
                        check_deep_nesting_expr(ctx, ast, *body, next, stack);
                    }
                }
            }
            stack.pop();
        }
        Expr::Derive { base, body, .. } => {
            check_deep_nesting_expr(ctx, ast, *base, depth, stack);
            check_deep_nesting_expr(ctx, ast, *body, depth, stack);
        }
        Expr::Block { statements, .. } => {
            for &s in statements {
                match &ast.stmt(s).value.kind {
                    StmtKind::Binding(binding) => {
                        if let Some(v) = binding.value {
                            check_deep_nesting_expr(ctx, ast, v, depth, stack);
                        }
                        if let Some(fb) = binding.fallback {
                            check_deep_nesting_expr(ctx, ast, fb, depth + 1, stack);
                        }
                    }
                    StmtKind::Expr(e) | StmtKind::Defer { body: e, .. } => {
                        check_deep_nesting_expr(ctx, ast, *e, depth, stack);
                    }
                    StmtKind::With(handlers) => {
                        for h in handlers {
                            check_deep_nesting_expr(ctx, ast, h.value, depth, stack);
                        }
                    }
                    StmtKind::WithCall { call, .. } => {
                        check_deep_nesting_expr(ctx, ast, *call, depth, stack);
                    }
                    _ => {}
                }
            }
        }
        Expr::Closure { body, .. } => {
            check_deep_nesting_expr(ctx, ast, *body, depth, stack);
        }
        Expr::Call { callee, args } => {
            check_deep_nesting_expr(ctx, ast, *callee, depth, stack);
            for a in args {
                check_deep_nesting_expr(ctx, ast, a.value, depth, stack);
            }
        }
        Expr::Pipeline { value, target, .. } => {
            check_deep_nesting_expr(ctx, ast, *value, depth, stack);
            check_deep_nesting_expr(ctx, ast, *target, depth, stack);
        }
        Expr::Binary { left, right, .. } => {
            check_deep_nesting_expr(ctx, ast, *left, depth, stack);
            check_deep_nesting_expr(ctx, ast, *right, depth, stack);
        }
        Expr::Unary { value, .. }
        | Expr::Cast { value, .. }
        | Expr::Meta(value)
        | Expr::Raw { base: value, .. }
        | Expr::Member { base: value, .. }
        | Expr::Transfer {
            value: Some(value), ..
        } => {
            check_deep_nesting_expr(ctx, ast, *value, depth, stack);
        }
        Expr::TailJump { args, .. } => {
            for a in args {
                check_deep_nesting_expr(ctx, ast, a.value, depth, stack);
            }
        }
        Expr::Index { base, index, .. } => {
            check_deep_nesting_expr(ctx, ast, *base, depth, stack);
            check_deep_nesting_expr(ctx, ast, *index, depth, stack);
        }
        Expr::Array(items) | Expr::Tuple(items) => {
            for &it in items {
                check_deep_nesting_expr(ctx, ast, it, depth, stack);
            }
        }
        Expr::Record { fields, .. } => {
            for f in fields {
                if let Some(v) = f.explicit_value() {
                    check_deep_nesting_expr(ctx, ast, v, depth, stack);
                }
            }
        }
        Expr::Map(entries) => {
            for &(k, v) in entries {
                check_deep_nesting_expr(ctx, ast, k, depth, stack);
                check_deep_nesting_expr(ctx, ast, v, depth, stack);
            }
        }
        Expr::ArrayComp { source, body, .. } => {
            check_deep_nesting_expr(ctx, ast, *source, depth, stack);
            check_deep_nesting_expr(ctx, ast, *body, depth, stack);
        }
        Expr::MapComp {
            source, key, value, ..
        } => {
            check_deep_nesting_expr(ctx, ast, *source, depth, stack);
            check_deep_nesting_expr(ctx, ast, *key, depth, stack);
            check_deep_nesting_expr(ctx, ast, *value, depth, stack);
        }
        Expr::In { value, target, .. } => {
            check_deep_nesting_expr(ctx, ast, *value, depth, stack);
            match target {
                lang_syntax::syntax::InTarget::Range { start, end, .. } => {
                    for &b in start.iter().chain(end) {
                        check_deep_nesting_expr(ctx, ast, b, depth, stack);
                    }
                }
                lang_syntax::syntax::InTarget::Expr(t) => {
                    check_deep_nesting_expr(ctx, ast, *t, depth, stack);
                }
            }
        }
        _ => {
            let _ = span;
        }
    }
}

fn peak_nesting_depth(ast: &Ast, expr_id: ExprId, current: usize) -> usize {
    match &ast.expr(expr_id).value {
        Expr::If { yes, no, .. } => {
            let y = peak_nesting_depth(ast, *yes, current + 1);
            let n = no.map_or(current + 1, |e| peak_nesting_depth(ast, e, current + 1));
            y.max(n)
        }
        Expr::Per { body, exit, .. } | Expr::Loop { body, exit, .. } => {
            let b = peak_nesting_depth(ast, *body, current + 1);
            let ex = exit.map_or(current + 1, |e| peak_nesting_depth(ast, e, current + 1));
            b.max(ex)
        }
        Expr::Match { arms, .. } => {
            let mut max_d = current + 1;
            for arm in arms {
                arm.for_each_case(&mut |_, _, body| {
                    max_d = max_d.max(peak_nesting_depth(ast, body, current + 1));
                });
            }
            max_d
        }
        Expr::GuardMatch { arms, .. } => arms
            .iter()
            .map(|a| match a {
                lang_syntax::syntax::GuardArm::Cond { body, .. }
                | lang_syntax::syntax::GuardArm::Wildcard(body) => {
                    peak_nesting_depth(ast, *body, current + 1)
                }
            })
            .max()
            .unwrap_or(current + 1),
        Expr::Derive { base, body, .. } => {
            peak_nesting_depth(ast, *base, current).max(peak_nesting_depth(ast, *body, current))
        }
        Expr::Block { statements, .. } => statements
            .iter()
            .map(|&s| match &ast.stmt(s).value.kind {
                StmtKind::Binding(binding) => {
                    let v = binding
                        .value
                        .map_or(current, |e| peak_nesting_depth(ast, e, current));
                    let f = binding
                        .fallback
                        .map_or(current, |e| peak_nesting_depth(ast, e, current + 1));
                    v.max(f)
                }
                StmtKind::Expr(e) | StmtKind::Defer { body: e, .. } => {
                    peak_nesting_depth(ast, *e, current)
                }
                StmtKind::WithCall { call, .. } => peak_nesting_depth(ast, *call, current),
                _ => current,
            })
            .max()
            .unwrap_or(current),
        Expr::Closure { body, .. } => peak_nesting_depth(ast, *body, current),
        _ => current,
    }
}

fn report_deep_nesting(
    ctx: &mut LintContext<'_>,
    ast: &Ast,
    expr_id: ExprId,
    depth: usize,
    stack: &[&'static str],
) {
    let span = ast.expr(expr_id).span;
    let peak = peak_nesting_depth(ast, expr_id, depth.saturating_sub(1));
    let max_nesting = ctx.config.options.max_nesting;
    let chain = stack.join(" > ");
    let peak_note = if peak > depth {
        format!(" (peak depth {peak} in this subtree)")
    } else {
        String::new()
    };
    let help = if stack.contains(&"if let") {
        "flatten with `let ... else` early exits or `if let P = e && cond`: `let Some(x) = opt else { return ... }`"
    } else if stack.iter().filter(|&&k| k == "if").count() >= 2 {
        "flatten with early-exit guards (`if !cond { return ... }`), `&&` `let`-chains, or a guard `match { ... }`"
    } else if stack.contains(&"match") {
        "flatten nested `match` arms using `let ... else`, guard `match { ... }`, or extract a `where` helper function"
    } else {
        "flatten control flow with early exits (`return` / `recur`) or extract a `where` helper function"
    };
    ctx.report(
        &registry::DEEP_NESTING,
        span,
        format!(
            "control-flow nesting depth {depth} exceeds max {max_nesting}{peak_note} [{chain}]"
        ),
    )
    .with_help(help);
}

pub(super) fn check_fn_cognitive_complexity(
    ctx: &mut LintContext<'_>,
    ast: &Ast,
    src: &str,
    fn_name_span: Span,
    fn_name: &str,
    body_id: ExprId,
) {
    let mut total = 0usize;
    let mut hotspots: Vec<(usize, usize, &'static str)> = Vec::new();
    collect_cognitive(ast, src, body_id, 0, &mut total, &mut hotspots);
    let max_cc = ctx.config.options.max_cognitive_complexity;
    if total > max_cc {
        hotspots.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
        let mut builder = ctx.report(
            &registry::COGNITIVE_COMPLEXITY,
            fn_name_span,
            format!(
                "function `{fn_name}` has cognitive complexity {total} (max configured: {max_cc})"
            ),
        );
        for (line, cost, kind) in hotspots.into_iter().take(3) {
            builder = builder.with_note(format!("hotspot at line {line}: +{cost} ({kind})"));
        }
        let _ = builder.with_help(
            "reduce nesting with early exits (`let ... else`, `if !cond { return ... }`) or extract `where` helper functions",
        );
    }
}

fn line_number_at(src: &str, byte_offset: usize) -> usize {
    src.get(..byte_offset).map_or(1, |prefix| {
        prefix.bytes().filter(|&b| b == b'\n').count() + 1
    })
}

fn collect_logical_transitions(
    ast: &Ast,
    src: &str,
    expr_id: ExprId,
    parent_op: Option<&str>,
    total: &mut usize,
    hotspots: &mut Vec<(usize, usize, &'static str)>,
) {
    let node = ast.expr(expr_id);
    if let Expr::Binary { op, left, right } = &node.value
        && matches!(op.value.as_str(), "&&" | "||")
    {
        let cur = op.value.as_str();
        if parent_op != Some(cur) {
            *total += 1;
            hotspots.push((line_number_at(src, node.span.start), 1, "boolean operator"));
        }
        collect_logical_transitions(ast, src, *left, Some(cur), total, hotspots);
        collect_logical_transitions(ast, src, *right, Some(cur), total, hotspots);
    }
}

fn collect_cognitive(
    ast: &Ast,
    src: &str,
    expr_id: ExprId,
    nesting: usize,
    total: &mut usize,
    hotspots: &mut Vec<(usize, usize, &'static str)>,
) {
    let node = ast.expr(expr_id);
    match &node.value {
        Expr::If {
            condition, yes, no, ..
        } => {
            let cost = 1 + nesting;
            *total += cost;
            hotspots.push((line_number_at(src, node.span.start), cost, "if"));
            for item in &condition.items {
                match item {
                    lang_syntax::syntax::ConditionItem::Expr(e) => {
                        collect_logical_transitions(ast, src, *e, None, total, hotspots);
                        collect_cognitive(ast, src, *e, nesting, total, hotspots);
                    }
                    lang_syntax::syntax::ConditionItem::Let { value: e, .. } => {
                        collect_cognitive(ast, src, *e, nesting, total, hotspots);
                    }
                }
            }
            if condition.items.len() > 1 {
                *total += 1;
            }
            collect_cognitive(ast, src, *yes, nesting + 1, total, hotspots);
            if let Some(n) = no {
                *total += 1;
                collect_cognitive(ast, src, *n, nesting + 1, total, hotspots);
            }
        }
        Expr::Per {
            source,
            state,
            body,
            exit,
            ..
        } => {
            collect_cognitive(ast, src, *source, nesting, total, hotspots);
            if let Some(st) = state {
                collect_cognitive(ast, src, st.value, nesting, total, hotspots);
            }
            let cost = 1 + nesting;
            *total += cost;
            hotspots.push((line_number_at(src, node.span.start), cost, "per"));
            collect_cognitive(ast, src, *body, nesting + 1, total, hotspots);
            if let Some(e) = exit {
                collect_cognitive(ast, src, *e, nesting + 1, total, hotspots);
            }
        }
        Expr::Loop {
            inits, body, exit, ..
        } => {
            for init in inits {
                collect_cognitive(ast, src, init.value, nesting, total, hotspots);
            }
            let cost = 1 + nesting;
            *total += cost;
            hotspots.push((line_number_at(src, node.span.start), cost, "loop"));
            collect_cognitive(ast, src, *body, nesting + 1, total, hotspots);
            if let Some(e) = exit {
                collect_cognitive(ast, src, *e, nesting + 1, total, hotspots);
            }
        }
        Expr::Match { value, arms, .. } => {
            collect_cognitive(ast, src, *value, nesting, total, hotspots);
            let cost = 1 + nesting;
            *total += cost;
            hotspots.push((line_number_at(src, node.span.start), cost, "match"));
            for arm in arms {
                arm.for_each_case(&mut |_, guard, body| {
                    if let Some(g) = guard {
                        *total += 1;
                        for item in &g.items {
                            if let lang_syntax::syntax::ConditionItem::Expr(e) = item {
                                collect_logical_transitions(ast, src, *e, None, total, hotspots);
                            }
                        }
                    }
                    collect_cognitive(ast, src, body, nesting + 1, total, hotspots);
                });
            }
        }
        Expr::GuardMatch { arms, .. } => {
            // SonarSource-fair GuardMatch scoring: +1+nesting once + +1 per extra conditional arm.
            let extra_arms = arms
                .iter()
                .filter(|a| matches!(a, lang_syntax::syntax::GuardArm::Cond { .. }))
                .count()
                .saturating_sub(1);
            let cost = 1 + nesting + extra_arms;
            *total += cost;
            hotspots.push((line_number_at(src, node.span.start), cost, "guard match"));
            for arm in arms {
                match arm {
                    lang_syntax::syntax::GuardArm::Cond { condition, body } => {
                        for item in &condition.items {
                            if let lang_syntax::syntax::ConditionItem::Expr(e) = item {
                                collect_logical_transitions(ast, src, *e, None, total, hotspots);
                            }
                        }
                        collect_cognitive(ast, src, *body, nesting + 1, total, hotspots);
                    }
                    lang_syntax::syntax::GuardArm::Wildcard(body) => {
                        collect_cognitive(ast, src, *body, nesting + 1, total, hotspots);
                    }
                }
            }
        }
        Expr::Derive { base, body, .. } => {
            collect_cognitive(ast, src, *base, nesting, total, hotspots);
            collect_cognitive(ast, src, *body, nesting, total, hotspots);
        }
        Expr::Block { statements, .. } => {
            for &s in statements {
                match &ast.stmt(s).value.kind {
                    StmtKind::Binding(binding) => {
                        if let Some(v) = binding.value {
                            collect_cognitive(ast, src, v, nesting, total, hotspots);
                        }
                        if let Some(fb) = binding.fallback {
                            *total += 1;
                            collect_cognitive(ast, src, fb, nesting + 1, total, hotspots);
                        }
                    }
                    StmtKind::Expr(e) | StmtKind::Defer { body: e, .. } => {
                        collect_cognitive(ast, src, *e, nesting, total, hotspots);
                    }
                    StmtKind::WithCall { call, .. } => {
                        collect_cognitive(ast, src, *call, nesting, total, hotspots);
                    }
                    _ => {}
                }
            }
        }
        Expr::Closure { body, .. } => {
            collect_cognitive(ast, src, *body, nesting + 1, total, hotspots);
        }
        Expr::Call { callee, args } => {
            collect_cognitive(ast, src, *callee, nesting, total, hotspots);
            for a in args {
                collect_cognitive(ast, src, a.value, nesting, total, hotspots);
            }
        }
        Expr::Pipeline { value, target, .. } => {
            collect_cognitive(ast, src, *value, nesting, total, hotspots);
            collect_cognitive(ast, src, *target, nesting, total, hotspots);
        }
        Expr::Binary { left, right, .. } => {
            collect_cognitive(ast, src, *left, nesting, total, hotspots);
            collect_cognitive(ast, src, *right, nesting, total, hotspots);
        }
        Expr::Unary { value, .. }
        | Expr::Cast { value, .. }
        | Expr::Meta(value)
        | Expr::Raw { base: value, .. }
        | Expr::Member { base: value, .. }
        | Expr::Transfer {
            value: Some(value), ..
        } => {
            collect_cognitive(ast, src, *value, nesting, total, hotspots);
        }
        Expr::TailJump { args, .. } => {
            for a in args {
                collect_cognitive(ast, src, a.value, nesting, total, hotspots);
            }
        }
        Expr::Index { base, index, .. } => {
            collect_cognitive(ast, src, *base, nesting, total, hotspots);
            collect_cognitive(ast, src, *index, nesting, total, hotspots);
        }
        Expr::Array(items) | Expr::Tuple(items) => {
            for &it in items {
                collect_cognitive(ast, src, it, nesting, total, hotspots);
            }
        }
        _ => {}
    }
}
