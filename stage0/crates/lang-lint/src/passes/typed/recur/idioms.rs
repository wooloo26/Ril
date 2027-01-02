use std::collections::HashSet;

use lang_hir::DefinitionId;
use lang_syntax::syntax::{
    Ast, ConditionItem, Expr, ExprId, GuardArm, InTarget, Mode, Pattern, StmtId, StmtKind,
    StringPart, Transfer,
};
use lang_ty::{Ty, TypedProgram};

use crate::{LintContext, passes::util::TypedEnv, registry};

use super::super::util::unwrap_refined_ty;
use super::prefer_in::{expr_mutates_root, expr_references_def, stmt_references_def};
use super::{is_array_push_callee, is_path_to_def};

#[derive(Clone, Copy)]
enum CompKind {
    Array,
    Map,
}

/// Checks adjacent block statements for:
/// 1. `prefer_comprehension`: `let mut out = [] / [:]; for ... as pat { ... push/insert ... }`
/// 2. `redundant_iter_allocation`: `let tmp = Map::entries(m); for tmp as ... { ... }`
pub(in crate::passes::typed) fn check_block_comprehension_and_iter_alloc(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    statements: &[StmtId],
) {
    let want_comp = ctx.may_fire(&registry::PREFER_COMPREHENSION);
    let want_iter_alloc = ctx.may_fire(&registry::REDUNDANT_ITER_ALLOCATION);
    if !want_comp && !want_iter_alloc {
        return;
    }
    let TypedEnv {
        typed, ast, src, ..
    } = env;

    for idx in 0..statements.len().saturating_sub(1) {
        let (Some(&s0), Some(&s1)) = (statements.get(idx), statements.get(idx + 1)) else {
            continue;
        };
        let StmtKind::Binding(binding) = &ast.stmt(s0).value.kind else {
            continue;
        };
        let Some(init_expr) = binding.value else {
            continue;
        };
        if binding.fallback.is_some() {
            continue;
        }
        let StmtKind::Expr(loop_expr_id) = ast.stmt(s1).value.kind else {
            continue;
        };
        let Expr::Per {
            is_meta: false,
            source,
            mode,
            pattern,
            state,
            spec,
            body,
            exit: None,
            ..
        } = &ast.expr(loop_expr_id).value
        else {
            continue;
        };

        // 1. `prefer_comprehension`
        if want_comp
            && !binding.storage.variable
            && binding.storage.mode == Mode::Mut
            && state.is_none()
            && spec.invariants.is_empty()
            && spec.helpers.is_empty()
            && let Pattern::Binding(st, out_name) = &ast.pattern(binding.pattern).value
            && !st.variable
            && st.mode == Mode::Plain
            && let Some(out_def) = typed
                .hir
                .resolve(out_name.span)
                .and_then(|r| r.definition())
        {
            let comp_kind = match &ast.expr(init_expr).value {
                Expr::Array(items) if items.is_empty() => Some(CompKind::Array),
                Expr::Map(entries) if entries.is_empty() => Some(CompKind::Map),
                _ => None,
            };
            if let Some(kind) = comp_kind {
                let out_ty = typed.bindings.get(&out_def).map(unwrap_refined_ty);
                let has_linear = out_ty.is_some_and(|t| match t {
                    Ty::Array(elem) => typed.is_must_consume(&elem.ty),
                    Ty::Map(k, v) => typed.is_must_consume(k) || typed.is_must_consume(&v.ty),
                    _ => false,
                });
                if !has_linear
                    && !expr_has_recur_jump_or_return(ast, *body)
                    && let Expr::Block {
                        statements: body_stmts,
                        helpers: body_helpers,
                    } = &ast.expr(*body).value
                    && body_helpers.is_empty()
                    && let Some((&last_body_stmt, prefix_stmts)) = body_stmts.split_last()
                    && let StmtKind::Expr(last_body_expr) = ast.stmt(last_body_stmt).value.kind
                {
                    let prefix_uses_out = prefix_stmts
                        .iter()
                        .any(|&st_id| stmt_references_def(typed, ast, st_id, out_def));
                    if !prefix_uses_out {
                        let src_span = ast.expr(*source).span;
                        let pat_span = ast.pattern(*pattern).span;
                        let src_txt = src.get(src_span.start..src_span.end).unwrap_or("src");
                        let omitted_wild = *mode == Mode::Plain
                            && matches!(ast.pattern(*pattern).value, Pattern::Wildcard);
                        let gen_header = if omitted_wild {
                            format!("per {src_txt}")
                        } else {
                            let pat_txt = src.get(pat_span.start..pat_span.end).unwrap_or("x");
                            let mode_prefix = match mode.as_str() {
                                Some(m) => format!("{m} "),
                                None => String::new(),
                            };
                            format!("per {src_txt} as {mode_prefix}{pat_txt}")
                        };
                        match kind {
                            CompKind::Array => {
                                if let Expr::Call { callee, args } = &ast.expr(last_body_expr).value
                                    && is_array_push_callee(typed, ast, *callee)
                                    && args.len() == 2
                                    && let (Some(dst_arg), Some(val_arg)) =
                                        (args.first(), args.get(1))
                                    && dst_arg.name.is_none()
                                    && dst_arg.mode == Mode::Mut
                                    && is_path_to_def(typed, ast, dst_arg.value, out_def)
                                    && val_arg.name.is_none()
                                    && val_arg.mode == Mode::Plain
                                    && !expr_references_def(typed, ast, val_arg.value, out_def)
                                {
                                    // Only suggest comprehension when the body is a single push expression
                                    // OR a single `let v = rhs; push(mut out, v)` binding pair.
                                    let effective_val = if prefix_stmts.is_empty() {
                                        Some(val_arg.value)
                                    } else if let [only_prefix] = prefix_stmts
                                        && let StmtKind::Binding(pre_b) =
                                            &ast.stmt(*only_prefix).value.kind
                                        && !pre_b.storage.variable
                                        && pre_b.storage.mode == Mode::Plain
                                        && pre_b.fallback.is_none()
                                        && let Some(pre_val) = pre_b.value
                                        && let Pattern::Binding(pre_st, pre_name) =
                                            &ast.pattern(pre_b.pattern).value
                                        && !pre_st.variable
                                        && pre_st.mode == Mode::Plain
                                        && let Some(pre_def) = typed
                                            .hir
                                            .resolve(pre_name.span)
                                            .and_then(|r| r.definition())
                                        && is_path_to_def(typed, ast, val_arg.value, pre_def)
                                    {
                                        Some(pre_val)
                                    } else {
                                        None
                                    };
                                    // Avoid duplicating `manual_array_extend` / `manual_array_slice` on plain copies
                                    // (`per arr as x { push(mut out, x) }` and `per lo..hi as i { push(mut out, arr[i]) }`).
                                    let is_plain_array_copy = effective_val.is_some_and(|ev| {
                                        let pat_inner = match &ast.pattern(*pattern).value {
                                            Pattern::Typed { pattern, .. } => *pattern,
                                            _ => *pattern,
                                        };
                                        let Some(edef) = (match &ast.pattern(pat_inner).value {
                                            Pattern::Binding(_, ename) => typed
                                                .hir
                                                .resolve(ename.span)
                                                .and_then(|r| r.definition()),
                                            _ => None,
                                        }) else {
                                            return false;
                                        };
                                        if matches!(
                                            typed.types.get(&src_span).map(unwrap_refined_ty),
                                            Some(Ty::Array(_))
                                        ) && is_path_to_def(typed, ast, ev, edef)
                                        {
                                            return true;
                                        }
                                        matches!(
                                            &ast.expr(*source).value,
                                            Expr::Range {
                                                start: Some(_),
                                                end: Some(_),
                                                inclusive: false,
                                            }
                                        ) && matches!(
                                            &ast.expr(ev).value,
                                            Expr::Index {
                                                base,
                                                index,
                                                safe: false,
                                            } if is_path_to_def(typed, ast, *index, edef)
                                                && typed
                                                    .types
                                                    .get(&ast.expr(*base).span)
                                                    .map(unwrap_refined_ty)
                                                    .is_some_and(|t| matches!(
                                                        t,
                                                        Ty::Array(elem)
                                                            if elem.mode.mode == Mode::Plain
                                                                && !elem.mode.variable
                                                    ))
                                        )
                                    });
                                    if let Some(ev) = effective_val
                                        && !is_plain_array_copy
                                    {
                                        let val_span = ast.expr(ev).span;
                                        let val_txt =
                                            src.get(val_span.start..val_span.end).unwrap_or("...");
                                        let suggestion = format!("[{gen_header} -> {val_txt}]");
                                        ctx.report(
                                            &registry::PREFER_COMPREHENSION,
                                            ast.expr(loop_expr_id).span,
                                            format!(
                                                "array populated unconditionally in `per` loop can use comprehension `{suggestion}`"
                                            ),
                                        )
                                        .with_help(format!("rewrite using `{suggestion}`"));
                                    }
                                }
                            }
                            CompKind::Map => {
                                if prefix_stmts.is_empty()
                                    && let Expr::Binary { op, left, right } =
                                        &ast.expr(last_body_expr).value
                                    && op.value == "="
                                    && let Expr::Index {
                                        base,
                                        index: key_expr,
                                        safe: false,
                                    } = &ast.expr(*left).value
                                    && is_path_to_def(typed, ast, *base, out_def)
                                    && !expr_references_def(typed, ast, *key_expr, out_def)
                                    && !expr_references_def(typed, ast, *right, out_def)
                                {
                                    let k_span = ast.expr(*key_expr).span;
                                    let v_span = ast.expr(*right).span;
                                    let k_txt = src.get(k_span.start..k_span.end).unwrap_or("k");
                                    let v_txt = src.get(v_span.start..v_span.end).unwrap_or("v");
                                    let suggestion = format!("[{gen_header} -> {k_txt}: {v_txt}]");
                                    ctx.report(
                                        &registry::PREFER_COMPREHENSION,
                                        ast.expr(loop_expr_id).span,
                                        format!(
                                            "map populated unconditionally in `per` loop can use comprehension `{suggestion}`"
                                        ),
                                    )
                                    .with_help(format!("rewrite using `{suggestion}`"));
                                }
                            }
                        }
                    }
                }
            }
        }

        // 2. `redundant_iter_allocation`: `let tmp = Map::entries(m); for tmp as ... { ... }`
        if want_iter_alloc
            && !binding.storage.variable
            && binding.storage.mode == Mode::Plain
            && let Pattern::Binding(st, tmp_name) = &ast.pattern(binding.pattern).value
            && !st.variable
            && st.mode == Mode::Plain
            && let Some(tmp_def) = typed
                .hir
                .resolve(tmp_name.span)
                .and_then(|r| r.definition())
            && let Some(alloc_info) = extract_iter_alloc_call(typed, ast, init_expr)
            && is_path_to_def(typed, ast, *source, tmp_def)
        {
            let used_in_body = expr_references_def(typed, ast, *body, tmp_def);
            let used_after = statements
                .get(idx + 2..)
                .unwrap_or_default()
                .iter()
                .any(|&later| stmt_references_def(typed, ast, later, tmp_def));
            let source_mutated = alloc_info
                .src_def
                .is_none_or(|sd| expr_mutates_root(typed, ast, *body, sd));
            if !used_in_body && !used_after && !source_mutated {
                let src_txt = src
                    .get(alloc_info.src_span.start..alloc_info.src_span.end)
                    .unwrap_or("src");
                ctx.report(
                    &registry::REDUNDANT_ITER_ALLOCATION,
                    ast.expr(init_expr).span,
                    format!(
                        "`{}` allocates an intermediate array solely for `per` iteration; iterate `{src_txt}` directly",
                        alloc_info.fn_label
                    ),
                )
                .with_help(format!(
                    "use `per {src_txt} as {}` directly",
                    alloc_info.pat_hint
                ));
            }
        }
    }
}

/// Checks direct `per Map::entries(m)` / `per Map::keys(m)` / `per Set::to_array(s)`
/// on `per` loops and array/map comprehensions.
pub(in crate::passes::typed) fn check_direct_iter_alloc(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    source_expr: ExprId,
    body_exprs: &[ExprId],
) {
    if !ctx.may_fire(&registry::REDUNDANT_ITER_ALLOCATION) {
        return;
    }
    let TypedEnv {
        typed, ast, src, ..
    } = env;
    let Some(alloc_info) = extract_iter_alloc_call(typed, ast, source_expr) else {
        return;
    };
    let source_mutated = alloc_info.src_def.is_none_or(|sd| {
        body_exprs
            .iter()
            .any(|&b| expr_mutates_root(typed, ast, b, sd))
    });
    if source_mutated {
        return;
    }
    let src_txt = src
        .get(alloc_info.src_span.start..alloc_info.src_span.end)
        .unwrap_or("src");
    ctx.report(
        &registry::REDUNDANT_ITER_ALLOCATION,
        ast.expr(source_expr).span,
        format!(
            "`{}` allocates an intermediate array solely for iteration; iterate `{src_txt}` directly",
            alloc_info.fn_label
        ),
    )
    .with_help(format!(
        "use `per {src_txt} as {}` directly",
        alloc_info.pat_hint
    ));
}

struct IterAllocCall {
    fn_label: &'static str,
    pat_hint: &'static str,
    src_def: Option<DefinitionId>,
    src_span: lang_source::span::Span,
}

fn extract_iter_alloc_call(
    typed: &TypedProgram,
    ast: &Ast,
    expr_id: ExprId,
) -> Option<IterAllocCall> {
    let Expr::Call { callee, args } = &ast.expr(expr_id).value else {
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
    let def_id = typed
        .hir
        .resolve(callee_p.span)
        .and_then(|r| r.definition())?;
    let def = typed.hir.definition(def_id);
    let file_path = typed
        .hir
        .file(def.name.span.file)
        .path
        .to_string_lossy()
        .replace('\\', "/");
    let (fn_label, pat_hint) = if file_path.ends_with("std/map.ril") {
        match def.name.value.as_str() {
            "entries" => ("Map::entries", "(k, v)"),
            "keys" => ("Map::keys", "(k, _)"),
            _ => return None,
        }
    } else if file_path.ends_with("std/set.ril") && def.name.value == "to_array" {
        ("Set::to_array", "elem")
    } else {
        return None;
    };
    let src_span = ast.expr(arg0.value).span;
    let src_def = if let Expr::Path(sp) = &ast.expr(arg0.value).value {
        typed.hir.resolve(sp.span).and_then(|r| r.definition())
    } else {
        None
    };
    Some(IterAllocCall {
        fn_label,
        pat_hint,
        src_def,
        src_span,
    })
}

fn expr_has_recur_jump_or_return(ast: &Ast, expr_id: ExprId) -> bool {
    let mut visited = HashSet::new();
    fn visit_stmt(ast: &Ast, stmt_id: StmtId, visited: &mut HashSet<ExprId>) -> bool {
        match &ast.stmt(stmt_id).value.kind {
            StmtKind::Expr(e) | StmtKind::Defer { body: e, .. } => visit_expr(ast, *e, visited),
            StmtKind::Binding(b) => {
                b.value.is_some_and(|v| visit_expr(ast, v, visited))
                    || b.fallback.is_some_and(|f| visit_expr(ast, f, visited))
            }
            StmtKind::With(hs) => hs.iter().any(|h| visit_expr(ast, h.value, visited)),
            StmtKind::WithCall { call, .. } => visit_expr(ast, *call, visited),
            _ => false,
        }
    }
    fn visit_expr(ast: &Ast, expr_id: ExprId, visited: &mut HashSet<ExprId>) -> bool {
        if !visited.insert(expr_id) {
            return false;
        }
        match &ast.expr(expr_id).value {
            Expr::RecurJump { .. }
            | Expr::TailJump { .. }
            | Expr::Transfer {
                kind: Transfer::Return | Transfer::Leave | Transfer::Onward,
                ..
            } => true,
            // Do not descend into nested `Per`/`Loop` or `Closure` (their jumps/returns belong to them).
            Expr::Per { .. } | Expr::Loop { .. } | Expr::Closure { .. } => false,
            Expr::Block {
                statements,
                helpers,
            } => {
                statements.iter().any(|&s| visit_stmt(ast, s, visited))
                    || helpers.iter().any(|&h| visit_stmt(ast, h, visited))
            }
            Expr::If {
                condition, yes, no, ..
            } => {
                condition.items.iter().any(|item| match item {
                    ConditionItem::Expr(c) | ConditionItem::Let { value: c, .. } => {
                        visit_expr(ast, *c, visited)
                    }
                }) || visit_expr(ast, *yes, visited)
                    || no.is_some_and(|n| visit_expr(ast, n, visited))
            }
            Expr::Match { value, arms, .. } => {
                visit_expr(ast, *value, visited)
                    || arms.iter().any(|arm| {
                        let mut found = false;
                        arm.for_each_case(&mut |_, guard, body| {
                            if let Some(g) = guard {
                                for item in &g.items {
                                    match item {
                                        ConditionItem::Expr(c)
                                        | ConditionItem::Let { value: c, .. } => {
                                            found |= visit_expr(ast, *c, visited);
                                        }
                                    }
                                }
                            }
                            found |= visit_expr(ast, body, visited);
                        });
                        found
                    })
            }
            Expr::GuardMatch { arms, .. } => arms.iter().any(|arm| match arm {
                GuardArm::Cond { condition, body } => {
                    condition.items.iter().any(|item| match item {
                        ConditionItem::Expr(c) | ConditionItem::Let { value: c, .. } => {
                            visit_expr(ast, *c, visited)
                        }
                    }) || visit_expr(ast, *body, visited)
                }
                GuardArm::Wildcard(b) => visit_expr(ast, *b, visited),
            }),
            Expr::Binary { left, right, .. } => {
                visit_expr(ast, *left, visited) || visit_expr(ast, *right, visited)
            }
            Expr::Unary { value, .. }
            | Expr::Member { base: value, .. }
            | Expr::Raw { base: value, .. }
            | Expr::Cast { value, .. }
            | Expr::Meta(value) => visit_expr(ast, *value, visited),
            Expr::Call { callee, args } => {
                visit_expr(ast, *callee, visited)
                    || args.iter().any(|a| visit_expr(ast, a.value, visited))
            }
            Expr::Pipeline { value, target, .. } => {
                visit_expr(ast, *value, visited) || visit_expr(ast, *target, visited)
            }
            Expr::Index { base, index, .. } => {
                visit_expr(ast, *base, visited) || visit_expr(ast, *index, visited)
            }
            Expr::Array(items) | Expr::Tuple(items) => {
                items.iter().any(|&i| visit_expr(ast, i, visited))
            }
            Expr::Map(entries) => entries
                .iter()
                .any(|&(k, v)| visit_expr(ast, k, visited) || visit_expr(ast, v, visited)),
            Expr::Record { fields, spread, .. } => {
                fields.iter().any(|f| {
                    f.explicit_value()
                        .is_some_and(|v| visit_expr(ast, v, visited))
                }) || spread.is_some_and(|s| visit_expr(ast, s, visited))
            }
            Expr::Wrap { args, .. } => args.iter().any(|a| visit_expr(ast, a.value, visited)),
            Expr::Derive { base, body, .. } => {
                visit_expr(ast, *base, visited) || visit_expr(ast, *body, visited)
            }
            Expr::Interpolated(parts) => parts.iter().any(|p| match p {
                StringPart::Interpolation(e) => visit_expr(ast, *e, visited),
                StringPart::Text(_) => false,
            }),
            Expr::In { value, target, .. } => {
                visit_expr(ast, *value, visited)
                    || match target {
                        InTarget::Range { start, end, .. } => start
                            .iter()
                            .chain(end)
                            .any(|&e| visit_expr(ast, e, visited)),
                        InTarget::Expr(e) => visit_expr(ast, *e, visited),
                    }
            }
            Expr::Range { start, end, .. } => start
                .iter()
                .chain(end)
                .any(|&e| visit_expr(ast, e, visited)),
            Expr::ArrayComp { source, body, .. } => {
                visit_expr(ast, *source, visited) || visit_expr(ast, *body, visited)
            }
            Expr::MapComp {
                source, key, value, ..
            } => {
                visit_expr(ast, *source, visited)
                    || visit_expr(ast, *key, visited)
                    || visit_expr(ast, *value, visited)
            }
            _ => false,
        }
    }
    visit_expr(ast, expr_id, &mut visited)
}
