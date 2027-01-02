use std::collections::HashSet;

use lang_hir::{DefinitionId, Intrinsic};
use lang_source::{
    fix::{Fix, FixKind, FixSafety, TextEdit},
    span::Span,
};
use lang_syntax::syntax::{
    Ast, ConditionItem, Expr, ExprId, GuardArm, InTarget, Mode, Pattern, RecurArg, StmtId,
    StmtKind, StringPart,
};
use lang_ty::{Ty, TypedProgram};

use crate::{LintContext, passes::util::TypedEnv, registry};

use super::super::util::{is_zero_int, unwrap_refined_ty};
use super::{RecurLoopCtx, is_path_to_def, is_var_plus_one};

/// Case A: `per 0..len([ref] xs) as i` where `i` is ONLY used as `xs[i]`.
pub(super) fn check_prefer_per_on_per(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    expr_id: ExprId,
) {
    let TypedEnv {
        typed, ast, src, ..
    } = env;
    let spanned = ast.expr(expr_id);
    let loop_span = spanned.span;
    let Expr::Per {
        is_meta: false,
        source,
        mode: Mode::Plain,
        pattern,
        body,
        ..
    } = &spanned.value
    else {
        return;
    };
    let Expr::Range {
        start: Some(lo_expr),
        end: Some(hi_expr),
        inclusive: false,
    } = &ast.expr(*source).value
    else {
        return;
    };
    if !is_zero_int(ast, *lo_expr) {
        return;
    }
    let pat_id = match &ast.pattern(*pattern).value {
        Pattern::Typed { pattern, .. } => *pattern,
        _ => *pattern,
    };
    let Pattern::Binding(storage, cursor_name) = &ast.pattern(pat_id).value else {
        return;
    };
    if storage.mode != Mode::Plain {
        return;
    }
    let Some(cursor_def) = typed
        .hir
        .resolve(cursor_name.span)
        .and_then(|r| r.definition())
    else {
        return;
    };
    let Some(c) = extract_len_container(typed, ast, *hi_expr) else {
        return;
    };
    let mut usage = UsageScan {
        cursor_def,
        src_def: Some(c.def),
        skip_exprs: HashSet::new(),
        cursor_uses: 0,
        cursor_non_plain_index: false,
        src_maybe_mutated: false,
    };
    usage.visit_expr(typed, ast, *body, false);
    if usage.cursor_uses > 0 && !usage.cursor_non_plain_index && !usage.src_maybe_mutated {
        let src_txt = src.get(c.span.start..c.span.end).unwrap_or("xs");
        let elem_pat = match c.elem_pat_mode {
            Mode::Via => "via elem",
            Mode::Ref => "ref elem",
            _ => "elem",
        };
        ctx.report(
            &registry::PREFER_PER,
            loop_span,
            format!(
                "`per 0..len(...)` only indexing `{src_txt}` can iterate `{src_txt}` directly with `per {src_txt} as {elem_pat}`"
            ),
        )
        .with_help(format!("rewrite to `per {src_txt} as {elem_pat} {{ ... }}`"));
    }
}

/// Case B: Single-cursor `loop lo..hi as i` (with 0 or 1 extra accumulator slot) stepping `+1`.
pub(super) fn check_prefer_per_on_loop(
    ctx: &mut LintContext<'_>,
    loop_ctx: &RecurLoopCtx<'_>,
    allow_diverge: bool,
) {
    let RecurLoopCtx {
        env:
            TypedEnv {
                typed,
                file_id,
                ast,
                src,
            },
        loop_span,
        inits,
        spec,
        body,
        exit,
        jumps,
        ..
    } = *loop_ctx;

    if allow_diverge || jumps.is_empty() {
        return;
    }
    if spec
        .invariants
        .iter()
        .any(|inv| matches!(inv.kind, lang_syntax::syntax::WhereProofKind::Recur(_)))
    {
        return;
    }
    // `per` supports 0-state traversal (inits.len() == 1) or 1-state fold (inits.len() == 2).
    // Multi-state loops with >= 2 non-cursor slots stay as `loop`.
    if inits.len() > 2 {
        return;
    }

    let state_inits = inits;

    for (state_idx, init) in state_inits.iter().enumerate() {
        let Expr::Range {
            start: Some(lo_expr),
            end: Some(hi_expr),
            inclusive,
        } = &ast.expr(init.value).value
        else {
            continue;
        };
        let pat_id = match &ast.pattern(init.pattern).value {
            Pattern::Typed { pattern, .. } => *pattern,
            _ => init.pattern,
        };
        let Pattern::Binding(storage, cursor_name) = &ast.pattern(pat_id).value else {
            continue;
        };
        if storage.mode != Mode::Plain {
            continue;
        }
        let Some(cursor_def) = typed
            .hir
            .resolve(cursor_name.span)
            .and_then(|r| r.definition())
        else {
            continue;
        };

        // Cursor must not be referenced by `else` exit block, `where` invariants, or `where` helpers.
        if exit.is_some_and(|e| expr_references_def(typed, ast, e, cursor_def)) {
            continue;
        }
        if spec.invariants.iter().any(|inv| match &inv.kind {
            lang_syntax::syntax::WhereProofKind::Entry(pred)
            | lang_syntax::syntax::WhereProofKind::Exit(pred) => {
                refinement_pred_references_def(typed, ast, pred, cursor_def)
            }
            lang_syntax::syntax::WhereProofKind::Recur(es) => es
                .iter()
                .any(|&e| expr_references_def(typed, ast, e, cursor_def)),
        }) {
            continue;
        }
        if spec
            .helpers
            .iter()
            .any(|&h| stmt_references_def(typed, ast, h, cursor_def))
        {
            continue;
        }

        // For 2-slot `loop lo..hi as i, acc_init as acc ... else { acc }`, only suggest fold `per`
        // when `else` simply returns the accumulator binding (not a distinct fallback expression).
        if state_inits.len() == 2 {
            let other_idx = 1 - state_idx;
            let Some(other_init) = state_inits.get(other_idx) else {
                continue;
            };
            let Some(exit_expr) = exit else {
                continue;
            };
            let other_pat = match &ast.pattern(other_init.pattern).value {
                Pattern::Typed { pattern, .. } => *pattern,
                _ => other_init.pattern,
            };
            let Pattern::Binding(_, acc_name) = &ast.pattern(other_pat).value else {
                continue;
            };
            let Some(acc_def) = typed
                .hir
                .resolve(acc_name.span)
                .and_then(|r| r.definition())
            else {
                continue;
            };
            let unwrapped_exit = super::super::util::unwrap_single_block_expr(ast, exit_expr);
            if !is_path_to_def(typed, ast, unwrapped_exit, acc_def) {
                continue;
            }
        }

        // Every direct `recur(...)` jump targeting this loop must advance `cursor_def` strictly by `+1`.
        let mut jump_step_exprs = HashSet::new();
        let mut all_jumps_step_one = true;
        for &(_, jump_args) in jumps {
            let is_named = jump_args.iter().any(|a| a.name.is_some());
            if is_named {
                let Some(jarg) = jump_args.iter().find(|a| {
                    a.name
                        .as_ref()
                        .is_some_and(|n| n.value == cursor_name.value)
                }) else {
                    all_jumps_step_one = false;
                    break;
                };
                if jarg.mode != Mode::Plain || !is_var_plus_one(typed, ast, jarg.value, cursor_def)
                {
                    all_jumps_step_one = false;
                    break;
                }
                jump_step_exprs.insert(jarg.value);
            } else {
                if jump_args.len() != state_inits.len() {
                    all_jumps_step_one = false;
                    break;
                }
                let Some(jarg) = jump_args.get(state_idx) else {
                    all_jumps_step_one = false;
                    break;
                };
                if jarg.mode != Mode::Plain || !is_var_plus_one(typed, ast, jarg.value, cursor_def)
                {
                    all_jumps_step_one = false;
                    break;
                }
                jump_step_exprs.insert(jarg.value);
            }
        }
        if !all_jumps_step_one {
            continue;
        }

        // Check whether the loop is iterating `0..len([ref] src)` over an array or bytes.
        let container = if !*inclusive && is_zero_int(ast, *lo_expr) {
            extract_len_container(typed, ast, *hi_expr)
        } else {
            None
        };

        let mut usage = UsageScan {
            cursor_def,
            src_def: container.as_ref().map(|c| c.def),
            skip_exprs: jump_step_exprs,
            cursor_uses: 0,
            cursor_non_plain_index: false,
            src_maybe_mutated: false,
        };
        usage.visit_expr(typed, ast, body, false);

        let range_span = ast.expr(init.value).span;
        let range_txt = src
            .get(range_span.start..range_span.end)
            .unwrap_or("lo..hi");

        if let Some(c) = container
            && usage.cursor_uses > 0
            && !usage.cursor_non_plain_index
            && !usage.src_maybe_mutated
        {
            let src_txt = src.get(c.span.start..c.span.end).unwrap_or("xs");
            let elem_pat = match c.elem_pat_mode {
                Mode::Via => "via elem",
                Mode::Ref => "ref elem",
                _ => "elem",
            };
            ctx.report(
                &registry::PREFER_PER,
                loop_span,
                format!(
                    "range `loop` indexing `{src_txt}` with `+1` step can use `per {src_txt} as {elem_pat}`"
                ),
            )
            .with_help(format!("rewrite to `per {src_txt} as {elem_pat}`"));
            return;
        }

        let pat_txt = if usage.cursor_uses == 0 {
            "_"
        } else {
            cursor_name.value.as_str()
        };
        let per_clause = if pat_txt == "_" {
            format!("per {range_txt}")
        } else {
            format!("per {range_txt} as {pat_txt}")
        };
        let mut builder = ctx
            .report(
                &registry::PREFER_PER,
                loop_span,
                format!("range `loop` with `+1` step can use `{per_clause}`"),
            )
            .with_help(format!("rewrite to `{per_clause}`"));
        if state_inits.len() == 1
            && let Some(fix) = build_range_prefer_per_fix(
                file_id,
                ast,
                src,
                loop_span,
                init,
                pat_txt,
                body,
                exit.is_some(),
                jumps,
            )
        {
            builder = builder.with_fix(fix);
        }
        let _ = builder;
        return;
    }
}

#[allow(clippy::too_many_arguments)]
fn build_range_prefer_per_fix(
    file_id: lang_source::span::FileId,
    ast: &Ast,
    src: &str,
    loop_span: Span,
    init: &lang_syntax::syntax::LoopInit,
    pat_txt: &str,
    body: ExprId,
    has_exit: bool,
    jumps: &[(Span, &[RecurArg])],
) -> Option<Fix> {
    if !src.get(loop_span.start..loop_span.end)?.starts_with("loop") {
        return None;
    }
    let range_span = ast.expr(init.value).span;
    let full_pat_span = ast.pattern(init.pattern).span;
    let header_span = Span::new(file_id, loop_span.start, full_pat_span.end);
    if src.get(header_span.start..header_span.end)?.contains("--") {
        return None;
    }
    let range_txt = src.get(range_span.start..range_span.end)?;
    let new_header = if pat_txt == "_" {
        format!("per {range_txt}")
    } else {
        let new_pat = if matches!(ast.pattern(init.pattern).value, Pattern::Typed { .. }) {
            src.get(full_pat_span.start..full_pat_span.end)?
        } else {
            pat_txt
        };
        format!("per {range_txt} as {new_pat}")
    };
    let mut edits = vec![TextEdit::new(header_span, new_header.clone())];

    // Check whether single-slot unit loop ends with a sole trailing `recur(i + 1)`.
    let sole_trailing_jump = if !has_exit && jumps.len() == 1 {
        if let Expr::Block {
            statements,
            helpers,
        } = &ast.expr(body).value
            && helpers.is_empty()
            && let Some(&last_stmt) = statements.last()
            && let StmtKind::Expr(last_expr) = ast.stmt(last_stmt).value.kind
            && let Some(&(first_jump_span, _)) = jumps.first()
            && ast.expr(last_expr).span == first_jump_span
        {
            Some(ast.stmt(last_stmt).span)
        } else {
            None
        }
    } else {
        None
    };

    if let Some(stmt_span) = sole_trailing_jump {
        let mut del_start = stmt_span.start;
        let bytes = src.as_bytes();
        while del_start > 0 && matches!(bytes.get(del_start - 1), Some(b' ' | b'\t')) {
            del_start -= 1;
        }
        if del_start > 0 && bytes.get(del_start - 1) == Some(&b'\n') {
            del_start -= 1;
        }
        let del_span = Span::new(file_id, del_start, stmt_span.end);
        if src.get(del_span.start..del_span.end)?.contains("--") {
            return None;
        }
        edits.push(TextEdit::new(del_span, String::new()));
    } else {
        for &(jump_span, _) in jumps {
            if src.get(jump_span.start..jump_span.end)?.contains("--") {
                return None;
            }
            edits.push(TextEdit::new(jump_span, "onward".to_owned()));
        }
    }

    Some(Fix {
        id: format!("prefer_per:{}:{}", file_id.0, header_span.start),
        title: format!("Rewrite to `{new_header}`"),
        safety: FixSafety::Safe,
        kind: FixKind::Lint,
        is_preferred: true,
        is_organize_imports: false,
        edits,
        delta: None,
    })
}

struct ContainerTarget {
    def: DefinitionId,
    span: lang_source::span::Span,
    elem_pat_mode: Mode,
}

fn extract_len_container(
    typed: &TypedProgram,
    ast: &Ast,
    hi_expr: ExprId,
) -> Option<ContainerTarget> {
    let Expr::Call { callee, args } = &ast.expr(hi_expr).value else {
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
    let Expr::Path(src_p) = &ast.expr(arg0.value).value else {
        return None;
    };
    let src_def = typed.hir.resolve(src_p.span).and_then(|r| r.definition())?;
    let src_span = ast.expr(arg0.value).span;
    let src_ty = typed.types.get(&src_span).map(unwrap_refined_ty)?;
    let elem_pat_mode = match src_ty {
        Ty::Bytes => Mode::Plain,
        Ty::Array(elem) => {
            if elem.mode.variable || may_contain_linear(typed, &elem.ty, &mut HashSet::new()) {
                return None;
            }
            match elem.mode.mode {
                Mode::Plain => Mode::Plain,
                Mode::Via => Mode::Via,
                Mode::Ref | Mode::Mut | Mode::Shared => Mode::Ref,
                Mode::New => return None,
            }
        }
        _ => return None,
    };
    Some(ContainerTarget {
        def: src_def,
        span: src_span,
        elem_pat_mode,
    })
}

fn may_contain_linear(typed: &TypedProgram, ty: &Ty, seen: &mut HashSet<DefinitionId>) -> bool {
    let ty = unwrap_refined_ty(ty);
    if typed.is_linear_root(ty) {
        return true;
    }
    match ty {
        Ty::Array(item) => may_contain_linear(typed, &item.ty, seen),
        Ty::Map(k, v) => {
            may_contain_linear(typed, k, seen) || may_contain_linear(typed, &v.ty, seen)
        }
        Ty::Set(e) => may_contain_linear(typed, e, seen),
        Ty::Tuple(items) => items
            .iter()
            .any(|item| may_contain_linear(typed, &item.ty, seen)),
        Ty::Record(fields, _) => fields
            .values()
            .any(|f| may_contain_linear(typed, &f.ty, seen)),
        Ty::Adt(adt) => {
            if !seen.insert(adt.definition) {
                return false;
            }
            adt.arguments.iter().any(|arg| match arg {
                lang_ty::GenericValue::Type(inner) => may_contain_linear(typed, inner, seen),
                _ => false,
            })
        }
        _ => false,
    }
}

struct UsageScan {
    cursor_def: DefinitionId,
    src_def: Option<DefinitionId>,
    skip_exprs: HashSet<ExprId>,
    cursor_uses: usize,
    cursor_non_plain_index: bool,
    src_maybe_mutated: bool,
}

pub(super) fn expr_references_def(
    typed: &TypedProgram,
    ast: &Ast,
    expr_id: ExprId,
    def: DefinitionId,
) -> bool {
    let mut scan = UsageScan {
        cursor_def: def,
        src_def: None,
        skip_exprs: HashSet::new(),
        cursor_uses: 0,
        cursor_non_plain_index: false,
        src_maybe_mutated: false,
    };
    scan.visit_expr(typed, ast, expr_id, false);
    scan.cursor_uses > 0
}

fn refinement_pred_references_def(
    typed: &TypedProgram,
    ast: &Ast,
    pred: &lang_syntax::syntax::RefinementPred,
    def: DefinitionId,
) -> bool {
    match pred {
        lang_syntax::syntax::RefinementPred::Named(p) => {
            typed.hir.resolve(p.span).and_then(|r| r.definition()) == Some(def)
        }
        lang_syntax::syntax::RefinementPred::Expr(e)
        | lang_syntax::syntax::RefinementPred::Lambda { body: e, .. } => {
            expr_references_def(typed, ast, *e, def)
        }
        lang_syntax::syntax::RefinementPred::Range { start, end, .. } => start
            .iter()
            .chain(end)
            .any(|&e| expr_references_def(typed, ast, e, def)),
        lang_syntax::syntax::RefinementPred::In { target, .. } => match target {
            InTarget::Range { start, end, .. } => start
                .iter()
                .chain(end)
                .any(|&e| expr_references_def(typed, ast, e, def)),
            InTarget::Expr(e) => expr_references_def(typed, ast, *e, def),
        },
    }
}

pub(super) fn stmt_references_def(
    typed: &TypedProgram,
    ast: &Ast,
    stmt_id: StmtId,
    def: DefinitionId,
) -> bool {
    let mut scan = UsageScan {
        cursor_def: def,
        src_def: None,
        skip_exprs: HashSet::new(),
        cursor_uses: 0,
        cursor_non_plain_index: false,
        src_maybe_mutated: false,
    };
    scan.visit_stmt(typed, ast, stmt_id);
    scan.cursor_uses > 0
}

pub(super) fn expr_mutates_root(
    typed: &TypedProgram,
    ast: &Ast,
    expr_id: ExprId,
    src_def: DefinitionId,
) -> bool {
    let mut scan = UsageScan {
        cursor_def: src_def,
        src_def: Some(src_def),
        skip_exprs: HashSet::new(),
        cursor_uses: 0,
        cursor_non_plain_index: false,
        src_maybe_mutated: false,
    };
    scan.visit_expr(typed, ast, expr_id, false);
    scan.src_maybe_mutated
}

impl UsageScan {
    fn is_src(&self, typed: &TypedProgram, ast: &Ast, id: ExprId) -> bool {
        self.src_def
            .is_some_and(|sd| is_path_to_def(typed, ast, id, sd))
    }

    fn references_src_root(&self, typed: &TypedProgram, ast: &Ast, id: ExprId) -> bool {
        if self.is_src(typed, ast, id) {
            return true;
        }
        match &ast.expr(id).value {
            Expr::Member { base, .. }
            | Expr::Raw { base, .. }
            | Expr::Index { base, .. }
            | Expr::Unary { value: base, .. } => self.references_src_root(typed, ast, *base),
            _ => false,
        }
    }

    fn visit_stmt(&mut self, typed: &TypedProgram, ast: &Ast, stmt_id: StmtId) {
        match &ast.stmt(stmt_id).value.kind {
            StmtKind::Expr(e) | StmtKind::Defer { body: e, .. } => {
                self.visit_expr(typed, ast, *e, false);
            }
            StmtKind::Binding(b) => {
                let non_plain_pat = pattern_binds_non_plain(ast, b.pattern);
                if let Some(v) = b.value {
                    self.visit_expr(typed, ast, v, non_plain_pat);
                }
                if let Some(fb) = b.fallback {
                    self.visit_expr(typed, ast, fb, false);
                }
            }
            StmtKind::With(handlers) => {
                for h in handlers {
                    self.visit_expr(typed, ast, h.value, false);
                }
            }
            StmtKind::WithCall { call, .. } => self.visit_expr(typed, ast, *call, false),
            StmtKind::Function(f) => {
                if let Some(b) = f.body {
                    self.visit_expr(typed, ast, b, false);
                }
                for &h in &f.helpers {
                    self.visit_stmt(typed, ast, h);
                }
            }
            _ => {}
        }
    }

    fn visit_expr(
        &mut self,
        typed: &TypedProgram,
        ast: &Ast,
        expr_id: ExprId,
        non_plain_ctx: bool,
    ) {
        if self.skip_exprs.contains(&expr_id) {
            return;
        }
        match &ast.expr(expr_id).value {
            Expr::Path(p) => {
                let def = typed.hir.resolve(p.span).and_then(|r| r.definition());
                if def == Some(self.cursor_def) {
                    self.cursor_uses += 1;
                    self.cursor_non_plain_index = true;
                }
            }
            Expr::Index { base, index, safe } => {
                if !*safe
                    && !non_plain_ctx
                    && self.is_src(typed, ast, *base)
                    && is_path_to_def(typed, ast, *index, self.cursor_def)
                {
                    self.cursor_uses += 1;
                    return;
                }
                self.visit_expr(typed, ast, *base, non_plain_ctx);
                self.visit_expr(typed, ast, *index, false);
            }
            Expr::Unary { op, value } => {
                let is_mode_op = matches!(op.value.as_str(), "ref" | "mut" | "^mut");
                if matches!(op.value.as_str(), "mut" | "^mut")
                    && self.references_src_root(typed, ast, *value)
                {
                    self.src_maybe_mutated = true;
                }
                self.visit_expr(typed, ast, *value, non_plain_ctx || is_mode_op);
            }
            Expr::Binary { op, left, right } => {
                if op.value == "=" {
                    if self.references_src_root(typed, ast, *left) {
                        self.src_maybe_mutated = true;
                    }
                    self.visit_expr(typed, ast, *left, true);
                    self.visit_expr(typed, ast, *right, false);
                } else {
                    self.visit_expr(typed, ast, *left, false);
                    self.visit_expr(typed, ast, *right, false);
                }
            }
            Expr::Call { callee, args } => {
                // Be conservative if a local `where` helper is called (it might capture `mut src`).
                if let Expr::Path(p) = &ast.expr(*callee).value
                    && let Some(def) = typed.hir.resolve(p.span).and_then(|r| r.definition())
                    && typed
                        .hir
                        .scope_parent(typed.hir.definition(def).scope)
                        .is_some()
                {
                    self.src_maybe_mutated = true;
                }
                self.visit_expr(typed, ast, *callee, false);
                for arg in args {
                    if matches!(arg.mode, Mode::Mut | Mode::Shared)
                        && self.references_src_root(typed, ast, arg.value)
                    {
                        self.src_maybe_mutated = true;
                    }
                    let arg_non_plain = !matches!(arg.mode, Mode::Plain);
                    self.visit_expr(typed, ast, arg.value, arg_non_plain);
                }
            }
            Expr::Pipeline {
                value,
                mode,
                target,
                ..
            } => {
                if matches!(mode, Mode::Mut | Mode::Shared)
                    && self.references_src_root(typed, ast, *value)
                {
                    self.src_maybe_mutated = true;
                }
                self.visit_expr(typed, ast, *value, !matches!(mode, Mode::Plain));
                self.visit_expr(typed, ast, *target, false);
            }
            Expr::Block {
                statements,
                helpers,
            } => {
                for &s in statements {
                    self.visit_stmt(typed, ast, s);
                }
                for &h in helpers {
                    self.visit_stmt(typed, ast, h);
                }
            }
            Expr::If {
                condition, yes, no, ..
            } => {
                for item in &condition.items {
                    match item {
                        ConditionItem::Expr(c) => self.visit_expr(typed, ast, *c, false),
                        ConditionItem::Let { pattern, value, .. } => {
                            self.visit_expr(
                                typed,
                                ast,
                                *value,
                                pattern_binds_non_plain(ast, *pattern),
                            );
                        }
                    }
                }
                self.visit_expr(typed, ast, *yes, false);
                if let Some(n) = no {
                    self.visit_expr(typed, ast, *n, false);
                }
            }
            Expr::Match {
                mode, value, arms, ..
            } => {
                if matches!(mode, Mode::Mut | Mode::Shared)
                    && self.references_src_root(typed, ast, *value)
                {
                    self.src_maybe_mutated = true;
                }
                self.visit_expr(typed, ast, *value, !matches!(mode, Mode::Plain));
                fn visit_arms(
                    v: &mut UsageScan,
                    typed: &TypedProgram,
                    ast: &Ast,
                    arms: &[lang_syntax::syntax::MatchArm],
                ) {
                    for arm in arms {
                        match arm {
                            lang_syntax::syntax::MatchArm::Case { guard, body, .. } => {
                                if let Some(g) = guard {
                                    for item in &g.items {
                                        match item {
                                            ConditionItem::Expr(c) => {
                                                v.visit_expr(typed, ast, *c, false);
                                            }
                                            ConditionItem::Let { pattern, value, .. } => {
                                                v.visit_expr(
                                                    typed,
                                                    ast,
                                                    *value,
                                                    pattern_binds_non_plain(ast, *pattern),
                                                );
                                            }
                                        }
                                    }
                                }
                                v.visit_expr(typed, ast, *body, false);
                            }
                            lang_syntax::syntax::MatchArm::Expansion(
                                lang_syntax::syntax::TemplateExpansion::Each {
                                    source,
                                    items: arms,
                                    ..
                                },
                            ) => {
                                v.visit_expr(typed, ast, *source, false);
                                visit_arms(v, typed, ast, arms);
                            }
                            lang_syntax::syntax::MatchArm::Expansion(
                                lang_syntax::syntax::TemplateExpansion::Select {
                                    condition,
                                    yes,
                                    no,
                                    ..
                                },
                            ) => {
                                for item in &condition.items {
                                    match item {
                                        ConditionItem::Expr(c) => {
                                            v.visit_expr(typed, ast, *c, false);
                                        }
                                        ConditionItem::Let { pattern, value, .. } => {
                                            v.visit_expr(
                                                typed,
                                                ast,
                                                *value,
                                                pattern_binds_non_plain(ast, *pattern),
                                            );
                                        }
                                    }
                                }
                                visit_arms(v, typed, ast, yes);
                                visit_arms(v, typed, ast, no);
                            }
                        }
                    }
                }
                visit_arms(self, typed, ast, arms);
            }
            Expr::GuardMatch { arms, .. } => {
                for arm in arms {
                    match arm {
                        GuardArm::Cond { condition, body } => {
                            for item in &condition.items {
                                match item {
                                    ConditionItem::Expr(c) => {
                                        self.visit_expr(typed, ast, *c, false);
                                    }
                                    ConditionItem::Let { pattern, value, .. } => {
                                        self.visit_expr(
                                            typed,
                                            ast,
                                            *value,
                                            pattern_binds_non_plain(ast, *pattern),
                                        );
                                    }
                                }
                            }
                            self.visit_expr(typed, ast, *body, false);
                        }
                        GuardArm::Wildcard(body) => self.visit_expr(typed, ast, *body, false),
                    }
                }
            }
            Expr::Per {
                source,
                mode,
                state,
                body,
                exit,
                ..
            } => {
                self.visit_expr(typed, ast, *source, !matches!(mode, Mode::Plain));
                if let Some(st) = state {
                    if matches!(st.mode, Mode::Mut | Mode::Shared)
                        && self.references_src_root(typed, ast, st.value)
                    {
                        self.src_maybe_mutated = true;
                    }
                    self.visit_expr(typed, ast, st.value, !matches!(st.mode, Mode::Plain));
                }
                self.visit_expr(typed, ast, *body, false);
                if let Some(e) = exit {
                    self.visit_expr(typed, ast, *e, false);
                }
            }
            Expr::Loop {
                inits, body, exit, ..
            } => {
                for init in inits {
                    if matches!(init.mode, Mode::Mut | Mode::Shared)
                        && self.references_src_root(typed, ast, init.value)
                    {
                        self.src_maybe_mutated = true;
                    }
                    self.visit_expr(typed, ast, init.value, !matches!(init.mode, Mode::Plain));
                }
                self.visit_expr(typed, ast, *body, false);
                if let Some(e) = exit {
                    self.visit_expr(typed, ast, *e, false);
                }
            }
            Expr::RecurJump { args } => {
                for arg in args {
                    if matches!(arg.mode, Mode::Mut | Mode::Shared)
                        && self.references_src_root(typed, ast, arg.value)
                    {
                        self.src_maybe_mutated = true;
                    }
                    self.visit_expr(typed, ast, arg.value, !matches!(arg.mode, Mode::Plain));
                }
            }
            Expr::Closure { body, .. } => self.visit_expr(typed, ast, *body, false),
            Expr::Derive { base, body, .. } => {
                self.visit_expr(typed, ast, *base, false);
                self.visit_expr(typed, ast, *body, false);
            }
            Expr::Member { base, .. } | Expr::Raw { base, .. } => {
                self.visit_expr(typed, ast, *base, non_plain_ctx);
            }
            Expr::Cast { value, .. } | Expr::Meta(value) => {
                self.visit_expr(typed, ast, *value, false);
            }
            Expr::Range { start, end, .. } => {
                if let Some(s) = start {
                    self.visit_expr(typed, ast, *s, false);
                }
                if let Some(e) = end {
                    self.visit_expr(typed, ast, *e, false);
                }
            }
            Expr::In { value, target, .. } => {
                self.visit_expr(typed, ast, *value, false);
                match target {
                    InTarget::Range { start, end, .. } => {
                        if let Some(s) = start {
                            self.visit_expr(typed, ast, *s, false);
                        }
                        if let Some(e) = end {
                            self.visit_expr(typed, ast, *e, false);
                        }
                    }
                    InTarget::Expr(e) => self.visit_expr(typed, ast, *e, false),
                }
            }
            Expr::Wrap { args, .. } => {
                for arg in args {
                    if matches!(arg.mode, Mode::Mut | Mode::Shared)
                        && self.references_src_root(typed, ast, arg.value)
                    {
                        self.src_maybe_mutated = true;
                    }
                    self.visit_expr(typed, ast, arg.value, !matches!(arg.mode, Mode::Plain));
                }
            }
            Expr::DynamicMember { member, args, .. } => {
                self.visit_expr(typed, ast, *member, false);
                if let Some(args) = args {
                    for arg in args {
                        self.visit_expr(typed, ast, arg.value, !matches!(arg.mode, Mode::Plain));
                    }
                }
            }
            Expr::Record { fields, spread, .. } => {
                for f in fields {
                    if let Some(v) = f.explicit_value() {
                        self.visit_expr(typed, ast, v, false);
                    }
                }
                if let Some(sp) = spread {
                    self.visit_expr(typed, ast, *sp, false);
                }
            }
            Expr::MappedRecord {
                iterable,
                key,
                value,
                ..
            } => {
                self.visit_expr(typed, ast, *iterable, false);
                self.visit_expr(typed, ast, *key, false);
                self.visit_expr(typed, ast, *value, false);
            }
            Expr::Array(items) | Expr::Tuple(items) => {
                for &item in items {
                    self.visit_expr(typed, ast, item, false);
                }
            }
            Expr::ArrayComp { source, body, .. } => {
                self.visit_expr(typed, ast, *source, false);
                self.visit_expr(typed, ast, *body, false);
            }
            Expr::Map(entries) => {
                for &(k, v) in entries {
                    self.visit_expr(typed, ast, k, false);
                    self.visit_expr(typed, ast, v, false);
                }
            }
            Expr::MapComp {
                source, key, value, ..
            } => {
                self.visit_expr(typed, ast, *source, false);
                self.visit_expr(typed, ast, *key, false);
                self.visit_expr(typed, ast, *value, false);
            }
            Expr::MappedTuple {
                iterable, value, ..
            } => {
                self.visit_expr(typed, ast, *iterable, false);
                self.visit_expr(typed, ast, *value, false);
            }
            Expr::Interpolated(parts) => {
                for part in parts {
                    if let StringPart::Interpolation(e) = part {
                        self.visit_expr(typed, ast, *e, false);
                    }
                }
            }
            Expr::Transfer { value: Some(v), .. } => self.visit_expr(typed, ast, *v, false),
            Expr::TailJump { args, .. } => {
                for a in args {
                    self.visit_expr(typed, ast, a.value, false);
                }
            }
            _ => {}
        }
    }
}

fn pattern_binds_non_plain(ast: &Ast, pat_id: lang_syntax::syntax::PatternId) -> bool {
    match &ast.pattern(pat_id).value {
        Pattern::Binding(storage, _) => storage.mode != Mode::Plain,
        Pattern::Typed { pattern, .. } => pattern_binds_non_plain(ast, *pattern),
        Pattern::Tuple(items) | Pattern::Or(items) => {
            items.iter().any(|&p| pattern_binds_non_plain(ast, p))
        }
        Pattern::Slice { elements, .. } => {
            elements.iter().any(|&p| pattern_binds_non_plain(ast, p))
        }
        Pattern::Record { fields, .. } => fields
            .iter()
            .any(|f| f.pattern.is_some_and(|p| pattern_binds_non_plain(ast, p))),
        Pattern::DynamicConstructor {
            payload: Some(p), ..
        } => pattern_binds_non_plain(ast, *p),
        Pattern::Constructor(_, Some(args)) | Pattern::Wrap(_, args) => {
            args.iter().any(|&p| pattern_binds_non_plain(ast, p))
        }
        Pattern::Subset { binding, .. } => pattern_binds_non_plain(ast, *binding),
        _ => false,
    }
}
