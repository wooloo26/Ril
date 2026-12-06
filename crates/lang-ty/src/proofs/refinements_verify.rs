use crate::{
    ProofAstArg, Ty, Value,
    check::{Checker, Env},
    dbm::{Atom, ProofPred},
};
use lang_hir::DefinitionId;
use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};
use lang_syntax::syntax::{self, Expr, ExprId, StmtKind};

use super::{LinExpr, ProofArgVal};

impl Checker<'_> {
    pub(crate) fn verify_expr_predicate(
        &mut self,
        env: &mut Env,
        pred_expr: ExprId,
        report_span: Span,
        guard_span: Span,
        msg_prefix: &str,
    ) {
        if env.flags.shadow || env.flow.refinements.dbm.unsat {
            return;
        }
        let mut scratch = env.flow.refinements.dbm.clone();
        if let Some(pred) = self.lower_expr_to_pred(env.dbm_ctx(), &mut scratch, pred_expr)
            && !scratch.entails(&pred)
        {
            let mut diag = Diagnostic::error(Code::E0323, report_span, msg_prefix.to_owned());
            if !self.hir.is_stdlib_file(guard_span.file) {
                diag = diag.with_label(guard_span, "required by this refinement predicate");
            }
            self.attach_proof_failure_notes(&mut diag, &scratch, &pred);
            self.diagnostics.push(diag);
        }
    }

    pub(crate) fn verify_ty_refinements(
        &mut self,
        env: &mut Env,
        expr: ExprId,
        expected_ty: &Ty,
        report_span: Span,
        msg_prefix: &str,
    ) {
        self.verify_ty_refinements_with_code(
            env,
            expr,
            expected_ty,
            report_span,
            msg_prefix,
            Code::E0323,
        );
    }

    pub(crate) fn verify_ty_refinements_with_code(
        &mut self,
        env: &mut Env,
        expr: ExprId,
        expected_ty: &Ty,
        report_span: Span,
        msg_prefix: &str,
        failure_code: Code,
    ) {
        use num_traits::ToPrimitive;
        if env.flags.shadow || env.flow.refinements.dbm.unsat {
            return;
        }
        let norm = self.normalize(expected_ty);
        match &norm {
            Ty::Literal(expected_val) => {
                let expr_span = self.ast(env.ctx.file).expr(expr).span;
                if let Some(actual_val) = self.staging.static_values.get(&expr_span) {
                    if actual_val != expected_val {
                        self.error(
                            failure_code,
                            report_span,
                            format!(
                                "{msg_prefix}: expected literal {}, got {}",
                                crate::render_preview(expected_val),
                                crate::render_preview(actual_val)
                            ),
                        );
                    }
                    return;
                }
                if let Expr::Literal(lit) = &self.ast(env.ctx.file).expr(expr).value
                    && let Ok(actual_val) = crate::literal(lit)
                {
                    if &actual_val != expected_val {
                        self.error(
                            failure_code,
                            report_span,
                            format!(
                                "{msg_prefix}: expected literal {}, got {}",
                                crate::render_preview(expected_val),
                                crate::render_preview(&actual_val)
                            ),
                        );
                    }
                    return;
                }
                if let Value::Int(n) = expected_val
                    && let Some(c) = n.to_i128()
                {
                    let mut scratch = env.flow.refinements.dbm.clone();
                    let a = self.expr_to_atom(env.dbm_ctx(), &mut scratch, expr);
                    let goal = ProofPred::diff_eq(Some(a), None, c);
                    if !scratch.entails(&goal) {
                        let mut diag = Diagnostic::error(
                            failure_code,
                            report_span,
                            format!("{msg_prefix}: value is not proved equal to {c}"),
                        );
                        self.attach_proof_failure_notes(&mut diag, &scratch, &goal);
                        self.diagnostics.push(diag);
                    }
                    return;
                }
                if let Some(actual_ty) = self.types.get(&expr_span)
                    && matches!(self.normalize(actual_ty), Ty::Literal(v) if &v == expected_val)
                {
                    return;
                }
                self.error(
                    failure_code,
                    report_span,
                    format!(
                        "{msg_prefix}: value is not statically proved equal to {}",
                        crate::render_preview(expected_val)
                    ),
                );
            }
            Ty::Refined(base, refs) => {
                self.verify_ty_refinements_with_code(
                    env,
                    expr,
                    base,
                    report_span,
                    msg_prefix,
                    failure_code,
                );
                for r in refs {
                    match r {
                        crate::TypeRefinement::IntRange { lo, hi, inclusive } => {
                            let mut scratch = env.flow.refinements.dbm.clone();
                            let val_atom = self.expr_to_atom(env.dbm_ctx(), &mut scratch, expr);
                            let subj = LinExpr::Pos {
                                atom: val_atom,
                                offset: 0,
                            };
                            let mut goals = Vec::new();
                            if let Some(lo_b) = lo
                                && let Some(lo_lin) =
                                    self.bound_expr_to_lin(env.dbm_ctx(), &mut scratch, lo_b)
                                && let Some(p) = LinExpr::compare("<=", lo_lin, subj.clone())
                            {
                                goals.push(p);
                            }
                            if let Some(hi_b) = hi
                                && let Some(hi_lin) =
                                    self.bound_expr_to_lin(env.dbm_ctx(), &mut scratch, hi_b)
                                && let Some(p) = LinExpr::compare(
                                    if *inclusive { "<=" } else { "<" },
                                    subj,
                                    hi_lin,
                                )
                            {
                                goals.push(p);
                            }
                            if !goals.is_empty() {
                                let goal = ProofPred::and(goals);
                                if !scratch.entails(&goal) {
                                    let mut diag = Diagnostic::error(
                                        failure_code,
                                        report_span,
                                        format!("{msg_prefix} '{}'", norm.display(self.hir)),
                                    );
                                    self.attach_proof_failure_notes(&mut diag, &scratch, &goal);
                                    self.diagnostics.push(diag);
                                }
                            }
                        }
                        crate::TypeRefinement::FloatRange { lo, hi, inclusive } => {
                            let mut scratch = env.flow.refinements.dbm.clone();
                            let val_atom = self.expr_to_atom(env.dbm_ctx(), &mut scratch, expr);
                            let mut goals = Vec::new();
                            if let Some(lo_b) = lo
                                && let Some(rhs) =
                                    self.float_bound_to_atom(env.dbm_ctx(), &mut scratch, lo_b)
                            {
                                goals.push(ProofPred::FloatBound {
                                    atom: val_atom.clone(),
                                    constraint: crate::dbm::FloatConstraint::Ge,
                                    rhs: Some(rhs),
                                    negated: false,
                                });
                            }
                            if let Some(hi_b) = hi
                                && let Some(rhs) =
                                    self.float_bound_to_atom(env.dbm_ctx(), &mut scratch, hi_b)
                            {
                                goals.push(ProofPred::FloatBound {
                                    atom: val_atom,
                                    constraint: if *inclusive {
                                        crate::dbm::FloatConstraint::Le
                                    } else {
                                        crate::dbm::FloatConstraint::Lt
                                    },
                                    rhs: Some(rhs),
                                    negated: false,
                                });
                            }
                            if !goals.is_empty() {
                                let goal = ProofPred::and(goals);
                                if !scratch.entails(&goal) {
                                    let mut diag = Diagnostic::error(
                                        failure_code,
                                        report_span,
                                        format!("{msg_prefix} '{}'", norm.display(self.hir)),
                                    );
                                    self.attach_proof_failure_notes(&mut diag, &scratch, &goal);
                                    self.diagnostics.push(diag);
                                }
                            }
                        }
                        crate::TypeRefinement::ArrayLen { lo, hi, inclusive } => {
                            let mut scratch = env.flow.refinements.dbm.clone();
                            let len_atom = scratch.fresh_temp();
                            self.constrain_len_expr(env.dbm_ctx(), &mut scratch, &len_atom, expr);
                            let subj = LinExpr::Pos {
                                atom: len_atom,
                                offset: 0,
                            };
                            let mut goals = Vec::new();
                            if let Some(lo_b) = lo
                                && let Some(lo_lin) =
                                    self.bound_expr_to_lin(env.dbm_ctx(), &mut scratch, lo_b)
                                && let Some(p) = LinExpr::compare("<=", lo_lin, subj.clone())
                            {
                                goals.push(p);
                            }
                            if let Some(hi_b) = hi
                                && let Some(hi_lin) =
                                    self.bound_expr_to_lin(env.dbm_ctx(), &mut scratch, hi_b)
                                && let Some(p) = LinExpr::compare(
                                    if *inclusive { "<=" } else { "<" },
                                    subj,
                                    hi_lin,
                                )
                            {
                                goals.push(p);
                            }
                            if !goals.is_empty() {
                                let goal = ProofPred::and(goals);
                                if !scratch.entails(&goal) {
                                    let mut diag = Diagnostic::error(
                                        failure_code,
                                        report_span,
                                        format!(
                                            "{msg_prefix}: array length does not satisfy '{}'",
                                            norm.display(self.hir)
                                        ),
                                    );
                                    self.attach_proof_failure_notes(&mut diag, &scratch, &goal);
                                    self.diagnostics.push(diag);
                                }
                            }
                        }
                        crate::TypeRefinement::ValueUnion(members) => {
                            let expr_span = self.ast(env.ctx.file).expr(expr).span;
                            // Fast path: literal value directly in the union.
                            let lit_val = self
                                .staging
                                .static_values
                                .get(&expr_span)
                                .cloned()
                                .or_else(|| {
                                    if let Expr::Literal(lit) =
                                        &self.ast(env.ctx.file).expr(expr).value
                                    {
                                        crate::literal(lit).ok()
                                    } else {
                                        None
                                    }
                                });
                            if let Some(val) = lit_val {
                                let matched = members.iter().any(|m| match m {
                                    crate::ValueUnionMember::Literal(lv) => lv == &val,
                                    crate::ValueUnionMember::IntRange { lo, hi, inclusive } => {
                                        let Value::Int(n) = &val else { return false };
                                        let Some(v) = n.to_i128() else { return false };
                                        let lo_ok = match lo {
                                            Some(crate::BoundExpr::Const(l)) => v >= *l,
                                            None => true,
                                            _ => false,
                                        };
                                        let hi_ok = match hi {
                                            Some(crate::BoundExpr::Const(h)) => {
                                                if *inclusive {
                                                    v <= *h
                                                } else {
                                                    v < *h
                                                }
                                            }
                                            None => true,
                                            _ => false,
                                        };
                                        lo_ok && hi_ok
                                    }
                                });
                                if !matched {
                                    self.error(
                                        failure_code,
                                        report_span,
                                        format!(
                                            "{msg_prefix}: literal {} is not in '{}'",
                                            crate::render(&val),
                                            norm.display(self.hir)
                                        ),
                                    );
                                }
                                continue;
                            }
                            if let Some(actual_ty) = self.types.get(&expr_span)
                                && self.normalize(actual_ty) == norm
                            {
                                continue;
                            }
                            // Integer range/literal union via DBM.
                            if **base == Ty::Int {
                                let mut scratch = env.flow.refinements.dbm.clone();
                                let val_atom = self.expr_to_atom(env.dbm_ctx(), &mut scratch, expr);
                                let subj = LinExpr::Pos {
                                    atom: val_atom,
                                    offset: 0,
                                };
                                let mut disj = Vec::new();
                                for m in members {
                                    match m {
                                        crate::ValueUnionMember::Literal(Value::Int(n)) => {
                                            if let Some(c) = n.to_i128()
                                                && let Some(p) = LinExpr::compare(
                                                    "==",
                                                    subj.clone(),
                                                    LinExpr::Const(c),
                                                )
                                            {
                                                disj.push(p);
                                            }
                                        }
                                        crate::ValueUnionMember::IntRange { lo, hi, inclusive } => {
                                            let mut parts = Vec::new();
                                            if let Some(lo_b) = lo
                                                && let Some(lo_lin) = self.bound_expr_to_lin(
                                                    env.dbm_ctx(),
                                                    &mut scratch,
                                                    lo_b,
                                                )
                                                && let Some(p) =
                                                    LinExpr::compare("<=", lo_lin, subj.clone())
                                            {
                                                parts.push(p);
                                            }
                                            if let Some(hi_b) = hi
                                                && let Some(hi_lin) = self.bound_expr_to_lin(
                                                    env.dbm_ctx(),
                                                    &mut scratch,
                                                    hi_b,
                                                )
                                                && let Some(p) = LinExpr::compare(
                                                    if *inclusive { "<=" } else { "<" },
                                                    subj.clone(),
                                                    hi_lin,
                                                )
                                            {
                                                parts.push(p);
                                            }
                                            if !parts.is_empty() {
                                                disj.push(ProofPred::and(parts));
                                            }
                                        }
                                        _ => {}
                                    }
                                }
                                if !disj.is_empty() {
                                    let goal = ProofPred::or(disj);
                                    if !scratch.entails(&goal) {
                                        let mut diag = Diagnostic::error(
                                            failure_code,
                                            report_span,
                                            format!("{msg_prefix} '{}'", norm.display(self.hir)),
                                        );
                                        self.attach_proof_failure_notes(&mut diag, &scratch, &goal);
                                        self.diagnostics.push(diag);
                                    }
                                    continue;
                                }
                            }
                            self.error(
                                failure_code,
                                report_span,
                                format!(
                                    "{msg_prefix}: value is not statically proved in '{}'",
                                    norm.display(self.hir)
                                ),
                            );
                        }
                        crate::TypeRefinement::SingletonExpr(bound) => {
                            let mut scratch = env.flow.refinements.dbm.clone();
                            let val_atom = self.expr_to_atom(env.dbm_ctx(), &mut scratch, expr);
                            let subj = LinExpr::Pos {
                                atom: val_atom,
                                offset: 0,
                            };
                            if let Some(rhs) =
                                self.bound_expr_to_lin(env.dbm_ctx(), &mut scratch, bound)
                                && let Some(goal) = LinExpr::compare("==", subj, rhs)
                                && !scratch.entails(&goal)
                            {
                                let mut diag = Diagnostic::error(
                                    failure_code,
                                    report_span,
                                    format!(
                                        "{msg_prefix}: value is not proved equal to '{}'",
                                        norm.display(self.hir)
                                    ),
                                );
                                self.attach_proof_failure_notes(&mut diag, &scratch, &goal);
                                self.diagnostics.push(diag);
                            }
                        }
                        crate::TypeRefinement::BoolSingleton { file, pred } => {
                            let mut scratch = env.flow.refinements.dbm.clone();
                            let expected_pred = match pred {
                                crate::BoolSingletonPred::Has { container, key } => {
                                    let mut eval_env = env.clone();
                                    eval_env.ctx.file = *file;
                                    self.key_expr_to_atom(eval_env.dbm_ctx(), &mut scratch, *key)
                                        .map(|ka| ProofPred::Contains {
                                            container: Atom::Val(container.clone()),
                                            key: ka,
                                            negated: false,
                                        })
                                }
                                crate::BoolSingletonPred::Expr(expr_id) => {
                                    let mut eval_env = env.clone();
                                    eval_env.ctx.file = *file;
                                    self.lower_expr_to_pred(
                                        eval_env.dbm_ctx(),
                                        &mut scratch,
                                        *expr_id,
                                    )
                                }
                                crate::BoolSingletonPred::Named { tf_id, value_args } => {
                                    let mut arg_vals = Vec::with_capacity(value_args.len());
                                    let mut ok = true;
                                    for opt in value_args {
                                        if let Some(v) = self.guard_arg_for_env(env, *file, *opt) {
                                            arg_vals.push(v);
                                        } else {
                                            ok = false;
                                            break;
                                        }
                                    }
                                    if ok {
                                        self.lower_and_instantiate_proof(
                                            env,
                                            &mut scratch,
                                            *tf_id,
                                            &arg_vals,
                                        )
                                        .ok()
                                        .flatten()
                                    } else {
                                        None
                                    }
                                }
                            };
                            if let Some(p) = expected_pred
                                && let Some(actual_pred) =
                                    self.lower_expr_to_pred(env.dbm_ctx(), &mut scratch, expr)
                            {
                                let not_p = p.negate();
                                let not_actual = actual_pred.negate();
                                let goal = ProofPred::or(vec![
                                    ProofPred::and(vec![actual_pred, p]),
                                    ProofPred::and(vec![not_actual, not_p]),
                                ]);
                                if !scratch.entails(&goal) {
                                    let mut diag = Diagnostic::error(
                                        failure_code,
                                        report_span,
                                        format!("{msg_prefix} '{}'", norm.display(self.hir)),
                                    );
                                    self.attach_proof_failure_notes(&mut diag, &scratch, &goal);
                                    self.diagnostics.push(diag);
                                }
                            }
                        }
                        crate::TypeRefinement::NamedGuard {
                            tf_id,
                            file,
                            value_args,
                            span,
                            ..
                        } => {
                            let mut arg_vals = Vec::with_capacity(1 + value_args.len());
                            arg_vals.push(ProofArgVal::Expr(expr));
                            let mut ok = true;
                            for opt in value_args {
                                if let Some(v) = self.guard_arg_for_env(env, *file, *opt) {
                                    arg_vals.push(v);
                                } else {
                                    ok = false;
                                    break;
                                }
                            }
                            if ok {
                                let mut scratch = env.flow.refinements.dbm.clone();
                                self.verify_proof_obligation_with_scratch_code(
                                    env,
                                    &mut scratch,
                                    *tf_id,
                                    &arg_vals,
                                    super::ProofReport {
                                        report_span,
                                        guard_span: *span,
                                        msg_prefix,
                                        failure_code,
                                    },
                                );
                            }
                        }
                        crate::TypeRefinement::ExprGuard {
                            file,
                            expr: pred_expr,
                            span,
                        } => {
                            let prev_file = std::mem::replace(&mut env.ctx.file, *file);
                            self.verify_expr_predicate(
                                env,
                                *pred_expr,
                                report_span,
                                *span,
                                msg_prefix,
                            );
                            env.ctx.file = prev_file;
                        }
                    }
                }
            }
            Ty::Tuple(expected_items) => {
                if let Expr::Tuple(expr_items) = self.ast(env.ctx.file).expr(expr).value.clone() {
                    for (item_expr, expected_member) in expr_items.iter().zip(expected_items) {
                        if Self::ty_contains_refinement(&expected_member.ty) {
                            let item_span = self.ast(env.ctx.file).expr(*item_expr).span;
                            self.verify_ty_refinements_with_code(
                                env,
                                *item_expr,
                                &expected_member.ty,
                                item_span,
                                msg_prefix,
                                failure_code,
                            );
                        }
                    }
                }
            }
            Ty::Record(expected_fields, _) => {
                if let Expr::Record { fields, .. } = self.ast(env.ctx.file).expr(expr).value.clone()
                {
                    for field in &fields {
                        if let Some(val_expr) = field.value
                            && let Some(expected_member) = expected_fields.get(&field.name.value)
                            && Self::ty_contains_refinement(&expected_member.ty)
                        {
                            let val_span = self.ast(env.ctx.file).expr(val_expr).span;
                            self.verify_ty_refinements_with_code(
                                env,
                                val_expr,
                                &expected_member.ty,
                                val_span,
                                msg_prefix,
                                failure_code,
                            );
                        }
                    }
                }
            }
            _ => {}
        }
    }

    pub(crate) fn violates_mutable_refinement_invariance(
        &mut self,
        env: &Env,
        actual: &Ty,
        expected: &Ty,
    ) -> bool {
        let a = self.normalize(actual);
        let b = self.normalize(expected);
        let a_has = matches!(a, Ty::Refined(..) | Ty::Literal(_));
        let b_has = matches!(b, Ty::Refined(..) | Ty::Literal(_));
        if !a_has && !b_has {
            return false;
        }
        // Passing an unrefined `[]T` to `mut xs: [n]T` where `n` is an implicit 0-quantity index
        // instantiates `n = Len(xs)` without widening any invariant on the caller's array.
        if let (Ty::Array(a_elem), Ty::Refined(b_base, b_refs)) = (&a, &b)
            && let Ty::Array(b_elem) = b_base.as_ref()
            && let [
                crate::TypeRefinement::ArrayLen {
                    lo: Some(crate::BoundExpr::Place(p1, 0)),
                    hi: Some(crate::BoundExpr::Place(p2, 0)),
                    inclusive: true,
                },
            ] = b_refs.as_slice()
            && p1 == p2
            && p1.path.is_empty()
            && self.hir.is_erased_index(p1.root)
        {
            return !self.equiv(env, &a_elem.ty, &b_elem.ty);
        }
        // Similarly passing `[5]T` to `mut xs: [n]T` where `n` is an implicit 0-quantity index.
        if let (Ty::Refined(a_base, a_refs), Ty::Refined(b_base, b_refs)) = (&a, &b)
            && let (Ty::Array(a_elem), Ty::Array(b_elem)) = (a_base.as_ref(), b_base.as_ref())
            && a_refs
                .iter()
                .any(|r| matches!(r, crate::TypeRefinement::ArrayLen { .. }))
            && let [
                crate::TypeRefinement::ArrayLen {
                    lo: Some(crate::BoundExpr::Place(p1, 0)),
                    hi: Some(crate::BoundExpr::Place(p2, 0)),
                    inclusive: true,
                },
            ] = b_refs.as_slice()
            && p1 == p2
            && p1.path.is_empty()
            && self.hir.is_erased_index(p1.root)
        {
            return !self.equiv(env, &a_elem.ty, &b_elem.ty);
        }
        !self.equiv(env, &a, &b)
    }

    pub(super) fn is_unstable_live_binding(&self, id: DefinitionId) -> bool {
        if !self.locals.live.contains(&id) {
            return false;
        }
        if self.locals.shared_live.contains(&id) {
            return true;
        }
        let def = self.hir.definition(id);
        let Some(stmt) = def.stmt else {
            return true;
        };
        match &self.ast(def.name.span.file).stmt(stmt).value.kind {
            StmtKind::Binding(binding) => {
                binding.storage.variable
                    || matches!(
                        binding.storage.mode,
                        syntax::Mode::Mut | syntax::Mode::Shared
                    )
            }
            StmtKind::Function(fun) => fun.signature.params.iter().any(|p| {
                p.name.as_ref().is_some_and(|n| n.span == def.name.span)
                    && matches!(p.mode, syntax::Mode::Mut | syntax::Mode::Shared)
            }),
            _ => false,
        }
    }

    pub(crate) fn check_stable_refinements(&mut self, ty: &Ty, span: Span) {
        let mut unstable = None;
        let check_bound = |b: &crate::BoundExpr| -> Option<DefinitionId> {
            match b {
                crate::BoundExpr::Place(p, _) | crate::BoundExpr::Len(p, _)
                    if self.is_unstable_live_binding(p.root) =>
                {
                    Some(p.root)
                }
                _ => None,
            }
        };
        crate::check::transform(&self.normalize(ty), &mut |part| {
            if unstable.is_some() {
                return None;
            }
            if let Ty::Refined(_, refs) = part {
                for r in refs {
                    match r {
                        crate::TypeRefinement::IntRange { lo, hi, .. }
                        | crate::TypeRefinement::ArrayLen { lo, hi, .. } => {
                            if let Some(b) = lo {
                                unstable = unstable.or_else(|| check_bound(b));
                            }
                            if let Some(b) = hi {
                                unstable = unstable.or_else(|| check_bound(b));
                            }
                        }
                        crate::TypeRefinement::FloatRange { lo, hi, .. } => {
                            for b in [lo, hi].into_iter().flatten() {
                                if let crate::FloatBound::Place(p) = b
                                    && self.is_unstable_live_binding(p.root)
                                {
                                    unstable = unstable.or(Some(p.root));
                                }
                            }
                        }
                        crate::TypeRefinement::SingletonExpr(b) => {
                            unstable = unstable.or_else(|| check_bound(b));
                        }
                        crate::TypeRefinement::ValueUnion(members) => {
                            for m in members {
                                if let crate::ValueUnionMember::IntRange { lo, hi, .. } = m {
                                    if let Some(b) = lo {
                                        unstable = unstable.or_else(|| check_bound(b));
                                    }
                                    if let Some(b) = hi {
                                        unstable = unstable.or_else(|| check_bound(b));
                                    }
                                }
                            }
                        }
                        crate::TypeRefinement::BoolSingleton { file, pred } => match pred {
                            crate::BoolSingletonPred::Has { container, key } => {
                                if self.is_unstable_live_binding(container.root) {
                                    unstable = unstable.or(Some(container.root));
                                }
                                let key_span = self.ast(*file).expr(*key).span;
                                for (_, def_id) in self.hir.references_within(key_span) {
                                    if self.is_unstable_live_binding(def_id) {
                                        unstable = unstable.or(Some(def_id));
                                    }
                                }
                            }
                            crate::BoolSingletonPred::Expr(expr_id) => {
                                let expr_span = self.ast(*file).expr(*expr_id).span;
                                for (_, def_id) in self.hir.references_within(expr_span) {
                                    if self.is_unstable_live_binding(def_id) {
                                        unstable = unstable.or(Some(def_id));
                                    }
                                }
                            }
                            crate::BoolSingletonPred::Named { value_args, .. } => {
                                for opt in value_args {
                                    if let Some(ProofAstArg::Expr(e)) = opt {
                                        let expr_span = self.ast(*file).expr(*e).span;
                                        for (_, def_id) in self.hir.references_within(expr_span) {
                                            if self.is_unstable_live_binding(def_id) {
                                                unstable = unstable.or(Some(def_id));
                                            }
                                        }
                                    }
                                }
                            }
                        },
                        crate::TypeRefinement::NamedGuard {
                            file, value_args, ..
                        } => {
                            for opt in value_args {
                                if let Some(ProofAstArg::Expr(e)) = opt {
                                    let expr_span = self.ast(*file).expr(*e).span;
                                    for (_, def_id) in self.hir.references_within(expr_span) {
                                        if self.is_unstable_live_binding(def_id) {
                                            unstable = unstable.or(Some(def_id));
                                        }
                                    }
                                }
                            }
                        }
                        crate::TypeRefinement::ExprGuard { file, expr, .. } => {
                            let expr_span = self.ast(*file).expr(*expr).span;
                            for (_, def_id) in self.hir.references_within(expr_span) {
                                if self.is_unstable_live_binding(def_id) {
                                    unstable = unstable.or(Some(def_id));
                                }
                            }
                        }
                    }
                }
            }
            None
        });
        if let Some(id) = unstable {
            let name = &self.hir.definition(id).name.value;
            self.error(
                Code::E0363,
                span,
                format!(
                    "dependent type cannot reference non-stable live/mutable binding '{name}'; snapshot into an immutable 'let' binding first"
                ),
            );
        }
    }
}
