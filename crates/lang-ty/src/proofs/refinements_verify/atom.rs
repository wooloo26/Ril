use crate::{
    Ty, Value,
    check::{Checker, Env},
    solver::{Atom, ProofPred},
};
use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};
use lang_syntax::syntax::ExprId;

use crate::proofs::{LinExpr, ProofArgVal};

impl Checker<'_> {
    pub(crate) fn verify_ty_refinements_on_atom(
        &mut self,
        env: &mut Env,
        base_dbm: &crate::solver::Dbm,
        atom: Atom,
        actual_ty: Option<&Ty>,
        expected_ty: &Ty,
        report: crate::proofs::ProofReport<'_>,
    ) {
        use num_traits::ToPrimitive;
        let crate::proofs::ProofReport {
            report_span,
            msg_prefix,
            failure_code,
            ..
        } = report;
        if env.flags.shadow || base_dbm.unsat {
            return;
        }
        let norm = self.normalize(expected_ty);
        if let Some(at) = actual_ty
            && self.equiv(env, at, &norm)
        {
            return;
        }
        match &norm {
            Ty::Literal(Value::Int(n)) => {
                if let Some(c) = n.to_i128() {
                    let goal = ProofPred::diff_eq(Some(atom), None, c);
                    if !base_dbm.entails(&goal) {
                        let mut diag = Diagnostic::error(
                            failure_code,
                            report_span,
                            format!("{msg_prefix}: value is not proved equal to {c}"),
                        );
                        self.attach_proof_failure_notes(
                            Some(&env.frame),
                            &mut diag,
                            base_dbm,
                            &goal,
                        );
                        self.diagnostics.push(diag);
                    }
                }
            }
            Ty::Refined(base, refs) => {
                self.verify_ty_refinements_on_atom(
                    env,
                    base_dbm,
                    atom.clone(),
                    actual_ty,
                    base,
                    report,
                );
                let mut scratch = base_dbm.clone();
                let subj = LinExpr::Pos {
                    atom: atom.clone(),
                    offset: 0,
                };
                for r in refs {
                    match r {
                        crate::TypeRefinement::IntRange { lo, hi, inclusive } => {
                            let mut goals = Vec::new();
                            if let Some(lo_b) = lo
                                && let Some(lin) =
                                    self.bound_expr_to_lin(env.dbm_ctx(), &mut scratch, lo_b)
                                && let Some(p) = LinExpr::compare("<=", lin, subj.clone())
                            {
                                goals.push(p);
                            }
                            if let Some(hi_b) = hi
                                && let Some(lin) =
                                    self.bound_expr_to_lin(env.dbm_ctx(), &mut scratch, hi_b)
                                && let Some(p) = LinExpr::compare(
                                    if *inclusive { "<=" } else { "<" },
                                    subj.clone(),
                                    lin,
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
                                    self.attach_proof_failure_notes(
                                        Some(&env.frame),
                                        &mut diag,
                                        &scratch,
                                        &goal,
                                    );
                                    self.diagnostics.push(diag);
                                }
                            }
                        }
                        crate::TypeRefinement::SingletonExpr(b) => {
                            if let Some(lin) =
                                self.bound_expr_to_lin(env.dbm_ctx(), &mut scratch, b)
                                && let Some(goal) = LinExpr::compare("==", subj.clone(), lin)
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
                                self.attach_proof_failure_notes(
                                    Some(&env.frame),
                                    &mut diag,
                                    &scratch,
                                    &goal,
                                );
                                self.diagnostics.push(diag);
                            }
                        }
                        crate::TypeRefinement::ValueUnion(elems) => {
                            let mut disjuncts = Vec::new();
                            for elem in elems {
                                match elem {
                                    crate::ValueUnionMember::Literal(Value::Int(n)) => {
                                        if let Some(c) = n.to_i128()
                                            && let Some(p) = LinExpr::compare(
                                                "==",
                                                subj.clone(),
                                                LinExpr::Const(c),
                                            )
                                        {
                                            disjuncts.push(p);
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
                                            disjuncts.push(ProofPred::and(parts));
                                        }
                                    }
                                    _ => {}
                                }
                            }
                            if !disjuncts.is_empty() {
                                let goal = ProofPred::or(disjuncts);
                                if !scratch.entails(&goal) {
                                    let mut diag = Diagnostic::error(
                                        failure_code,
                                        report_span,
                                        format!("{msg_prefix} '{}'", norm.display(self.hir)),
                                    );
                                    self.attach_proof_failure_notes(
                                        Some(&env.frame),
                                        &mut diag,
                                        &scratch,
                                        &goal,
                                    );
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
                            arg_vals.push(if self.ty_has_len(base) {
                                ProofArgVal::LenAtom(atom.clone())
                            } else {
                                ProofArgVal::Atom(atom.clone())
                            });
                            let mut ok = true;
                            for opt in value_args {
                                if let Some(val) = self.guard_arg_for_env(env, *file, *opt) {
                                    arg_vals.push(val);
                                } else {
                                    ok = false;
                                    break;
                                }
                            }
                            if ok {
                                self.verify_proof_obligation_with_scratch_code(
                                    env,
                                    &mut scratch,
                                    *tf_id,
                                    &arg_vals,
                                    crate::proofs::ProofReport {
                                        report_span,
                                        guard_span: *span,
                                        msg_prefix,
                                        failure_code,
                                    },
                                );
                            }
                        }
                        crate::TypeRefinement::Pred(pred) => {
                            let mut check_scratch = scratch.clone();
                            let dctx = env.dbm_ctx();
                            let goal = pred.map_atoms(&mut |a| match a {
                                crate::RefinementAtom::SelfVal(steps) if steps.is_empty() => {
                                    Some(atom.clone())
                                }
                                crate::RefinementAtom::SelfVal(steps) => {
                                    if let Atom::Val(p) = &atom {
                                        let mut sub = p.clone();
                                        sub.path.extend(steps.iter().copied());
                                        let sub_a = Atom::Val(sub);
                                        check_scratch.ensure_atom(sub_a.clone());
                                        Some(sub_a)
                                    } else {
                                        None
                                    }
                                }
                                crate::RefinementAtom::SelfLen(steps) => {
                                    if let Atom::Val(p) = &atom {
                                        let mut sub = p.clone();
                                        sub.path.extend(steps.iter().copied());
                                        let sub_a = Atom::Len(sub);
                                        check_scratch.ensure_atom(sub_a.clone());
                                        Some(sub_a)
                                    } else {
                                        None
                                    }
                                }
                                crate::RefinementAtom::Const(kc) => {
                                    Some(Atom::KeyConst(kc.clone()))
                                }
                                crate::RefinementAtom::Bound(b) => {
                                    let lin =
                                        self.bound_expr_to_lin(dctx, &mut check_scratch, b)?;
                                    match lin {
                                        LinExpr::Const(0) => Some(Atom::Zero),
                                        LinExpr::Const(c) => {
                                            let t = check_scratch.fresh_temp();
                                            check_scratch.add_eq(t.clone(), Atom::Zero, c);
                                            Some(t)
                                        }
                                        LinExpr::Pos {
                                            atom: ba,
                                            offset: 0,
                                        } => {
                                            check_scratch.ensure_atom(ba.clone());
                                            Some(ba)
                                        }
                                        LinExpr::Pos { atom: ba, offset } => {
                                            let t = check_scratch.fresh_temp();
                                            check_scratch.add_eq(t.clone(), ba, offset);
                                            Some(t)
                                        }
                                        _ => None,
                                    }
                                }
                            });
                            if let Some(goal) = goal
                                && !check_scratch.entails(&goal)
                            {
                                let mut diag = Diagnostic::error(
                                    failure_code,
                                    report_span,
                                    format!("{msg_prefix} '{}'", norm.display(self.hir)),
                                );
                                self.attach_proof_failure_notes(
                                    Some(&env.frame),
                                    &mut diag,
                                    &check_scratch,
                                    &goal,
                                );
                                self.diagnostics.push(diag);
                            }
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }

    pub(crate) fn verify_ty_refinement_subsumption(
        &mut self,
        env: &mut Env,
        actual_ty: &Ty,
        expected_ty: &Ty,
        report_span: Span,
        msg_prefix: &str,
        failure_code: Code,
    ) {
        let norm_actual = self.normalize(actual_ty);
        let norm_expected = self.normalize(expected_ty);
        if self.equiv(env, &norm_actual, &norm_expected) || norm_actual == Ty::Never {
            return;
        }
        if norm_expected.is_sigma_record()
            && !crate::proofs::export_proofs_entail(
                &self.record_dependencies(&norm_actual),
                &self.record_dependencies(&norm_expected),
            )
        {
            self.error(
                failure_code,
                report_span,
                format!("{msg_prefix} '{}'", norm_expected.display(self.hir)),
            );
            return;
        }
        let mut scratch = env.flow.refinements.dbm.clone();
        let sym = scratch.fresh_temp();
        self.constrain_atom_from_ty(env.dbm_ctx(), &mut scratch, &sym, &norm_actual);
        self.verify_ty_refinements_on_atom(
            env,
            &scratch,
            sym,
            Some(&norm_actual),
            &norm_expected,
            crate::proofs::ProofReport {
                report_span,
                guard_span: report_span,
                msg_prefix,
                failure_code,
            },
        );
    }

    pub(crate) fn verify_compound_assign_refinements(
        &mut self,
        env: &mut Env,
        op: &str,
        left: ExprId,
        right: ExprId,
        expected_ty: &Ty,
        report_span: Span,
    ) {
        if env.flags.shadow || env.flow.refinements.dbm.unsat {
            return;
        }
        let mut scratch = env.flow.refinements.dbm.clone();
        let old_atom = if let Some(place) = self.resolve_place(env, left) {
            let a = Atom::Val(place);
            self.constrain_atom_from_ty(env.dbm_ctx(), &mut scratch, &a, expected_ty);
            a
        } else {
            let t = scratch.fresh_temp();
            self.constrain_atom_from_ty(env.dbm_ctx(), &mut scratch, &t, expected_ty);
            t
        };
        let r_atom = self
            .resolve_place(env, right)
            .map(Atom::Val)
            .unwrap_or_else(|| self.expr_to_atom(env.dbm_ctx(), &mut scratch, right));
        if let Some(r_ty) = self
            .types
            .get(&self.ast(env.ctx.file).expr(right).span)
            .cloned()
        {
            let norm_r = self.normalize(&r_ty);
            self.constrain_atom_from_ty(env.dbm_ctx(), &mut scratch, &r_atom, &norm_r);
        }
        let new_atom = scratch.fresh_temp();
        match op {
            "+=" | "-=" => {
                let sign_add = op == "+=";
                if let Some(c) = scratch.exact(&r_atom) {
                    if let Some(delta) = if sign_add { Some(c) } else { c.checked_neg() } {
                        scratch.add_eq(new_atom.clone(), old_atom, delta);
                    }
                } else if sign_add {
                    if let Some((hi, bonus)) = scratch.find_diff_eq_sum(&old_atom, &r_atom) {
                        scratch.add_eq(new_atom.clone(), hi, bonus);
                    }
                    scratch.add_lin_le(
                        &[
                            (new_atom.clone(), 1),
                            (old_atom.clone(), -1),
                            (r_atom.clone(), -1),
                        ],
                        0,
                    );
                    scratch.add_lin_le(
                        &[
                            (new_atom.clone(), -1),
                            (old_atom.clone(), 1),
                            (r_atom.clone(), 1),
                        ],
                        0,
                    );
                    if let Some(lb) = scratch.lb(&r_atom)
                        && let Some(neg) = lb.checked_neg()
                    {
                        scratch.add_le(old_atom.clone(), new_atom.clone(), neg);
                    }
                    if let Some(ub) = scratch.ub(&r_atom) {
                        scratch.add_le(new_atom.clone(), old_atom, ub);
                    }
                } else {
                    scratch.add_diff_eq(new_atom.clone(), old_atom.clone(), r_atom.clone(), 0);
                    scratch.add_lin_le(
                        &[
                            (new_atom.clone(), 1),
                            (old_atom.clone(), -1),
                            (r_atom.clone(), 1),
                        ],
                        0,
                    );
                    scratch.add_lin_le(
                        &[
                            (new_atom.clone(), -1),
                            (old_atom.clone(), 1),
                            (r_atom.clone(), -1),
                        ],
                        0,
                    );
                    if let Some(du) = scratch.diff_ub(&old_atom, &r_atom) {
                        scratch.add_le(new_atom.clone(), Atom::Zero, du);
                    }
                    if let Some(dl) = scratch.diff_ub(&r_atom, &old_atom) {
                        scratch.add_le(Atom::Zero, new_atom.clone(), dl);
                    }
                    if let Some(lb) = scratch.lb(&r_atom)
                        && let Some(neg) = lb.checked_neg()
                    {
                        scratch.add_le(new_atom.clone(), old_atom.clone(), neg);
                    }
                    if let Some(ub) = scratch.ub(&r_atom) {
                        scratch.add_le(old_atom, new_atom.clone(), ub);
                    }
                }
            }
            "/=" if expected_ty.erased_base() == Ty::Int => {
                Self::constrain_division(&mut scratch, &new_atom, old_atom, r_atom);
            }
            ">>=" => {
                Self::constrain_right_shift(&mut scratch, &new_atom, old_atom, r_atom);
            }
            "&=" | "|=" | "^=" => {
                if let (Some(lv), Some(rv)) = (scratch.exact(&old_atom), scratch.exact(&r_atom)) {
                    let res = match op {
                        "&=" => Some(lv & rv),
                        "|=" => Some(lv | rv),
                        "^=" => Some(lv ^ rv),
                        _ => None,
                    };
                    if let Some(v) = res {
                        scratch.add_eq(new_atom.clone(), Atom::Zero, v);
                    }
                } else {
                    let l_lo = scratch.lb(&old_atom);
                    let l_hi = scratch.ub(&old_atom);
                    let r_lo = scratch.lb(&r_atom);
                    let r_hi = scratch.ub(&r_atom);
                    match op {
                        "&=" => {
                            if l_lo.is_some_and(|v| v >= 0) || r_lo.is_some_and(|v| v >= 0) {
                                scratch.add_le(Atom::Zero, new_atom.clone(), 0);
                            }
                            if let (Some(lo), Some(hi)) = (l_lo, l_hi)
                                && lo >= 0
                            {
                                scratch.add_le(new_atom.clone(), Atom::Zero, hi);
                            }
                            if let (Some(lo), Some(hi)) = (r_lo, r_hi)
                                && lo >= 0
                            {
                                scratch.add_le(new_atom.clone(), Atom::Zero, hi);
                            }
                        }
                        "|=" | "^=" => {
                            if let (Some(ll), Some(lh), Some(rl), Some(rh)) =
                                (l_lo, l_hi, r_lo, r_hi)
                                && ll >= 0
                                && rl >= 0
                            {
                                let max_u = (lh.max(rh)) as u128;
                                let mask = if max_u == 0 {
                                    0i128
                                } else {
                                    let bits = 128 - max_u.leading_zeros();
                                    if bits < 127 {
                                        ((1u128 << bits) - 1) as i128
                                    } else {
                                        i128::MAX
                                    }
                                };
                                scratch.add_le(Atom::Zero, new_atom.clone(), 0);
                                scratch.add_le(new_atom.clone(), Atom::Zero, mask);
                            }
                        }
                        _ => {}
                    }
                }
            }
            _ => {
                // Other compound assignments (*=, %=): `new_atom` is unconstrained
                // unless constant-folded, safely rejecting unproved updates.
                if let (Some(lv), Some(rv)) = (scratch.exact(&old_atom), scratch.exact(&r_atom)) {
                    let res = match op {
                        "*=" => lv.checked_mul(rv),
                        "%=" if rv != 0 => lv.checked_rem(rv),
                        _ => None,
                    };
                    if let Some(v) = res {
                        scratch.add_eq(new_atom.clone(), Atom::Zero, v);
                    }
                }
            }
        }
        self.verify_ty_refinements_on_atom(
            env,
            &scratch,
            new_atom,
            None,
            expected_ty,
            crate::proofs::ProofReport {
                report_span,
                guard_span: report_span,
                msg_prefix: "assigned value does not satisfy refined type",
                failure_code: Code::E0364,
            },
        );
    }
}
