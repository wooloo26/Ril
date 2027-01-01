use std::collections::HashSet;

use lang_hir::DefinitionId;
use lang_syntax::syntax::{self, Expr, ExprId, Mode, Pattern, StmtKind};

use crate::{
    check::{Checker, Env, RecurRangeSlot, RecurSlot},
    env::DbmCtx,
    narrowing::invalidate::{LoopMutations, MutationArg, OpenMutation},
    solver::{Atom, Dbm, Place},
};

const MAX_WIDEN_NODES: usize = 256;

pub(crate) struct WidenIterInit {
    pub(crate) def_id: Option<DefinitionId>,
    pub(crate) all_defs: Vec<DefinitionId>,
    /// Monotone `+1` iteration counter `(counter_atom, lo_atom, hi_atom, inclusive)`:
    /// - Named range `per lo..hi as i`: `(Atom::Val(i), lo_snap, hi_snap, inclusive)`
    /// - Wildcard range `per lo..hi`: `(k_atom, lo_snap, hi_snap, inclusive)`
    /// - Collection `per xs as x`: `(k_atom, Atom::Zero, len_snap, false)`
    pub(crate) counter: Option<(Atom, Atom, Atom, bool)>,
    pub(crate) is_bytes: bool,
}

pub(crate) struct WidenLoopInput<'a> {
    pub(crate) entry_base_dbm: &'a Dbm,
    pub(crate) init_constraints: &'a [(DefinitionId, ExprId)],
    pub(crate) range_init_constraints:
        &'a [(Option<DefinitionId>, Option<DefinitionId>, Atom, Atom)],
    pub(crate) iter_inits: &'a [WidenIterInit],
    pub(crate) auto_step_unit: bool,
    pub(crate) thresholds: &'a [i128],
    pub(crate) slots: &'a [RecurSlot],
    pub(crate) single_cursors: &'a [RecurRangeSlot],
    pub(crate) all_state_defs: &'a [DefinitionId],
    pub(crate) body: ExprId,
}

struct WidenCtx<'a> {
    dctx: DbmCtx<'a>,
    slots: &'a [RecurSlot],
    single_cursors: &'a [RecurRangeSlot],
    iter_inits: &'a [WidenIterInit],
    auto_step_unit: bool,
    all_state_defs: &'a [DefinitionId],
    via_param_defs: &'a HashSet<DefinitionId>,
    current_mut_params: &'a HashSet<DefinitionId>,
    current_ref_params: &'a HashSet<DefinitionId>,
}

struct WidenStepState {
    body_locals: Vec<DefinitionId>,
    jumps: Option<Dbm>,
    budget: usize,
}

impl Checker<'_> {
    /// Post-fixpoint-verified bounded 2–3 step loop widening (`S1 = S0 ⊔ F(S0)`, `S2 = S1 ⊔ F(S1)`,
    /// `W = S1 ∇ S2`) with mandatory `Dbm::subsumes(&W, &S0) && Dbm::subsumes(&W, &F(W))` check
    /// (up to 2 shrinking retries). Returns `None` on budget exhaustion, unsupported constructs,
    /// or non-inductive candidate, so callers safely fall back to `loop_fallback_dbm`.
    pub(crate) fn infer_widened_loop_dbm(
        &self,
        env: &Env,
        input: &WidenLoopInput<'_>,
    ) -> Option<Dbm> {
        let WidenLoopInput {
            entry_base_dbm,
            init_constraints,
            range_init_constraints,
            iter_inits,
            auto_step_unit,
            thresholds,
            slots,
            single_cursors,
            all_state_defs,
            body,
        } = *input;
        // Require every slot to be either a range slot or a simple binding so jump updates are exact.
        if slots
            .iter()
            .any(|s| s.is_range.is_none() && s.simple_def.is_none())
        {
            return None;
        }
        // Build concrete entry DBM `S0`.
        let mut s0 = entry_base_dbm.clone();
        for &(def_id, init_expr) in init_constraints {
            let p_atom = Atom::Val(Place::local(def_id));
            if self.is_int_expr_in(env.ctx.file, init_expr) {
                self.constrain_expr(env.dbm_ctx(), &mut s0, &p_atom, init_expr);
            } else if slots
                .iter()
                .find(|s| s.simple_def == Some(def_id))
                .is_some_and(|s| self.ty_has_len(&s.ty))
            {
                let len_atom = Atom::Len(Place::local(def_id));
                self.constrain_len_expr(env.dbm_ctx(), &mut s0, &len_atom, init_expr);
            }
        }
        for (lo_def, hi_def, init_lo, init_hi) in range_init_constraints {
            if let Some(ld) = lo_def {
                let a = Atom::Val(Place::local(*ld));
                s0.add_le(a.clone(), init_lo.clone(), 0);
                s0.add_le(init_lo.clone(), a, 0);
            }
            if let Some(hd) = hi_def {
                let a = Atom::Val(Place::local(*hd));
                s0.add_le(a.clone(), init_hi.clone(), 0);
                s0.add_le(init_hi.clone(), a, 0);
            }
        }
        for it in iter_inits {
            if let Some((ref cnt, ref lo, _, _)) = it.counter {
                s0.add_le(cnt.clone(), lo.clone(), 0);
                s0.add_le(lo.clone(), cnt.clone(), 0);
            }
            if let Some(d) = it.def_id
                && it.is_bytes
            {
                let a = Atom::Val(Place::local(d));
                s0.add_le(Atom::Zero, a.clone(), 0);
                s0.add_le(a, Atom::Zero, 255);
            }
        }
        s0.forget_temps();
        if s0.unsat {
            return None;
        }

        let wctx = WidenCtx {
            dctx: env.dbm_ctx(),
            slots,
            single_cursors,
            iter_inits,
            auto_step_unit,
            all_state_defs,
            via_param_defs: &env.fn_ctx.via_param_defs,
            current_mut_params: &env.fn_ctx.current_mut_params,
            current_ref_params: &env.fn_ctx.current_ref_params,
        };

        let f0 = self.widen_abstract_step(&wctx, &s0, body)?;
        if f0.unsat {
            // No reachable back-edge: `S0` itself is an exact post-fixpoint.
            return Some(s0);
        }
        let s1 = Dbm::join(&s0, &f0);
        let f1 = self.widen_abstract_step(&wctx, &s1, body)?;
        let s2 = Dbm::join(&s1, &f1);
        let mut cand = Dbm::widen_with_thresholds(&s1, &s2, thresholds);

        // Capped (<= 8) affine step-ratio template synthesis for monotone `+1` cursors:
        // If cursor `i` starts at `lo` (`i_0 == lo`) and advances by `+1` in `f0` (`f0.exact_diff(i, lo) == 1`),
        // and another integer slot `s` starts at constant `s0` and changes by `[d_lo, d_hi]` in `f0`,
        // propose `s0 + d_lo * (i - lo) <= s <= s0 + d_hi * (i - lo)` (checked by post-fixpoint `subsumes`).
        Self::propose_affine_step_templates(&s0, &f0, single_cursors, iter_inits, slots, &mut cand);

        // Mandatory post-fixpoint soundness verification with up to 2 shrinking retries.
        for _ in 0..3 {
            let fw = self.widen_abstract_step(&wctx, &cand, body)?;
            if Dbm::subsumes(&cand, &s0) && Dbm::subsumes(&cand, &fw) {
                return Some(cand);
            }
            let shrunk = Dbm::drop_unentailed(&cand, &s0);
            cand = Dbm::drop_unentailed(&shrunk, &fw);
        }
        None
    }

    fn propose_affine_step_templates(
        s0: &Dbm,
        f0: &Dbm,
        single_cursors: &[RecurRangeSlot],
        iter_inits: &[WidenIterInit],
        slots: &[RecurSlot],
        cand: &mut Dbm,
    ) {
        let mut cursors: Vec<(Atom, Atom)> = Vec::new();
        for rs in single_cursors {
            if let Some(ld) = rs.lo_def {
                cursors.push((Atom::Val(Place::local(ld)), rs.init_lo.clone()));
            }
        }
        for it in iter_inits {
            if let Some((cnt, lo, _, _)) = &it.counter {
                cursors.push((cnt.clone(), lo.clone()));
            }
        }
        let mut added = 0usize;
        for (i_atom, lo_atom) in cursors {
            if added >= 8 {
                break;
            }
            // Require monotone `+1` step on the first iteration (`f0 |= i == lo + 1`).
            if !(f0.entails_le(&i_atom, &lo_atom, 1) && f0.entails_le(&lo_atom, &i_atom, -1)) {
                continue;
            }
            let lo_const = s0.exact(&lo_atom);
            for slot in slots {
                if added >= 8 {
                    break;
                }
                if slot.is_range.is_some() || slot.ty.erased_base() != crate::Ty::Int {
                    continue;
                }
                let Some(s_def) = slot.simple_def else {
                    continue;
                };
                let s_atom = Atom::Val(Place::local(s_def));
                if s_atom == i_atom {
                    continue;
                }
                let Some(c0) = s0.exact(&s_atom) else {
                    continue;
                };
                let d_lo = f0.lb(&s_atom).and_then(|l| l.checked_sub(c0));
                let d_hi = f0.ub(&s_atom).and_then(|u| u.checked_sub(c0));
                if let Some(dh) = d_hi
                    && dh.abs() >= 2
                    && dh.abs() <= 1024
                {
                    // `s - dh * i + dh * lo <= c0`
                    if let Some(lc) = lo_const {
                        if let Some(rhs) = dh.checked_mul(lc).and_then(|p| c0.checked_sub(p))
                            && let Some(neg_dh) = dh.checked_neg()
                        {
                            cand.add_lin_le(&[(s_atom.clone(), 1), (i_atom.clone(), neg_dh)], rhs);
                            added += 1;
                        }
                    } else if let Some(neg_dh) = dh.checked_neg() {
                        cand.add_lin_le(
                            &[
                                (s_atom.clone(), 1),
                                (i_atom.clone(), neg_dh),
                                (lo_atom.clone(), dh),
                            ],
                            c0,
                        );
                        added += 1;
                    }
                }
                if added < 8
                    && let Some(dl) = d_lo
                    && dl.abs() >= 2
                    && dl.abs() <= 1024
                {
                    // `dl * i - s - dl * lo <= -c0`
                    if let Some(lc) = lo_const {
                        if let Some(rhs) = dl
                            .checked_mul(lc)
                            .and_then(|p| c0.checked_neg()?.checked_add(p))
                        {
                            cand.add_lin_le(&[(i_atom.clone(), dl), (s_atom.clone(), -1)], rhs);
                            added += 1;
                        }
                    } else if let Some(neg_c0) = c0.checked_neg()
                        && let Some(neg_dl) = dl.checked_neg()
                    {
                        cand.add_lin_le(
                            &[
                                (i_atom.clone(), dl),
                                (s_atom.clone(), -1),
                                (lo_atom.clone(), neg_dl),
                            ],
                            neg_c0,
                        );
                        added += 1;
                    }
                }
            }
        }
    }

    /// Lightweight pure-DBM abstract step `F(S)` over loop `body`, returning the join of all
    /// reachable post-jump states at `recur(...)` (or implicit `auto_step_unit` fallthrough) sites,
    /// or `unsat` if no back-edge is reachable.
    fn widen_abstract_step(&self, wctx: &WidenCtx<'_>, state: &Dbm, body: ExprId) -> Option<Dbm> {
        let mut cur = state.clone();
        for rs in wctx.single_cursors {
            if let Some(ld) = rs.lo_def {
                let bound = if rs.inclusive { 0 } else { -1 };
                if rs.single_cursor {
                    cur.add_le(Atom::Val(Place::local(ld)), rs.init_hi.clone(), bound);
                } else if let Some(hd) = rs.hi_def {
                    cur.add_le(
                        Atom::Val(Place::local(ld)),
                        Atom::Val(Place::local(hd)),
                        bound,
                    );
                }
            }
        }
        for it in wctx.iter_inits {
            if let Some((ref cnt, ref lo, ref hi, inclusive)) = it.counter {
                cur.add_le(lo.clone(), cnt.clone(), 0);
                cur.add_le(cnt.clone(), hi.clone(), if inclusive { 0 } else { -1 });
            }
            if let Some(d) = it.def_id
                && it.is_bytes
            {
                let a = Atom::Val(Place::local(d));
                cur.add_le(Atom::Zero, a.clone(), 0);
                cur.add_le(a, Atom::Zero, 255);
            }
        }
        if cur.unsat {
            return Some(Dbm::unsat_state());
        }
        let mut st = WidenStepState {
            body_locals: Vec::new(),
            jumps: None,
            budget: MAX_WIDEN_NODES,
        };
        if !wctx.iter_inits.is_empty() && !wctx.auto_step_unit {
            self.widen_step_fold_tail(wctx, &mut cur, body, &mut st)?;
        } else {
            self.widen_step_expr(wctx, &mut cur, body, &mut st)?;
            if !wctx.iter_inits.is_empty() && !cur.unsat {
                self.widen_record_for_step(wctx, cur, None, &mut st);
            }
        }
        Some(st.jumps.unwrap_or_else(Dbm::unsat_state))
    }

    fn widen_step_fold_tail(
        &self,
        wctx: &WidenCtx<'_>,
        cur: &mut Dbm,
        expr: ExprId,
        st: &mut WidenStepState,
    ) -> Option<()> {
        if cur.unsat {
            return Some(());
        }
        if st.budget == 0 {
            return None;
        }
        st.budget -= 1;
        let ast = self.ast(wctx.dctx.file);
        match &ast.expr(expr).value {
            Expr::Block { statements, .. } => {
                if statements.iter().any(|&s| {
                    matches!(
                        ast.stmt(s).value.kind,
                        StmtKind::With(_) | StmtKind::WithCall { .. }
                    )
                }) {
                    return None;
                }
                let saved_locals = st.body_locals.len();
                let last_idx = statements.len().saturating_sub(1);
                for (idx, &stmt_id) in statements.iter().enumerate() {
                    if cur.unsat {
                        break;
                    }
                    if idx == last_idx
                        && let StmtKind::Expr(tail_expr) = ast.stmt(stmt_id).value.kind
                    {
                        self.widen_step_fold_tail(wctx, cur, tail_expr, st)?;
                        break;
                    }
                    self.widen_step_stmt(wctx, cur, stmt_id, st)?;
                }
                if st.body_locals.len() > saved_locals {
                    let dropped: HashSet<DefinitionId> =
                        st.body_locals.drain(saved_locals..).collect();
                    cur.project_out(|a| match a {
                        Atom::Val(p) | Atom::Len(p) => dropped.contains(&p.root),
                        _ => false,
                    });
                }
                Some(())
            }
            Expr::If {
                condition,
                yes,
                no: Some(no_expr),
                ..
            } => {
                if let Some(cond) = condition.as_single_expr() {
                    self.widen_step_expr(wctx, cur, cond, st)?;
                    if cur.unsat {
                        return Some(());
                    }
                    let mut then_dbm = cur.clone();
                    self.relate_proofs_in_dbm(wctx.dctx, &mut then_dbm, cond, true);
                    self.widen_step_fold_tail(wctx, &mut then_dbm, *yes, st)?;

                    let mut else_dbm = cur.clone();
                    self.relate_proofs_in_dbm(wctx.dctx, &mut else_dbm, cond, false);
                    self.widen_step_fold_tail(wctx, &mut else_dbm, *no_expr, st)?;
                } else {
                    for item in &condition.items {
                        match item {
                            syntax::ConditionItem::Expr(e)
                            | syntax::ConditionItem::Let { value: e, .. } => {
                                self.widen_step_expr(wctx, cur, *e, st)?;
                            }
                        }
                    }
                    let mut then_dbm = cur.clone();
                    self.widen_step_fold_tail(wctx, &mut then_dbm, *yes, st)?;
                    let mut else_dbm = cur.clone();
                    self.widen_step_fold_tail(wctx, &mut else_dbm, *no_expr, st)?;
                }
                cur.unsat = true;
                Some(())
            }
            Expr::GuardMatch { arms, .. } => {
                let mut rem = cur.clone();
                for arm in arms {
                    if rem.unsat {
                        break;
                    }
                    let mut arm_dbm = rem.clone();
                    match arm {
                        syntax::GuardArm::Wildcard(arm_body) => {
                            self.widen_step_fold_tail(wctx, &mut arm_dbm, *arm_body, st)?;
                            rem.unsat = true;
                        }
                        syntax::GuardArm::Cond {
                            condition,
                            body: arm_body,
                        } => {
                            if let Some(cond) = condition.as_single_expr() {
                                self.widen_step_expr(wctx, &mut arm_dbm, cond, st)?;
                                self.relate_proofs_in_dbm(wctx.dctx, &mut arm_dbm, cond, true);
                                self.relate_proofs_in_dbm(wctx.dctx, &mut rem, cond, false);
                            } else {
                                for item in &condition.items {
                                    match item {
                                        syntax::ConditionItem::Expr(e)
                                        | syntax::ConditionItem::Let { value: e, .. } => {
                                            self.widen_step_expr(wctx, &mut arm_dbm, *e, st)?;
                                        }
                                    }
                                }
                            }
                            self.widen_step_fold_tail(wctx, &mut arm_dbm, *arm_body, st)?;
                        }
                    }
                }
                cur.unsat = true;
                Some(())
            }
            Expr::Match { value, arms, .. } => {
                self.widen_step_expr(wctx, cur, *value, st)?;
                if cur.unsat {
                    return Some(());
                }
                let mut ok = true;
                for arm in arms {
                    arm.for_each_case(&mut |_, guard, body| {
                        if !ok {
                            return;
                        }
                        let mut arm_dbm = cur.clone();
                        if let Some(guard) = guard
                            && let Some(cond) = guard.as_single_expr()
                        {
                            if self.widen_step_expr(wctx, &mut arm_dbm, cond, st).is_none() {
                                ok = false;
                                return;
                            }
                            self.relate_proofs_in_dbm(wctx.dctx, &mut arm_dbm, cond, true);
                        }
                        if self
                            .widen_step_fold_tail(wctx, &mut arm_dbm, body, st)
                            .is_none()
                        {
                            ok = false;
                        }
                    });
                    if !ok {
                        return None;
                    }
                }
                cur.unsat = true;
                Some(())
            }
            _ => {
                self.widen_step_expr(wctx, cur, expr, st)?;
                if !cur.unsat {
                    self.widen_record_for_step(wctx, cur.clone(), Some(expr), st);
                    cur.unsat = true;
                }
                Some(())
            }
        }
    }

    fn widen_record_for_step(
        &self,
        wctx: &WidenCtx<'_>,
        mut post: Dbm,
        fold_expr: Option<ExprId>,
        st: &mut WidenStepState,
    ) {
        enum FoldUpdate {
            Int(DefinitionId, Atom),
            Len(DefinitionId, Atom),
        }
        let mut fold_update: Option<FoldUpdate> = None;
        if let Some(val_expr) = fold_expr
            && let [only_slot] = wctx.slots
            && let Some(acc_def) = only_slot.simple_def
        {
            if only_slot.ty.erased_base() == crate::Ty::Int {
                let tmp = post.fresh_temp();
                self.constrain_expr(wctx.dctx, &mut post, &tmp, val_expr);
                fold_update = Some(FoldUpdate::Int(acc_def, tmp));
            } else if self.ty_has_len(&only_slot.ty) {
                let tmp = post.fresh_temp();
                self.constrain_len_expr(wctx.dctx, &mut post, &tmp, val_expr);
                fold_update = Some(FoldUpdate::Len(acc_def, tmp));
            }
        }
        let body_set: HashSet<DefinitionId> = st.body_locals.iter().copied().collect();
        let mut counter_updates: Vec<(Atom, Atom)> = Vec::new();
        let mut non_range_iters: HashSet<DefinitionId> = HashSet::new();
        for it in wctx.iter_inits {
            if let Some((ref cnt, _, _, _)) = it.counter {
                let tmp = post.fresh_temp();
                post.add_eq(tmp.clone(), cnt.clone(), 1);
                counter_updates.push((cnt.clone(), tmp));
                let is_direct_elem_cursor = it
                    .def_id
                    .is_some_and(|d| *cnt == Atom::Val(Place::local(d)));
                if !is_direct_elem_cursor {
                    non_range_iters.extend(it.all_defs.iter().copied());
                }
            } else {
                non_range_iters.extend(it.all_defs.iter().copied());
            }
        }
        let fold_def = fold_update.as_ref().map(|u| match *u {
            FoldUpdate::Int(d, _) | FoldUpdate::Len(d, _) => d,
        });
        post.project_out(|a| {
            if counter_updates.iter().any(|(cnt, _)| cnt == a) {
                return true;
            }
            match a {
                Atom::Val(p) | Atom::Len(p) => {
                    (body_set.contains(&p.root) && !wctx.all_state_defs.contains(&p.root))
                        || non_range_iters.contains(&p.root)
                        || fold_def == Some(p.root)
                        || (fold_expr.is_some()
                            && fold_def.is_none()
                            && wctx.all_state_defs.contains(&p.root))
                }
                _ => false,
            }
        });
        for (cnt, tmp) in counter_updates {
            post.add_eq(cnt, tmp, 0);
        }
        if let Some(update) = fold_update {
            match update {
                FoldUpdate::Int(acc_def, tmp) => {
                    post.add_eq(Atom::Val(Place::local(acc_def)), tmp, 0);
                }
                FoldUpdate::Len(acc_def, tmp) => {
                    post.add_eq(Atom::Len(Place::local(acc_def)), tmp, 0);
                }
            }
        }
        for it in wctx.iter_inits {
            if let Some(d) = it.def_id
                && it.is_bytes
            {
                let a = Atom::Val(Place::local(d));
                post.add_le(Atom::Zero, a.clone(), 0);
                post.add_le(a, Atom::Zero, 255);
            }
        }
        post.forget_temps();
        st.jumps = Some(match st.jumps.take() {
            None => post,
            Some(acc) => Dbm::join(&acc, &post),
        });
    }

    fn widen_step_stmt(
        &self,
        wctx: &WidenCtx<'_>,
        cur: &mut Dbm,
        stmt_id: syntax::StmtId,
        st: &mut WidenStepState,
    ) -> Option<()> {
        let ast = self.ast(wctx.dctx.file);
        match &ast.stmt(stmt_id).value.kind {
            StmtKind::Binding(binding) => {
                if let Some(fb) = binding.fallback {
                    let rhs = binding.value?;
                    self.widen_step_expr(wctx, cur, rhs, st)?;
                    if cur.unsat {
                        return Some(());
                    }
                    let mut fb_dbm = cur.clone();
                    self.negate_pattern_proofs_in_dbm(wctx.dctx, &mut fb_dbm, binding.pattern, rhs);
                    self.widen_step_expr(wctx, &mut fb_dbm, fb, st)?;
                    if !fb_dbm.unsat {
                        return None;
                    }
                    let mut pat_ids = HashSet::new();
                    self.collect_pattern_def_ids(wctx.dctx.file, binding.pattern, &mut pat_ids);
                    st.body_locals.extend(pat_ids);
                    self.seed_pattern_proofs_in_dbm(wctx.dctx, cur, binding.pattern, rhs);
                    return Some(());
                }
                if let Some(rhs) = binding.value {
                    self.widen_step_expr(wctx, cur, rhs, st)?;
                    if cur.unsat {
                        return Some(());
                    }
                    if let Pattern::Binding(_, name) = &ast.pattern(binding.pattern).value
                        && let Some(id) = self.resolve(name.span)
                    {
                        st.body_locals.push(id);
                        let target = Place::local(id);
                        if self.is_int_expr_in(wctx.dctx.file, rhs) {
                            let a = Atom::Val(target.clone());
                            let t = cur.fresh_temp();
                            self.constrain_expr(wctx.dctx, cur, &t, rhs);
                            cur.add_eq(a.clone(), t.clone(), 0);
                            cur.project_out(|x| *x == t);
                            if let Some((callee, _, false)) =
                                self.desugar_call_like(wctx.dctx.file, rhs)
                                && let Expr::Path(cp) = &ast.expr(callee).value
                                && let Some(cid) = self.resolve(cp.span)
                                && let Some(sig) = self.callables.get(&cid)
                                && sig.preconditions.is_empty()
                            {
                                self.constrain_atom_from_ty(wctx.dctx, cur, &a, &sig.result);
                            }
                        } else if matches!(
                            &ast.expr(rhs).value,
                            Expr::Array(_) | Expr::Map(_) | Expr::Literal(_)
                        ) {
                            let len_a = Atom::Len(target);
                            self.constrain_len_expr(wctx.dctx, cur, &len_a, rhs);
                            cur.forget_temps();
                        }
                    } else {
                        let mut pat_ids = HashSet::new();
                        self.collect_pattern_def_ids(wctx.dctx.file, binding.pattern, &mut pat_ids);
                        st.body_locals.extend(pat_ids);
                        self.seed_pattern_proofs_in_dbm(wctx.dctx, cur, binding.pattern, rhs);
                    }
                }
                Some(())
            }
            StmtKind::Expr(e) => self.widen_step_expr(wctx, cur, *e, st),
            _ => None,
        }
    }

    fn widen_step_expr(
        &self,
        wctx: &WidenCtx<'_>,
        cur: &mut Dbm,
        expr: ExprId,
        st: &mut WidenStepState,
    ) -> Option<()> {
        if cur.unsat {
            return Some(());
        }
        if st.budget == 0 {
            return None;
        }
        st.budget -= 1;
        let ast = self.ast(wctx.dctx.file);
        match &ast.expr(expr).value {
            Expr::Block { statements, .. } => {
                if statements.iter().any(|&s| {
                    matches!(
                        ast.stmt(s).value.kind,
                        StmtKind::With(_) | StmtKind::WithCall { .. }
                    )
                }) {
                    return None;
                }
                let saved_locals = st.body_locals.len();
                for &stmt_id in statements {
                    if cur.unsat {
                        break;
                    }
                    self.widen_step_stmt(wctx, cur, stmt_id, st)?;
                }
                if st.body_locals.len() > saved_locals {
                    let dropped: HashSet<DefinitionId> =
                        st.body_locals.drain(saved_locals..).collect();
                    cur.project_out(|a| match a {
                        Atom::Val(p) | Atom::Len(p) => dropped.contains(&p.root),
                        _ => false,
                    });
                }
                Some(())
            }
            Expr::If {
                condition, yes, no, ..
            } => {
                if let Some(cond) = condition.as_single_expr() {
                    self.widen_step_expr(wctx, cur, cond, st)?;
                    if cur.unsat {
                        return Some(());
                    }
                    let mut then_dbm = cur.clone();
                    self.relate_proofs_in_dbm(wctx.dctx, &mut then_dbm, cond, true);
                    self.widen_step_expr(wctx, &mut then_dbm, *yes, st)?;

                    let mut else_dbm = cur.clone();
                    self.relate_proofs_in_dbm(wctx.dctx, &mut else_dbm, cond, false);
                    if let Some(no_expr) = no {
                        self.widen_step_expr(wctx, &mut else_dbm, *no_expr, st)?;
                    }
                    *cur = Dbm::join(&then_dbm, &else_dbm);
                } else {
                    for item in &condition.items {
                        match item {
                            syntax::ConditionItem::Expr(e)
                            | syntax::ConditionItem::Let { value: e, .. } => {
                                self.widen_step_expr(wctx, cur, *e, st)?;
                            }
                        }
                    }
                    let mut then_dbm = cur.clone();
                    self.widen_step_expr(wctx, &mut then_dbm, *yes, st)?;
                    let mut else_dbm = cur.clone();
                    if let Some(no_expr) = no {
                        self.widen_step_expr(wctx, &mut else_dbm, *no_expr, st)?;
                    }
                    *cur = Dbm::join(&then_dbm, &else_dbm);
                }
                Some(())
            }
            Expr::GuardMatch { arms, .. } => {
                let mut rem = cur.clone();
                let mut joined: Option<Dbm> = None;
                for arm in arms {
                    if rem.unsat {
                        break;
                    }
                    let mut arm_dbm = rem.clone();
                    match arm {
                        syntax::GuardArm::Wildcard(arm_body) => {
                            self.widen_step_expr(wctx, &mut arm_dbm, *arm_body, st)?;
                            rem.unsat = true;
                        }
                        syntax::GuardArm::Cond {
                            condition,
                            body: arm_body,
                        } => {
                            if let Some(cond) = condition.as_single_expr() {
                                self.widen_step_expr(wctx, &mut arm_dbm, cond, st)?;
                                self.relate_proofs_in_dbm(wctx.dctx, &mut arm_dbm, cond, true);
                                self.relate_proofs_in_dbm(wctx.dctx, &mut rem, cond, false);
                            } else {
                                for item in &condition.items {
                                    match item {
                                        syntax::ConditionItem::Expr(e)
                                        | syntax::ConditionItem::Let { value: e, .. } => {
                                            self.widen_step_expr(wctx, &mut arm_dbm, *e, st)?;
                                        }
                                    }
                                }
                            }
                            self.widen_step_expr(wctx, &mut arm_dbm, *arm_body, st)?;
                        }
                    }
                    joined = Some(match joined {
                        None => arm_dbm,
                        Some(acc) => Dbm::join(&acc, &arm_dbm),
                    });
                }
                *cur = joined.unwrap_or_else(Dbm::unsat_state);
                Some(())
            }
            Expr::Match { value, arms, .. } => {
                self.widen_step_expr(wctx, cur, *value, st)?;
                if cur.unsat {
                    return Some(());
                }
                let mut joined: Option<Dbm> = None;
                let mut ok = true;
                for arm in arms {
                    arm.for_each_case(&mut |_, guard, body| {
                        if !ok {
                            return;
                        }
                        let mut arm_dbm = cur.clone();
                        if let Some(guard) = guard
                            && let Some(cond) = guard.as_single_expr()
                        {
                            if self.widen_step_expr(wctx, &mut arm_dbm, cond, st).is_none() {
                                ok = false;
                                return;
                            }
                            self.relate_proofs_in_dbm(wctx.dctx, &mut arm_dbm, cond, true);
                        }
                        if self.widen_step_expr(wctx, &mut arm_dbm, body, st).is_none() {
                            ok = false;
                            return;
                        }
                        joined = Some(match joined.take() {
                            None => arm_dbm,
                            Some(acc) => Dbm::join(&acc, &arm_dbm),
                        });
                    });
                    if !ok {
                        return None;
                    }
                }
                *cur = joined.unwrap_or_else(Dbm::unsat_state);
                Some(())
            }
            Expr::Binary { op, left, right } => {
                if matches!(
                    op.value.as_str(),
                    "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "<<=" | ">>=" | "&=" | "|=" | "^="
                ) {
                    self.widen_step_expr(wctx, cur, *right, st)?;
                    if !cur.unsat {
                        self.step_assign_in_dbm(wctx.dctx, cur, &op.value, *left, *right);
                    }
                } else if matches!(op.value.as_str(), "&&" | "||") {
                    self.widen_step_expr(wctx, cur, *left, st)?;
                    let mut rhs_dbm = cur.clone();
                    self.relate_proofs_in_dbm(wctx.dctx, &mut rhs_dbm, *left, op.value == "&&");
                    self.widen_step_expr(wctx, &mut rhs_dbm, *right, st)?;
                    *cur = Dbm::join(cur, &rhs_dbm);
                } else {
                    self.widen_step_expr(wctx, cur, *left, st)?;
                    self.widen_step_expr(wctx, cur, *right, st)?;
                }
                Some(())
            }
            Expr::Unary { value, .. }
            | Expr::Member { base: value, .. }
            | Expr::Raw { base: value, .. } => self.widen_step_expr(wctx, cur, *value, st),
            Expr::Index { base, index, .. } => {
                self.widen_step_expr(wctx, cur, *base, st)?;
                self.widen_step_expr(wctx, cur, *index, st)
            }
            Expr::Tuple(items) | Expr::Array(items) => {
                for &item in items {
                    self.widen_step_expr(wctx, cur, item, st)?;
                }
                Some(())
            }
            Expr::Record { fields, spread, .. } => {
                for f in fields {
                    if let Some(v) = f.explicit_value() {
                        self.widen_step_expr(wctx, cur, v, st)?;
                    }
                }
                if let Some(s) = spread {
                    self.widen_step_expr(wctx, cur, *s, st)?;
                }
                Some(())
            }
            Expr::Wrap { args, .. } => {
                for a in args {
                    self.widen_step_expr(wctx, cur, a.value, st)?;
                }
                Some(())
            }
            Expr::Call { callee, args } => {
                let arg_pairs = self.mutation_args(ast.expr(expr).span, *callee, None, args);
                self.widen_step_call(wctx, cur, *callee, &arg_pairs, st)
            }
            Expr::Pipeline {
                value,
                mode,
                target,
                ..
            } => match &ast.expr(*target).value {
                Expr::Call { callee, args } => {
                    let arg_pairs = self.mutation_args(
                        ast.expr(expr).span,
                        *callee,
                        Some((*mode, *value)),
                        args,
                    );
                    self.widen_step_call(wctx, cur, *callee, &arg_pairs, st)
                }
                _ => self.widen_step_call(
                    wctx,
                    cur,
                    *target,
                    &self.mutation_args(ast.expr(expr).span, *target, Some((*mode, *value)), &[]),
                    st,
                ),
            },
            Expr::RecurJump { args } => self.widen_step_recur_jump(wctx, cur, args, st),
            Expr::Transfer { kind, value } => {
                if let Some(v) = value {
                    self.widen_step_expr(wctx, cur, *v, st)?;
                }
                if *kind == syntax::Transfer::Onward && !wctx.iter_inits.is_empty() && !cur.unsat {
                    self.widen_record_for_step(wctx, cur.clone(), *value, st);
                }
                cur.unsat = true;
                Some(())
            }
            Expr::TailJump { args, .. } => {
                for a in args {
                    self.widen_step_expr(wctx, cur, a.value, st)?;
                }
                cur.unsat = true;
                Some(())
            }
            Expr::Per {
                source,
                state,
                body: inner,
                exit,
                ..
            } => {
                self.widen_step_expr(wctx, cur, *source, st)?;
                if let Some(s) = state {
                    self.widen_step_expr(wctx, cur, s.value, st)?;
                }
                let mut muts = LoopMutations::default();
                self.collect_loop_mutations_detailed_in(wctx.dctx.file, *inner, &mut muts);
                if let Some(ex) = exit {
                    self.collect_loop_mutations_detailed_in(wctx.dctx.file, *ex, &mut muts);
                }
                self.widen_invalidate_roots(cur, &muts, wctx);
                Some(())
            }
            Expr::Loop {
                inits,
                body: inner,
                exit,
                ..
            } => {
                for init in inits {
                    self.widen_step_expr(wctx, cur, init.value, st)?;
                }
                let mut muts = LoopMutations::default();
                self.collect_loop_mutations_detailed_in(wctx.dctx.file, *inner, &mut muts);
                if let Some(ex) = exit {
                    self.collect_loop_mutations_detailed_in(wctx.dctx.file, *ex, &mut muts);
                }
                self.widen_invalidate_roots(cur, &muts, wctx);
                Some(())
            }
            Expr::Literal(_)
            | Expr::Path(_)
            | Expr::Unit
            | Expr::Quote(_)
            | Expr::Macro(_)
            | Expr::Hole
            | Expr::Closure { .. }
            | Expr::Accessor(_) => Some(()),
            Expr::Cast { value, .. } => self.widen_step_expr(wctx, cur, *value, st),
            Expr::Range { start, end, .. } => {
                if let Some(s) = start {
                    self.widen_step_expr(wctx, cur, *s, st)?;
                }
                if let Some(e) = end {
                    self.widen_step_expr(wctx, cur, *e, st)?;
                }
                Some(())
            }
            Expr::In { value, target, .. } => {
                self.widen_step_expr(wctx, cur, *value, st)?;
                match target {
                    syntax::InTarget::Range { start, end, .. } => {
                        if let Some(s) = start {
                            self.widen_step_expr(wctx, cur, *s, st)?;
                        }
                        if let Some(e) = end {
                            self.widen_step_expr(wctx, cur, *e, st)?;
                        }
                    }
                    syntax::InTarget::Expr(e) => {
                        self.widen_step_expr(wctx, cur, *e, st)?;
                    }
                }
                Some(())
            }
            Expr::Map(entries) => {
                for (k, v) in entries {
                    self.widen_step_expr(wctx, cur, *k, st)?;
                    self.widen_step_expr(wctx, cur, *v, st)?;
                }
                Some(())
            }
            Expr::Interpolated(parts) => {
                for part in parts {
                    if let syntax::StringPart::Interpolation(e) = part {
                        self.widen_step_expr(wctx, cur, *e, st)?;
                    }
                }
                Some(())
            }
            Expr::DynamicMember { member, args, .. } => {
                self.widen_step_expr(wctx, cur, *member, st)?;
                if let Some(arg_list) = args {
                    for a in arg_list {
                        self.widen_step_expr(wctx, cur, a.value, st)?;
                    }
                }
                Some(())
            }
            Expr::Derive { .. }
            | Expr::ArrayComp { .. }
            | Expr::MapComp { .. }
            | Expr::MappedRecord { .. }
            | Expr::MappedTuple { .. }
            | Expr::Meta(_) => {
                // Soundness guard: bail out if any unmodeled expression could mutate outer state.
                let mut muts = LoopMutations::default();
                self.collect_loop_mutations_detailed_in(wctx.dctx.file, expr, &mut muts);
                if muts.mutated_places.is_empty()
                    && muts.indexed_places.is_empty()
                    && muts.resized_places.is_empty()
                    && muts.open_mut == OpenMutation::None
                {
                    Some(())
                } else {
                    None
                }
            }
        }
    }

    fn widen_step_call(
        &self,
        wctx: &WidenCtx<'_>,
        cur: &mut Dbm,
        callee: ExprId,
        args: &[MutationArg],
        st: &mut WidenStepState,
    ) -> Option<()> {
        // Step callee and all argument subexpressions first (in evaluation order).
        self.widen_step_expr(wctx, cur, callee, st)?;
        for arg in args {
            self.widen_step_expr(wctx, cur, arg.value, st)?;
        }
        if cur.unsat {
            return Some(());
        }
        let ast = self.ast(wctx.dctx.file);
        let callee_id = match &ast.expr(callee).value {
            Expr::Path(path) => self.resolve(path.span),
            _ => None,
        };
        if let Some(id) = callee_id
            && let Some(sig) = self.callables.get(&id)
        {
            let is_pure_local_call = !sig.open_effects
                && sig.effect_vars.is_empty()
                && sig.effect_infers.is_empty()
                && sig.effects.iter().all(|e| e == "io")
                && !sig.open_state
                && !sig.has_live_up()
                && !sig.has_open_effect_or_state_param()
                && !sig.has_shared_param()
                && args
                    .iter()
                    .all(|arg| arg.mode != Mode::Shared && arg.formal.is_some());
            let mut_args: Vec<(usize, ExprId)> = args
                .iter()
                .filter(|arg| arg.mode == Mode::Mut)
                .filter_map(|arg| Some((arg.formal?, arg.value)))
                .collect();
            if is_pure_local_call
                && !mut_args.is_empty()
                && mut_args.iter().all(|&(idx, arg_e)| {
                    self.resolve_place_in(wctx.dctx.file, arg_e).is_some()
                        && (Self::analyze_postcondition_len_effect(sig, idx).is_some()
                            || sig
                                .parameters
                                .get(idx)
                                .is_some_and(|p| Self::is_exact_array_len_refinement(&p.ty)))
                })
            {
                let mut touched_shared = false;
                for (idx, arg_e) in mut_args {
                    let Some(coll) = self.resolve_place_in(wctx.dctx.file, arg_e) else {
                        continue;
                    };
                    let effect = Self::analyze_postcondition_len_effect(sig, idx)
                        .unwrap_or(crate::proofs::PostLenEffect::PreservesLen);
                    let len_a = Atom::Len(coll.clone());
                    let coll_val = Atom::Val(coll.clone());
                    match effect {
                        crate::proofs::PostLenEffect::PreservesLen => {
                            cur.forget_matching(|a| match a {
                                Atom::Val(p) => p.extends(&coll),
                                Atom::Len(p) => {
                                    p.root == coll.root
                                        && p.path.len() > coll.path.len()
                                        && p.path.starts_with(&coll.path)
                                }
                                _ => false,
                            });
                            cur.bump_arr_version(&coll);
                            cur.on_array_store_foralls(&coll, None, None);
                        }
                        crate::proofs::PostLenEffect::ExactDelta(delta) => {
                            cur.forget_matching(|a| match a {
                                Atom::Val(p) | Atom::Len(p) => {
                                    p.root == coll.root
                                        && p.path.len() > coll.path.len()
                                        && p.path.starts_with(&coll.path)
                                }
                                _ => false,
                            });
                            if delta < 0 {
                                cur.invalidate_container_remove(&coll_val, None, false);
                            }
                            if delta > 0 {
                                cur.invalidate_container_insert(&coll_val, None, false);
                            }
                            cur.bump_arr_version(&coll);
                            cur.on_array_store_foralls(&coll, None, None);
                            cur.assign_via_temp(len_a.clone(), |d, t| {
                                d.add_le(Atom::Zero, t.clone(), 0);
                                d.add_eq(t.clone(), len_a, delta);
                            });
                        }
                        crate::proofs::PostLenEffect::ConstLen(c) => {
                            cur.forget_matching(|a| match a {
                                Atom::Val(p) | Atom::Len(p) => p.extends(&coll),
                                _ => false,
                            });
                            cur.bump_arr_version(&coll);
                            cur.on_array_store_foralls(&coll, None, None);
                            cur.add_eq(Atom::Len(coll.clone()), Atom::Zero, c);
                        }
                        crate::proofs::PostLenEffect::PopWhenNonEmpty { .. } => {
                            let ge1 = cur.lb(&len_a).is_some_and(|l| l >= 1);
                            cur.forget_matching(|a| match a {
                                Atom::Val(p) | Atom::Len(p) => {
                                    p.root == coll.root
                                        && p.path.len() > coll.path.len()
                                        && p.path.starts_with(&coll.path)
                                }
                                _ => false,
                            });
                            cur.invalidate_container_remove(&coll_val, None, false);
                            cur.bump_arr_version(&coll);
                            cur.on_array_store_foralls(&coll, None, None);
                            cur.assign_via_temp(len_a.clone(), |d, t| {
                                d.add_le(Atom::Zero, t.clone(), 0);
                                if ge1 {
                                    d.add_eq(t.clone(), len_a, -1);
                                } else {
                                    d.add_le(t.clone(), len_a, 0);
                                }
                            });
                        }
                        crate::proofs::PostLenEffect::BoundedDelta {
                            min_delta,
                            max_delta,
                        } => {
                            cur.forget_matching(|a| match a {
                                Atom::Val(p) | Atom::Len(p) => {
                                    p.root == coll.root
                                        && p.path.len() > coll.path.len()
                                        && p.path.starts_with(&coll.path)
                                }
                                _ => false,
                            });
                            if min_delta.is_none_or(|lo| lo < 0) {
                                cur.invalidate_container_remove(&coll_val, None, false);
                            }
                            if max_delta.is_none_or(|hi| hi > 0) {
                                cur.invalidate_container_insert(&coll_val, None, false);
                            }
                            cur.bump_arr_version(&coll);
                            cur.on_array_store_foralls(&coll, None, None);
                            cur.assign_via_temp(len_a.clone(), |d, t| {
                                d.add_le(Atom::Zero, t.clone(), 0);
                                if let Some(lo) = min_delta
                                    && let Some(neg_lo) = lo.checked_neg()
                                {
                                    d.add_le(len_a.clone(), t.clone(), neg_lo);
                                }
                                if let Some(hi) = max_delta {
                                    d.add_le(t.clone(), len_a, hi);
                                }
                            });
                        }
                    }
                    if self.locals.shared_live.contains(&coll.root) {
                        touched_shared = true;
                    }
                }
                if touched_shared {
                    self.widen_invalidate_non_confined_live(cur, wctx.via_param_defs);
                }
                return Some(());
            }
        }
        // General call: invalidate mutated args and, if open/shared, all non-confined live atoms.
        let mut muts = LoopMutations::default();
        self.collect_call_mutations_detailed_in(wctx.dctx.file, callee, args, &mut muts);
        self.widen_invalidate_roots(cur, &muts, wctx);
        Some(())
    }

    fn widen_invalidate_non_confined_live(
        &self,
        cur: &mut Dbm,
        via_param_defs: &HashSet<DefinitionId>,
    ) {
        cur.forget_matching(|a| match a {
            Atom::Val(p) => {
                self.locals.live.contains(&p.root)
                    && !(p.path.is_empty() && self.locals.confined_locals.contains(&p.root))
            }
            Atom::Len(p) => {
                if p.path.is_empty() && via_param_defs.contains(&p.root) {
                    return false;
                }
                self.locals.live.contains(&p.root)
                    && !(p.path.is_empty() && self.locals.confined_locals.contains(&p.root))
            }
            _ => false,
        });
    }

    fn widen_invalidate_roots(&self, cur: &mut Dbm, muts: &LoopMutations, wctx: &WidenCtx<'_>) {
        match muts.open_mut {
            OpenMutation::None => {}
            OpenMutation::EffectOnly => {
                let empty_excluded = HashSet::new();
                cur.forget_matching(|a| match a {
                    Atom::Val(p) => {
                        if !self.locals.live.contains(&p.root) {
                            return false;
                        }
                        !(self.is_effect_preserved_root(
                            p.root,
                            wctx.current_mut_params,
                            wctx.current_ref_params,
                            true,
                            &empty_excluded,
                        ) && self.place_subtree_is_exclusive(p))
                    }
                    Atom::Len(p) => {
                        if p.path.is_empty() && wctx.via_param_defs.contains(&p.root) {
                            return false;
                        }
                        if !self.locals.live.contains(&p.root) {
                            return false;
                        }
                        !(self.is_effect_preserved_root(
                            p.root,
                            wctx.current_mut_params,
                            wctx.current_ref_params,
                            true,
                            &empty_excluded,
                        ) && self.place_spine_is_exclusive(p))
                    }
                    _ => false,
                });
            }
            OpenMutation::AnyLive => {
                self.widen_invalidate_non_confined_live(cur, wctx.via_param_defs);
            }
        }
        if !muts.mutated_places.is_empty()
            || !muts.indexed_places.is_empty()
            || !muts.resized_places.is_empty()
        {
            cur.forget_matching(|a| muts.atom_invalidated(a));
        }
        for ip in &muts.indexed_places {
            cur.on_array_store_foralls(ip, None, None);
            cur.bump_arr_version(ip);
        }
    }

    fn widen_step_recur_jump(
        &self,
        wctx: &WidenCtx<'_>,
        cur: &mut Dbm,
        args: &[syntax::RecurArg],
        st: &mut WidenStepState,
    ) -> Option<()> {
        let has_named = args.iter().any(|a| a.name.is_some());
        let has_pos = args.iter().any(|a| a.name.is_none());
        if has_named && has_pos {
            return None;
        }
        if !has_named && args.len() != wctx.slots.len() {
            return None;
        }
        let ast = self.ast(wctx.dctx.file);
        // Step side-effects in argument expressions before snapshotting updates.
        for arg in args {
            if let Expr::Range {
                start: Some(s),
                end: Some(e),
                ..
            } = ast.expr(arg.value).value
            {
                self.widen_step_expr(wctx, cur, s, st)?;
                self.widen_step_expr(wctx, cur, e, st)?;
            } else {
                self.widen_step_expr(wctx, cur, arg.value, st)?;
            }
        }
        if cur.unsat {
            return Some(());
        }

        // Compute parallel updates into fresh temps before mutating slot atoms.
        let mut updates: Vec<(DefinitionId, Atom)> = Vec::new();
        let mut updated_defs: HashSet<DefinitionId> = HashSet::new();
        let mut post = cur.clone();

        if has_named {
            for arg in args {
                let name = arg.name.as_ref()?.value.as_str();
                let mut matched_def = None;
                for slot in wctx.slots {
                    if let Some(rs) = &slot.is_range {
                        if rs.lo_name.as_deref() == Some(name) {
                            matched_def = rs.lo_def;
                            break;
                        }
                        if rs.hi_name.as_deref() == Some(name) {
                            matched_def = rs.hi_def;
                            break;
                        }
                    } else if slot.simple_name.as_deref() == Some(name) {
                        matched_def = slot.simple_def;
                        break;
                    }
                }
                let def_id = matched_def?;
                let tmp = post.fresh_temp();
                if self.is_int_expr_in(wctx.dctx.file, arg.value) {
                    self.constrain_expr(wctx.dctx, &mut post, &tmp, arg.value);
                }
                updates.push((def_id, tmp));
                updated_defs.insert(def_id);
            }
        } else {
            for (slot, arg) in wctx.slots.iter().zip(args.iter()) {
                if let Some(rs) = &slot.is_range {
                    if rs.single_cursor {
                        let def_id = rs.lo_def?;
                        let tmp = post.fresh_temp();
                        self.constrain_expr(wctx.dctx, &mut post, &tmp, arg.value);
                        updates.push((def_id, tmp));
                        updated_defs.insert(def_id);
                    } else if let Expr::Range {
                        start: Some(s),
                        end: Some(e),
                        ..
                    } = ast.expr(arg.value).value
                    {
                        if let Some(ld) = rs.lo_def {
                            let tmp = post.fresh_temp();
                            self.constrain_expr(wctx.dctx, &mut post, &tmp, s);
                            updates.push((ld, tmp));
                            updated_defs.insert(ld);
                        }
                        if let Some(hd) = rs.hi_def {
                            let tmp = post.fresh_temp();
                            self.constrain_expr(wctx.dctx, &mut post, &tmp, e);
                            updates.push((hd, tmp));
                            updated_defs.insert(hd);
                        }
                    } else {
                        return None;
                    }
                } else {
                    let def_id = slot.simple_def?;
                    let tmp = post.fresh_temp();
                    if self.is_int_expr_in(wctx.dctx.file, arg.value) {
                        self.constrain_expr(wctx.dctx, &mut post, &tmp, arg.value);
                    }
                    updates.push((def_id, tmp));
                    updated_defs.insert(def_id);
                }
            }
        }

        // Advance range iterators (`d -> d + 1`) and havoc non-range iterator bindings
        // so iteration-local branch assumptions on `in(...)` bindings never leak across back-edges.
        let mut counter_updates: Vec<(Atom, Atom)> = Vec::new();
        let mut non_range_iters: HashSet<DefinitionId> = HashSet::new();
        for it in wctx.iter_inits {
            if let Some((ref cnt, _, _, _)) = it.counter {
                let tmp = post.fresh_temp();
                post.add_eq(tmp.clone(), cnt.clone(), 1);
                counter_updates.push((cnt.clone(), tmp));
                let is_direct_elem_cursor = it
                    .def_id
                    .is_some_and(|d| *cnt == Atom::Val(Place::local(d)));
                if !is_direct_elem_cursor {
                    non_range_iters.extend(it.all_defs.iter().copied());
                }
            } else {
                non_range_iters.extend(it.all_defs.iter().copied());
            }
        }

        // Forget loop-body locals (which go out of scope at jump), old updated slot values,
        // and non-range iterator bindings.
        let body_set: HashSet<DefinitionId> = st.body_locals.iter().copied().collect();
        post.project_out(|a| {
            if counter_updates.iter().any(|(cnt, _)| cnt == a) {
                return true;
            }
            match a {
                Atom::Val(p) | Atom::Len(p) => {
                    (body_set.contains(&p.root) && !wctx.all_state_defs.contains(&p.root))
                        || updated_defs.contains(&p.root)
                        || non_range_iters.contains(&p.root)
                }
                _ => false,
            }
        });
        for (def_id, tmp) in updates {
            let slot_atom = Atom::Val(Place::local(def_id));
            post.add_eq(slot_atom, tmp, 0);
        }
        for (cnt, tmp) in counter_updates {
            post.add_eq(cnt, tmp, 0);
        }
        for it in wctx.iter_inits {
            if let Some(d) = it.def_id
                && it.is_bytes
            {
                let a = Atom::Val(Place::local(d));
                post.add_le(Atom::Zero, a.clone(), 0);
                post.add_le(a, Atom::Zero, 255);
            }
        }
        post.forget_temps();

        st.jumps = Some(match st.jumps.take() {
            None => post,
            Some(acc) => Dbm::join(&acc, &post),
        });
        // `recur(...)` transfers control back to the header, so fall-through is unreachable.
        cur.unsat = true;
        Some(())
    }
}
