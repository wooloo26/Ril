use crate::{
    RootId,
    pred::{Atom, ProofAtom, ProofPred},
};

use super::Dbm;

impl<R: RootId> Dbm<R> {
    pub fn entails(&self, pred: &ProofPred<Atom<R>>) -> bool {
        if self.entails_direct(pred) {
            return true;
        }
        if self.clauses.is_empty() {
            return false;
        }
        let mut work = self.clone();
        work.entails_via_clauses(pred)
    }

    /// Mutable variant of `entails` that uses scoped undo-trail backtracking instead of cloning `self`.
    pub fn entails_mut(&mut self, pred: &ProofPred<Atom<R>>) -> bool {
        if self.entails_direct_mut(pred) {
            return true;
        }
        if self.clauses.is_empty() {
            return false;
        }
        self.entails_via_clauses(pred)
    }

    fn entails_via_clauses(&mut self, pred: &ProofPred<Atom<R>>) -> bool {
        let mut goal_atoms = Vec::new();
        pred.any_atom(&mut |a| {
            if !goal_atoms.contains(a) {
                goal_atoms.push(a.clone());
            }
            false
        });
        // Expand 1-hop DBM adjacency, explicitly skipping vertex `0` (`Atom::Zero`)
        // so constant bounds never explode relevance to the whole graph.
        let base_count = goal_atoms.len();
        for idx in 0..base_count {
            if goal_atoms.len() >= 32 {
                break;
            }
            let Some(u) = goal_atoms.get(idx).and_then(|a| self.atom_idx(a)) else {
                continue;
            };
            if u == 0 {
                continue;
            }
            let mut neighbors = Vec::new();
            if let Some(outs) = self.out_edges.get(u) {
                for &(v, _) in outs {
                    if v != 0 {
                        neighbors.push(v);
                    }
                }
            }
            if let Some(ins) = self.in_edges.get(u) {
                for &(v, _) in ins {
                    if v != 0 {
                        neighbors.push(v);
                    }
                }
            }
            for v in neighbors {
                if goal_atoms.len() >= 32 {
                    break;
                }
                if let Some(at) = self.atoms.get(v)
                    && !goal_atoms.contains(at)
                {
                    goal_atoms.push(at.clone());
                }
            }
        }
        let clauses = self.clauses.clone();
        let mut tried = 0usize;
        for (ci, clause) in clauses.iter().enumerate() {
            if tried >= 8 {
                break;
            }
            if clause.len() > 4 {
                continue;
            }
            if !goal_atoms.is_empty()
                && !clause.iter().any(|d| {
                    d.any_atom(&mut |a| {
                        goal_atoms
                            .iter()
                            .any(|g| a == g || Self::same_container_atom(a, g))
                    })
                })
            {
                continue;
            }
            tried += 1;
            let all_entail = clause.iter().all(|disjunct| {
                self.scope(|branch| {
                    // Preserve unrelated clauses for unit propagation during `assume(disjunct)`,
                    // while keeping the branch entailment query strictly `entails_direct_mut` (no depth-2 split).
                    branch.record_clauses_before_mut();
                    branch.clauses = clauses
                        .iter()
                        .enumerate()
                        .filter(|&(j, _)| j != ci)
                        .map(|(_, cl)| cl.clone())
                        .collect();
                    branch.assume(disjunct);
                    branch.entails_direct_mut(pred)
                })
            });
            if all_entail {
                return true;
            }
        }
        // Depth-1 sign split (`u <= -1` vs `u >= 1`) for `u != 0` in `non_equal`
        // when `u` appears in active clauses (e.g., `NonZero` unlocking sign-guarded `%` / `AbsOf`).
        if !self.non_equal.is_empty() {
            let candidates: Vec<(usize, usize, i128)> = self.non_equal.iter().copied().collect();
            let mut sign_tried = 0usize;
            for (a, b, k) in candidates {
                if sign_tried >= 4 {
                    break;
                }
                let nz_idx = if k == 0 && a == 0 {
                    b
                } else if k == 0 && b == 0 {
                    a
                } else {
                    continue;
                };
                let Some(atom) = self.atoms.get(nz_idx).cloned() else {
                    continue;
                };
                if !self.clauses_mention_any(&atom, &Atom::Zero) {
                    continue;
                }
                sign_tried += 1;
                let neg_pred = ProofPred::diff_le(Some(atom.clone()), None, -1);
                let pos_pred = ProofPred::diff_le(None, Some(atom), -1);
                let neg_ok = self.scope(|b_neg| {
                    b_neg.assume(&neg_pred);
                    b_neg.entails_direct_mut(pred)
                });
                if !neg_ok {
                    continue;
                }
                let pos_ok = self.scope(|b_pos| {
                    b_pos.assume(&pos_pred);
                    b_pos.entails_direct_mut(pred)
                });
                if pos_ok {
                    return true;
                }
            }
        }
        false
    }

    pub(super) fn entails_direct_mut(&mut self, pred: &ProofPred<Atom<R>>) -> bool {
        if self.unsat {
            return true;
        }
        match pred {
            ProofPred::And(ps) => ps.iter().all(|p| self.entails_direct_mut(p)),
            ProofPred::Or(ps) => {
                if ps.iter().any(|p| self.entails_direct_mut(p)) {
                    return true;
                }
                let mut budget = 8usize;
                pred.try_negate()
                    .is_some_and(|neg| self.is_refuted_mut(&neg, &mut budget))
            }
            _ => self.entails_direct(pred),
        }
    }

    pub fn entails_direct(&self, pred: &ProofPred<Atom<R>>) -> bool {
        if self.unsat {
            return true;
        }
        match pred {
            ProofPred::True => true,
            ProofPred::False => false,
            ProofPred::DiffLe { lhs, rhs, bound } => self.entails_le(
                lhs.as_ref().unwrap_or(&Atom::Zero),
                rhs.as_ref().unwrap_or(&Atom::Zero),
                *bound,
            ),
            ProofPred::DiffNe { lhs, rhs, offset } => self.entails_ne(
                lhs.as_ref().unwrap_or(&Atom::Zero),
                rhs.as_ref().unwrap_or(&Atom::Zero),
                *offset,
            ),
            ProofPred::DiffEq3 {
                target,
                hi,
                lo,
                bonus,
                negated,
            } => {
                if *negated {
                    self.entails_not_diff_eq(target, hi, lo, *bonus)
                } else {
                    self.entails_diff_eq(target, hi, lo, *bonus)
                }
            }
            ProofPred::Contains {
                container,
                key,
                negated,
            } => {
                if *negated {
                    self.entails_not_contains(container, key)
                } else {
                    self.entails_contains(container, key)
                }
            }
            ProofPred::Bool { atom, negated } => self.entails_bool_atom(atom, !*negated),
            ProofPred::IsTag {
                target,
                tag,
                negated,
            } => {
                if *negated {
                    self.entails_not_tag(target, *tag)
                } else {
                    self.entails_is_tag(target, *tag)
                }
            }
            ProofPred::Aligned {
                atom,
                mask,
                negated,
            } => {
                let t = self.tnum_of(atom);
                let m = u128::from(*mask);
                if *negated {
                    (t.val & m) != 0
                } else {
                    (t.mask & m) == 0 && (t.val & m) == 0
                }
            }
            ProofPred::LinLe { .. } => self.entails_via_simplex(pred),
            ProofPred::MulLe { a, b, rhs, negated } => {
                if *negated {
                    false
                } else {
                    self.entails_mul_le(a, b, rhs)
                }
            }
            ProofPred::MulEq {
                factors,
                rhs,
                negated,
            } => {
                if *negated {
                    false
                } else {
                    self.entails_mul_eq(factors, rhs)
                }
            }
            ProofPred::FloatBound {
                atom,
                constraint,
                rhs,
                negated,
            } => self.entails_float_bound(atom, *constraint, rhs.as_ref(), *negated),
            ProofPred::Forall {
                container,
                lo,
                hi,
                pred,
            } => {
                if self.entails_le(hi, lo, 0) {
                    return true;
                }
                if let Atom::Val(place) = container {
                    self.entails_forall(place, lo, hi, pred)
                } else {
                    false
                }
            }
            ProofPred::And(ps) => ps.iter().all(|p| self.entails_direct(p)),
            ProofPred::Or(ps) => {
                if ps.iter().any(|p| self.entails_direct(p)) {
                    return true;
                }
                // Bounded refutation for disjunctive goals (e.g., `0 <= x <= 1 |= x == 0 || x == 1`).
                let mut budget = 8usize;
                pred.try_negate()
                    .is_some_and(|neg| self.is_refuted(&neg, &mut budget))
            }
        }
    }

    /// Checks whether `self ∧ assumption |= goal`, splitting disjunctive assumptions with a bounded budget.
    pub fn entails_under(
        &self,
        assumption: &ProofPred<Atom<R>>,
        goal: &ProofPred<Atom<R>>,
    ) -> bool {
        let mut dbm = self.clone();
        let mut queue = vec![assumption.clone()];
        preds_entail_rec(&mut dbm, &mut queue, goal, 8)
    }

    /// Zero-clone variant of `entails_under` using scoped undo-trail backtracking.
    pub fn entails_under_mut(
        &mut self,
        assumption: &ProofPred<Atom<R>>,
        goal: &ProofPred<Atom<R>>,
    ) -> bool {
        self.scope(|dbm| {
            let mut queue = vec![assumption.clone()];
            preds_entail_rec(dbm, &mut queue, goal, 8)
        })
    }

    fn is_refuted(&self, neg_pred: &ProofPred<Atom<R>>, budget: &mut usize) -> bool {
        if self.unsat {
            return true;
        }
        if *budget == 0 {
            return false;
        }
        match neg_pred {
            ProofPred::True => false,
            ProofPred::False => true,
            _ => {
                let mut work = self.clone();
                work.is_refuted_mut(neg_pred, budget)
            }
        }
    }

    fn is_refuted_mut(&mut self, neg_pred: &ProofPred<Atom<R>>, budget: &mut usize) -> bool {
        if self.unsat {
            return true;
        }
        if *budget == 0 {
            return false;
        }
        match neg_pred {
            ProofPred::True => false,
            ProofPred::False => true,
            ProofPred::DiffLe { .. }
            | ProofPred::DiffNe { .. }
            | ProofPred::DiffEq3 { .. }
            | ProofPred::Contains { .. }
            | ProofPred::Bool { .. }
            | ProofPred::IsTag { .. }
            | ProofPred::Aligned { .. }
            | ProofPred::LinLe { .. }
            | ProofPred::MulLe { .. }
            | ProofPred::MulEq { .. }
            | ProofPred::FloatBound { .. }
            | ProofPred::Forall { .. } => {
                *budget -= 1;
                self.scope(|copy| {
                    copy.assume(neg_pred);
                    copy.unsat
                })
            }
            ProofPred::And(ps) => self.scope(|copy| {
                let mut ors = Vec::new();
                for p in ps {
                    if matches!(p, ProofPred::Or(_)) {
                        ors.push(p);
                    } else {
                        copy.assume(p);
                        if copy.unsat {
                            return true;
                        }
                    }
                }
                if let Some((first_or, rest)) = ors.split_first() {
                    let ProofPred::Or(alts) = first_or else {
                        unreachable!()
                    };
                    let rest_vec: Vec<ProofPred<Atom<R>>> = rest.iter().copied().cloned().collect();
                    alts.iter().all(|alt| {
                        let mut sub = rest_vec.clone();
                        sub.push(alt.clone());
                        copy.is_refuted_mut(&ProofPred::and(sub), budget)
                    })
                } else {
                    copy.unsat
                }
            }),
            ProofPred::Or(ps) => ps.iter().all(|p| self.is_refuted_mut(p, budget)),
        }
    }

    pub fn entails_le(&self, lhs: &Atom<R>, rhs: &Atom<R>, bound: i128) -> bool {
        if self.unsat {
            return true;
        }
        if lhs == rhs {
            return 0 <= bound;
        }
        // Implicit axiom: `0 - Len(_) <= 0` even if atom is not yet registered.
        if matches!(lhs, Atom::Zero)
            && matches!(rhs, Atom::Len(_) | Atom::EntryLen(_))
            && bound >= 0
        {
            return true;
        }
        let (Some(u), Some(v)) = (self.atom_idx(lhs), self.atom_idx(rhs)) else {
            return false;
        };
        if self.get(u, v).is_some_and(|c| c <= bound) {
            return true;
        }
        if !self.lin_le.is_empty() || !self.sum_le.is_empty() || !self.diff_eq.is_empty() {
            return self.entails_via_simplex(&ProofPred::diff_le(
                (u != 0).then(|| lhs.clone()),
                (v != 0).then(|| rhs.clone()),
                bound,
            ));
        }
        false
    }

    fn is_loop_invariant_atom(
        atom: &Atom<R>,
        varying_roots: &std::collections::HashSet<R>,
    ) -> bool {
        match atom {
            Atom::Zero | Atom::EntryVal(_) | Atom::EntryLen(_) | Atom::LoopBound(_) => true,
            Atom::Val(p) | Atom::Len(p) => !varying_roots.contains(&p.root),
            _ => false,
        }
    }

    fn is_term_lower_bounded(
        &self,
        idx: usize,
        coeff: i128,
        varying_roots: &std::collections::HashSet<R>,
    ) -> bool {
        if self
            .atoms
            .get(idx)
            .is_some_and(|atom| Self::is_loop_invariant_atom(atom, varying_roots))
        {
            return true;
        }
        if coeff > 0 {
            self.get(0, idx).is_some()
        } else {
            self.get(idx, 0).is_some()
        }
    }

    /// Returns `true` iff `lhs` has a finite loop-invariant upper bound (via direct DBM edge,
    /// `sum_le`, or general `lin_le` where all remaining terms are loop-invariant or lower-bounded).
    pub fn has_upper_bound_atom(
        &self,
        lhs: &Atom<R>,
        varying_roots: &std::collections::HashSet<R>,
    ) -> bool {
        if self.unsat {
            return true;
        }
        let Some(u) = self.atom_idx(lhs) else {
            return false;
        };
        for (v, atom) in self.atoms.iter().enumerate() {
            if v != u
                && Self::is_loop_invariant_atom(atom, varying_roots)
                && self.get(u, v).is_some()
            {
                return true;
            }
        }
        for &(a, b, c, _k) in &self.sum_le {
            // a + b <= c + k
            if a == u
                && self.is_term_lower_bounded(b, 1, varying_roots)
                && self.is_term_lower_bounded(c, -1, varying_roots)
            {
                return true;
            }
            if b == u
                && self.is_term_lower_bounded(a, 1, varying_roots)
                && self.is_term_lower_bounded(c, -1, varying_roots)
            {
                return true;
            }
        }
        for (terms, _rhs) in &self.lin_le {
            if terms.iter().any(|&(idx, coeff)| idx == u && coeff > 0)
                && terms.iter().all(|&(idx, coeff)| {
                    idx == u || self.is_term_lower_bounded(idx, coeff, varying_roots)
                })
            {
                return true;
            }
        }
        false
    }

    /// Returns `true` iff `lhs` has a finite loop-invariant lower bound (e.g., `lhs >= const`,
    /// `lhs >= lo`, or via `sum_le` / `lin_le` against loop-invariant or lower-bounded terms).
    pub fn has_lower_bound_atom(
        &self,
        lhs: &Atom<R>,
        varying_roots: &std::collections::HashSet<R>,
    ) -> bool {
        if self.unsat {
            return true;
        }
        let Some(u) = self.atom_idx(lhs) else {
            return false;
        };
        for (v, atom) in self.atoms.iter().enumerate() {
            if v != u
                && Self::is_loop_invariant_atom(atom, varying_roots)
                && self.get(v, u).is_some()
            {
                return true;
            }
        }
        for &(a, b, c, _k) in &self.sum_le {
            // a + b <= c + k => c >= a + b - k
            if c == u
                && self.is_term_lower_bounded(a, 1, varying_roots)
                && self.is_term_lower_bounded(b, 1, varying_roots)
            {
                return true;
            }
        }
        for (terms, _rhs) in &self.lin_le {
            if terms.iter().any(|&(idx, coeff)| idx == u && coeff < 0)
                && terms.iter().all(|&(idx, coeff)| {
                    idx == u || self.is_term_lower_bounded(idx, coeff, varying_roots)
                })
            {
                return true;
            }
        }
        false
    }

    /// Returns local root definitions whose `Atom::Len(Place::local(root))` is proved `<= 0`
    /// (i.e. empty collection) in this DBM state.
    pub fn zero_len_roots(&self) -> Vec<R> {
        if self.unsat {
            return Vec::new();
        }
        let mut out = Vec::new();
        for (idx, atom) in self.atoms.iter().enumerate() {
            if let Atom::Len(place) = atom
                && place.path.is_empty()
                && self.get(idx, 0).is_some_and(|c| c <= 0)
            {
                out.push(place.root);
            }
        }
        out
    }

    pub fn entails_ne(&self, lhs: &Atom<R>, rhs: &Atom<R>, offset: i128) -> bool {
        if self.unsat {
            return true;
        }
        if lhs == rhs {
            return 0 != offset;
        }
        if offset
            .checked_sub(1)
            .is_some_and(|km1| self.entails_le(lhs, rhs, km1))
        {
            return true;
        }
        if offset
            .checked_neg()
            .and_then(|nk| nk.checked_sub(1))
            .is_some_and(|nkm1| self.entails_le(rhs, lhs, nkm1))
        {
            return true;
        }
        if !self.tnum.is_empty() {
            let tl = self.tnum_of(lhs);
            let tr = self.tnum_of(rhs).add(crate::tnum::Tnum::from_const(offset));
            if tl.meet(tr).is_none() {
                return true;
            }
        }
        let (Some(u), Some(v)) = (self.atom_idx(lhs), self.atom_idx(rhs)) else {
            return false;
        };
        Self::canonical_ne(u, v, offset).is_some_and(|entry| self.non_equal.contains(&entry))
    }

    // Convenience queries
    pub fn lb(&self, atom: &Atom<R>) -> Option<i128> {
        if *atom == Atom::Zero {
            return Some(0);
        }
        if let Some(idx) = self.atom_idx(atom) {
            return self.get(0, idx).and_then(|c| c.checked_neg());
        }
        if matches!(
            atom,
            Atom::Len(_) | Atom::EntryLen(_) | Atom::Proof(ProofAtom::Len(_))
        ) {
            Some(0)
        } else {
            None
        }
    }

    pub fn ub(&self, atom: &Atom<R>) -> Option<i128> {
        if *atom == Atom::Zero {
            return Some(0);
        }
        self.atom_idx(atom).and_then(|idx| self.get(idx, 0))
    }

    pub fn exact(&self, atom: &Atom<R>) -> Option<i128> {
        let lo = self.lb(atom)?;
        let hi = self.ub(atom)?;
        (lo == hi).then_some(lo)
    }

    pub fn diff_ub(&self, lhs: &Atom<R>, rhs: &Atom<R>) -> Option<i128> {
        if lhs == rhs {
            return Some(0);
        }
        if matches!(lhs, Atom::Zero) && matches!(rhs, Atom::Len(_) | Atom::Proof(ProofAtom::Len(_)))
        {
            return Some(
                self.atom_idx(rhs)
                    .and_then(|v| self.get(0, v))
                    .map_or(0, |c| c.min(0)),
            );
        }
        let (Some(u), Some(v)) = (self.atom_idx(lhs), self.atom_idx(rhs)) else {
            return None;
        };
        self.get(u, v)
    }

    /// Known disequalities in their canonical orientation.
    pub fn disequalities(&self) -> impl Iterator<Item = (&Atom<R>, &Atom<R>, i128)> {
        self.non_equal
            .iter()
            .filter_map(|&(i, j, k)| Some((self.atoms.get(i)?, self.atoms.get(j)?, k)))
    }

    pub fn is_nonzero(&self, atom: &Atom<R>) -> bool {
        self.entails_ne(atom, &Atom::Zero, 0)
    }

    pub fn is_nonneg(&self, atom: &Atom<R>) -> bool {
        self.entails_le(&Atom::Zero, atom, 0)
    }

    pub fn is_pos(&self, atom: &Atom<R>) -> bool {
        self.entails_le(&Atom::Zero, atom, -1)
    }

    /// Extracts all finite difference bounds touching `target` against caller-visible atoms
    /// (`Zero`, `Val`, `Len`, `EntryVal`, `EntryLen`, `KeyConst`).
    /// Each tuple `(target_is_lhs, other, bound)` means:
    /// - `(true, None, c)` => `target <= c`
    /// - `(false, None, c)` => `-target <= c` (i.e. `target >= -c`)
    /// - `(true, Some(other), c)` => `target - other <= c`
    /// - `(false, Some(other), c)` => `other - target <= c`
    pub fn extract_atom_diff_bounds(&self, target: &Atom<R>) -> Vec<(bool, Option<Atom<R>>, i128)> {
        let mut out = Vec::new();
        if self.unsat {
            return out;
        }
        let Some(u) = self.atom_idx(target) else {
            return out;
        };
        for (v, other) in self.atoms.iter().enumerate() {
            if v == u {
                continue;
            }
            let other_opt = match other {
                Atom::Zero => None,
                Atom::Val(_)
                | Atom::Len(_)
                | Atom::EntryVal(_)
                | Atom::EntryLen(_)
                | Atom::KeyConst(_) => Some(other.clone()),
                _ => continue,
            };
            if let Some(c) = self.get(u, v) {
                out.push((true, other_opt.clone(), c));
            }
            if let Some(c) = self.get(v, u) {
                out.push((false, other_opt, c));
            }
        }
        out
    }
}

/// Summary of provable constant and delta bounds on `post_len` relative to `pre_len`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PostLenBounds {
    pub const_lo: Option<i128>,
    pub const_hi: Option<i128>,
    pub delta_lo: Option<i128>,
    pub delta_hi: Option<i128>,
}

/// Checks whether a conjunction of `assumptions` semantically entails `target` over difference logic
pub fn preds_entail(assumptions: &[ProofPred<ProofAtom>], target: &ProofPred<ProofAtom>) -> bool {
    let mapped_assumptions: Vec<ProofPred<Atom<()>>> = assumptions
        .iter()
        .filter_map(|p| p.map_atoms(&mut |a| Some(Atom::Proof(a.clone()))))
        .collect();
    let Some(mapped_target) = target.map_atoms(&mut |a| Some(Atom::Proof(a.clone()))) else {
        return false;
    };
    let mut dbm: Dbm<()> = Dbm::new();
    let mut queue: Vec<ProofPred<Atom<()>>> = mapped_assumptions;
    visit_pred_leaves(&mut dbm, &mut queue, 8, &mut |leaf| {
        leaf.entails_mut(&mapped_target)
    })
}

fn preds_entail_rec<R: RootId>(
    dbm: &mut Dbm<R>,
    queue: &mut Vec<ProofPred<Atom<R>>>,
    target: &ProofPred<Atom<R>>,
    or_budget: usize,
) -> bool {
    visit_pred_leaves(dbm, queue, or_budget, &mut |leaf| leaf.entails_mut(target))
}

/// Extracts provable lower/upper constant bounds on `post_len` and delta bounds on
/// `post_len - pre_len` across all satisfiable disjunctive branches of `assumptions`.
pub fn extract_post_len_bounds(
    assumptions: &[ProofPred<ProofAtom>],
    post_len: &ProofAtom,
    pre_len: &ProofAtom,
) -> Option<PostLenBounds> {
    let mapped_assumptions: Vec<ProofPred<Atom<()>>> = assumptions
        .iter()
        .filter_map(|p| p.map_atoms(&mut |a| Some(Atom::Proof(a.clone()))))
        .collect();
    let post_atom: Atom<()> = Atom::Proof(post_len.clone());
    let pre_atom: Atom<()> = Atom::Proof(pre_len.clone());
    let mut dbm: Dbm<()> = Dbm::new();
    dbm.ensure_atom(post_atom.clone());
    dbm.ensure_atom(pre_atom.clone());
    let mut queue: Vec<ProofPred<Atom<()>>> = mapped_assumptions;
    let mut saw_sat = false;
    let mut agg = PostLenBounds {
        const_lo: None,
        const_hi: None,
        delta_lo: None,
        delta_hi: None,
    };
    let ok = visit_pred_leaves(&mut dbm, &mut queue, 8, &mut |leaf| {
        let leaf_const_lo = leaf.lb(&post_atom);
        let leaf_const_hi = leaf.ub(&post_atom);
        let leaf_delta_hi = leaf.diff_ub(&post_atom, &pre_atom);
        let leaf_delta_lo = leaf
            .diff_ub(&pre_atom, &post_atom)
            .and_then(|v| v.checked_neg());
        if !saw_sat {
            saw_sat = true;
            agg = PostLenBounds {
                const_lo: leaf_const_lo,
                const_hi: leaf_const_hi,
                delta_lo: leaf_delta_lo,
                delta_hi: leaf_delta_hi,
            };
        } else {
            agg.const_lo = match (agg.const_lo, leaf_const_lo) {
                (Some(a), Some(b)) => Some(a.min(b)),
                _ => None,
            };
            agg.const_hi = match (agg.const_hi, leaf_const_hi) {
                (Some(a), Some(b)) => Some(a.max(b)),
                _ => None,
            };
            agg.delta_lo = match (agg.delta_lo, leaf_delta_lo) {
                (Some(a), Some(b)) => Some(a.min(b)),
                _ => None,
            };
            agg.delta_hi = match (agg.delta_hi, leaf_delta_hi) {
                (Some(a), Some(b)) => Some(a.max(b)),
                _ => None,
            };
        }
        true
    });
    (ok && saw_sat).then_some(agg)
}

fn visit_pred_leaves<R: RootId>(
    dbm: &mut Dbm<R>,
    queue: &mut Vec<ProofPred<Atom<R>>>,
    or_budget: usize,
    on_leaf: &mut impl FnMut(&mut Dbm<R>) -> bool,
) -> bool {
    if dbm.unsat {
        return true;
    }
    while let Some(pred) = queue.pop() {
        match pred {
            ProofPred::True => {}
            ProofPred::False => return true,
            ProofPred::DiffLe { lhs, rhs, bound } => {
                let u = lhs.unwrap_or(Atom::Zero);
                let v = rhs.unwrap_or(Atom::Zero);
                dbm.add_le(u, v, bound);
                if dbm.unsat {
                    return true;
                }
            }
            ProofPred::DiffNe { lhs, rhs, offset } => {
                let u = lhs.unwrap_or(Atom::Zero);
                let v = rhs.unwrap_or(Atom::Zero);
                dbm.add_ne(u, v, offset);
                if dbm.unsat {
                    return true;
                }
            }
            ProofPred::DiffEq3 {
                target,
                hi,
                lo,
                bonus,
                negated,
            } => {
                if negated {
                    if dbm.entails_diff_eq(&target, &hi, &lo, bonus) {
                        dbm.unsat = true;
                        return true;
                    }
                } else {
                    dbm.add_diff_eq(target, hi, lo, bonus);
                    if dbm.unsat {
                        return true;
                    }
                }
            }
            ProofPred::Contains {
                container,
                key,
                negated,
            } => {
                if negated {
                    dbm.add_not_contains(container, key);
                } else {
                    dbm.add_contains(container, key);
                }
                if dbm.unsat {
                    return true;
                }
            }
            ProofPred::Bool { atom, negated } => {
                dbm.add_bool_atom(atom, !negated);
                if dbm.unsat {
                    return true;
                }
            }
            ProofPred::IsTag {
                target,
                tag,
                negated,
            } => {
                if negated {
                    dbm.add_not_tag(target, tag);
                } else {
                    dbm.add_is_tag(target, tag);
                }
                if dbm.unsat {
                    return true;
                }
            }
            ProofPred::Aligned {
                atom,
                mask,
                negated,
            } => {
                let m = u128::from(mask);
                if negated {
                    let t = dbm.tnum_of(&atom);
                    if (t.mask & m) == 0 && (t.val & m) == 0 {
                        dbm.unsat = true;
                        return true;
                    }
                } else if m != 0 {
                    let align_t = crate::tnum::Tnum {
                        val: 0,
                        mask: !m,
                        tail: crate::tnum::TailBits::Any,
                        known_pow2: false,
                    };
                    dbm.add_tnum(atom, align_t);
                    if dbm.unsat {
                        return true;
                    }
                }
            }
            ProofPred::LinLe { terms, bound } => {
                dbm.add_lin_le(&terms, bound);
                if dbm.unsat {
                    return true;
                }
            }
            ProofPred::MulLe { a, b, rhs, negated } => {
                if !negated {
                    dbm.add_mul_le(a, b, rhs);
                } else if dbm.entails_mul_le(&a, &b, &rhs) {
                    dbm.unsat = true;
                    return true;
                }
            }
            ProofPred::MulEq {
                factors,
                rhs,
                negated,
            } => {
                if !negated {
                    dbm.add_mul_eq(&factors, rhs);
                } else if dbm.entails_mul_eq(&factors, &rhs) {
                    dbm.unsat = true;
                    return true;
                }
            }
            ProofPred::FloatBound {
                atom,
                constraint,
                rhs,
                negated,
            } => {
                dbm.add_float_bound(atom, constraint, rhs.as_ref(), negated);
                if dbm.unsat {
                    return true;
                }
            }
            ProofPred::Forall {
                container,
                lo,
                hi,
                pred,
            } => {
                if let Atom::Val(place) = container {
                    dbm.add_forall(place, lo, hi, *pred);
                }
            }
            ProofPred::And(items) => {
                queue.extend(items);
            }
            ProofPred::Or(items) => {
                if or_budget == 0 || items.len() > 8 {
                    continue;
                }
                if !queue.is_empty() && queue.iter().any(|p| !matches!(p, ProofPred::Or(_))) {
                    queue.insert(0, ProofPred::Or(items));
                    continue;
                }
                for branch in items {
                    let ok = dbm.scope(|branch_dbm| {
                        let mut branch_q = queue.clone();
                        branch_q.push(branch);
                        visit_pred_leaves(branch_dbm, &mut branch_q, or_budget - 1, on_leaf)
                    });
                    if !ok {
                        return false;
                    }
                }
                return true;
            }
        }
    }
    on_leaf(dbm)
}
