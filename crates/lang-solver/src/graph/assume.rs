use std::{cmp::Reverse, collections::BinaryHeap};

use crate::{
    MAX_CLAUSE_WIDTH, MAX_CLAUSES, RootId,
    pred::{Atom, ProofPred},
};

use super::Dbm;

impl<R: RootId> Dbm<R> {
    /// Incremental Cotton-Maler potential-maintaining edge insertion `atoms[u] - atoms[v] <= c`.
    pub fn add_le_idx(&mut self, u: usize, v: usize, c: i128) {
        if self.unsat {
            return;
        }
        if u == v {
            if c < 0 {
                self.unsat = true;
            }
            return;
        }
        if self.direct_edge(u, v).is_some_and(|cur| cur <= c) {
            return;
        }
        let (Some(&pot_u), Some(&pot_v)) = (self.pot.get(u), self.pot.get(v)) else {
            return;
        };
        let Some(delta) = pot_u.checked_sub(pot_v).and_then(|d| d.checked_sub(c)) else {
            // Overflowing huge difference: ignore conservatively.
            return;
        };
        if delta > 0 {
            // Run bounded Dijkstra from `v` on reduced weights with cutoff `< delta`.
            let n = self.n();
            let mut dist: Vec<Option<i128>> = vec![None; n];
            let mut heap: BinaryHeap<Reverse<(i128, usize)>> = BinaryHeap::new();
            let mut settled: Vec<(usize, i128)> = Vec::new();
            if let Some(slot) = dist.get_mut(v) {
                *slot = Some(0);
            }
            heap.push(Reverse((0, v)));
            while let Some(Reverse((d, x))) = heap.pop() {
                if d >= delta {
                    break;
                }
                if dist.get(x).copied().flatten().is_some_and(|cur| d > cur) {
                    continue;
                }
                if x == u {
                    // Negative cycle detected: path `v ~> u` plus new edge `u -> v` has weight < 0.
                    self.unsat = true;
                    return;
                }
                settled.push((x, d));
                let Some(&pot_x) = self.pot.get(x) else {
                    continue;
                };
                let Some(edges) = self.out_edges.get(x) else {
                    continue;
                };
                for &(y, w) in edges {
                    let Some(&pot_y) = self.pot.get(y) else {
                        continue;
                    };
                    let Some(rw) = w.checked_add(pot_y).and_then(|s| s.checked_sub(pot_x)) else {
                        continue;
                    };
                    if rw < 0 {
                        continue;
                    }
                    let Some(nd) = d.checked_add(rw) else {
                        continue;
                    };
                    if nd < delta && dist.get(y).copied().flatten().is_none_or(|cur| nd < cur) {
                        if let Some(slot) = dist.get_mut(y) {
                            *slot = Some(nd);
                        }
                        heap.push(Reverse((nd, y)));
                    }
                }
            }
            // Stage all potential increments & re-anchoring before mutating `self.pot`
            // so overflow never leaves half-updated potentials.
            let mut next_pot = self.pot.clone();
            for (x, d) in settled {
                let inc = delta - d;
                let Some(slot) = next_pot.get_mut(x) else {
                    return;
                };
                let Some(new_pot) = slot.checked_add(inc) else {
                    return;
                };
                *slot = new_pot;
            }
            if let Some(&p0) = next_pot.first()
                && p0 != 0
            {
                for p in &mut next_pot {
                    let Some(shifted) = p.checked_sub(p0) else {
                        return;
                    };
                    *p = shifted;
                }
            }
            self.record_pot_before_mut();
            self.pot = next_pot;
        }
        self.upsert_edge(u, v, c);
        self.simplex_cache = None;
        self.propagate_disequalities();
        if !self.unsat && !self.tnum.is_empty() {
            if u != 0 {
                self.check_tnum_consistency_idx(u);
            }
            if !self.unsat && v != 0 {
                self.check_tnum_consistency_idx(v);
            }
        }
        // O(1)-guarded DBM -> EUF equality bridge: `u == v` implies `pot[u] == pot[v]`.
        if !self.unsat
            && !self.in_euf_mirror
            && !self.euf.is_empty()
            && c <= 0
            && u != 0
            && v != 0
            && self.pot.get(u) == self.pot.get(v)
            && self.get(u, v) == Some(0)
            && self.get(v, u) == Some(0)
            && let (Some(au), Some(av)) = (self.atoms.get(u).cloned(), self.atoms.get(v).cloned())
        {
            self.record_euf_before_mut();
            let discovered = self.euf.add_eq(au, av);
            if !discovered.is_empty() {
                self.mirror_euf_equalities(discovered);
            }
        }
    }

    pub(super) fn canonical_ne(u: usize, v: usize, k: i128) -> Option<(usize, usize, i128)> {
        if u < v {
            Some((u, v, k))
        } else if v < u {
            k.checked_neg().map(|nk| (v, u, nk))
        } else {
            None
        }
    }

    pub fn add_ne_idx(&mut self, u: usize, v: usize, k: i128) {
        if self.unsat {
            return;
        }
        if u == v {
            if k == 0 {
                self.unsat = true;
            }
            return;
        }
        if let Some(entry) = Self::canonical_ne(u, v, k) {
            if self.non_equal.insert(entry) {
                self.log_undo(|| super::trail::UndoEntry::NonEqualInserted(entry));
            }
            self.propagate_disequalities();
        }
    }

    pub(super) fn propagate_disequalities(&mut self) {
        loop {
            if self.unsat || self.non_equal.is_empty() {
                return;
            }
            let mut tightened: Option<(usize, usize, i128)> = None;
            let mut drop_list = Vec::new();
            for &(a, b, k) in &self.non_equal {
                let ab = self.get(a, b);
                let ba = self.get(b, a);
                let neg_k = k.checked_neg();
                if ab == Some(k) && neg_k.is_some() && ba == neg_k {
                    self.unsat = true;
                    return;
                }
                if k.checked_sub(1)
                    .is_some_and(|km1| ab.is_some_and(|x| x <= km1))
                    || neg_k
                        .and_then(|nk| nk.checked_sub(1))
                        .is_some_and(|nkm1| ba.is_some_and(|x| x <= nkm1))
                {
                    drop_list.push((a, b, k));
                } else if ab == Some(k)
                    && let Some(km1) = k.checked_sub(1)
                {
                    drop_list.push((a, b, k));
                    tightened = Some((a, b, km1));
                    break;
                } else if neg_k.is_some()
                    && ba == neg_k
                    && let Some(nkm1) = neg_k.and_then(|nk| nk.checked_sub(1))
                {
                    drop_list.push((a, b, k));
                    tightened = Some((b, a, nkm1));
                    break;
                }
            }
            for item in drop_list {
                if self.non_equal.remove(&item) {
                    self.log_undo(|| super::trail::UndoEntry::NonEqualRemoved(item));
                }
            }
            if let Some((u, v, c)) = tightened {
                self.add_le_idx(u, v, c);
            } else {
                break;
            }
        }
    }

    pub(super) fn clauses_mention_any(&self, a: &Atom<R>, b: &Atom<R>) -> bool {
        if self.clauses.is_empty() {
            return false;
        }
        self.clauses.iter().any(|clause| {
            clause.iter().any(|d| {
                d.any_atom(&mut |atom| {
                    (*a != Atom::Zero && atom == a) || (*b != Atom::Zero && atom == b)
                })
            })
        })
    }

    pub fn add_le(&mut self, lhs: Atom<R>, rhs: Atom<R>, bound: i128) {
        if self.unsat {
            return;
        }
        let touch = self.clauses_mention_any(&lhs, &rhs);
        let Some(u) = self.ensure_atom(lhs) else {
            return;
        };
        let Some(v) = self.ensure_atom(rhs) else {
            return;
        };
        self.add_le_idx(u, v, bound);
        if touch && !self.unsat {
            self.propagate_clauses();
        }
    }

    pub fn add_eq(&mut self, lhs: Atom<R>, rhs: Atom<R>, offset: i128) {
        if self.unsat {
            return;
        }
        let touch = self.clauses_mention_any(&lhs, &rhs);
        let lhs_tnum = if offset == 0 {
            self.tnum.get(&lhs).copied()
        } else {
            None
        };
        let rhs_tnum = if offset == 0 {
            self.tnum.get(&rhs).copied()
        } else {
            None
        };
        let Some(u) = self.ensure_atom(lhs.clone()) else {
            return;
        };
        let Some(v) = self.ensure_atom(rhs.clone()) else {
            return;
        };
        self.add_le_idx(u, v, offset);
        if let Some(neg) = offset.checked_neg() {
            self.add_le_idx(v, u, neg);
        }
        if !self.unsat && offset == 0 {
            match (lhs_tnum, rhs_tnum) {
                (Some(tl), Some(tr)) => {
                    if let Some(m) = tl.meet(tr) {
                        if lhs != Atom::Zero && !m.is_top() {
                            let prev = self.tnum.insert(lhs.clone(), m);
                            self.log_undo(|| super::trail::UndoEntry::Tnum(lhs.clone(), prev));
                        }
                        if rhs != Atom::Zero && !m.is_top() {
                            let prev = self.tnum.insert(rhs.clone(), m);
                            self.log_undo(|| super::trail::UndoEntry::Tnum(rhs.clone(), prev));
                        }
                    } else {
                        self.unsat = true;
                    }
                }
                (Some(tl), None) if rhs != Atom::Zero => {
                    self.add_tnum(rhs.clone(), tl);
                }
                (None, Some(tr)) if lhs != Atom::Zero => {
                    self.add_tnum(lhs.clone(), tr);
                }
                _ => {}
            }
            if !self.unsat && !self.euf.is_empty() {
                self.record_euf_before_mut();
                let discovered = self.euf.add_eq(lhs, rhs);
                for (ea, eb) in discovered {
                    if self.unsat {
                        break;
                    }
                    if let (Some(eu), Some(ev)) = (self.ensure_atom(ea), self.ensure_atom(eb)) {
                        self.add_le_idx(eu, ev, 0);
                        self.add_le_idx(ev, eu, 0);
                    }
                }
            }
        }
        if touch && !self.unsat {
            self.propagate_clauses();
        }
    }

    pub fn add_ne(&mut self, lhs: Atom<R>, rhs: Atom<R>, offset: i128) {
        if self.unsat {
            return;
        }
        let touch = self.clauses_mention_any(&lhs, &rhs);
        let Some(u) = self.ensure_atom(lhs) else {
            return;
        };
        let Some(v) = self.ensure_atom(rhs) else {
            return;
        };
        self.add_ne_idx(u, v, offset);
        if touch && !self.unsat {
            self.propagate_clauses();
        }
    }

    pub fn assume(&mut self, pred: &ProofPred<Atom<R>>) {
        self.assume_inner(pred);
        if !self.unsat && !self.clauses.is_empty() {
            self.propagate_clauses();
        }
    }

    pub(super) fn assume_inner(&mut self, pred: &ProofPred<Atom<R>>) {
        if self.unsat {
            return;
        }
        match pred {
            ProofPred::True => {}
            ProofPred::False => self.unsat = true,
            ProofPred::DiffLe { lhs, rhs, bound } => {
                let u = lhs.clone().unwrap_or(Atom::Zero);
                let v = rhs.clone().unwrap_or(Atom::Zero);
                let Some(ui) = self.ensure_atom(u) else {
                    return;
                };
                let Some(vi) = self.ensure_atom(v) else {
                    return;
                };
                self.add_le_idx(ui, vi, *bound);
            }
            ProofPred::DiffNe { lhs, rhs, offset } => {
                let u = lhs.clone().unwrap_or(Atom::Zero);
                let v = rhs.clone().unwrap_or(Atom::Zero);
                let Some(ui) = self.ensure_atom(u) else {
                    return;
                };
                let Some(vi) = self.ensure_atom(v) else {
                    return;
                };
                self.add_ne_idx(ui, vi, *offset);
            }
            ProofPred::DiffEq3 {
                target,
                hi,
                lo,
                bonus,
                negated,
            } => {
                if *negated {
                    if self.entails_diff_eq(target, hi, lo, *bonus) {
                        self.unsat = true;
                    }
                } else {
                    self.add_diff_eq(target.clone(), hi.clone(), lo.clone(), *bonus);
                }
            }
            ProofPred::Contains {
                container,
                key,
                negated,
            } => {
                if *negated {
                    self.add_not_contains(container.clone(), key.clone());
                } else {
                    self.add_contains(container.clone(), key.clone());
                }
            }
            ProofPred::Bool { atom, negated } => {
                self.add_bool_atom(atom.clone(), !*negated);
            }
            ProofPred::IsTag {
                target,
                tag,
                negated,
            } => {
                if *negated {
                    self.add_not_tag(target.clone(), *tag);
                } else {
                    self.add_is_tag(target.clone(), *tag);
                }
            }
            ProofPred::Aligned {
                atom,
                mask,
                negated,
            } => {
                let m = u128::from(*mask);
                if *negated {
                    let t = self.tnum_of(atom);
                    if (t.mask & m) == 0 && (t.val & m) == 0 {
                        self.unsat = true;
                    }
                } else if m != 0 {
                    let align_t = crate::tnum::Tnum {
                        val: 0,
                        mask: !m,
                        tail: crate::tnum::TailBits::Any,
                        known_pow2: false,
                    };
                    self.add_tnum(atom.clone(), align_t);
                }
            }
            ProofPred::Forall {
                container,
                lo,
                hi,
                pred,
            } => {
                if let Atom::Val(place) = container {
                    self.add_forall(place.clone(), lo.clone(), hi.clone(), (**pred).clone());
                }
            }
            ProofPred::LinLe { terms, bound } => {
                self.add_lin_le_inner(terms, *bound, false);
            }
            ProofPred::MulLe { a, b, rhs, negated } => {
                if !*negated {
                    self.add_mul_le(a.clone(), b.clone(), rhs.clone());
                } else if self.entails_mul_le(a, b, rhs) {
                    self.unsat = true;
                }
            }
            ProofPred::MulEq {
                factors,
                rhs,
                negated,
            } => {
                if !*negated {
                    self.add_mul_eq(factors, rhs.clone());
                } else if self.entails_mul_eq(factors, rhs) {
                    self.unsat = true;
                }
            }
            ProofPred::FloatBound {
                atom,
                constraint,
                rhs,
                negated,
            } => {
                self.add_float_bound(atom.clone(), *constraint, rhs.as_ref(), *negated);
            }
            ProofPred::And(ps) => {
                for p in ps {
                    self.assume_inner(p);
                    if self.unsat {
                        break;
                    }
                }
            }
            ProofPred::Or(ps) => {
                let mut acc: Option<Dbm<R>> = None;
                let mut surviving = Vec::new();
                for p in ps {
                    let mut branch = self.clone();
                    branch.assume_inner(p);
                    if !branch.unsat {
                        surviving.push(p.clone());
                        acc = Some(match acc {
                            None => branch,
                            Some(cur) => Dbm::join(&cur, &branch),
                        });
                    }
                }
                match acc {
                    Some(joined) => {
                        self.record_full_snapshot();
                        let trail = std::mem::take(&mut self.trail);
                        *self = joined;
                        self.trail = trail;
                        if (2..=MAX_CLAUSE_WIDTH).contains(&surviving.len())
                            && self.clauses.len() < MAX_CLAUSES
                            && !self.clauses.contains(&surviving)
                        {
                            self.clauses.push(surviving);
                        }
                    }
                    None => self.unsat = true,
                }
            }
        }
    }

    pub(crate) fn propagate_clauses(&mut self) {
        for _ in 0..4 {
            if self.unsat || self.clauses.is_empty() {
                return;
            }
            self.record_clauses_before_mut();
            let existing = std::mem::take(&mut self.clauses);
            let mut forced = Vec::new();
            for clause in existing {
                let mut remaining = Vec::with_capacity(clause.len());
                let mut already_satisfied = false;
                for disjunct in clause {
                    if self.entails_direct(&disjunct) {
                        already_satisfied = true;
                        break;
                    }
                    if !disjunct
                        .try_negate()
                        .is_some_and(|neg| self.entails_direct(&neg))
                    {
                        remaining.push(disjunct);
                    }
                }
                if already_satisfied {
                    continue;
                }
                match remaining.len() {
                    0 => {
                        self.unsat = true;
                        return;
                    }
                    1 => {
                        if let Some(only) = remaining.pop() {
                            forced.push(only);
                        }
                    }
                    _ => {
                        if self.clauses.len() < MAX_CLAUSES && !self.clauses.contains(&remaining) {
                            self.clauses.push(remaining);
                        }
                    }
                }
            }
            if forced.is_empty() {
                return;
            }
            let saved = std::mem::take(&mut self.clauses);
            for p in forced {
                self.assume_inner(&p);
                if self.unsat {
                    return;
                }
            }
            for clause in saved {
                if self.clauses.len() < MAX_CLAUSES && !self.clauses.contains(&clause) {
                    self.clauses.push(clause);
                }
            }
        }
    }
}
