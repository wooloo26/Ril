use std::{
    cmp::Reverse,
    collections::{BinaryHeap, HashMap, HashSet},
};

use crate::{
    MAX_CLAUSE_WIDTH, MAX_CLAUSES, MAX_DBM_ATOMS, RootId,
    float_domain::FloatFacts,
    path::PathStep,
    pred::{Atom, FloatConstraint, ProofAtom, ProofPred},
    simplex::canonicalize_lin_le,
};

/// Sparse Potential-Maintained Difference Graph over `{Zero} ∪ active integer/length atoms`,
/// augmented with canonical disequalities `(u, v, k)` (`u - v != k`, `u < v`),
/// sum bounds, 3-variable difference equalities, container membership facts, and boolean facts.
#[derive(Clone, Debug)]
pub struct Dbm<R> {
    pub(crate) atoms: Vec<Atom<R>>,
    pub(crate) index: HashMap<Atom<R>, usize>,
    /// Outgoing edges: `(v, c)` in `out_edges[u]` means `atoms[u] - atoms[v] <= c`.
    pub(crate) out_edges: Vec<Vec<(usize, i128)>>,
    /// Incoming edges mirror: `(u, c)` in `in_edges[v]` means `atoms[u] - atoms[v] <= c`.
    pub(crate) in_edges: Vec<Vec<(usize, i128)>>,
    /// Feasible vertex potentials: `pot[u] - pot[v] <= c` for every edge `(u -> v, c)`, with `pot[0] == 0`.
    pub(crate) pot: Vec<i128>,
    /// Canonical disequalities `(u, v, k)` with `u < v` meaning `atoms[u] - atoms[v] != k`.
    pub(crate) non_equal: HashSet<(usize, usize, i128)>,
    /// Canonical sum upper bounds `(a, b, c, k)` with `a <= b` meaning `atoms[a] + atoms[b] <= atoms[c] + k`.
    pub(crate) sum_le: HashSet<(usize, usize, usize, i128)>,
    /// Exact 3-variable difference equalities `(target, hi, lo, bonus)` meaning `atoms[target] == atoms[hi] - atoms[lo] + bonus`.
    pub(crate) diff_eq: HashSet<(usize, usize, usize, i128)>,
    /// Proven membership facts: `(container_atom, key_atom)` meaning `key ∈ container`.
    pub(crate) contains: HashSet<(Atom<R>, Atom<R>)>,
    /// Proven absence facts: `(container_atom, key_atom)` meaning `key ∉ container`.
    pub(crate) not_contains: HashSet<(Atom<R>, Atom<R>)>,
    /// Proven boolean facts on boolean atoms: `atom -> bool`.
    pub(crate) bool_facts: HashMap<Atom<R>, bool>,
    /// Proven exact sum-type tag facts: `atom -> variant_tag_name`.
    pub(crate) tag_eq: HashMap<Atom<R>, String>,
    /// Proven negated sum-type tag facts: `(atom, excluded_variant_tag_name)`.
    pub(crate) tag_ne: HashSet<(Atom<R>, String)>,
    /// Layer 2 general linear integer inequalities: `Σ coeff_i * atoms[idx_i] <= rhs`.
    pub(crate) lin_le: Vec<(Vec<(usize, i128)>, i128)>,
    /// Layer 0 EUF pure function applications: `(def_id, args, result_atom)`.
    pub(crate) pure_apps: Vec<(R, Vec<Atom<R>>, Atom<R>)>,
    /// Layer 3 targeted 2D stride / rectangle product bounds `(a, b, rhs)` with `a <= b`: `a * b <= rhs`.
    pub(crate) mul_le: HashSet<(usize, usize, usize)>,
    /// Recorded product equalities `target == a * b` for 2D stride indexing (`row = y * stride; row + x`).
    pub(crate) prod_eq: HashMap<Atom<R>, (Atom<R>, Atom<R>)>,
    /// Isolated IEEE-754 `f64` classification / interval facts per atom.
    pub(crate) float_facts: HashMap<Atom<R>, FloatFacts>,
    /// Relational IEEE-754 `f64` orderings `(lo, hi, strict)` meaning `lo < hi` or `lo <= hi` (both NonNaN).
    pub(crate) float_rel: HashSet<(Atom<R>, Atom<R>, bool)>,
    /// Bounded disjunctive clauses retained for unit propagation and depth-1 case splitting.
    pub(crate) clauses: Vec<Vec<ProofPred<Atom<R>>>>,
    pub unsat: bool,
    pub(crate) next_temp: u32,
}

impl<R: RootId> Default for Dbm<R> {
    fn default() -> Self {
        Self::new()
    }
}

impl<R: RootId> Dbm<R> {
    pub fn new() -> Self {
        let mut index = HashMap::new();
        index.insert(Atom::Zero, 0);
        Self {
            atoms: vec![Atom::Zero],
            index,
            out_edges: vec![Vec::new()],
            in_edges: vec![Vec::new()],
            pot: vec![0],
            non_equal: HashSet::new(),
            sum_le: HashSet::new(),
            diff_eq: HashSet::new(),
            contains: HashSet::new(),
            not_contains: HashSet::new(),
            bool_facts: HashMap::new(),
            tag_eq: HashMap::new(),
            tag_ne: HashSet::new(),
            lin_le: Vec::new(),
            pure_apps: Vec::new(),
            mul_le: HashSet::new(),
            prod_eq: HashMap::new(),
            float_facts: HashMap::new(),
            float_rel: HashSet::new(),
            clauses: Vec::new(),
            unsat: false,
            next_temp: 0,
        }
    }

    pub fn atom_count(&self) -> usize {
        self.atoms.len()
    }

    #[inline]
    pub(crate) fn n(&self) -> usize {
        self.atoms.len()
    }

    #[inline]
    fn direct_edge(&self, u: usize, v: usize) -> Option<i128> {
        self.out_edges
            .get(u)?
            .iter()
            .find_map(|&(dst, w)| (dst == v).then_some(w))
    }

    pub(crate) fn upsert_edge(&mut self, u: usize, v: usize, c: i128) {
        if let Some(outs) = self.out_edges.get_mut(u) {
            if let Some(slot) = outs.iter_mut().find(|(dst, _)| *dst == v) {
                if c < slot.1 {
                    slot.1 = c;
                }
            } else {
                outs.push((v, c));
            }
        }
        if let Some(ins) = self.in_edges.get_mut(v) {
            if let Some(slot) = ins.iter_mut().find(|(src, _)| *src == u) {
                if c < slot.1 {
                    slot.1 = c;
                }
            } else {
                ins.push((u, c));
            }
        }
    }

    /// Shortest path distance `u ~> v` (`atoms[u] - atoms[v] <= dist`) using reduced-weight Dijkstra.
    fn shortest_dist(&self, src: usize, dst: usize) -> Option<i128> {
        if src == dst {
            return Some(0);
        }
        let n = self.n();
        let (&pot_src, &pot_dst) = (self.pot.get(src)?, self.pot.get(dst)?);
        if let Some(direct) = self.direct_edge(src, dst)
            && pot_src.checked_sub(pot_dst) == Some(direct)
        {
            // Reduced weight is 0 — globally optimal immediately!
            return Some(direct);
        }
        let mut dist: Vec<Option<i128>> = vec![None; n];
        let mut heap: BinaryHeap<Reverse<(i128, usize)>> = BinaryHeap::new();
        if let Some(slot) = dist.get_mut(src) {
            *slot = Some(0);
        }
        heap.push(Reverse((0, src)));
        while let Some(Reverse((d, x))) = heap.pop() {
            if dist.get(x).copied().flatten().is_some_and(|cur| d > cur) {
                continue;
            }
            if x == dst {
                return d.checked_add(pot_src).and_then(|v| v.checked_sub(pot_dst));
            }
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
                let Some(rw) = w.checked_add(pot_y).and_then(|v| v.checked_sub(pot_x)) else {
                    continue;
                };
                if rw < 0 {
                    continue;
                }
                let Some(nd) = d.checked_add(rw) else {
                    continue;
                };
                if dist.get(y).copied().flatten().is_none_or(|cur| nd < cur) {
                    if let Some(slot) = dist.get_mut(y) {
                        *slot = Some(nd);
                    }
                    heap.push(Reverse((nd, y)));
                }
            }
        }
        None
    }

    /// Single-source shortest paths from `src` to all reachable vertices (Johnson's algorithm step).
    fn all_dists_from(&self, src: usize) -> Vec<Option<i128>> {
        let n = self.n();
        let mut rdist: Vec<Option<i128>> = vec![None; n];
        let Some(&pot_src) = self.pot.get(src) else {
            return rdist;
        };
        let mut heap: BinaryHeap<Reverse<(i128, usize)>> = BinaryHeap::new();
        if let Some(slot) = rdist.get_mut(src) {
            *slot = Some(0);
        }
        heap.push(Reverse((0, src)));
        while let Some(Reverse((d, x))) = heap.pop() {
            if rdist.get(x).copied().flatten().is_some_and(|cur| d > cur) {
                continue;
            }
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
                let Some(rw) = w.checked_add(pot_y).and_then(|v| v.checked_sub(pot_x)) else {
                    continue;
                };
                if rw < 0 {
                    continue;
                }
                let Some(nd) = d.checked_add(rw) else {
                    continue;
                };
                if rdist.get(y).copied().flatten().is_none_or(|cur| nd < cur) {
                    if let Some(slot) = rdist.get_mut(y) {
                        *slot = Some(nd);
                    }
                    heap.push(Reverse((nd, y)));
                }
            }
        }
        for (v, slot) in rdist.iter_mut().enumerate() {
            if let Some(rd) = *slot {
                *slot = self
                    .pot
                    .get(v)
                    .and_then(|&pv| rd.checked_add(pot_src).and_then(|s| s.checked_sub(pv)));
            }
        }
        rdist
    }

    #[inline]
    pub(crate) fn get(&self, u: usize, v: usize) -> Option<i128> {
        self.shortest_dist(u, v)
    }

    pub fn fresh_temp_id(&mut self) -> u32 {
        let id = self.next_temp;
        self.next_temp = self.next_temp.wrapping_add(1);
        id
    }

    pub fn fresh_temp(&mut self) -> Atom<R> {
        Atom::Temp(self.fresh_temp_id())
    }

    pub fn fresh_loop_bound(&mut self) -> (u32, Atom<R>) {
        let id = self.fresh_temp_id();
        (id, Atom::LoopBound(id))
    }

    pub fn fresh_iter_len(&mut self) -> (u32, Atom<R>) {
        let id = self.fresh_temp_id();
        (id, Atom::IterLen(id))
    }

    pub fn fresh_pop_pre_len(&mut self) -> (u32, Atom<R>) {
        let id = self.fresh_temp_id();
        (id, Atom::PopPreLen(id))
    }

    pub fn ensure_atom(&mut self, atom: Atom<R>) -> Option<usize> {
        if let Some(&idx) = self.index.get(&atom) {
            return Some(idx);
        }
        let old_n = self.atoms.len();
        if old_n >= MAX_DBM_ATOMS {
            return None;
        }
        let is_len = matches!(
            atom,
            Atom::Len(_)
                | Atom::EntryLen(_)
                | Atom::Proof(ProofAtom::Len(_))
                | Atom::IterLen(_)
                | Atom::PopPreLen(_)
        );
        let inner_len_parent = match &atom {
            Atom::Len(p) if matches!(p.path.last(), Some(PathStep::Inner)) => {
                let mut parent = p.clone();
                parent.path.pop();
                Some(Atom::Len(parent))
            }
            _ => None,
        };
        self.atoms.push(atom.clone());
        self.index.insert(atom, old_n);
        self.out_edges.push(Vec::new());
        self.in_edges.push(Vec::new());
        self.pot.push(0);
        if is_len {
            // Axiom: every collection/string/bytes length is >= 0 (`0 - len(p) <= 0`).
            self.add_le_idx(0, old_n, 0);
        }
        if let Some(parent_atom) = inner_len_parent
            && let Some(parent_idx) = self.ensure_atom(parent_atom)
        {
            // Axiom: `len(inner(w)) == len(w)` for nominal/opaque collection wrappers (`Set<T>`, `Derived<T>`).
            self.add_le_idx(old_n, parent_idx, 0);
            self.add_le_idx(parent_idx, old_n, 0);
        }
        Some(old_n)
    }

    pub(crate) fn atom_idx(&self, atom: &Atom<R>) -> Option<usize> {
        self.index.get(atom).copied()
    }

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
            self.pot = next_pot;
        }
        self.upsert_edge(u, v, c);
        self.propagate_disequalities();
    }

    fn canonical_ne(u: usize, v: usize, k: i128) -> Option<(usize, usize, i128)> {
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
            self.non_equal.insert(entry);
            self.propagate_disequalities();
        }
    }

    fn propagate_disequalities(&mut self) {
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
                self.non_equal.remove(&item);
            }
            if let Some((u, v, c)) = tightened {
                self.add_le_idx(u, v, c);
            } else {
                break;
            }
        }
    }

    fn clauses_mention_any(&self, a: &Atom<R>, b: &Atom<R>) -> bool {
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
        let Some(u) = self.ensure_atom(lhs) else {
            return;
        };
        let Some(v) = self.ensure_atom(rhs) else {
            return;
        };
        self.add_le_idx(u, v, offset);
        if let Some(neg) = offset.checked_neg() {
            self.add_le_idx(v, u, neg);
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

    fn assume_inner(&mut self, pred: &ProofPred<Atom<R>>) {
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
                    self.add_not_tag(target.clone(), tag.clone());
                } else {
                    self.add_is_tag(target.clone(), tag.clone());
                }
            }
            ProofPred::LinLe { terms, bound } => {
                self.add_lin_le(terms, *bound);
            }
            ProofPred::MulLe { a, b, rhs, negated } => {
                if !*negated {
                    self.add_mul_le(a.clone(), b.clone(), rhs.clone());
                } else if self.entails_mul_le(a, b, rhs) {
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
                        *self = joined;
                        if (2..=MAX_CLAUSE_WIDTH).contains(&surviving.len())
                            && self.clauses.len() < MAX_CLAUSES
                            && !surviving
                                .iter()
                                .any(|p| p.any_atom(&mut |a| matches!(a, Atom::Temp(_))))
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

    pub fn entails(&self, pred: &ProofPred<Atom<R>>) -> bool {
        if self.entails_direct(pred) {
            return true;
        }
        if self.clauses.is_empty() {
            return false;
        }
        let mut goal_atoms = Vec::new();
        pred.any_atom(&mut |a| {
            if !goal_atoms.contains(a) {
                goal_atoms.push(a.clone());
            }
            false
        });
        let mut tried = 0usize;
        for clause in &self.clauses {
            if tried >= 8 {
                break;
            }
            if !goal_atoms.is_empty()
                && !clause
                    .iter()
                    .any(|d| d.any_atom(&mut |a| goal_atoms.contains(a)))
            {
                continue;
            }
            tried += 1;
            let all_entail = clause.iter().all(|disjunct| {
                let mut branch = self.clone();
                branch.clauses.clear();
                branch.assume(disjunct);
                branch.entails_direct(pred)
            });
            if all_entail {
                return true;
            }
        }
        false
    }

    fn entails_direct(&self, pred: &ProofPred<Atom<R>>) -> bool {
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
                    self.entails_not_tag(target, tag)
                } else {
                    self.entails_is_tag(target, tag)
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
            ProofPred::FloatBound {
                atom,
                constraint,
                rhs,
                negated,
            } => self.entails_float_bound(atom, *constraint, rhs.as_ref(), *negated),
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
            ProofPred::DiffLe { .. }
            | ProofPred::DiffNe { .. }
            | ProofPred::DiffEq3 { .. }
            | ProofPred::Contains { .. }
            | ProofPred::Bool { .. }
            | ProofPred::IsTag { .. }
            | ProofPred::LinLe { .. }
            | ProofPred::MulLe { .. }
            | ProofPred::FloatBound { .. } => {
                *budget -= 1;
                let mut copy = self.clone();
                copy.assume(neg_pred);
                copy.unsat
            }
            ProofPred::And(ps) => {
                // Split into non-Or parts first, then branch on first Or.
                let mut copy = self.clone();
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
                        copy.is_refuted(&ProofPred::and(sub), budget)
                    })
                } else {
                    copy.unsat
                }
            }
            ProofPred::Or(ps) => ps.iter().all(|p| self.is_refuted(p, budget)),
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

    /// Returns `true` iff `lhs` has a finite upper bound `lhs <= rhs + c` against a loop-invariant atom `rhs`
    /// (i.e., `Zero`, an `EntryLen`, or a `Val`/`Len` whose root is not in `varying_roots`).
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
            if v == u {
                continue;
            }
            let invariant = match atom {
                Atom::Zero | Atom::EntryVal(_) | Atom::EntryLen(_) | Atom::LoopBound(_) => true,
                Atom::Val(p) | Atom::Len(p) => !varying_roots.contains(&p.root),
                _ => false,
            };
            if invariant && self.get(u, v).is_some() {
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

    pub fn is_nonzero(&self, atom: &Atom<R>) -> bool {
        self.entails_ne(atom, &Atom::Zero, 0)
    }

    pub fn is_nonneg(&self, atom: &Atom<R>) -> bool {
        self.entails_le(&Atom::Zero, atom, 0)
    }

    pub fn is_pos(&self, atom: &Atom<R>) -> bool {
        self.entails_le(&Atom::Zero, atom, -1)
    }

    /// Exact branch merge using Johnson's algorithm over common atoms.
    pub fn join(a: &Dbm<R>, b: &Dbm<R>) -> Dbm<R> {
        if a.unsat {
            return b.clone();
        }
        if b.unsat {
            return a.clone();
        }
        let mut out = Dbm::new();
        out.next_temp = a.next_temp.max(b.next_temp);
        let mut common: Vec<(Atom<R>, usize, usize)> = vec![(Atom::Zero, 0, 0)];
        for (ai, atom) in a.atoms.iter().enumerate().skip(1) {
            if let Some(&bi) = b.index.get(atom) {
                common.push((atom.clone(), ai, bi));
            }
        }
        let n = common.len();
        out.atoms = common.iter().map(|(at, _, _)| at.clone()).collect();
        out.index = out
            .atoms
            .iter()
            .enumerate()
            .map(|(i, at)| (at.clone(), i))
            .collect();
        out.out_edges = vec![Vec::new(); n];
        out.in_edges = vec![Vec::new(); n];
        // Valid potentials for the join: `a`'s potentials satisfy every `max(dist_a, dist_b)` edge!
        out.pot = common
            .iter()
            .map(|&(_, ai, _)| a.pot.get(ai).copied().unwrap_or(0))
            .collect();
        // Compute all-pairs shortest distances on `a` and `b` over common vertices via Johnson's step.
        let mut joined_dists: Vec<Vec<Option<i128>>> = vec![vec![None; n]; n];
        for (i, &(_, ai, bi)) in common.iter().enumerate() {
            let da = a.all_dists_from(ai);
            let db = b.all_dists_from(bi);
            if let Some(row) = joined_dists.get_mut(i) {
                for (j, &(_, aj, bj)) in common.iter().enumerate() {
                    if i == j {
                        if let Some(cell) = row.get_mut(j) {
                            *cell = Some(0);
                        }
                    } else if let (Some(x), Some(y)) =
                        (da.get(aj).copied().flatten(), db.get(bj).copied().flatten())
                        && let Some(cell) = row.get_mut(j)
                    {
                        *cell = Some(x.max(y));
                    }
                }
            }
        }
        // Exact SCC-aware transitive reduction: collapse 0-cycles into star trees around
        // each equivalence class's minimum representative, then reduce edges between reps.
        let mut rep: Vec<usize> = (0..n).collect();
        for i in 0..n {
            for j in 0..i {
                if let (Some(ij), Some(ji)) = (
                    joined_dists
                        .get(i)
                        .and_then(|r| r.get(j))
                        .copied()
                        .flatten(),
                    joined_dists
                        .get(j)
                        .and_then(|r| r.get(i))
                        .copied()
                        .flatten(),
                ) && ij.checked_add(ji) == Some(0)
                {
                    if let Some(slot) = rep.get_mut(i) {
                        *slot = j;
                    }
                    break;
                }
            }
        }
        // Star edges within each 0-cycle class: `i <-> rep[i]`.
        for i in 0..n {
            let r = rep.get(i).copied().unwrap_or(i);
            if r != i {
                if let Some(ir) = joined_dists
                    .get(i)
                    .and_then(|row| row.get(r))
                    .copied()
                    .flatten()
                {
                    out.upsert_edge(i, r, ir);
                }
                if let Some(ri) = joined_dists
                    .get(r)
                    .and_then(|row| row.get(i))
                    .copied()
                    .flatten()
                {
                    out.upsert_edge(r, i, ri);
                }
            }
        }
        // Transitive reduction strictly among distinct class representatives (DAG: no 0-cycles!).
        let reps: Vec<usize> = (0..n).filter(|&i| rep.get(i).copied() == Some(i)).collect();
        for &i in &reps {
            for &j in &reps {
                if i == j {
                    continue;
                }
                let Some(w) = joined_dists
                    .get(i)
                    .and_then(|r| r.get(j))
                    .copied()
                    .flatten()
                else {
                    continue;
                };
                let mut redundant = false;
                for &k in &reps {
                    if k == i || k == j {
                        continue;
                    }
                    if let (Some(ik), Some(kj)) = (
                        joined_dists
                            .get(i)
                            .and_then(|r| r.get(k))
                            .copied()
                            .flatten(),
                        joined_dists
                            .get(k)
                            .and_then(|r| r.get(j))
                            .copied()
                            .flatten(),
                    ) && ik.checked_add(kj).is_some_and(|sum| sum <= w)
                    {
                        redundant = true;
                        break;
                    }
                }
                if !redundant {
                    out.upsert_edge(i, j, w);
                }
            }
        }
        // Retain disequalities entailed by BOTH branches.
        let mut candidates: HashSet<(usize, usize, i128)> = HashSet::new();
        for &(au, av, k) in &a.non_equal {
            if let (Some(at_u), Some(at_v)) = (a.atoms.get(au), a.atoms.get(av))
                && let (Some(&ou), Some(&ov)) = (out.index.get(at_u), out.index.get(at_v))
                && let Some(c) = Self::canonical_ne(ou, ov, k)
            {
                candidates.insert(c);
            }
        }
        for &(bu, bv, k) in &b.non_equal {
            if let (Some(at_u), Some(at_v)) = (b.atoms.get(bu), b.atoms.get(bv))
                && let (Some(&ou), Some(&ov)) = (out.index.get(at_u), out.index.get(at_v))
                && let Some(c) = Self::canonical_ne(ou, ov, k)
            {
                candidates.insert(c);
            }
        }
        for i in 1..n {
            candidates.insert((0, i, 0));
        }
        for (ou, ov, k) in candidates {
            if let (Some(at_u), Some(at_v)) = (out.atoms.get(ou), out.atoms.get(ov))
                && a.entails_ne(at_u, at_v, k)
                && b.entails_ne(at_u, at_v, k)
                && !out.entails_ne(at_u, at_v, k)
            {
                out.non_equal.insert((ou, ov, k));
            }
        }
        // Symmetric joins across auxiliary theories: check both `a -> b` and `b -> a`.
        for (src, other) in [(a, b), (b, a)] {
            for &(su, sv, sw, k) in &src.sum_le {
                if let (Some(at_u), Some(at_v), Some(at_w)) =
                    (src.atoms.get(su), src.atoms.get(sv), src.atoms.get(sw))
                    && let (Some(&ou), Some(&ov), Some(&ow)) = (
                        out.index.get(at_u),
                        out.index.get(at_v),
                        out.index.get(at_w),
                    )
                    && other.has_sum_le(at_u, at_v, at_w, k)
                {
                    let (x, y) = if ou <= ov { (ou, ov) } else { (ov, ou) };
                    out.sum_le.insert((x, y, ow, k));
                }
            }
            for &(st, shi, slo, bonus) in &src.diff_eq {
                if let (Some(at_t), Some(at_hi), Some(at_lo)) =
                    (src.atoms.get(st), src.atoms.get(shi), src.atoms.get(slo))
                    && let (Some(&ot), Some(&ohi), Some(&olo)) = (
                        out.index.get(at_t),
                        out.index.get(at_hi),
                        out.index.get(at_lo),
                    )
                    && other.has_diff_eq(at_t, at_hi, at_lo, bonus)
                {
                    out.diff_eq.insert((ot, ohi, olo, bonus));
                }
            }
        }
        for (c, k) in &a.contains {
            if b.entails_contains(c, k) {
                out.contains.insert((c.clone(), k.clone()));
            }
        }
        for (c, k) in &b.contains {
            if a.entails_contains(c, k) {
                out.contains.insert((c.clone(), k.clone()));
            }
        }
        for (c, k) in &a.not_contains {
            if b.entails_not_contains(c, k) {
                out.not_contains.insert((c.clone(), k.clone()));
            }
        }
        for (c, k) in &b.not_contains {
            if a.entails_not_contains(c, k) {
                out.not_contains.insert((c.clone(), k.clone()));
            }
        }
        for (place, &val) in &a.bool_facts {
            if b.bool_facts.get(place) == Some(&val) {
                out.bool_facts.insert(place.clone(), val);
            }
        }
        for (target, tag) in &a.tag_eq {
            if b.entails_is_tag(target, tag) {
                out.tag_eq.insert(target.clone(), tag.clone());
            }
        }
        for (target, tag) in &a.tag_ne {
            if b.entails_not_tag(target, tag) {
                out.tag_ne.insert((target.clone(), tag.clone()));
            }
        }
        for (target, tag) in &b.tag_ne {
            if a.entails_not_tag(target, tag) {
                out.tag_ne.insert((target.clone(), tag.clone()));
            }
        }
        // Symmetric `lin_le` join with RHS widening (`L <= c1` ∧ `L <= c2` => `L <= max(c1, c2)`).
        let mut push_joined_lin_le = |canon: Vec<(usize, i128)>, crhs: i128| {
            if let Some(existing) = out.lin_le.iter_mut().find(|(t, _)| *t == canon) {
                if crhs < existing.1 {
                    existing.1 = crhs;
                }
            } else if out.lin_le.len() < 128 {
                out.lin_le.push((canon, crhs));
            }
        };
        let mut b_lin_map: HashMap<Vec<(usize, i128)>, i128> = HashMap::new();
        for (terms, rhs) in &b.lin_le {
            let mut mapped_out = Vec::with_capacity(terms.len());
            let mut all_present = true;
            for &(bu, c) in terms {
                if let Some(at) = b.atoms.get(bu)
                    && let Some(&ou) = out.index.get(at)
                {
                    mapped_out.push((ou, c));
                } else {
                    all_present = false;
                    break;
                }
            }
            if all_present
                && !mapped_out.is_empty()
                && let Some((canon, crhs)) =
                    crate::simplex::try_canonicalize_lin_le(mapped_out, *rhs)
            {
                b_lin_map
                    .entry(canon)
                    .and_modify(|e| *e = (*e).min(crhs))
                    .or_insert(crhs);
            }
        }
        for (src, other) in [(a, b), (b, a)] {
            for (terms, rhs) in &src.lin_le {
                let mut mapped_out = Vec::with_capacity(terms.len());
                let mut mapped_atoms = Vec::with_capacity(terms.len());
                let mut all_present = true;
                for &(su, c) in terms {
                    if let Some(at) = src.atoms.get(su)
                        && let Some(&ou) = out.index.get(at)
                    {
                        mapped_out.push((ou, c));
                        mapped_atoms.push((at.clone(), c));
                    } else {
                        all_present = false;
                        break;
                    }
                }
                if all_present
                    && !mapped_out.is_empty()
                    && let Some((canon, crhs)) =
                        crate::simplex::try_canonicalize_lin_le(mapped_out, *rhs)
                {
                    if let Some(pred) = ProofPred::try_lin_le(mapped_atoms, *rhs)
                        && other.entails(&pred)
                    {
                        push_joined_lin_le(canon, crhs);
                    } else if std::ptr::eq(src, a)
                        && let Some(&b_rhs) = b_lin_map.get(&canon)
                    {
                        push_joined_lin_le(canon, crhs.max(b_rhs));
                    }
                }
            }
        }
        for (def, args, res) in &a.pure_apps {
            if b.pure_apps
                .iter()
                .any(|(d2, a2, r2)| d2 == def && a2 == args && r2 == res)
            {
                out.pure_apps.push((*def, args.clone(), res.clone()));
            }
        }
        for (src, other) in [(a, b), (b, a)] {
            for &(su, sv, sw) in &src.mul_le {
                if let (Some(at_u), Some(at_v), Some(at_w)) =
                    (src.atoms.get(su), src.atoms.get(sv), src.atoms.get(sw))
                    && let (Some(&ou), Some(&ov), Some(&ow)) = (
                        out.index.get(at_u),
                        out.index.get(at_v),
                        out.index.get(at_w),
                    )
                    && other.entails_mul_le(at_u, at_v, at_w)
                {
                    let (x, y) = if ou <= ov { (ou, ov) } else { (ov, ou) };
                    out.mul_le.insert((x, y, ow));
                }
            }
        }
        for (at, fa) in &a.float_facts {
            if let Some(fb) = b.float_facts.get(at) {
                let joined = FloatFacts::join(fa, fb);
                if joined != FloatFacts::default() {
                    out.float_facts.insert(at.clone(), joined);
                }
            }
        }
        for (src, other) in [(a, b), (b, a)] {
            for &(ref lo, ref hi, strict) in &src.float_rel {
                let c = if strict {
                    FloatConstraint::Lt
                } else {
                    FloatConstraint::Le
                };
                if other.entails_float_bound(lo, c, Some(hi), false) {
                    out.float_rel.insert((lo.clone(), hi.clone(), strict));
                } else if strict
                    && other.entails_float_bound(lo, FloatConstraint::Le, Some(hi), false)
                {
                    out.float_rel.insert((lo.clone(), hi.clone(), false));
                }
            }
        }
        for clause in &a.clauses {
            if b.clauses.contains(clause) && out.clauses.len() < MAX_CLAUSES {
                out.clauses.push(clause.clone());
            }
        }
        for (k, v) in &a.prod_eq {
            if b.prod_eq.get(k) == Some(v) {
                out.prod_eq.insert(k.clone(), v.clone());
            }
        }
        out
    }

    /// Existential projection: forgets all constraints on `atom` while preserving all
    /// transitive relations among remaining atoms via sparse Fourier-Motzkin elimination.
    pub fn forget(&mut self, atom: &Atom<R>) {
        if self.unsat || *atom == Atom::Zero {
            return;
        }
        // Always filter non-matrix facts BEFORE `atom_idx` early return (Map/Set/str/bool places are not in `atoms`).
        self.contains
            .retain(|(c, k)| !Self::same_container_atom(c, atom) && k != atom);
        self.not_contains
            .retain(|(c, k)| !Self::same_container_atom(c, atom) && k != atom);
        self.bool_facts.remove(atom);
        self.tag_eq.remove(atom);
        self.tag_ne.retain(|(t, _)| t != atom);
        self.pure_apps
            .retain(|(_, args, res)| res != atom && !args.iter().any(|a| a == atom));
        self.prod_eq
            .retain(|k, (a, b)| k != atom && a != atom && b != atom);
        self.float_facts.remove(atom);
        self.float_rel
            .retain(|(lo, hi, _)| lo != atom && hi != atom);
        self.clauses.retain(|cl| {
            !cl.iter()
                .any(|p| p.any_atom(&mut |a| a == atom || Self::same_container_atom(a, atom)))
        });
        let Some(idx) = self.atom_idx(atom) else {
            return;
        };
        self.eliminate_vertex(idx);
        self.non_equal.retain(|&(u, v, _)| u != idx && v != idx);
        self.sum_le
            .retain(|&(a, b, c, _)| a != idx && b != idx && c != idx);
        self.diff_eq
            .retain(|&(t, hi, lo, _)| t != idx && hi != idx && lo != idx);
        self.lin_le
            .retain(|(terms, _)| !terms.iter().any(|&(v, _)| v == idx));
        self.mul_le
            .retain(|&(a, b, r)| a != idx && b != idx && r != idx);
        if matches!(atom, Atom::Len(_)) {
            self.add_le_idx(0, idx, 0);
        }
    }

    /// Remove atoms matching `pred` completely from the graph (shrinking N after FM elimination).
    pub fn project_out<F>(&mut self, mut pred: F)
    where
        F: FnMut(&Atom<R>) -> bool,
    {
        if self.unsat {
            return;
        }
        self.contains.retain(|(c, k)| !pred(c) && !pred(k));
        self.not_contains.retain(|(c, k)| !pred(c) && !pred(k));
        self.bool_facts.retain(|a, _| !pred(a));
        self.tag_eq.retain(|a, _| !pred(a));
        self.tag_ne.retain(|(a, _)| !pred(a));
        self.pure_apps
            .retain(|(_, args, res)| !pred(res) && !args.iter().any(&mut pred));
        self.prod_eq
            .retain(|k, (a, b)| !pred(k) && !pred(a) && !pred(b));
        self.float_facts.retain(|a, _| !pred(a));
        self.float_rel.retain(|(a, b, _)| !pred(a) && !pred(b));
        self.clauses
            .retain(|c| !c.iter().any(|p| p.any_atom(&mut pred)));
        let mut remove_indices = Vec::new();
        let mut keep = Vec::new();
        for (i, atom) in self.atoms.iter().enumerate() {
            if i == 0 || !pred(atom) {
                keep.push(i);
            } else {
                remove_indices.push(i);
            }
        }
        if remove_indices.is_empty() {
            return;
        }
        // Before eliminating removed vertices, record exact substitutions `removed == kept + delta`
        // so `lin_le` constraints referencing temporary expression atoms (like `len(xs) - 1`) survive.
        let mut exact_subst: HashMap<usize, (usize, i128)> = HashMap::new();
        if !self.lin_le.is_empty() {
            for &ridx in &remove_indices {
                if self
                    .lin_le
                    .iter()
                    .any(|(terms, _)| terms.iter().any(|&(v, _)| v == ridx))
                {
                    for &kidx in &keep {
                        if let Some(delta) = self.exact_diff(ridx, kidx) {
                            exact_subst.insert(ridx, (kidx, delta));
                            break;
                        }
                    }
                }
            }
        }
        for idx in remove_indices {
            self.eliminate_vertex(idx);
        }
        let old_n = self.n();
        let new_n = keep.len();
        let mut remap = vec![None; old_n];
        let mut new_atoms = Vec::with_capacity(new_n);
        let mut new_index = HashMap::with_capacity(new_n);
        let mut new_pot = Vec::with_capacity(new_n);
        for (new_i, &old_i) in keep.iter().enumerate() {
            if let Some(slot) = remap.get_mut(old_i) {
                *slot = Some(new_i);
            }
            if let Some(atom) = self.atoms.get(old_i).cloned() {
                new_index.insert(atom.clone(), new_i);
                new_atoms.push(atom);
            }
            new_pot.push(self.pot.get(old_i).copied().unwrap_or(0));
        }
        let mut new_out = vec![Vec::new(); new_n];
        let mut new_in = vec![Vec::new(); new_n];
        for (ni, &oi) in keep.iter().enumerate() {
            if let Some(edges) = self.out_edges.get(oi) {
                for &(oj, w) in edges {
                    if let Some(Some(nj)) = remap.get(oj).copied() {
                        if let Some(dst) = new_out.get_mut(ni) {
                            dst.push((nj, w));
                        }
                        if let Some(dst) = new_in.get_mut(nj) {
                            dst.push((ni, w));
                        }
                    }
                }
            }
        }
        let mut new_ne = HashSet::new();
        for &(ou, ov, k) in &self.non_equal {
            if let (Some(Some(nu)), Some(Some(nv))) = (remap.get(ou), remap.get(ov))
                && let Some(c) = Self::canonical_ne(*nu, *nv, k)
            {
                new_ne.insert(c);
            }
        }
        let mut new_sum_le = HashSet::new();
        for &(oa, ob, oc, k) in &self.sum_le {
            if let (Some(Some(na)), Some(Some(nb)), Some(Some(nc))) =
                (remap.get(oa), remap.get(ob), remap.get(oc))
            {
                let (x, y) = if na <= nb { (*na, *nb) } else { (*nb, *na) };
                new_sum_le.insert((x, y, *nc, k));
            }
        }
        let mut new_diff_eq = HashSet::new();
        for &(ot, ohi, olo, bonus) in &self.diff_eq {
            if let (Some(Some(nt)), Some(Some(nhi)), Some(Some(nlo))) =
                (remap.get(ot), remap.get(ohi), remap.get(olo))
            {
                new_diff_eq.insert((*nt, *nhi, *nlo, bonus));
            }
        }
        let mut new_lin_le = Vec::new();
        for (terms, rhs) in &self.lin_le {
            let mut remapped = Vec::with_capacity(terms.len());
            let mut adj_rhs = *rhs;
            let mut ok = true;
            for &(ov, c) in terms {
                if let Some(Some(nv)) = remap.get(ov).copied() {
                    if nv != 0 {
                        remapped.push((nv, c));
                    }
                } else if let Some(&(kold, delta)) = exact_subst.get(&ov)
                    && let Some(Some(nv)) = remap.get(kold).copied()
                    && let Some(shift) = c.checked_mul(delta)
                    && let Some(next_rhs) = adj_rhs.checked_sub(shift)
                {
                    adj_rhs = next_rhs;
                    if nv != 0 {
                        remapped.push((nv, c));
                    }
                } else {
                    ok = false;
                    break;
                }
            }
            if ok && !remapped.is_empty() {
                let (canon, crhs) = canonicalize_lin_le(remapped, adj_rhs);
                if !canon.is_empty() && !new_lin_le.contains(&(canon.clone(), crhs)) {
                    new_lin_le.push((canon, crhs));
                }
            }
        }
        let mut new_mul_le = HashSet::new();
        for &(oa, ob, or) in &self.mul_le {
            if let (Some(Some(na)), Some(Some(nb)), Some(Some(nr))) =
                (remap.get(oa), remap.get(ob), remap.get(or))
            {
                let (x, y) = if na <= nb { (*na, *nb) } else { (*nb, *na) };
                new_mul_le.insert((x, y, *nr));
            }
        }
        self.atoms = new_atoms;
        self.index = new_index;
        self.out_edges = new_out;
        self.in_edges = new_in;
        self.pot = new_pot;
        self.non_equal = new_ne;
        self.sum_le = new_sum_le;
        self.diff_eq = new_diff_eq;
        self.lin_le = new_lin_le;
        self.mul_le = new_mul_le;
    }

    pub fn fresh_call_snap(&mut self) -> Atom<R> {
        let id = self.next_temp;
        self.next_temp = self.next_temp.wrapping_add(1);
        Atom::CallSnap(id)
    }

    pub fn forget_temps(&mut self) {
        self.project_out(|a| matches!(a, Atom::Temp(_)));
    }

    pub fn forget_matching<F>(&mut self, mut pred: F)
    where
        F: FnMut(&Atom<R>) -> bool,
    {
        if self.unsat {
            return;
        }
        self.contains.retain(|(c, k)| !pred(c) && !pred(k));
        self.not_contains.retain(|(c, k)| !pred(c) && !pred(k));
        self.bool_facts.retain(|a, _| !pred(a));
        self.tag_eq.retain(|a, _| !pred(a));
        self.tag_ne.retain(|(a, _)| !pred(a));
        self.pure_apps
            .retain(|(_, args, res)| !pred(res) && !args.iter().any(&mut pred));
        self.prod_eq
            .retain(|k, (a, b)| !pred(k) && !pred(a) && !pred(b));
        self.float_facts.retain(|a, _| !pred(a));
        self.float_rel.retain(|(a, b, _)| !pred(a) && !pred(b));
        self.clauses
            .retain(|c| !c.iter().any(|p| p.any_atom(&mut pred)));
        let targets: Vec<Atom<R>> = self
            .atoms
            .iter()
            .skip(1)
            .filter(|a| pred(a))
            .cloned()
            .collect();
        for atom in targets {
            self.forget(&atom);
        }
    }

    /// Atom<R>ic update `target := rhs(pre_state)`:
    /// constrains a fresh `Temp` against the pre-update DBM, forgets `target`, then copies `Temp -> target`.
    pub fn assign_via_temp<F>(&mut self, target: Atom<R>, build: F)
    where
        F: FnOnce(&mut Dbm<R>, &Atom<R>),
    {
        if self.unsat || target == Atom::Zero {
            return;
        }
        let temp = self.fresh_temp();
        if self.ensure_atom(temp.clone()).is_none() {
            self.forget(&target);
            return;
        }
        build(self, &temp);
        self.forget(&target);
        self.add_eq(target, temp.clone(), 0);
        self.project_out(|a| *a == temp);
    }
}

/// Checks whether a conjunction of `assumptions` semantically entails `target` over difference logic
/// (including `len(p) >= 0` axioms for all `ProofAtom::Len` atoms).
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
    preds_entail_rec(&mut dbm, &mut queue, &mapped_target, 8)
}

fn preds_entail_rec<R: RootId>(
    dbm: &mut Dbm<R>,
    queue: &mut Vec<ProofPred<Atom<R>>>,
    target: &ProofPred<Atom<R>>,
    or_budget: usize,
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
                return items.into_iter().all(|branch| {
                    let mut branch_dbm = dbm.clone();
                    let mut branch_q = queue.clone();
                    branch_q.push(branch);
                    preds_entail_rec(&mut branch_dbm, &mut branch_q, target, or_budget - 1)
                });
            }
        }
    }
    dbm.entails(target)
}
