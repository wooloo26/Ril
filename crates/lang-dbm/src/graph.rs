use std::{
    cmp::Reverse,
    collections::{BinaryHeap, HashMap, HashSet},
    sync::Arc,
};

use crate::{
    MAX_CLAUSE_WIDTH, MAX_CLAUSES, MAX_DBM_ATOMS, RootId,
    euf::EufTable,
    float_domain::FloatFacts,
    path::PathStep,
    pred::{Atom, FloatConstraint, ProofAtom, ProofPred},
    simplex::{DualSimplex, canonicalize_lin_le},
    tnum::Tnum,
};

/// Quantified container element invariant:
/// `∀ i ∈ [lo, hi), pred[QuantElem -> container[i], QuantIdx -> i]`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ForallFact<R> {
    pub container: crate::path::Place<R>,
    pub lo: Atom<R>,
    pub hi: Atom<R>,
    pub pred: ProofPred<Atom<R>>,
}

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
    /// Lazy Copy-on-Write cached Layer 2 `DualSimplex` tableau (`Dbm::clone` stays O(1)).
    pub(crate) simplex_cache: Option<Arc<DualSimplex>>,
    /// Layer 0 dedicated EUF congruence-closure + versioned McCarthy `Select`/`Store` table.
    pub(crate) euf: EufTable<R>,
    /// Layer 3 targeted ND stride / product bounds `(factors, rhs)` with sorted `factors` (`2 <= len <= 4`): `Π factors <= rhs`.
    pub(crate) mul_le: HashSet<(Vec<usize>, usize)>,
    /// Recorded product equalities `target == a * b` for 2D stride indexing (`row = y * stride; row + x`).
    pub(crate) prod_eq: HashMap<Atom<R>, (Atom<R>, Atom<R>)>,
    /// Isolated IEEE-754 `f64` classification / interval facts per atom.
    pub(crate) float_facts: HashMap<Atom<R>, FloatFacts>,
    /// Relational IEEE-754 `f64` orderings `(lo, hi, strict)` meaning `lo < hi` or `lo <= hi` (both NonNaN).
    pub(crate) float_rel: HashSet<(Atom<R>, Atom<R>, bool)>,
    /// Infinite-prefix signed known-bits (`Tnum`) abstractions per integer atom.
    pub(crate) tnum: HashMap<Atom<R>, Tnum>,
    /// Quantified container element invariants (`All<xs, P>` / element refinements).
    pub(crate) foralls: Vec<ForallFact<R>>,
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
    /// Returns `true` when this DBM holds no facts (and is not `unsat`).
    pub fn is_empty(&self) -> bool {
        !self.unsat
            && self.atoms.len() <= 1
            && self.contains.is_empty()
            && self.not_contains.is_empty()
            && self.bool_facts.is_empty()
            && self.tag_eq.is_empty()
            && self.tag_ne.is_empty()
            && self.lin_le.is_empty()
            && self.euf.is_empty()
            && self.mul_le.is_empty()
            && self.prod_eq.is_empty()
            && self.float_facts.is_empty()
            && self.float_rel.is_empty()
            && self.tnum.is_empty()
            && self.foralls.is_empty()
            && self.clauses.is_empty()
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
            simplex_cache: None,
            euf: EufTable::new(),
            mul_le: HashSet::new(),
            prod_eq: HashMap::new(),
            float_facts: HashMap::new(),
            float_rel: HashSet::new(),
            tnum: HashMap::new(),
            foralls: Vec::new(),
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
            // Axiom: `len(inner(w)) == len(w)` for nominal/opaque collection wrappers (`Set<T>`).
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
                            self.tnum.insert(lhs.clone(), m);
                        }
                        if rhs != Atom::Zero && !m.is_top() {
                            self.tnum.insert(rhs.clone(), m);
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
                self.add_lin_le(terms, *bound);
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
                        *self = joined;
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
        // Depth-1 sign split (`u <= -1` vs `u >= 1`) for `u != 0` in `non_equal`
        // when `u` appears in active clauses (e.g., `NonZero` unlocking sign-guarded `%` / `AbsOf`).
        if !self.non_equal.is_empty() {
            let mut sign_tried = 0usize;
            for &(a, b, k) in &self.non_equal {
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
                let Some(atom) = self.atoms.get(nz_idx) else {
                    continue;
                };
                if !self.clauses_mention_any(atom, &Atom::Zero) {
                    continue;
                }
                sign_tried += 1;
                let neg_pred = ProofPred::diff_le(Some(atom.clone()), None, -1);
                let pos_pred = ProofPred::diff_le(None, Some(atom.clone()), -1);
                let mut b_neg = self.clone();
                b_neg.assume(&neg_pred);
                if !b_neg.entails_direct(pred) {
                    continue;
                }
                let mut b_pos = self.clone();
                b_pos.assume(&pos_pred);
                if b_pos.entails_direct(pred) {
                    return true;
                }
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
            | ProofPred::MulEq { .. }
            | ProofPred::FloatBound { .. }
            | ProofPred::Forall { .. } => {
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
        out.euf = EufTable::join(&a.euf, &b.euf);
        for (src, other) in [(a, b), (b, a)] {
            for (sf, sw) in &src.mul_le {
                let mut at_f = Vec::with_capacity(sf.len());
                let mut out_f = Vec::with_capacity(sf.len());
                let mut ok = true;
                for &si in sf {
                    if let Some(at) = src.atoms.get(si)
                        && let Some(&oi) = out.index.get(at)
                    {
                        at_f.push(at.clone());
                        out_f.push(oi);
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok
                    && let Some(at_w) = src.atoms.get(*sw)
                    && let Some(&ow) = out.index.get(at_w)
                    && other.entails_mul_le_n(&at_f, at_w)
                {
                    out_f.sort_unstable();
                    out.mul_le.insert((out_f, ow));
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
        for at in a.tnum.keys().chain(b.tnum.keys()) {
            if out.tnum.contains_key(at) {
                continue;
            }
            let ta = a.tnum_of(at);
            let tb = b.tnum_of(at);
            let joined = ta.join(tb);
            if !joined.is_top() {
                out.tnum.insert(at.clone(), joined);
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
        for fa in &a.foralls {
            if b.entails_forall(&fa.container, &fa.lo, &fa.hi, &fa.pred) {
                out.add_forall(
                    fa.container.clone(),
                    fa.lo.clone(),
                    fa.hi.clone(),
                    fa.pred.clone(),
                );
            }
        }
        for fb in &b.foralls {
            if a.entails_forall(&fb.container, &fb.lo, &fb.hi, &fb.pred) {
                out.add_forall(
                    fb.container.clone(),
                    fb.lo.clone(),
                    fb.hi.clone(),
                    fb.pred.clone(),
                );
            }
        }
        out
    }

    /// Returns a canonical bottom (`unsat = true`) DBM state.
    pub fn unsat_state() -> Self {
        let mut d = Self::new();
        d.unsat = true;
        d
    }

    /// Checks whether `sub ⊑ sup` (i.e. `sub` entails every constraint recorded in `sup`).
    /// Used as the mandatory post-fixpoint soundness check (`W ⊒ S0 && W ⊒ F(W)`) after loop widening.
    pub fn subsumes(sup: &Dbm<R>, sub: &Dbm<R>) -> bool {
        if sub.unsat {
            return true;
        }
        if sup.unsat {
            return false;
        }
        for (u, edges) in sup.out_edges.iter().enumerate() {
            let Some(at_u) = sup.atoms.get(u) else {
                continue;
            };
            for &(v, c) in edges {
                let Some(at_v) = sup.atoms.get(v) else {
                    continue;
                };
                if !sub.entails_le(at_u, at_v, c) {
                    return false;
                }
            }
        }
        for &(u, v, k) in &sup.non_equal {
            let (Some(at_u), Some(at_v)) = (sup.atoms.get(u), sup.atoms.get(v)) else {
                continue;
            };
            if !sub.entails_ne(at_u, at_v, k) {
                return false;
            }
        }
        for &(a, b, c, k) in &sup.sum_le {
            let (Some(aa), Some(ab), Some(ac)) =
                (sup.atoms.get(a), sup.atoms.get(b), sup.atoms.get(c))
            else {
                continue;
            };
            if !sub.has_sum_le(aa, ab, ac, k) {
                return false;
            }
        }
        for &(t, hi, lo, bonus) in &sup.diff_eq {
            let (Some(at_t), Some(at_hi), Some(at_lo)) =
                (sup.atoms.get(t), sup.atoms.get(hi), sup.atoms.get(lo))
            else {
                continue;
            };
            if !sub.entails_diff_eq(at_t, at_hi, at_lo, bonus) {
                return false;
            }
        }
        for (terms, rhs) in &sup.lin_le {
            let mut atom_terms = Vec::with_capacity(terms.len());
            for &(v, c) in terms {
                if let Some(at) = sup.atoms.get(v) {
                    atom_terms.push((at.clone(), c));
                }
            }
            if let Some(pred) = ProofPred::try_lin_le(atom_terms, *rhs)
                && !sub.entails(&pred)
            {
                return false;
            }
        }
        for (c, k) in &sup.contains {
            if !sub.entails_contains(c, k) {
                return false;
            }
        }
        for (c, k) in &sup.not_contains {
            if !sub.entails_not_contains(c, k) {
                return false;
            }
        }
        for (at, &val) in &sup.bool_facts {
            if !sub.entails_bool_atom(at, val) {
                return false;
            }
        }
        for (at, tag) in &sup.tag_eq {
            if !sub.entails_is_tag(at, tag) {
                return false;
            }
        }
        for (at, tag) in &sup.tag_ne {
            if !sub.entails_not_tag(at, tag) {
                return false;
            }
        }
        for (pf, pr) in &sup.mul_le {
            let mut at_f = Vec::with_capacity(pf.len());
            let mut ok = true;
            for &pi in pf {
                if let Some(at) = sup.atoms.get(pi) {
                    at_f.push(at.clone());
                } else {
                    ok = false;
                    break;
                }
            }
            if !ok {
                continue;
            }
            let Some(ar) = sup.atoms.get(*pr) else {
                continue;
            };
            if !sub.entails_mul_le_n(&at_f, ar) {
                return false;
            }
        }
        for (k, v) in &sup.prod_eq {
            if sub.prod_eq.get(k) != Some(v) {
                return false;
            }
        }
        for (at, f) in &sup.float_facts {
            let sf = sub.float_facts_of(at);
            if f.non_nan && !sf.is_non_nan_known() {
                return false;
            }
            if f.finite && !sf.is_finite_known() {
                return false;
            }
            if f.non_zero && !sf.non_zero {
                return false;
            }
            if let Some((l, inc)) = f.lo {
                let c = if inc {
                    FloatConstraint::Ge
                } else {
                    FloatConstraint::Gt
                };
                if !sub.entails_float_bound(
                    at,
                    c,
                    Some(&Atom::KeyConst(crate::KeyConst::F64(l.to_bits()))),
                    false,
                ) {
                    return false;
                }
            }
            if let Some((h, inc)) = f.hi {
                let c = if inc {
                    FloatConstraint::Le
                } else {
                    FloatConstraint::Lt
                };
                if !sub.entails_float_bound(
                    at,
                    c,
                    Some(&Atom::KeyConst(crate::KeyConst::F64(h.to_bits()))),
                    false,
                ) {
                    return false;
                }
            }
        }
        for (lo, hi, strict) in &sup.float_rel {
            let c = if *strict {
                FloatConstraint::Lt
            } else {
                FloatConstraint::Le
            };
            if !sub.entails_float_bound(lo, c, Some(hi), false) {
                return false;
            }
        }
        for (at, &t) in &sup.tnum {
            if !t.subsumes(&sub.tnum_of(at)) {
                return false;
            }
        }
        for clause in &sup.clauses {
            if !sub.clauses.contains(clause) && !clause.iter().any(|d| sub.entails_direct(d)) {
                return false;
            }
        }
        for f in &sup.foralls {
            if !sub.entails_forall(&f.container, &f.lo, &f.hi, &f.pred) {
                return false;
            }
        }
        true
    }

    /// Standard Cousot–Cousot DBM widening (`prev ∇ next`, where `prev ⊑ next`):
    /// retains only bounds and relations that stabilized (`d_next <= d_prev`) and widens drifting
    /// bounds to `+∞`. Callers MUST verify `Dbm::subsumes(&w, &s0) && Dbm::subsumes(&w, &f(w))`.
    pub fn widen(prev: &Dbm<R>, next: &Dbm<R>) -> Dbm<R> {
        if prev.unsat {
            return next.clone();
        }
        if next.unsat {
            return prev.clone();
        }
        let mut out = Dbm::new();
        out.next_temp = prev.next_temp.max(next.next_temp);
        let mut common: Vec<(Atom<R>, usize, usize)> = vec![(Atom::Zero, 0, 0)];
        for (pi, atom) in prev.atoms.iter().enumerate().skip(1) {
            if matches!(atom, Atom::Temp(_)) {
                continue;
            }
            if let Some(&ni) = next.index.get(atom) {
                common.push((atom.clone(), pi, ni));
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
        out.pot = common
            .iter()
            .map(|&(_, pi, _)| prev.pot.get(pi).copied().unwrap_or(0))
            .collect();

        // Keep only stabilized shortest-path bounds (`d_next <= d_prev`).
        let mut kept: Vec<Vec<Option<i128>>> = vec![vec![None; n]; n];
        for (i, &(_, pi, ni)) in common.iter().enumerate() {
            let dp = prev.all_dists_from(pi);
            let dn = next.all_dists_from(ni);
            if let Some(row) = kept.get_mut(i) {
                for (j, &(_, pj, nj)) in common.iter().enumerate() {
                    if i == j {
                        if let Some(cell) = row.get_mut(j) {
                            *cell = Some(0);
                        }
                    } else if let (Some(xp), Some(xn)) =
                        (dp.get(pj).copied().flatten(), dn.get(nj).copied().flatten())
                        && xn <= xp
                        && let Some(cell) = row.get_mut(j)
                    {
                        *cell = Some(xp);
                    }
                }
            }
        }
        // Collapse 0-cycles and add non-redundant edges (preserving valid potentials from `prev`).
        let mut rep: Vec<usize> = (0..n).collect();
        for i in 0..n {
            for j in 0..i {
                if let (Some(ij), Some(ji)) = (
                    kept.get(i).and_then(|r| r.get(j)).copied().flatten(),
                    kept.get(j).and_then(|r| r.get(i)).copied().flatten(),
                ) && ij.checked_add(ji) == Some(0)
                {
                    if let Some(slot) = rep.get_mut(i) {
                        *slot = j;
                    }
                    break;
                }
            }
        }
        for i in 0..n {
            let r = rep.get(i).copied().unwrap_or(i);
            if r != i {
                if let Some(ir) = kept.get(i).and_then(|row| row.get(r)).copied().flatten() {
                    out.upsert_edge(i, r, ir);
                }
                if let Some(ri) = kept.get(r).and_then(|row| row.get(i)).copied().flatten() {
                    out.upsert_edge(r, i, ri);
                }
            }
        }
        let reps: Vec<usize> = (0..n).filter(|&i| rep.get(i).copied() == Some(i)).collect();
        for &i in &reps {
            for &j in &reps {
                if i == j {
                    continue;
                }
                let Some(w) = kept.get(i).and_then(|r| r.get(j)).copied().flatten() else {
                    continue;
                };
                let mut redundant = false;
                for &k in &reps {
                    if k == i || k == j {
                        continue;
                    }
                    if let (Some(ik), Some(kj)) = (
                        kept.get(i).and_then(|r| r.get(k)).copied().flatten(),
                        kept.get(k).and_then(|r| r.get(j)).copied().flatten(),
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
        for &(pu, pv, k) in &prev.non_equal {
            if let (Some(at_u), Some(at_v)) = (prev.atoms.get(pu), prev.atoms.get(pv))
                && let (Some(&ou), Some(&ov)) = (out.index.get(at_u), out.index.get(at_v))
                && next.entails_ne(at_u, at_v, k)
                && !out.entails_ne(at_u, at_v, k)
                && let Some(c) = Self::canonical_ne(ou, ov, k)
            {
                out.non_equal.insert(c);
            }
        }
        for &(pa, pb, pc, k) in &prev.sum_le {
            if let (Some(aa), Some(ab), Some(ac)) =
                (prev.atoms.get(pa), prev.atoms.get(pb), prev.atoms.get(pc))
                && let (Some(&oa), Some(&ob), Some(&oc)) =
                    (out.index.get(aa), out.index.get(ab), out.index.get(ac))
                && next.has_sum_le(aa, ab, ac, k)
            {
                let (x, y) = if oa <= ob { (oa, ob) } else { (ob, oa) };
                out.sum_le.insert((x, y, oc, k));
            }
        }
        for &(pt, phi, plo, bonus) in &prev.diff_eq {
            if let (Some(at_t), Some(at_hi), Some(at_lo)) =
                (prev.atoms.get(pt), prev.atoms.get(phi), prev.atoms.get(plo))
                && let (Some(&ot), Some(&ohi), Some(&olo)) = (
                    out.index.get(at_t),
                    out.index.get(at_hi),
                    out.index.get(at_lo),
                )
                && next.entails_diff_eq(at_t, at_hi, at_lo, bonus)
            {
                out.diff_eq.insert((ot, ohi, olo, bonus));
            }
        }
        for (c, k) in &prev.contains {
            if next.entails_contains(c, k) {
                out.contains.insert((c.clone(), k.clone()));
            }
        }
        for (c, k) in &prev.not_contains {
            if next.entails_not_contains(c, k) {
                out.not_contains.insert((c.clone(), k.clone()));
            }
        }
        for (at, &val) in &prev.bool_facts {
            if next.entails_bool_atom(at, val) {
                out.bool_facts.insert(at.clone(), val);
            }
        }
        for (at, tag) in &prev.tag_eq {
            if next.entails_is_tag(at, tag) {
                out.tag_eq.insert(at.clone(), tag.clone());
            }
        }
        for (at, tag) in &prev.tag_ne {
            if next.entails_not_tag(at, tag) {
                out.tag_ne.insert((at.clone(), tag.clone()));
            }
        }
        for (pf, pr) in &prev.mul_le {
            let mut at_f = Vec::with_capacity(pf.len());
            let mut out_f = Vec::with_capacity(pf.len());
            let mut ok = true;
            for &pi in pf {
                if let Some(at) = prev.atoms.get(pi)
                    && let Some(&oi) = out.index.get(at)
                {
                    at_f.push(at.clone());
                    out_f.push(oi);
                } else {
                    ok = false;
                    break;
                }
            }
            if ok
                && let Some(ar) = prev.atoms.get(*pr)
                && let Some(&or) = out.index.get(ar)
                && next.entails_mul_le_n(&at_f, ar)
            {
                out_f.sort_unstable();
                out.mul_le.insert((out_f, or));
            }
        }
        for (k, v) in &prev.prod_eq {
            if next.prod_eq.get(k) == Some(v) {
                out.prod_eq.insert(k.clone(), v.clone());
            }
        }
        for (at, fp) in &prev.float_facts {
            if let Some(fnx) = next.float_facts.get(at)
                && fp == fnx
                && *fp != FloatFacts::default()
            {
                out.float_facts.insert(at.clone(), fp.clone());
            }
        }
        for (lo, hi, strict) in &prev.float_rel {
            let c = if *strict {
                FloatConstraint::Lt
            } else {
                FloatConstraint::Le
            };
            if next.entails_float_bound(lo, c, Some(hi), false) {
                out.float_rel.insert((lo.clone(), hi.clone(), *strict));
            }
        }
        for (at, &tp) in &prev.tnum {
            if next.tnum.get(at) == Some(&tp) && !tp.is_top() {
                out.tnum.insert(at.clone(), tp);
            }
        }
        for f in &prev.foralls {
            if next.entails_forall(&f.container, &f.lo, &f.hi, &f.pred) {
                out.add_forall(
                    f.container.clone(),
                    f.lo.clone(),
                    f.hi.clone(),
                    f.pred.clone(),
                );
            }
        }
        out
    }

    /// Drops from `candidate` every constraint not entailed by `step_out` (shrinking retry step).
    pub fn drop_unentailed(candidate: &Dbm<R>, step_out: &Dbm<R>) -> Dbm<R> {
        if step_out.unsat {
            return candidate.clone();
        }
        Self::widen(candidate, &Self::join(candidate, step_out))
    }

    /// Conjoins verified facts from `other` (e.g. a post-fixpoint-checked widened loop invariant)
    /// into `self`. Since both `self` and `other` over-approximate the same reachable states,
    /// their meet is strictly stronger while remaining sound.
    pub fn meet_verified_from(&mut self, other: &Dbm<R>) {
        if self.unsat || other.unsat {
            return;
        }
        for (u, edges) in other.out_edges.iter().enumerate() {
            let Some(at_u) = other.atoms.get(u) else {
                continue;
            };
            for &(v, c) in edges {
                let Some(at_v) = other.atoms.get(v) else {
                    continue;
                };
                self.add_le(at_u.clone(), at_v.clone(), c);
                if self.unsat {
                    return;
                }
            }
        }
        for &(u, v, k) in &other.non_equal {
            if let (Some(at_u), Some(at_v)) = (other.atoms.get(u), other.atoms.get(v)) {
                self.add_ne(at_u.clone(), at_v.clone(), k);
                if self.unsat {
                    return;
                }
            }
        }
        for &(a, b, c, k) in &other.sum_le {
            if let (Some(aa), Some(ab), Some(ac)) =
                (other.atoms.get(a), other.atoms.get(b), other.atoms.get(c))
            {
                self.add_sum_le(aa.clone(), ab.clone(), ac.clone(), k);
                if self.unsat {
                    return;
                }
            }
        }
        for (at, &t) in &other.tnum {
            if !t.is_top() {
                self.add_tnum(at.clone(), t);
                if self.unsat {
                    return;
                }
            }
        }
        for f in &other.foralls {
            self.add_forall(
                f.container.clone(),
                f.lo.clone(),
                f.hi.clone(),
                f.pred.clone(),
            );
        }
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
        self.euf
            .forget_matching(|a| a == atom || Self::same_container_atom(a, atom));
        self.prod_eq
            .retain(|k, (a, b)| k != atom && a != atom && b != atom);
        self.float_facts.remove(atom);
        self.float_rel
            .retain(|(lo, hi, _)| lo != atom && hi != atom);
        self.tnum.remove(atom);
        self.foralls.retain(|f| {
            let ca = Atom::Val(f.container.clone());
            ca != *atom
                && !Self::same_container_atom(&ca, atom)
                && f.lo != *atom
                && f.hi != *atom
                && !f.pred.any_atom(&mut |a| {
                    !matches!(a, Atom::QuantElem | Atom::QuantIdx)
                        && (a == atom || Self::same_container_atom(a, atom))
                })
        });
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
        self.simplex_cache = None;
        self.mul_le
            .retain(|(fs, r)| *r != idx && !fs.contains(&idx));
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
        self.euf.forget_matching(&mut pred);
        let mut remove_indices = Vec::new();
        let mut keep = Vec::new();
        for (i, atom) in self.atoms.iter().enumerate() {
            if i == 0 || !pred(atom) {
                keep.push(i);
            } else {
                remove_indices.push(i);
            }
        }
        // Before eliminating removed vertices, record exact substitutions `removed == kept + delta`
        // so `lin_le`, `mul_le`, and `prod_eq` referencing temporary atoms (like `a.rows * b.cols`) survive.
        let mut exact_subst: HashMap<usize, (usize, i128)> = HashMap::new();
        let mut exact_eq_atom: HashMap<Atom<R>, Atom<R>> = HashMap::new();
        if !remove_indices.is_empty()
            && (!self.lin_le.is_empty() || !self.mul_le.is_empty() || !self.prod_eq.is_empty())
        {
            for &ridx in &remove_indices {
                let in_lin = self
                    .lin_le
                    .iter()
                    .any(|(terms, _)| terms.iter().any(|&(v, _)| v == ridx));
                let in_mul = self
                    .mul_le
                    .iter()
                    .any(|(fs, r)| *r == ridx || fs.contains(&ridx));
                let in_prod = self.atoms.get(ridx).is_some_and(|at| {
                    self.prod_eq
                        .iter()
                        .any(|(k, (a, b))| k == at || a == at || b == at)
                });
                if in_lin || in_mul || in_prod {
                    let mut best_any: Option<(usize, i128)> = None;
                    let mut best_zero: Option<usize> = None;
                    for &kidx in &keep {
                        if let Some(delta) = self.exact_diff(ridx, kidx) {
                            if best_any.is_none() {
                                best_any = Some((kidx, delta));
                            }
                            if delta == 0 && kidx != 0 {
                                best_zero = Some(kidx);
                                break;
                            }
                        }
                    }
                    if let Some(kidx) = best_zero {
                        exact_subst.insert(ridx, (kidx, 0));
                        if let (Some(ra), Some(ka)) = (self.atoms.get(ridx), self.atoms.get(kidx)) {
                            exact_eq_atom.insert(ra.clone(), ka.clone());
                        }
                    } else if let Some((kidx, delta)) = best_any {
                        exact_subst.insert(ridx, (kidx, delta));
                    }
                }
            }
        }
        if !exact_eq_atom.is_empty() && !self.prod_eq.is_empty() {
            let old_prod = std::mem::take(&mut self.prod_eq);
            for (k, (a, b)) in old_prod {
                let nk = exact_eq_atom.get(&k).cloned().unwrap_or(k);
                let na = exact_eq_atom.get(&a).cloned().unwrap_or(a);
                let nb = exact_eq_atom.get(&b).cloned().unwrap_or(b);
                if !pred(&nk) && !pred(&na) && !pred(&nb) {
                    self.prod_eq.insert(nk, (na, nb));
                }
            }
        } else {
            self.prod_eq
                .retain(|k, (a, b)| !pred(k) && !pred(a) && !pred(b));
        }
        self.float_facts.retain(|a, _| !pred(a));
        self.float_rel.retain(|(a, b, _)| !pred(a) && !pred(b));
        self.tnum.retain(|a, _| !pred(a));
        self.foralls.retain(|f| {
            !pred(&Atom::Val(f.container.clone()))
                && !pred(&f.lo)
                && !pred(&f.hi)
                && !f
                    .pred
                    .any_atom(&mut |a| !matches!(a, Atom::QuantElem | Atom::QuantIdx) && pred(a))
        });
        self.clauses
            .retain(|c| !c.iter().any(|p| p.any_atom(&mut pred)));
        if remove_indices.is_empty() {
            return;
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
        let remap_exact = |ov: usize| -> Option<usize> {
            if let Some(Some(nv)) = remap.get(ov).copied() {
                Some(nv)
            } else if let Some(&(kold, 0)) = exact_subst.get(&ov) {
                remap.get(kold).copied().flatten()
            } else {
                None
            }
        };
        for (of, or) in &self.mul_le {
            if let Some(nr) = remap_exact(*or) {
                let mut nf = Vec::with_capacity(of.len());
                let mut ok = true;
                for &oi in of {
                    if let Some(ni) = remap_exact(oi) {
                        nf.push(ni);
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    nf.sort_unstable();
                    new_mul_le.insert((nf, nr));
                }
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
        self.simplex_cache = None;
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

    /// Replaces occurrences of `from` with `to` inside stored clauses (used when moving a constrained temp into a place).
    pub fn substitute_clauses_atom(&mut self, from: &Atom<R>, to: &Atom<R>) {
        if self.clauses.is_empty() || from == to {
            return;
        }
        for clause in &mut self.clauses {
            for pred in clause.iter_mut() {
                if let Some(mapped) = pred.map_atoms(&mut |a| {
                    if a == from {
                        Some(to.clone())
                    } else {
                        Some(a.clone())
                    }
                }) {
                    *pred = mapped;
                }
            }
        }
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
        self.euf.forget_matching(&mut pred);
        self.prod_eq
            .retain(|k, (a, b)| !pred(k) && !pred(a) && !pred(b));
        self.float_facts.retain(|a, _| !pred(a));
        self.float_rel.retain(|(a, b, _)| !pred(a) && !pred(b));
        self.tnum.retain(|a, _| !pred(a));
        self.foralls.retain(|f| {
            !pred(&Atom::Val(f.container.clone()))
                && !pred(&f.lo)
                && !pred(&f.hi)
                && !f
                    .pred
                    .any_atom(&mut |a| !matches!(a, Atom::QuantElem | Atom::QuantIdx) && pred(a))
        });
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
