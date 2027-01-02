mod assume;
mod entails;
mod lattice;
mod offsets;
mod project;
pub(crate) mod trail;

pub use entails::{PostLenBounds, extract_post_len_bounds, preds_entail};

use std::{
    cmp::Reverse,
    collections::{BinaryHeap, HashMap, HashSet},
    sync::Arc,
};

use crate::{
    MAX_DBM_ATOMS, RootId,
    euf::EufTable,
    float_domain::FloatFacts,
    path::PathStep,
    pred::{Atom, ProofAtom, ProofPred},
    simplex::DualSimplex,
    tnum::Tnum,
};

#[inline]
fn reduced_weight(from: i128, to: i128, bound: i128) -> Option<i128> {
    bound.checked_add(to)?.checked_sub(from)
}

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
    pub(crate) tag_eq: HashMap<Atom<R>, lang_source::symbol::Symbol>,
    /// Proven negated sum-type tag facts: `(atom, excluded_variant_tag_name)`.
    pub(crate) tag_ne: HashSet<(Atom<R>, lang_source::symbol::Symbol)>,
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
    pub(crate) in_euf_mirror: bool,
    pub(crate) in_lin_clause_prop: bool,
    pub(crate) trail: trail::TrailSlot<R>,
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
            in_euf_mirror: false,
            in_lin_clause_prop: false,
            trail: trail::TrailSlot::default(),
        }
    }

    pub fn observed_atoms(&self) -> impl Iterator<Item = &Atom<R>> {
        self.atoms
            .iter()
            .chain(self.bool_facts.keys())
            .chain(self.tag_eq.keys())
            .chain(self.tag_ne.iter().map(|(a, _)| a))
    }

    pub fn atom_count(&self) -> usize {
        self.atoms.len()
    }

    #[inline]
    pub fn has_tnum(&self) -> bool {
        !self.tnum.is_empty()
    }

    #[inline]
    pub fn has_mul_le(&self) -> bool {
        !self.mul_le.is_empty()
    }

    #[inline]
    pub fn has_forall_for(&self, container: &crate::path::Place<R>) -> bool {
        self.foralls.iter().any(|f| &f.container == container)
    }

    #[inline]
    pub(crate) fn n(&self) -> usize {
        self.atoms.len()
    }

    #[inline]
    pub(super) fn direct_edge(&self, u: usize, v: usize) -> Option<i128> {
        self.out_edges
            .get(u)?
            .iter()
            .find_map(|&(dst, w)| (dst == v).then_some(w))
    }

    pub(crate) fn upsert_edge(&mut self, u: usize, v: usize, c: i128) {
        let mut undo: Option<trail::UndoEntry<R>> = None;
        if let Some(outs) = self.out_edges.get_mut(u) {
            if let Some(slot) = outs.iter_mut().find(|(dst, _)| *dst == v) {
                if c < slot.1 {
                    let old_c = slot.1;
                    slot.1 = c;
                    if self.trail.is_active() {
                        undo = Some(trail::UndoEntry::EdgeTightened { u, v, old_c });
                    }
                }
            } else {
                outs.push((v, c));
                if self.trail.is_active() {
                    undo = Some(trail::UndoEntry::EdgeAdded { u, v });
                }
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
        if let Some(entry) = undo {
            self.log_undo(|| entry);
        }
    }

    /// Shortest path distance `u ~> v` (`atoms[u] - atoms[v] <= dist`) using reduced-weight Dijkstra.
    pub(super) fn shortest_dist(&self, src: usize, dst: usize) -> Option<i128> {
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
                let Some(rw) = reduced_weight(pot_x, pot_y, w) else {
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
    pub(super) fn all_dists_from(&self, src: usize) -> Vec<Option<i128>> {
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
                let Some(rw) = reduced_weight(pot_x, pot_y, w) else {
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

    pub fn fresh_iter_val(&mut self) -> (u32, Atom<R>) {
        let id = self.fresh_temp_id();
        (id, Atom::IterVal(id))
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
            // Axiom: every collection/string/bytes length is >= 0 (`0 - len(p) <= 0`)
            // and fits within a 63-bit tagged `SmallInt` (`len(p) <= 2^62 - 1`).
            self.add_le_idx(0, old_n, 0);
            self.add_le_idx(old_n, 0, (1i128 << 62) - 1);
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
}
