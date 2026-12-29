use std::collections::{HashMap, HashSet};

use crate::{
    RootId,
    path::Place,
    pred::{Atom, KeyConst},
};

pub const MAX_EUF_TERMS: usize = 512;
pub const MAX_ROW_DEPTH: usize = 8;
pub const MAX_CLIQUE_KEYS: usize = 16;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct EufId(pub usize);

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum EufTerm<R> {
    Atom(Atom<R>),
    ArrVer(Place<R>, u32),
    App(R, Vec<EufId>),
    Select(EufId, EufId),
    Store(EufId, EufId, EufId),
}

/// Dedicated Layer 0 EUF congruence-closure table with versioned McCarthy `Select`/`Store` ROW.
/// Kept separate from `Dbm.atoms` so pure/array terms never exhaust `MAX_DBM_ATOMS`.
#[derive(Clone, Debug)]
pub struct EufTable<R> {
    terms: Vec<EufTerm<R>>,
    intern: HashMap<EufTerm<R>, EufId>,
    parent: Vec<usize>,
    arr_ver: HashMap<Place<R>, u32>,
    /// Versioned `Store` chain links: `arr_id -> (prev_arr, index_id, value_id)`.
    store_defs: HashMap<EufId, (EufId, EufId, EufId)>,
}

impl<R: RootId> Default for EufTable<R> {
    fn default() -> Self {
        Self::new()
    }
}

impl<R: RootId> EufTable<R> {
    pub fn new() -> Self {
        Self {
            terms: Vec::new(),
            intern: HashMap::new(),
            parent: Vec::new(),
            arr_ver: HashMap::new(),
            store_defs: HashMap::new(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.terms.is_empty()
    }

    pub fn len(&self) -> usize {
        self.terms.len()
    }

    pub fn find(&mut self, id: EufId) -> EufId {
        let mut x = id.0;
        while let Some(&p) = self.parent.get(x) {
            if p == x {
                break;
            }
            x = p;
        }
        let root = x;
        let mut cur = id.0;
        while let Some(&p) = self.parent.get(cur) {
            if p == root {
                break;
            }
            if let Some(slot) = self.parent.get_mut(cur) {
                *slot = root;
            }
            cur = p;
        }
        EufId(root)
    }

    pub fn find_const(&self, id: EufId) -> EufId {
        let mut x = id.0;
        while let Some(&p) = self.parent.get(x) {
            if p == x {
                break;
            }
            x = p;
        }
        EufId(x)
    }

    fn union(&mut self, a: EufId, b: EufId) -> bool {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra == rb {
            return false;
        }
        // Keep the smaller id as representative for determinism.
        let (lo, hi) = if ra.0 < rb.0 { (ra, rb) } else { (rb, ra) };
        if let Some(slot) = self.parent.get_mut(hi.0) {
            *slot = lo.0;
        }
        true
    }

    fn intern_term(&mut self, term: EufTerm<R>) -> Option<EufId> {
        if let Some(&id) = self.intern.get(&term) {
            return Some(id);
        }
        if self.terms.len() >= MAX_EUF_TERMS {
            return None;
        }
        let id = EufId(self.terms.len());
        self.terms.push(term.clone());
        self.parent.push(id.0);
        self.intern.insert(term, id);
        Some(id)
    }

    pub fn intern_atom(&mut self, atom: Atom<R>) -> Option<EufId> {
        self.intern_term(EufTerm::Atom(atom))
    }

    pub fn current_arr(&mut self, place: &Place<R>) -> Option<EufId> {
        let ver = *self.arr_ver.entry(place.clone()).or_insert(0);
        self.intern_term(EufTerm::ArrVer(place.clone(), ver))
    }

    pub fn bump_arr_ver(&mut self, place: &Place<R>) -> Option<EufId> {
        let ver = self.arr_ver.entry(place.clone()).or_insert(0);
        *ver = ver.wrapping_add(1);
        let next = *ver;
        self.intern_term(EufTerm::ArrVer(place.clone(), next))
    }

    /// Runs bounded congruence closure over all `App`, `Select`, and `Store` terms.
    /// Returns pairs of `Atom<R>` that became newly equivalent during closure.
    fn close_congruence(&mut self) -> Vec<(Atom<R>, Atom<R>)> {
        let mut discovered = Vec::new();
        for _ in 0..4 {
            let mut changed = false;
            let mut sig_map: HashMap<EufTerm<R>, EufId> = HashMap::new();
            let count = self.terms.len();
            for i in 0..count {
                let Some(term) = self.terms.get(i).cloned() else {
                    continue;
                };
                let canon = match term {
                    EufTerm::App(def, args) => {
                        let cargs = args.into_iter().map(|a| self.find(a)).collect();
                        EufTerm::App(def, cargs)
                    }
                    EufTerm::Select(arr, idx) => EufTerm::Select(self.find(arr), self.find(idx)),
                    EufTerm::Store(arr, idx, val) => {
                        EufTerm::Store(self.find(arr), self.find(idx), self.find(val))
                    }
                    EufTerm::Atom(_) | EufTerm::ArrVer(..) => continue,
                };
                let id = EufId(i);
                if let Some(&prev) = sig_map.get(&canon) {
                    if self.union(prev, id) {
                        changed = true;
                        self.collect_atom_pair(prev, id, &mut discovered);
                    }
                } else {
                    sig_map.insert(canon, id);
                }
            }
            if !changed {
                break;
            }
        }
        discovered
    }

    fn collect_atom_pair(&self, a: EufId, b: EufId, out: &mut Vec<(Atom<R>, Atom<R>)>) {
        let ra = self.find_const(a);
        let rb = self.find_const(b);
        let mut first_atom: Option<Atom<R>> = None;
        for (i, term) in self.terms.iter().enumerate() {
            if let EufTerm::Atom(at) = term {
                let r = self.find_const(EufId(i));
                if r == ra || r == rb {
                    if let Some(ref f) = first_atom {
                        if f != at && out.len() < 32 {
                            out.push((f.clone(), at.clone()));
                        }
                    } else {
                        first_atom = Some(at.clone());
                    }
                }
            }
        }
    }

    fn atoms_in_class(&self, id: EufId) -> Vec<Atom<R>> {
        let rep = self.find_const(id);
        let mut out = Vec::new();
        for (i, term) in self.terms.iter().enumerate() {
            if let EufTerm::Atom(at) = term
                && self.find_const(EufId(i)) == rep
            {
                out.push(at.clone());
            }
        }
        out
    }

    fn class_distinct(
        &self,
        a: EufId,
        b: EufId,
        ne_check: &impl Fn(&Atom<R>, &Atom<R>) -> bool,
    ) -> bool {
        let atoms_a = self.atoms_in_class(a);
        let atoms_b = self.atoms_in_class(b);
        for xa in &atoms_a {
            for xb in &atoms_b {
                if ne_check(xa, xb) {
                    return true;
                }
            }
        }
        false
    }

    /// Merges `a == b` in EUF and propagates congruence closure.
    pub fn add_eq(&mut self, a: Atom<R>, b: Atom<R>) -> Vec<(Atom<R>, Atom<R>)> {
        if a == b {
            return Vec::new();
        }
        let (Some(ia), Some(ib)) = (self.intern_atom(a), self.intern_atom(b)) else {
            return Vec::new();
        };
        if !self.union(ia, ib) {
            return Vec::new();
        }
        self.close_congruence()
    }

    /// Records pure function application `res == def(args...)` and runs congruence closure.
    pub fn add_app(&mut self, def: R, args: &[Atom<R>], res: Atom<R>) -> Vec<(Atom<R>, Atom<R>)> {
        let mut arg_ids = Vec::with_capacity(args.len());
        for a in args {
            let Some(id) = self.intern_atom(a.clone()) else {
                return Vec::new();
            };
            arg_ids.push(id);
        }
        let Some(app_id) = self.intern_term(EufTerm::App(def, arg_ids)) else {
            return Vec::new();
        };
        let Some(res_id) = self.intern_atom(res.clone()) else {
            return Vec::new();
        };
        let mut discovered = Vec::new();
        self.union(app_id, res_id);
        discovered.extend(self.close_congruence());
        for other in self.atoms_in_class(res_id) {
            if other != res && discovered.len() < 32 {
                discovered.push((res.clone(), other));
            }
        }
        discovered
    }

    /// Records array/map read `res == place[idx]` and reduces through McCarthy `Store` chains
    /// (up to `MAX_ROW_DEPTH`), returning equalities discovered for `res`.
    pub fn add_select(
        &mut self,
        place: &Place<R>,
        idx: Atom<R>,
        res: Atom<R>,
        ne_check: impl Fn(&Atom<R>, &Atom<R>) -> bool,
    ) -> Vec<(Atom<R>, Atom<R>)> {
        let Some(arr_id) = self.current_arr(place) else {
            return Vec::new();
        };
        let Some(idx_id) = self.intern_atom(idx) else {
            return Vec::new();
        };
        let Some(res_id) = self.intern_atom(res.clone()) else {
            return Vec::new();
        };
        let Some(sel_id) = self.intern_term(EufTerm::Select(arr_id, idx_id)) else {
            return Vec::new();
        };
        self.union(sel_id, res_id);

        // McCarthy Read-Over-Write unwinding along the versioned store chain.
        let mut cur_arr = arr_id;
        for _ in 0..MAX_ROW_DEPTH {
            let Some(&(prev_arr, store_idx, store_val)) = self.store_defs.get(&cur_arr) else {
                break;
            };
            if self.find(store_idx) == self.find(idx_id) {
                // ROW-same: `select(store(a, i, v), i) == v`.
                self.union(res_id, store_val);
                break;
            }
            if self.class_distinct(store_idx, idx_id, &ne_check) {
                // ROW-other: `i != j => select(store(a, i, v), j) == select(a, j)`.
                if let Some(prev_sel) = self.intern_term(EufTerm::Select(prev_arr, idx_id)) {
                    self.union(res_id, prev_sel);
                }
                cur_arr = prev_arr;
            } else {
                break;
            }
        }

        let mut discovered = self.close_congruence();
        for other in self.atoms_in_class(res_id) {
            if other != res && discovered.len() < 32 {
                discovered.push((res.clone(), other));
            }
        }
        discovered
    }

    /// Records array/map write `place' = store(place, idx, val)`.
    pub fn add_store(&mut self, place: &Place<R>, idx: Atom<R>, val: Atom<R>) {
        let Some(old_arr) = self.current_arr(place) else {
            return;
        };
        let Some(idx_id) = self.intern_atom(idx) else {
            return;
        };
        let Some(val_id) = self.intern_atom(val) else {
            return;
        };
        let Some(new_arr) = self.bump_arr_ver(place) else {
            return;
        };
        if let Some(store_id) = self.intern_term(EufTerm::Store(old_arr, idx_id, val_id)) {
            self.union(new_arr, store_id);
        }
        self.store_defs.insert(new_arr, (old_arr, idx_id, val_id));
    }

    /// Records `Array::swap(mut place, i, j)` as `store(store(a, i, select(a, j)), j, select(a, i))`.
    /// Sound even when `i == j` because both `select`s read from `old_arr`.
    pub fn add_swap(&mut self, place: &Place<R>, i: Atom<R>, j: Atom<R>) {
        let Some(old_arr) = self.current_arr(place) else {
            return;
        };
        let Some(i_id) = self.intern_atom(i) else {
            return;
        };
        let Some(j_id) = self.intern_atom(j) else {
            return;
        };
        let Some(vi_id) = self.intern_term(EufTerm::Select(old_arr, i_id)) else {
            return;
        };
        let Some(vj_id) = self.intern_term(EufTerm::Select(old_arr, j_id)) else {
            return;
        };
        let Some(mid_arr) = self.bump_arr_ver(place) else {
            return;
        };
        if let Some(s1) = self.intern_term(EufTerm::Store(old_arr, i_id, vj_id)) {
            self.union(mid_arr, s1);
        }
        self.store_defs.insert(mid_arr, (old_arr, i_id, vj_id));

        let Some(new_arr) = self.bump_arr_ver(place) else {
            return;
        };
        if let Some(s2) = self.intern_term(EufTerm::Store(mid_arr, j_id, vi_id)) {
            self.union(new_arr, s2);
        }
        self.store_defs.insert(new_arr, (mid_arr, j_id, vi_id));
    }

    /// Checks whether `a` and `b` are provably equal in EUF.
    pub fn entails_eq(&self, a: &Atom<R>, b: &Atom<R>) -> bool {
        if a == b {
            return true;
        }
        let (Some(&ia), Some(&ib)) = (
            self.intern.get(&EufTerm::Atom(a.clone())),
            self.intern.get(&EufTerm::Atom(b.clone())),
        ) else {
            return false;
        };
        self.find_const(ia) == self.find_const(ib)
    }

    /// Rebuilds the table dropping all terms mentioning atoms matching `pred`
    /// (and array versions whose container `Atom::Val(place)` matches `pred`).
    pub fn forget_matching<F>(&mut self, mut pred: F)
    where
        F: FnMut(&Atom<R>) -> bool,
    {
        if self.terms.is_empty() {
            return;
        }
        let mut dead = vec![false; self.terms.len()];
        for (i, term) in self.terms.iter().enumerate() {
            let is_dead = match term {
                EufTerm::Atom(a) => pred(a),
                EufTerm::ArrVer(p, _) => pred(&Atom::Val(p.clone())),
                _ => false,
            };
            if is_dead && let Some(slot) = dead.get_mut(i) {
                *slot = true;
            }
        }
        // Propagate deadness to compound terms referencing any dead child.
        loop {
            let mut changed = false;
            for (i, term) in self.terms.iter().enumerate() {
                if dead.get(i).copied().unwrap_or(false) {
                    continue;
                }
                let child_dead = match term {
                    EufTerm::App(_, args) => {
                        args.iter().any(|a| dead.get(a.0).copied().unwrap_or(true))
                    }
                    EufTerm::Select(a, b) => {
                        dead.get(a.0).copied().unwrap_or(true)
                            || dead.get(b.0).copied().unwrap_or(true)
                    }
                    EufTerm::Store(a, b, c) => {
                        dead.get(a.0).copied().unwrap_or(true)
                            || dead.get(b.0).copied().unwrap_or(true)
                            || dead.get(c.0).copied().unwrap_or(true)
                    }
                    EufTerm::Atom(_) | EufTerm::ArrVer(..) => false,
                };
                if child_dead {
                    if let Some(slot) = dead.get_mut(i) {
                        *slot = true;
                    }
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        if !dead.iter().any(|&d| d) {
            return;
        }
        // Rebuild surviving terms and preserve equivalence classes among surviving terms.
        let mut next = EufTable::new();
        let mut old_to_new: Vec<Option<EufId>> = vec![None; self.terms.len()];
        for (i, term) in self.terms.iter().enumerate() {
            if dead.get(i).copied().unwrap_or(true) {
                continue;
            }
            let mapped = match term {
                EufTerm::Atom(a) => Some(EufTerm::Atom(a.clone())),
                EufTerm::ArrVer(p, v) => {
                    next.arr_ver
                        .entry(p.clone())
                        .and_modify(|cur| *cur = (*cur).max(*v))
                        .or_insert(*v);
                    Some(EufTerm::ArrVer(p.clone(), *v))
                }
                EufTerm::App(def, args) => {
                    let mut margs = Vec::with_capacity(args.len());
                    let mut ok = true;
                    for a in args {
                        if let Some(Some(na)) = old_to_new.get(a.0).copied() {
                            margs.push(na);
                        } else {
                            ok = false;
                            break;
                        }
                    }
                    ok.then_some(EufTerm::App(*def, margs))
                }
                EufTerm::Select(a, b) => match (
                    old_to_new.get(a.0).copied().flatten(),
                    old_to_new.get(b.0).copied().flatten(),
                ) {
                    (Some(na), Some(nb)) => Some(EufTerm::Select(na, nb)),
                    _ => None,
                },
                EufTerm::Store(a, b, c) => match (
                    old_to_new.get(a.0).copied().flatten(),
                    old_to_new.get(b.0).copied().flatten(),
                    old_to_new.get(c.0).copied().flatten(),
                ) {
                    (Some(na), Some(nb), Some(nc)) => Some(EufTerm::Store(na, nb, nc)),
                    _ => None,
                },
            };
            if let Some(mterm) = mapped
                && let Some(nid) = next.intern_term(mterm)
                && let Some(slot) = old_to_new.get_mut(i)
            {
                *slot = Some(nid);
            }
        }
        // Re-link surviving store definitions.
        for (&arr_old, &(prev_old, idx_old, val_old)) in &self.store_defs {
            if let (Some(na), Some(np), Some(ni), Some(nv)) = (
                old_to_new.get(arr_old.0).copied().flatten(),
                old_to_new.get(prev_old.0).copied().flatten(),
                old_to_new.get(idx_old.0).copied().flatten(),
                old_to_new.get(val_old.0).copied().flatten(),
            ) {
                next.store_defs.insert(na, (np, ni, nv));
            }
        }
        // Re-union surviving terms that shared an old equivalence class.
        let mut rep_first: HashMap<EufId, EufId> = HashMap::new();
        for (i, mapped) in old_to_new.iter().enumerate() {
            if let Some(nid) = *mapped {
                let old_rep = self.find_const(EufId(i));
                if let Some(&first_new) = rep_first.get(&old_rep) {
                    next.union(first_new, nid);
                } else {
                    rep_first.insert(old_rep, nid);
                }
            }
        }
        *self = next;
    }

    /// Returns representative `(rep, member)` pairs for all non-trivial atom equivalence classes.
    pub fn atom_eq_pairs(&self) -> Vec<(Atom<R>, Atom<R>)> {
        if self.terms.is_empty() {
            return Vec::new();
        }
        let mut by_rep: HashMap<EufId, Vec<Atom<R>>> = HashMap::new();
        for (i, term) in self.terms.iter().enumerate() {
            if let EufTerm::Atom(at) = term {
                by_rep
                    .entry(self.find_const(EufId(i)))
                    .or_default()
                    .push(at.clone());
            }
        }
        let mut pairs = Vec::new();
        for group in by_rep.values() {
            if let Some((first, rest)) = group.split_first() {
                for other in rest {
                    pairs.push((first.clone(), other.clone()));
                }
            }
        }
        pairs
    }

    /// Sound join of two EUF tables: preserves `Atom` equalities that hold in both branches.
    pub fn join(a: &Self, b: &Self) -> Self {
        let mut out = EufTable::new();
        if a.is_empty() || b.is_empty() {
            return out;
        }
        let mut by_rep: HashMap<EufId, Vec<Atom<R>>> = HashMap::new();
        for (i, term) in a.terms.iter().enumerate() {
            if let EufTerm::Atom(at) = term
                && b.intern.contains_key(&EufTerm::Atom(at.clone()))
            {
                by_rep
                    .entry(a.find_const(EufId(i)))
                    .or_default()
                    .push(at.clone());
            }
        }
        for group in by_rep.values() {
            if group.len() < 2 {
                continue;
            }
            for i in 0..group.len() {
                for j in (i + 1)..group.len() {
                    if let (Some(x), Some(y)) = (group.get(i), group.get(j))
                        && b.entails_eq(x, y)
                    {
                        out.add_eq(x.clone(), y.clone());
                    }
                }
            }
        }
        out
    }

    /// Checks whether two key atoms are guaranteed distinct purely by syntactic constant value
    /// (excluding `F32`/`F64` because `-0.0 == +0.0` and `NaN != NaN`).
    pub fn distinct_const_keys(a: &Atom<R>, b: &Atom<R>) -> bool {
        match (a, b) {
            (Atom::KeyConst(ka), Atom::KeyConst(kb)) => match (ka, kb) {
                (KeyConst::F32(_) | KeyConst::F64(_), _)
                | (_, KeyConst::F32(_) | KeyConst::F64(_)) => false,
                _ => ka != kb,
            },
            _ => false,
        }
    }

    /// Computes a greedy clique of pairwise-distinct keys from `keys` (capped at `MAX_CLIQUE_KEYS`),
    /// returning the clique size as a sound lower bound on `len(container)`.
    pub fn distinct_key_clique_len(
        keys: &[Atom<R>],
        is_distinct: impl Fn(&Atom<R>, &Atom<R>) -> bool,
    ) -> usize {
        let mut clique: Vec<&Atom<R>> = Vec::new();
        let mut seen: HashSet<&Atom<R>> = HashSet::new();
        for k in keys.iter().take(MAX_CLIQUE_KEYS) {
            if !seen.insert(k) {
                continue;
            }
            if clique.iter().all(|&m| is_distinct(k, m)) {
                clique.push(k);
            }
        }
        clique.len()
    }
}
