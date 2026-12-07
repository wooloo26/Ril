use crate::{
    MAX_FM_PAIRS, RootId,
    graph::Dbm,
    path::{PathStep, Place},
    pred::{Atom, KeyConst, ProofAtom, ProofPred},
    simplex::{DualSimplex, SatResult, canonicalize_lin_le},
};

impl<R: RootId> Dbm<R> {
    pub(crate) fn key_const_int(&self, atom: &Atom<R>) -> Option<i128> {
        match atom {
            Atom::Zero => Some(0),
            Atom::KeyConst(KeyConst::Int(c)) | Atom::Proof(ProofAtom::Const(KeyConst::Int(c))) => {
                Some(*c)
            }
            _ => self.exact(atom),
        }
    }

    pub(crate) fn key_const_non_int(atom: &Atom<R>) -> Option<&KeyConst> {
        match atom {
            Atom::KeyConst(k) | Atom::Proof(ProofAtom::Const(k)) => Some(k),
            _ => None,
        }
    }

    pub(crate) fn atom_same_key(&self, a: &Atom<R>, b: &Atom<R>) -> bool {
        if a == b {
            return true;
        }
        if let (Some(ca), Some(cb)) = (self.key_const_int(a), self.key_const_int(b)) {
            return ca == cb;
        }
        if let (Some(ka), Some(kb)) = (Self::key_const_non_int(a), Self::key_const_non_int(b)) {
            return match (ka, kb) {
                (KeyConst::F64(ba), KeyConst::F64(bb)) => {
                    let fa = f64::from_bits(*ba);
                    let fb = f64::from_bits(*bb);
                    !fa.is_nan() && !fb.is_nan() && fa == fb
                }
                _ => ka == kb,
            };
        }
        if self.atom_idx(a).is_some() && self.atom_idx(b).is_some() {
            return self.entails_le(a, b, 0) && self.entails_le(b, a, 0);
        }
        false
    }

    pub(crate) fn atom_distinct_key(&self, a: &Atom<R>, b: &Atom<R>) -> bool {
        if a == b {
            return false;
        }
        if let (Some(ka), Some(kb)) = (Self::key_const_non_int(a), Self::key_const_non_int(b)) {
            return match (ka, kb) {
                (KeyConst::F64(ba), KeyConst::F64(bb)) => {
                    let fa = f64::from_bits(*ba);
                    let fb = f64::from_bits(*bb);
                    !fa.is_nan() && !fb.is_nan() && fa != fb
                }
                _ => ka != kb,
            };
        }
        if let (Some(ca), Some(cb)) = (self.key_const_int(a), self.key_const_int(b)) {
            return ca != cb;
        }
        if let Some(c) = self.key_const_int(a)
            && self.atom_idx(b).is_some()
        {
            return self.entails_ne(b, &Atom::Zero, c);
        }
        if let Some(c) = self.key_const_int(b)
            && self.atom_idx(a).is_some()
        {
            return self.entails_ne(a, &Atom::Zero, c);
        }
        if self.atom_idx(a).is_some() && self.atom_idx(b).is_some() {
            return self.entails_ne(a, b, 0);
        }
        false
    }

    pub(crate) fn len_atom_for_container(container: &Atom<R>) -> Option<Atom<R>> {
        match container {
            Atom::Val(p) => Some(Atom::Len(p.clone())),
            Atom::Proof(ProofAtom::Val(p)) => Some(Atom::Proof(ProofAtom::Len(p.clone()))),
            _ => None,
        }
    }

    pub(crate) fn same_container_atom(a: &Atom<R>, b: &Atom<R>) -> bool {
        if a == b {
            return true;
        }
        fn strip_inner<R: Copy>(p: &Place<R>) -> (R, &[PathStep]) {
            let mut path = p.path.as_slice();
            while let Some((PathStep::Inner, rest)) = path.split_last() {
                path = rest;
            }
            (p.root, path)
        }
        match (a, b) {
            (Atom::Val(pa), Atom::Val(pb)) => strip_inner(pa) == strip_inner(pb),
            _ => false,
        }
    }

    pub fn add_contains(&mut self, container: Atom<R>, key: Atom<R>) {
        if self.unsat {
            return;
        }
        if self
            .not_contains
            .iter()
            .any(|(c, k)| Self::same_container_atom(c, &container) && self.atom_same_key(k, &key))
        {
            self.unsat = true;
            return;
        }
        if let Some(len_a) = Self::len_atom_for_container(&container) {
            self.add_le(Atom::Zero, len_a, -1);
            if self.unsat {
                return;
            }
        }
        self.contains.insert((container, key));
        if !self.unsat && !self.clauses.is_empty() {
            self.propagate_clauses();
        }
    }

    pub fn add_not_contains(&mut self, container: Atom<R>, key: Atom<R>) {
        if self.unsat {
            return;
        }
        if self
            .contains
            .iter()
            .any(|(c, k)| Self::same_container_atom(c, &container) && self.atom_same_key(k, &key))
        {
            self.unsat = true;
            return;
        }
        self.not_contains.insert((container, key));
        if !self.unsat && !self.clauses.is_empty() {
            self.propagate_clauses();
        }
    }

    pub fn entails_contains(&self, container: &Atom<R>, key: &Atom<R>) -> bool {
        if self.unsat {
            return true;
        }
        self.contains
            .iter()
            .any(|(c, k)| Self::same_container_atom(c, container) && self.atom_same_key(k, key))
    }

    pub fn entails_not_contains(&self, container: &Atom<R>, key: &Atom<R>) -> bool {
        if self.unsat {
            return true;
        }
        if Self::len_atom_for_container(container).is_some_and(|la| self.ub(&la) == Some(0)) {
            return true;
        }
        self.not_contains
            .iter()
            .any(|(c, k)| Self::same_container_atom(c, container) && self.atom_same_key(k, key))
    }

    /// Sound update after `m[k] = v` / `Map::insert` / `Set::insert`.
    /// Preserves existing `contains` facts, drops `not_contains` unless proved distinct from `key`,
    /// and optionally seeds `key ∈ container` (caller skips seeding when key type can be `f64`).
    pub fn invalidate_container_insert(
        &mut self,
        container: &Atom<R>,
        key: Option<&Atom<R>>,
        seed_key: bool,
    ) {
        if self.unsat {
            return;
        }
        let keep: Vec<(Atom<R>, Atom<R>)> = self
            .not_contains
            .iter()
            .filter(|(c, k)| {
                !Self::same_container_atom(c, container)
                    || key.is_some_and(|ins| self.atom_distinct_key(k, ins))
            })
            .cloned()
            .collect();
        self.not_contains = keep.into_iter().collect();
        if seed_key && let Some(ins) = key {
            self.add_contains(container.clone(), ins.clone());
        }
    }

    /// Sound update after `Map::remove` / `Set::remove` / `Map::pop_entry`.
    /// Preserves existing `not_contains` facts, drops `contains` unless proved distinct from `key`,
    /// and optionally seeds `key ∉ container`.
    pub fn invalidate_container_remove(
        &mut self,
        container: &Atom<R>,
        key: Option<&Atom<R>>,
        seed_absent: bool,
    ) {
        if self.unsat {
            return;
        }
        let keep: Vec<(Atom<R>, Atom<R>)> = self
            .contains
            .iter()
            .filter(|(c, k)| {
                !Self::same_container_atom(c, container)
                    || key.is_some_and(|rem| self.atom_distinct_key(k, rem))
            })
            .cloned()
            .collect();
        self.contains = keep.into_iter().collect();
        if seed_absent && let Some(rem) = key {
            self.add_not_contains(container.clone(), rem.clone());
        }
    }

    pub fn invalidate_container_clear(&mut self, container: &Atom<R>) {
        self.contains
            .retain(|(c, _)| !Self::same_container_atom(c, container));
    }

    pub fn copy_container_membership(&mut self, dst: &Atom<R>, src: &Atom<R>) {
        if self.unsat || dst == src {
            return;
        }
        let new_in: Vec<Atom<R>> = self
            .contains
            .iter()
            .filter(|(c, _)| Self::same_container_atom(c, src))
            .map(|(_, k)| k.clone())
            .collect();
        let new_out: Vec<Atom<R>> = self
            .not_contains
            .iter()
            .filter(|(c, _)| Self::same_container_atom(c, src))
            .map(|(_, k)| k.clone())
            .collect();
        for k in new_in {
            self.contains.insert((dst.clone(), k));
        }
        for k in new_out {
            self.not_contains.insert((dst.clone(), k));
        }
    }

    pub fn add_bool(&mut self, place: Place<R>, val: bool) {
        self.add_bool_atom(Atom::Val(place), val);
    }

    pub fn add_bool_atom(&mut self, atom: Atom<R>, val: bool) {
        if self.unsat {
            return;
        }
        if self.bool_facts.get(&atom) == Some(&!val) {
            self.unsat = true;
            return;
        }
        self.bool_facts.insert(atom, val);
        if !self.unsat && !self.clauses.is_empty() {
            self.propagate_clauses();
        }
    }

    pub fn entails_bool_atom(&self, atom: &Atom<R>, val: bool) -> bool {
        if self.unsat {
            return true;
        }
        self.bool_facts.get(atom) == Some(&val)
    }

    pub fn add_is_tag(&mut self, target: Atom<R>, tag: String) {
        if self.unsat {
            return;
        }
        if let Some(existing) = self.tag_eq.get(&target) {
            if existing != &tag {
                self.unsat = true;
            }
            return;
        }
        if self.tag_ne.contains(&(target.clone(), tag.clone())) {
            self.unsat = true;
            return;
        }
        self.tag_eq.insert(target, tag);
        if !self.unsat && !self.clauses.is_empty() {
            self.propagate_clauses();
        }
    }

    pub fn add_not_tag(&mut self, target: Atom<R>, tag: String) {
        if self.unsat {
            return;
        }
        if self.tag_eq.get(&target).is_some_and(|t| t == &tag) {
            self.unsat = true;
            return;
        }
        self.tag_ne.insert((target, tag));
        if !self.unsat && !self.clauses.is_empty() {
            self.propagate_clauses();
        }
    }

    pub fn entails_is_tag(&self, target: &Atom<R>, tag: &str) -> bool {
        if self.unsat {
            return true;
        }
        self.tag_eq.get(target).is_some_and(|t| t == tag)
    }

    pub fn entails_not_tag(&self, target: &Atom<R>, tag: &str) -> bool {
        if self.unsat {
            return true;
        }
        self.tag_eq.get(target).is_some_and(|t| t != tag)
            || self
                .tag_ne
                .iter()
                .any(|(t, name)| t == target && name == tag)
    }

    pub fn copy_tag_facts(&mut self, dst: &Atom<R>, src: &Atom<R>) {
        if self.unsat || dst == src {
            return;
        }
        if let Some(tag) = self.tag_eq.get(src).cloned() {
            self.add_is_tag(dst.clone(), tag);
        }
        let negs: Vec<String> = self
            .tag_ne
            .iter()
            .filter(|(t, _)| t == src)
            .map(|(_, tag)| tag.clone())
            .collect();
        for tag in negs {
            self.add_not_tag(dst.clone(), tag);
        }
    }

    pub(crate) fn exact_diff(&self, u: usize, v: usize) -> Option<i128> {
        if u == v {
            return Some(0);
        }
        let d = self.get(u, v)?;
        let neg = d.checked_neg()?;
        (self.get(v, u) == Some(neg)).then_some(d)
    }

    /// Records exact 3-variable difference equality `target == hi - lo + bonus` (i.e. `target + lo == hi + bonus`),
    /// cross-links `target + lo <= hi + bonus` into `sum_le`, and runs congruence closure against existing `diff_eq` facts.
    pub fn add_diff_eq(&mut self, target: Atom<R>, hi: Atom<R>, lo: Atom<R>, bonus: i128) {
        if self.unsat {
            return;
        }
        let (Some(ut), Some(uhi), Some(ulo)) = (
            self.ensure_atom(target),
            self.ensure_atom(hi),
            self.ensure_atom(lo),
        ) else {
            return;
        };
        let mut derived: Vec<(usize, usize, i128)> = Vec::new();
        for &(t2, hi2, lo2, bonus2) in &self.diff_eq {
            if t2 == ut {
                continue;
            }
            if let (Some(dh), Some(dl)) = (self.exact_diff(uhi, hi2), self.exact_diff(ulo, lo2))
                && let Some(delta) = dh
                    .checked_sub(dl)
                    .and_then(|d| d.checked_add(bonus))
                    .and_then(|d| d.checked_sub(bonus2))
            {
                derived.push((ut, t2, delta));
            }
        }
        if let Some(d) = self.exact_diff(uhi, ulo)
            && let Some(val) = d.checked_add(bonus)
        {
            derived.push((ut, 0, val));
        }
        if let Some(tv) = self.exact_diff(ut, 0)
            && let Some(val) = tv.checked_sub(bonus)
        {
            derived.push((uhi, ulo, val));
        }
        if let Some(d) = self.exact_diff(ut, uhi)
            && let Some(val) = bonus.checked_sub(d)
        {
            derived.push((ulo, 0, val));
        }
        if let Some(lv) = self.exact_diff(ulo, 0)
            && let Some(val) = bonus.checked_sub(lv)
        {
            derived.push((ut, uhi, val));
        }
        self.diff_eq.insert((ut, uhi, ulo, bonus));
        let (x, y) = if ut <= ulo { (ut, ulo) } else { (ulo, ut) };
        self.sum_le.insert((x, y, uhi, bonus));
        for (u, v, delta) in derived {
            self.add_le_idx(u, v, delta);
            if let Some(neg) = delta.checked_neg() {
                self.add_le_idx(v, u, neg);
            }
        }
    }

    pub fn entails_diff_eq(
        &self,
        target: &Atom<R>,
        hi: &Atom<R>,
        lo: &Atom<R>,
        bonus: i128,
    ) -> bool {
        if self.unsat {
            return true;
        }
        let (Some(ut), Some(uhi), Some(ulo)) =
            (self.atom_idx(target), self.atom_idx(hi), self.atom_idx(lo))
        else {
            return false;
        };
        if let (Some(tv), Some(d)) = (self.exact_diff(ut, 0), self.exact_diff(uhi, ulo))
            && d.checked_add(bonus) == Some(tv)
        {
            return true;
        }
        if let (Some(d), Some(lv)) = (self.exact_diff(ut, uhi), self.exact_diff(ulo, 0))
            && d.checked_add(lv) == Some(bonus)
        {
            return true;
        }
        for &(t2, hi2, lo2, bonus2) in &self.diff_eq {
            if let (Some(dt), Some(dhi), Some(dlo)) = (
                self.exact_diff(ut, t2),
                self.exact_diff(uhi, hi2),
                self.exact_diff(ulo, lo2),
            ) && bonus2
                .checked_add(dt)
                .and_then(|v| v.checked_sub(dhi))
                .and_then(|v| v.checked_add(dlo))
                == Some(bonus)
            {
                return true;
            }
            if let (Some(dt), Some(dhi), Some(dlo)) = (
                self.exact_diff(ut, lo2),
                self.exact_diff(uhi, hi2),
                self.exact_diff(ulo, t2),
            ) && bonus2
                .checked_add(dt)
                .and_then(|v| v.checked_sub(dhi))
                .and_then(|v| v.checked_add(dlo))
                == Some(bonus)
            {
                return true;
            }
        }
        false
    }

    pub fn entails_not_diff_eq(
        &self,
        target: &Atom<R>,
        hi: &Atom<R>,
        lo: &Atom<R>,
        bonus: i128,
    ) -> bool {
        if self.unsat {
            return true;
        }
        let (Some(ut), Some(uhi), Some(ulo)) =
            (self.atom_idx(target), self.atom_idx(hi), self.atom_idx(lo))
        else {
            return false;
        };
        if let (Some(tv), Some(d)) = (self.exact_diff(ut, 0), self.exact_diff(uhi, ulo))
            && d.checked_add(bonus).is_some_and(|rhs| rhs != tv)
        {
            return true;
        }
        if let (Some(d), Some(lv)) = (self.exact_diff(ut, uhi), self.exact_diff(ulo, 0))
            && d.checked_add(lv).is_some_and(|lhs| lhs != bonus)
        {
            return true;
        }
        for &(t2, hi2, lo2, bonus2) in &self.diff_eq {
            if let (Some(dt), Some(dhi), Some(dlo)) = (
                self.exact_diff(ut, t2),
                self.exact_diff(uhi, hi2),
                self.exact_diff(ulo, lo2),
            ) && bonus2
                .checked_add(dt)
                .and_then(|v| v.checked_sub(dhi))
                .and_then(|v| v.checked_add(dlo))
                .is_some_and(|rhs| rhs != bonus)
            {
                return true;
            }
            if let (Some(dt), Some(dhi), Some(dlo)) = (
                self.exact_diff(ut, lo2),
                self.exact_diff(uhi, hi2),
                self.exact_diff(ulo, t2),
            ) && bonus2
                .checked_add(dt)
                .and_then(|v| v.checked_sub(dhi))
                .and_then(|v| v.checked_add(dlo))
                .is_some_and(|rhs| rhs != bonus)
            {
                return true;
            }
        }
        false
    }

    pub fn has_diff_eq(&self, target: &Atom<R>, hi: &Atom<R>, lo: &Atom<R>, bonus: i128) -> bool {
        if self.unsat {
            return true;
        }
        let (Some(ut), Some(uhi), Some(ulo)) =
            (self.atom_idx(target), self.atom_idx(hi), self.atom_idx(lo))
        else {
            return false;
        };
        self.diff_eq.contains(&(ut, uhi, ulo, bonus))
    }

    /// If `a == hi - b + bonus` (or symmetric), returns `Some((hi, bonus))` so `a + b == hi + bonus`.
    pub fn find_diff_eq_sum(&self, a: &Atom<R>, b: &Atom<R>) -> Option<(Atom<R>, i128)> {
        let (ua, ub) = (self.atom_idx(a)?, self.atom_idx(b)?);
        for &(ut, uhi, ulo, bonus) in &self.diff_eq {
            if ut == ua && self.get(ub, ulo) == Some(0) && self.get(ulo, ub) == Some(0) {
                return Some((self.atoms.get(uhi)?.clone(), bonus));
            }
            if ut == ub && self.get(ua, ulo) == Some(0) && self.get(ulo, ua) == Some(0) {
                return Some((self.atoms.get(uhi)?.clone(), bonus));
            }
        }
        None
    }

    /// Records `a + b <= c + k` (sliding-window upper bound).
    pub fn add_sum_le(&mut self, a: Atom<R>, b: Atom<R>, c: Atom<R>, k: i128) {
        if self.unsat {
            return;
        }
        let (Some(ua), Some(ub), Some(uc)) = (
            self.ensure_atom(a),
            self.ensure_atom(b),
            self.ensure_atom(c),
        ) else {
            return;
        };
        let (x, y) = if ua <= ub { (ua, ub) } else { (ub, ua) };
        self.sum_le.insert((x, y, uc, k));
    }

    pub fn has_sum_le(&self, a: &Atom<R>, b: &Atom<R>, c: &Atom<R>, k: i128) -> bool {
        if self.unsat {
            return true;
        }
        let (Some(ua), Some(ub), Some(uc)) = (self.atom_idx(a), self.atom_idx(b), self.atom_idx(c))
        else {
            return false;
        };
        let (x, y) = if ua <= ub { (ua, ub) } else { (ub, ua) };
        self.sum_le
            .iter()
            .any(|&(sx, sy, sc, sk)| sx == x && sy == y && sc == uc && sk <= k)
    }

    pub fn sum_upper_bounds(&self, a: &Atom<R>, b: &Atom<R>) -> Vec<(Atom<R>, i128)> {
        let (Some(ua), Some(ub)) = (self.atom_idx(a), self.atom_idx(b)) else {
            return Vec::new();
        };
        let (x, y) = if ua <= ub { (ua, ub) } else { (ub, ua) };
        self.sum_le
            .iter()
            .filter_map(|&(sx, sy, sc, sk)| {
                if sx == x && sy == y {
                    self.atoms.get(sc).cloned().map(|atom| (atom, sk))
                } else {
                    None
                }
            })
            .collect()
    }

    /// Sparse Fourier-Motzkin elimination of vertex `idx`: materializes transitive
    /// `u -> idx -> v` paths before disconnecting `idx` so no bounds among remaining atoms are lost.
    pub(crate) fn eliminate_vertex(&mut self, idx: usize) {
        let ins: Vec<(usize, i128)> = self
            .in_edges
            .get_mut(idx)
            .map(std::mem::take)
            .unwrap_or_default();
        let outs: Vec<(usize, i128)> = self
            .out_edges
            .get_mut(idx)
            .map(std::mem::take)
            .unwrap_or_default();
        // Disconnect `idx` from neighbors' edge lists.
        for &(u, _) in &ins {
            if let Some(u_out) = self.out_edges.get_mut(u) {
                u_out.retain(|&(dst, _)| dst != idx);
            }
        }
        for &(v, _) in &outs {
            if let Some(v_in) = self.in_edges.get_mut(v) {
                v_in.retain(|&(src, _)| src != idx);
            }
        }
        // Materialize transitive paths `(u -> v, w1 + w2)` up to `MAX_FM_PAIRS`.
        // Since existing potentials already satisfy `pot[u] - pot[idx] <= w1` and
        // `pot[idx] - pot[v] <= w2`, they automatically satisfy `pot[u] - pot[v] <= w1 + w2`!
        let mut emitted = 0usize;
        for &(u, w1) in &ins {
            if u == idx {
                continue;
            }
            for &(v, w2) in &outs {
                if v == idx || u == v {
                    continue;
                }
                if emitted >= MAX_FM_PAIRS {
                    return;
                }
                if let Some(sum) = w1.checked_add(w2) {
                    self.upsert_edge(u, v, sum);
                    emitted += 1;
                }
            }
        }
    }

    /// Records a Layer 2 general linear inequality `Σ coeff_i * atom_i <= bound`.
    pub fn add_lin_le(&mut self, terms: &[(Atom<R>, i128)], bound: i128) {
        if self.unsat {
            return;
        }
        let mut idx_terms: Vec<(usize, i128)> = Vec::with_capacity(terms.len());
        for (atom, coeff) in terms {
            if *coeff == 0 || *atom == Atom::Zero {
                continue;
            }
            let Some(idx) = self.ensure_atom(atom.clone()) else {
                return;
            };
            idx_terms.push((idx, *coeff));
        }
        let Some((canon, rhs)) = crate::simplex::try_canonicalize_lin_le(idx_terms, bound) else {
            return;
        };
        match canon.as_slice() {
            [] => {
                if 0 > rhs {
                    self.unsat = true;
                }
                return;
            }
            [(u, 1)] => {
                self.add_le_idx(*u, 0, rhs);
                return;
            }
            [(u, -1)] => {
                self.add_le_idx(0, *u, rhs);
                return;
            }
            [(u, 1), (v, -1)] => {
                self.add_le_idx(*u, *v, rhs);
                return;
            }
            [(u, -1), (v, 1)] => {
                self.add_le_idx(*v, *u, rhs);
                return;
            }
            [(a, 1), (b, 1), (c, -1)] | [(a, 1), (c, -1), (b, 1)] | [(c, -1), (a, 1), (b, 1)] => {
                let (x, y) = if a <= b { (*a, *b) } else { (*b, *a) };
                self.sum_le.insert((x, y, *c, rhs));
            }
            _ => {}
        }
        if !self.lin_le.contains(&(canon.clone(), rhs)) && self.lin_le.len() < 128 {
            self.lin_le.push((canon, rhs));
        }
        if self.check_simplex_unsat(&[]) {
            self.unsat = true;
        }
    }

    /// Layer 0 EUF congruence closure for pure function applications `res == def(args...)`.
    #[allow(dead_code)]
    pub fn add_pure_app(&mut self, def: R, args: Vec<Atom<R>>, res: Atom<R>) {
        if self.unsat {
            return;
        }
        let mut matched: Vec<Atom<R>> = Vec::new();
        for (d2, a2, r2) in &self.pure_apps {
            if *d2 == def
                && a2.len() == args.len()
                && a2
                    .iter()
                    .zip(args.iter())
                    .all(|(x, y)| x == y || (self.entails_le(x, y, 0) && self.entails_le(y, x, 0)))
            {
                matched.push(r2.clone());
            }
        }
        if self.pure_apps.len() < 128 {
            self.pure_apps.push((def, args, res.clone()));
        }
        for other in matched {
            self.add_eq(res.clone(), other, 0);
        }
    }

    /// Runs Layer 2 Dual Simplex over all active DiffGraph edges, `sum_le`, `diff_eq`,
    /// `lin_le`, and any extra constraints `extra_le`, returning `true` iff provably unsatisfiable.
    pub(crate) fn check_simplex_unsat(&self, extra_le: &[(Vec<(usize, i128)>, i128)]) -> bool {
        let n = self.n();
        let mut sx = DualSimplex::new(n);
        sx.set_lower(0, 0);
        sx.set_upper(0, 0);
        for (u, edges) in self.out_edges.iter().enumerate() {
            for &(v, c) in edges {
                if v == 0 {
                    sx.set_upper(u, c);
                } else if u == 0 {
                    if let Some(neg) = c.checked_neg() {
                        sx.set_lower(v, neg);
                    }
                } else {
                    sx.add_le(&[(u, 1), (v, -1)], c);
                }
            }
        }
        for &(a, b, c, k) in &self.sum_le {
            let (canon, rhs) = canonicalize_lin_le(vec![(a, 1), (b, 1), (c, -1)], k);
            sx.add_le(&canon, rhs);
        }
        for &(t, hi, lo, bonus) in &self.diff_eq {
            let (c1, r1) = canonicalize_lin_le(vec![(t, 1), (hi, -1), (lo, 1)], bonus);
            sx.add_le(&c1, r1);
            if let Some(neg_b) = bonus.checked_neg() {
                let (c2, r2) = canonicalize_lin_le(vec![(t, -1), (hi, 1), (lo, -1)], neg_b);
                sx.add_le(&c2, r2);
            }
        }
        for (terms, rhs) in &self.lin_le {
            sx.add_le(terms, *rhs);
        }
        for (terms, rhs) in extra_le {
            sx.add_le(terms, *rhs);
        }
        sx.check_sat() == SatResult::Unsat
    }

    /// Checks whether `self |= goal` using Layer 2 Dual Simplex refutation (`self ∧ ¬goal` is UNSAT).
    pub(crate) fn entails_via_simplex(&self, goal: &ProofPred<Atom<R>>) -> bool {
        if self.unsat {
            return true;
        }
        let Some(neg) = goal.try_negate() else {
            return false;
        };
        let mut extra = Vec::new();
        let mut push_pred = |p: &ProofPred<Atom<R>>| -> bool {
            match p {
                ProofPred::DiffLe { lhs, rhs, bound } => {
                    let mut terms = Vec::new();
                    if let Some(a) = lhs {
                        let Some(u) = self.atom_idx(a) else {
                            return false;
                        };
                        if u != 0 {
                            terms.push((u, 1));
                        }
                    }
                    if let Some(b) = rhs {
                        let Some(v) = self.atom_idx(b) else {
                            return false;
                        };
                        if v != 0 {
                            terms.push((v, -1));
                        }
                    }
                    let (canon, crhs) = canonicalize_lin_le(terms, *bound);
                    extra.push((canon, crhs));
                    true
                }
                ProofPred::LinLe { terms, bound } => {
                    let mut idx_terms = Vec::with_capacity(terms.len());
                    for (a, c) in terms {
                        if *c == 0 || *a == Atom::Zero {
                            continue;
                        }
                        let Some(u) = self.atom_idx(a) else {
                            return false;
                        };
                        idx_terms.push((u, *c));
                    }
                    let Some((canon, crhs)) =
                        crate::simplex::try_canonicalize_lin_le(idx_terms, *bound)
                    else {
                        return false;
                    };
                    extra.push((canon, crhs));
                    true
                }
                _ => false,
            }
        };
        if !push_pred(&neg) {
            return false;
        }
        self.check_simplex_unsat(&extra)
    }

    /// Records targeted 2D stride / rectangle product bound `a * b <= rhs`.
    pub fn add_mul_le(&mut self, a: Atom<R>, b: Atom<R>, rhs: Atom<R>) {
        if self.unsat {
            return;
        }
        let (Some(ua), Some(ub), Some(ur)) = (
            self.ensure_atom(a),
            self.ensure_atom(b),
            self.ensure_atom(rhs),
        ) else {
            return;
        };
        let (x, y) = if ua <= ub { (ua, ub) } else { (ub, ua) };
        self.mul_le.insert((x, y, ur));
    }

    pub fn entails_mul_le(&self, a: &Atom<R>, b: &Atom<R>, rhs: &Atom<R>) -> bool {
        if self.unsat {
            return true;
        }
        let (Some(ua), Some(ub), Some(ur)) =
            (self.atom_idx(a), self.atom_idx(b), self.atom_idx(rhs))
        else {
            return false;
        };
        // Direct or monotone match: `a <= a2 && b <= b2 && a2 * b2 <= r2 <= rhs` (when nonneg).
        let (x, y) = if ua <= ub { (ua, ub) } else { (ub, ua) };
        if self.mul_le.contains(&(x, y, ur)) {
            return true;
        }
        for &(ma, mb, mr) in &self.mul_le {
            let r_ok = self.get(mr, ur).is_some_and(|d| d <= 0);
            if !r_ok {
                continue;
            }
            let direct = self.get(ua, ma).is_some_and(|d| d <= 0)
                && self.get(ub, mb).is_some_and(|d| d <= 0);
            let swapped = self.get(ua, mb).is_some_and(|d| d <= 0)
                && self.get(ub, ma).is_some_and(|d| d <= 0);
            if (direct || swapped) && self.is_nonneg(a) && self.is_nonneg(b) {
                return true;
            }
        }
        false
    }

    pub fn add_prod_eq(&mut self, target: Atom<R>, a: Atom<R>, b: Atom<R>) {
        if !self.unsat {
            self.prod_eq.insert(target, (a, b));
        }
    }

    pub fn find_prod_eq(&self, target: &Atom<R>) -> Option<(Atom<R>, Atom<R>)> {
        self.prod_eq.get(target).cloned()
    }

    /// Returns all capacity atoms `cap` such that `h * stride <= cap` is proved and `y < h` (`y <= h - 1`).
    /// Used by the 2D stride lemma: `0 <= y < h && 0 <= x < stride && h * stride <= cap => y * stride + x < cap`.
    pub fn find_mul_le_for_stride(&self, y: &Atom<R>, stride: &Atom<R>) -> Vec<Atom<R>> {
        let mut caps = Vec::new();
        let (Some(uy), Some(us)) = (self.atom_idx(y), self.atom_idx(stride)) else {
            return caps;
        };
        for &(ma, mb, mr) in &self.mul_le {
            let match_a =
                self.exact_diff(us, ma) == Some(0) && self.get(uy, mb).is_some_and(|d| d <= -1);
            let match_b =
                self.exact_diff(us, mb) == Some(0) && self.get(uy, ma).is_some_and(|d| d <= -1);
            if (match_a || match_b)
                && let Some(cap) = self.atoms.get(mr).cloned()
            {
                caps.push(cap);
            }
        }
        caps
    }
}
