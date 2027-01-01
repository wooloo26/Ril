use crate::{
    MAX_FM_PAIRS, RootId,
    euf::EufTable,
    graph::Dbm,
    path::{PathStep, Place},
    pred::{Atom, KeyConst, ProofAtom, ProofPred},
    simplex::{DualSimplex, SatResult, canonicalize_lin_le},
    tnum::Tnum,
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
                (KeyConst::F32(ba), KeyConst::F32(bb)) => {
                    let fa = f32::from_bits(*ba);
                    let fb = f32::from_bits(*bb);
                    !fa.is_nan() && !fb.is_nan() && fa == fb
                }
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
                (KeyConst::F32(ba), KeyConst::F32(bb)) => {
                    let fa = f32::from_bits(*ba);
                    let fb = f32::from_bits(*bb);
                    !fa.is_nan() && !fb.is_nan() && fa != fb
                }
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

    pub(crate) fn same_len_atom(a: &Atom<R>, b: &Atom<R>) -> bool {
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
            (Atom::Len(pa), Atom::Len(pb)) => strip_inner(pa) == strip_inner(pb),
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
        let entry = (container.clone(), key);
        if self.contains.insert(entry.clone()) {
            self.log_undo(|| crate::graph::trail::UndoEntry::ContainsInserted(entry));
        }
        // Distinct-key Map/Set cardinality lower bound: a greedy clique of pairwise-distinct
        // proven keys implies `len(container) >= clique.len()`.
        if let Some(len_a) = Self::len_atom_for_container(&container) {
            let keys: Vec<Atom<R>> = self
                .contains
                .iter()
                .filter(|(c, _)| Self::same_container_atom(c, &container))
                .map(|(_, k)| k.clone())
                .collect();
            if keys.len() >= 2 {
                let clique_len = EufTable::distinct_key_clique_len(&keys, |a, b| {
                    EufTable::distinct_const_keys(a, b) || self.atom_distinct_key(a, b)
                });
                if clique_len >= 2 {
                    self.add_le(Atom::Zero, len_a, -(clique_len as i128));
                }
            }
        }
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
        let entry = (container, key);
        if self.not_contains.insert(entry.clone()) {
            self.log_undo(|| crate::graph::trail::UndoEntry::NotContainsInserted(entry));
        }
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

    /// Sound update after `m[k] = v` / `Set::insert`.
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
        self.record_full_snapshot();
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
        self.record_full_snapshot();
        self.contains = keep.into_iter().collect();
        if seed_absent && let Some(rem) = key {
            self.add_not_contains(container.clone(), rem.clone());
        }
    }

    pub fn invalidate_container_clear(&mut self, container: &Atom<R>) {
        self.record_full_snapshot();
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
            let entry = (dst.clone(), k);
            if self.contains.insert(entry.clone()) {
                self.log_undo(|| crate::graph::trail::UndoEntry::ContainsInserted(entry));
            }
        }
        for k in new_out {
            let entry = (dst.clone(), k);
            if self.not_contains.insert(entry.clone()) {
                self.log_undo(|| crate::graph::trail::UndoEntry::NotContainsInserted(entry));
            }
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
        let prev = self.bool_facts.insert(atom.clone(), val);
        self.log_undo(|| crate::graph::trail::UndoEntry::BoolFact(atom, prev));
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

    pub fn add_is_tag(&mut self, target: Atom<R>, tag: impl Into<lang_source::symbol::Symbol>) {
        if self.unsat {
            return;
        }
        let tag = tag.into();
        if let Some(&existing) = self.tag_eq.get(&target) {
            if existing != tag {
                self.unsat = true;
            }
            return;
        }
        if self.tag_ne.contains(&(target.clone(), tag)) {
            self.unsat = true;
            return;
        }
        let prev = self.tag_eq.insert(target.clone(), tag);
        self.log_undo(|| crate::graph::trail::UndoEntry::TagEq(target, prev));
        if !self.unsat && !self.clauses.is_empty() {
            self.propagate_clauses();
        }
    }

    pub fn add_not_tag(&mut self, target: Atom<R>, tag: impl Into<lang_source::symbol::Symbol>) {
        if self.unsat {
            return;
        }
        let tag = tag.into();
        if self.tag_eq.get(&target).is_some_and(|&t| t == tag) {
            self.unsat = true;
            return;
        }
        let entry = (target, tag);
        if self.tag_ne.insert(entry.clone()) {
            self.log_undo(|| crate::graph::trail::UndoEntry::TagNeInserted(entry));
        }
        if !self.unsat && !self.clauses.is_empty() {
            self.propagate_clauses();
        }
    }

    /// Facts which may be exported to analyses that run after narrowing.
    pub fn known_tag(&self, atom: &Atom<R>) -> Option<lang_source::symbol::Symbol> {
        self.tag_eq.get(atom).copied()
    }

    pub fn excluded_tags<'a>(
        &'a self,
        atom: &'a Atom<R>,
    ) -> impl Iterator<Item = lang_source::symbol::Symbol> + 'a {
        self.tag_ne
            .iter()
            .filter_map(move |(subject, tag)| (atom == subject).then_some(*tag))
    }

    pub fn entails_is_tag(
        &self,
        target: &Atom<R>,
        tag: impl Into<lang_source::symbol::Symbol>,
    ) -> bool {
        if self.unsat {
            return true;
        }
        let tag = tag.into();
        self.tag_eq.get(target).is_some_and(|&t| t == tag)
    }

    pub fn entails_not_tag(
        &self,
        target: &Atom<R>,
        tag: impl Into<lang_source::symbol::Symbol>,
    ) -> bool {
        if self.unsat {
            return true;
        }
        let tag = tag.into();
        self.tag_eq.get(target).is_some_and(|&t| t != tag)
            || self.tag_ne.contains(&(target.clone(), tag))
    }

    pub fn copy_tag_facts(&mut self, dst: &Atom<R>, src: &Atom<R>) {
        if self.unsat || dst == src {
            return;
        }
        if let Some(&tag) = self.tag_eq.get(src) {
            self.add_is_tag(dst.clone(), tag);
        }
        let negs: Vec<lang_source::symbol::Symbol> = self
            .tag_ne
            .iter()
            .filter(|(t, _)| t == src)
            .map(|&(_, tag)| tag)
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
        let diff_entry = (ut, uhi, ulo, bonus);
        if self.diff_eq.insert(diff_entry) {
            self.log_undo(|| crate::graph::trail::UndoEntry::DiffEqInserted(diff_entry));
        }
        self.simplex_cache = None;
        let (x, y) = if ut <= ulo { (ut, ulo) } else { (ulo, ut) };
        let sum_entry = (x, y, uhi, bonus);
        if self.sum_le.insert(sum_entry) {
            self.log_undo(|| crate::graph::trail::UndoEntry::SumLeInserted(sum_entry));
        }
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
        let sum_entry = (x, y, uc, k);
        if self.sum_le.insert(sum_entry) {
            self.log_undo(|| crate::graph::trail::UndoEntry::SumLeInserted(sum_entry));
        }
        self.simplex_cache = None;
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
        let mut out = Vec::new();
        for &(sx, sy, sc, sk) in &self.sum_le {
            let Some(atom_c) = self.atoms.get(sc) else {
                continue;
            };
            // `sx + sy <= sc + sk`; if `ua - sx <= d1` and `ub - sy <= d2` (or swapped),
            // then `ua + ub <= sc + (sk + d1 + d2)`.
            let mut best: Option<i128> = None;
            for (d1, d2) in [
                (self.get(ua, sx), self.get(ub, sy)),
                (self.get(ua, sy), self.get(ub, sx)),
            ] {
                if let (Some(d1), Some(d2)) = (d1, d2)
                    && let Some(bound) = sk.checked_add(d1).and_then(|v| v.checked_add(d2))
                {
                    best = Some(best.map_or(bound, |prev| prev.min(bound)));
                }
            }
            if let Some(bound) = best {
                out.push((atom_c.clone(), bound));
            }
        }
        out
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
        self.add_lin_le_inner(terms, bound, true);
    }

    pub(crate) fn add_lin_le_inner(
        &mut self,
        terms: &[(Atom<R>, i128)],
        bound: i128,
        propagate: bool,
    ) {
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
                let sum_entry = (x, y, *c, rhs);
                if self.sum_le.insert(sum_entry) {
                    self.log_undo(|| crate::graph::trail::UndoEntry::SumLeInserted(sum_entry));
                }
            }
            _ => {}
        }
        let inserted = if !self.lin_le.contains(&(canon.clone(), rhs)) && self.lin_le.len() < 128 {
            self.lin_le.push((canon.clone(), rhs));
            true
        } else {
            false
        };
        self.simplex_cache = None;
        let mut sx = self.build_simplex();
        match sx.solve_lia() {
            SatResult::Unsat => {
                self.unsat = true;
            }
            SatResult::Sat => {
                // 1-pass O(nnz) row-interval bound tightening + bounded Nelson-Oppen feedback.
                let tightened = sx.tighten_bounds_pass();
                let mut fed_back = false;
                for (var, lo_opt, hi_opt) in tightened {
                    if var == 0 {
                        continue;
                    }
                    if let Some(lo) = lo_opt
                        && let Some(neg) = lo.checked_neg()
                        && self.get(0, var).is_none_or(|cur| neg < cur)
                    {
                        self.add_le_idx(0, var, neg);
                        fed_back = true;
                    }
                    if !self.unsat
                        && let Some(hi) = hi_opt
                        && self.get(var, 0).is_none_or(|cur| hi < cur)
                    {
                        self.add_le_idx(var, 0, hi);
                        fed_back = true;
                    }
                }
                if !self.unsat && inserted && canon.len() <= 4 {
                    // Bounded Nelson-Oppen equality/bound probes (<= 8 probes) on vars in `canon`.
                    let mut probes = 0usize;
                    let vars: Vec<usize> = canon.iter().map(|&(v, _)| v).collect();
                    for &v in &vars {
                        if probes >= 8 || self.unsat {
                            break;
                        }
                        if self.exact_diff(v, 0).is_some() {
                            continue;
                        }
                        // Probe if `v` is pinned to its current LP/LIA integer value.
                        if let (Some(lo), Some(hi)) = (sx.lower_int(v), sx.upper_int(v))
                            && lo == hi
                        {
                            if let Some(neg) = lo.checked_neg() {
                                self.add_le_idx(0, v, neg);
                            }
                            self.add_le_idx(v, 0, hi);
                            fed_back = true;
                            continue;
                        }
                        probes += 1;
                    }
                    // Probe pairwise equalities `u == v` among variables in `canon`.
                    'pairs: for i in 0..vars.len() {
                        for j in (i + 1)..vars.len() {
                            if probes >= 8 || self.unsat {
                                break 'pairs;
                            }
                            let (Some(&u), Some(&v)) = (vars.get(i), vars.get(j)) else {
                                continue;
                            };
                            if self.exact_diff(u, v).is_some() {
                                continue;
                            }
                            probes += 1;
                            let mut probe_le = sx.clone();
                            probe_le.add_le(&[(u, 1), (v, -1)], -1);
                            let u_ge_v = probe_le.solve_lia() == SatResult::Unsat;
                            if u_ge_v {
                                self.add_le_idx(v, u, 0);
                                fed_back = true;
                                if probes < 8 && !self.unsat {
                                    probes += 1;
                                    let mut probe_ge = sx.clone();
                                    probe_ge.add_le(&[(v, 1), (u, -1)], -1);
                                    if probe_ge.solve_lia() == SatResult::Unsat {
                                        self.add_le_idx(u, v, 0);
                                    }
                                }
                            }
                        }
                    }
                }
                if propagate
                    && !self.unsat
                    && fed_back
                    && !self.clauses.is_empty()
                    && !self.in_lin_clause_prop
                {
                    self.in_lin_clause_prop = true;
                    self.propagate_clauses();
                    self.in_lin_clause_prop = false;
                }
                if !self.unsat && !fed_back {
                    self.simplex_cache = Some(std::sync::Arc::new(sx));
                }
            }
            SatResult::Unknown => {}
        }
    }

    /// Records a Layer 2 general linear equality `Σ coeff_i * atom_i == bound` in a single Simplex solve.
    pub fn add_lin_eq(&mut self, terms: &[(Atom<R>, i128)], bound: i128) {
        if self.unsat {
            return;
        }
        let Some(neg_bound) = bound.checked_neg() else {
            self.add_lin_le(terms, bound);
            return;
        };
        let mut neg_terms = Vec::with_capacity(terms.len());
        for (a, c) in terms {
            let Some(nc) = c.checked_neg() else {
                self.add_lin_le(terms, bound);
                return;
            };
            neg_terms.push((a.clone(), nc));
        }
        let mut idx_pos = Vec::with_capacity(terms.len());
        for (atom, coeff) in terms {
            if *coeff == 0 || *atom == Atom::Zero {
                continue;
            }
            let Some(idx) = self.ensure_atom(atom.clone()) else {
                return;
            };
            idx_pos.push((idx, *coeff));
        }
        let Some((canon_pos, rhs_pos)) = crate::simplex::try_canonicalize_lin_le(idx_pos, bound)
        else {
            return;
        };
        if canon_pos.len() <= 2 {
            self.add_lin_le(terms, bound);
            self.add_lin_le(&neg_terms, neg_bound);
            return;
        }
        if !self.lin_le.contains(&(canon_pos.clone(), rhs_pos)) && self.lin_le.len() < 128 {
            self.lin_le.push((canon_pos, rhs_pos));
        }
        self.add_lin_le(&neg_terms, neg_bound);
    }

    /// Bounded LP-relaxation-only entailment check for `Σ coeff_i * atom_i <= bound` (no B&B).
    pub fn entails_lin_le_lp_capped(
        &self,
        terms: &[(Atom<R>, i128)],
        bound: i128,
        max_pivots: usize,
    ) -> bool {
        if self.unsat {
            return true;
        }
        if self.lin_le.is_empty() && self.sum_le.is_empty() && self.diff_eq.is_empty() {
            return false;
        }
        // Negate `Σ c_i x_i <= bound` => `Σ (-c_i) x_i <= -bound - 1`.
        let Some(neg_rhs) = bound.checked_neg().and_then(|v| v.checked_sub(1)) else {
            return false;
        };
        let mut idx_terms = Vec::with_capacity(terms.len());
        for (a, c) in terms {
            if *c == 0 || *a == Atom::Zero {
                continue;
            }
            let Some(u) = self.atom_idx(a) else {
                return false;
            };
            let Some(nc) = c.checked_neg() else {
                return false;
            };
            idx_terms.push((u, nc));
        }
        let Some((canon, crhs)) = crate::simplex::try_canonicalize_lin_le(idx_terms, neg_rhs)
        else {
            return false;
        };
        let mut sx = if let Some(cached) = &self.simplex_cache
            && cached.num_orig_vars() == self.n()
        {
            (**cached).clone()
        } else {
            self.build_simplex()
        };
        sx.add_le(&canon, crhs);
        sx.check_sat_lp_capped(max_pivots) == SatResult::Unsat
    }

    /// Mirrors newly discovered EUF atom equalities into Layer 1 DBM.
    pub(crate) fn mirror_euf_equalities(&mut self, pairs: Vec<(Atom<R>, Atom<R>)>) {
        let prev = self.in_euf_mirror;
        self.in_euf_mirror = true;
        for (a, b) in pairs {
            if self.unsat || a == b {
                continue;
            }
            match (&a, &b) {
                (Atom::KeyConst(KeyConst::Int(c)), other)
                | (other, Atom::KeyConst(KeyConst::Int(c)))
                    if !matches!(other, Atom::KeyConst(_)) =>
                {
                    let c = *c;
                    let other = other.clone();
                    self.add_eq(other, Atom::Zero, c);
                }
                (Atom::KeyConst(_), _) | (_, Atom::KeyConst(_)) => {}
                _ => {
                    if let (Some(u), Some(v)) = (self.ensure_atom(a), self.ensure_atom(b)) {
                        self.add_le_idx(u, v, 0);
                        self.add_le_idx(v, u, 0);
                    }
                }
            }
        }
        self.in_euf_mirror = prev;
    }

    /// Syncs exact `0`-difference DBM equalities for `atom` into `self.euf` before closure.
    fn sync_dbm_eq_into_euf(&mut self, atom: &Atom<R>) {
        if let Some(u) = self.atom_idx(atom) {
            let mut peers = Vec::new();
            for (v, other) in self.atoms.iter().enumerate() {
                if v != u && self.exact_diff(u, v) == Some(0) {
                    peers.push(other.clone());
                }
            }
            if !peers.is_empty() {
                self.record_euf_before_mut();
            }
            for peer in peers {
                let _ = self.euf.add_eq(atom.clone(), peer);
            }
        }
    }

    /// Layer 0 EUF congruence closure for pure function applications `res == def(args...)`.
    pub fn add_pure_app(&mut self, def: R, args: Vec<Atom<R>>, res: Atom<R>) {
        if self.unsat {
            return;
        }
        for a in &args {
            self.sync_dbm_eq_into_euf(a);
        }
        self.record_euf_before_mut();
        let discovered = self.euf.add_app(def, &args, res);
        self.mirror_euf_equalities(discovered);
    }

    /// Layer 0 McCarthy `Select`: records `res == place[idx]` and reduces across `Store` chains.
    pub fn add_select(&mut self, place: &Place<R>, idx: Atom<R>, res: Atom<R>) {
        if self.unsat {
            return;
        }
        self.sync_dbm_eq_into_euf(&idx);
        self.record_euf_before_mut();
        let mut euf = std::mem::take(&mut self.euf);
        let discovered = euf.add_select(place, idx, res, |a, b| {
            EufTable::distinct_const_keys(a, b) || self.atom_distinct_key(a, b)
        });
        self.euf = euf;
        self.mirror_euf_equalities(discovered);
    }

    /// Layer 0 McCarthy `Store`: records `place' = store(place, idx, val)`.
    pub fn add_store(&mut self, place: &Place<R>, idx: Atom<R>, val: Atom<R>) {
        if self.unsat {
            return;
        }
        self.sync_dbm_eq_into_euf(&idx);
        self.sync_dbm_eq_into_euf(&val);
        self.record_euf_before_mut();
        self.euf.add_store(place, idx, val);
    }

    /// Layer 0 McCarthy `Swap`: records `Array::swap(mut place, i, j)`.
    pub fn add_swap(&mut self, place: &Place<R>, i: Atom<R>, j: Atom<R>) {
        if self.unsat {
            return;
        }
        self.sync_dbm_eq_into_euf(&i);
        self.sync_dbm_eq_into_euf(&j);
        self.record_euf_before_mut();
        self.euf.add_swap(place, i, j);
    }

    /// Invalidates all prior `Select` facts on `place` by bumping its EUF array version.
    pub fn bump_arr_version(&mut self, place: &Place<R>) {
        if !self.euf.is_empty() {
            self.record_euf_before_mut();
            let _ = self.euf.bump_arr_ver(place);
        }
    }

    /// Checks whether `a == b` is proved in Layer 0 EUF.
    pub fn entails_euf_eq(&self, a: &Atom<R>, b: &Atom<R>) -> bool {
        if self.unsat {
            return true;
        }
        self.euf.entails_eq(a, b)
    }

    pub(crate) fn build_simplex(&self) -> DualSimplex {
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
        sx
    }

    /// Runs Layer 2 Dual Simplex + true LIA (root Gomory cuts + bounded B&B) over all active
    /// DiffGraph edges, `sum_le`, `diff_eq`, `lin_le`, and any extra constraints `extra_le`,
    /// reusing the CoW `simplex_cache` when valid.
    pub(crate) fn check_simplex_unsat(&self, extra_le: &[(Vec<(usize, i128)>, i128)]) -> bool {
        if extra_le.is_empty() && self.simplex_cache.is_some() {
            return false;
        }
        let mut sx = if let Some(cached) = &self.simplex_cache
            && cached.num_orig_vars() == self.n()
        {
            (**cached).clone()
        } else {
            self.build_simplex()
        };
        for (terms, rhs) in extra_le {
            sx.add_le(terms, *rhs);
        }
        sx.solve_lia() == SatResult::Unsat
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
        self.add_mul_le_n(&[a, b], rhs);
    }

    /// Records targeted ND stride / product bound `Π factors <= rhs` (`2 <= factors.len() <= 4`).
    pub fn add_mul_le_n(&mut self, factors: &[Atom<R>], rhs: Atom<R>) {
        if self.unsat || factors.len() < 2 || factors.len() > 4 {
            return;
        }
        let Some(ur) = self.ensure_atom(rhs) else {
            return;
        };
        let mut idxs = Vec::with_capacity(factors.len());
        for f in factors {
            let Some(u) = self.ensure_atom(f.clone()) else {
                return;
            };
            idxs.push(u);
        }
        idxs.sort_unstable();
        let entry = (idxs, ur);
        if self.mul_le.insert(entry.clone()) {
            self.log_undo(|| crate::graph::trail::UndoEntry::MulLeInserted(entry));
        }
    }

    pub fn entails_mul_le(&self, a: &Atom<R>, b: &Atom<R>, rhs: &Atom<R>) -> bool {
        self.entails_mul_le_n(&[a.clone(), b.clone()], rhs)
    }

    /// Returns a proven upper bound on `a * b` from recorded 2-factor `mul_le` facts
    /// when both `a` and `b` are provably non-negative.
    pub fn mul_le_ub(&self, a: &Atom<R>, b: &Atom<R>) -> Option<i128> {
        if self.unsat || self.mul_le.is_empty() {
            return None;
        }
        if !self.is_nonneg(a) || !self.is_nonneg(b) {
            return None;
        }
        let (Some(ua), Some(ub)) = (self.atom_idx(a), self.atom_idx(b)) else {
            return None;
        };
        let mut best: Option<i128> = None;
        for (mf, mr) in &self.mul_le {
            let [m0, m1] = mf.as_slice() else {
                continue;
            };
            let matched = (self.get(ua, *m0).is_some_and(|d| d <= 0)
                && self.get(ub, *m1).is_some_and(|d| d <= 0))
                || (self.get(ua, *m1).is_some_and(|d| d <= 0)
                    && self.get(ub, *m0).is_some_and(|d| d <= 0));
            if matched && let Some(cap_ub) = self.get(*mr, 0) {
                best = Some(best.map_or(cap_ub, |prev| prev.min(cap_ub)));
            }
        }
        best
    }

    /// Copies proven facts from `src.*` subtree onto `dst.*` subtree (used for CoW `derive` drafts).
    pub fn copy_place_subtree(&mut self, src: &Place<R>, dst: &Place<R>) {
        if self.unsat || src == dst {
            return;
        }
        let remap_place = |p: &Place<R>| -> Option<Place<R>> {
            if !p.extends(src) {
                return None;
            }
            let mut path = dst.path.clone();
            path.extend(p.path.iter().skip(src.path.len()).copied());
            Some(Place {
                root: dst.root,
                path,
            })
        };
        let val_pairs: Vec<(Atom<R>, Atom<R>)> = self
            .atoms
            .iter()
            .filter_map(|at| match at {
                Atom::Val(p) => remap_place(p).map(|np| (at.clone(), Atom::Val(np))),
                Atom::Len(p) => remap_place(p).map(|np| (at.clone(), Atom::Len(np))),
                _ => None,
            })
            .collect();
        for (old_a, new_a) in val_pairs {
            self.add_eq(new_a, old_a, 0);
            if self.unsat {
                return;
            }
        }
        let contains_copy: Vec<(Atom<R>, Atom<R>)> = self
            .contains
            .iter()
            .filter_map(|(c, k)| match c {
                Atom::Val(p) => remap_place(p).map(|np| (Atom::Val(np), k.clone())),
                _ => None,
            })
            .collect();
        for (c, k) in contains_copy {
            self.add_contains(c, k);
        }
        let not_contains_copy: Vec<(Atom<R>, Atom<R>)> = self
            .not_contains
            .iter()
            .filter_map(|(c, k)| match c {
                Atom::Val(p) => remap_place(p).map(|np| (Atom::Val(np), k.clone())),
                _ => None,
            })
            .collect();
        for (c, k) in not_contains_copy {
            self.add_not_contains(c, k);
        }
        let bool_copy: Vec<(Atom<R>, bool)> = self
            .bool_facts
            .iter()
            .filter_map(|(at, &v)| match at {
                Atom::Val(p) => remap_place(p).map(|np| (Atom::Val(np), v)),
                _ => None,
            })
            .collect();
        for (at, v) in bool_copy {
            self.add_bool_atom(at, v);
        }
        let tag_eq_copy: Vec<(Atom<R>, lang_source::symbol::Symbol)> = self
            .tag_eq
            .iter()
            .filter_map(|(at, tag)| match at {
                Atom::Val(p) => remap_place(p).map(|np| (Atom::Val(np), *tag)),
                _ => None,
            })
            .collect();
        for (at, tag) in tag_eq_copy {
            self.add_is_tag(at, tag);
        }
        let tag_ne_copy: Vec<(Atom<R>, lang_source::symbol::Symbol)> = self
            .tag_ne
            .iter()
            .filter_map(|(at, tag)| match at {
                Atom::Val(p) => remap_place(p).map(|np| (Atom::Val(np), *tag)),
                _ => None,
            })
            .collect();
        for (at, tag) in tag_ne_copy {
            self.add_not_tag(at, tag);
        }
        let tnum_copy: Vec<(Atom<R>, Tnum)> = self
            .tnum
            .iter()
            .filter_map(|(at, &t)| match at {
                Atom::Val(p) => remap_place(p).map(|np| (Atom::Val(np), t)),
                _ => None,
            })
            .collect();
        for (at, t) in tnum_copy {
            self.add_tnum(at, t);
        }
        let float_copy: Vec<(Atom<R>, crate::float_domain::FloatFacts)> = self
            .float_facts
            .iter()
            .filter_map(|(at, f)| match at {
                Atom::Val(p) => remap_place(p).map(|np| (Atom::Val(np), f.clone())),
                _ => None,
            })
            .collect();
        for (at, f) in float_copy {
            self.add_float_facts(at, f);
        }
        let foralls_copy: Vec<crate::ForallFact<R>> = self
            .foralls
            .iter()
            .filter_map(|f| {
                let np = remap_place(&f.container)?;
                let mut mapped_lo = f.lo.clone();
                if let Atom::Len(lp) = &f.lo
                    && let Some(nlp) = remap_place(lp)
                {
                    mapped_lo = Atom::Len(nlp);
                }
                let mut mapped_hi = f.hi.clone();
                if let Atom::Len(hp) = &f.hi
                    && let Some(nhp) = remap_place(hp)
                {
                    mapped_hi = Atom::Len(nhp);
                }
                Some(crate::ForallFact {
                    container: np,
                    lo: mapped_lo,
                    hi: mapped_hi,
                    pred: f.pred.clone(),
                })
            })
            .collect();
        for f in foralls_copy {
            self.add_forall(f.container, f.lo, f.hi, f.pred);
        }
    }

    /// Checks whether `Π factors <= rhs` is entailed (direct or monotone factor-by-factor match, `k <= 4`).
    pub fn entails_mul_le_n(&self, factors: &[Atom<R>], rhs: &Atom<R>) -> bool {
        if self.unsat {
            return true;
        }
        if factors.len() < 2 || factors.len() > 4 {
            return false;
        }
        let Some(ur) = self.atom_idx(rhs) else {
            return false;
        };
        let mut req = Vec::with_capacity(factors.len());
        for f in factors {
            let Some(u) = self.atom_idx(f) else {
                return false;
            };
            req.push(u);
        }
        let mut sorted = req.clone();
        sorted.sort_unstable();
        if self.mul_le.contains(&(sorted, ur)) {
            return true;
        }
        if !factors.iter().all(|f| self.is_nonneg(f)) {
            return false;
        }
        for (mf, mr) in &self.mul_le {
            if mf.len() != req.len() || !self.get(*mr, ur).is_some_and(|d| d <= 0) {
                continue;
            }
            if self.match_monotone_factors(&req, mf, 0, &mut [false; 4]) {
                return true;
            }
        }
        false
    }

    fn match_monotone_factors(
        &self,
        req: &[usize],
        mf: &[usize],
        pos: usize,
        used: &mut [bool; 4],
    ) -> bool {
        if pos == req.len() {
            return true;
        }
        let Some(&u) = req.get(pos) else {
            return false;
        };
        for (j, &m) in mf.iter().enumerate() {
            if let Some(slot) = used.get_mut(j)
                && !*slot
                && self.get(u, m).is_some_and(|d| d <= 0)
            {
                *slot = true;
                if self.match_monotone_factors(req, mf, pos + 1, used) {
                    return true;
                }
                if let Some(slot) = used.get_mut(j) {
                    *slot = false;
                }
            }
        }
        false
    }

    /// Expands an atom through `prod_eq` into flat factors (up to 4 factors, cycle-safe).
    pub fn expand_prod_factors(&self, atom: &Atom<R>, out: &mut Vec<Atom<R>>) {
        let mut visiting = Vec::with_capacity(4);
        self.expand_prod_factors_inner(atom, 0, &mut visiting, out);
    }

    fn expand_prod_factors_inner(
        &self,
        atom: &Atom<R>,
        depth: usize,
        visiting: &mut Vec<Atom<R>>,
        out: &mut Vec<Atom<R>>,
    ) {
        if out.len() >= 4 {
            return;
        }
        if depth < 4
            && !visiting.contains(atom)
            && let Some((a, b)) = self.prod_eq.get(atom)
            && out.len() + 2 <= 4
        {
            visiting.push(atom.clone());
            self.expand_prod_factors_inner(a, depth + 1, visiting, out);
            self.expand_prod_factors_inner(b, depth + 1, visiting, out);
            visiting.pop();
        } else {
            out.push(atom.clone());
        }
    }

    /// Records exact ND product equality `Π factors == rhs` (`2 <= factors.len() <= 4`).
    pub fn add_mul_eq(&mut self, factors: &[Atom<R>], rhs: Atom<R>) {
        if self.unsat || factors.len() < 2 || factors.len() > 4 {
            return;
        }
        // Check if all factors are exact constants -> bridge exact product into DBM.
        let mut exact_prod: Option<i128> = Some(1);
        for f in factors {
            exact_prod = exact_prod.and_then(|acc| self.exact(f).and_then(|c| acc.checked_mul(c)));
        }
        if let Some(p) = exact_prod {
            self.add_eq(rhs.clone(), Atom::Zero, p);
        }
        // Check congruence against any existing `prod_eq` with the same multiset of factors.
        if let [a, b] = factors {
            if let Some(existing) = self.find_prod_target(a, b) {
                self.add_eq(rhs.clone(), existing, 0);
            }
            self.add_prod_eq(rhs.clone(), a.clone(), b.clone());
        }
        self.add_mul_le_n(factors, rhs.clone());
        // Also record expanded factor chain when any factor is itself a known `prod_eq`.
        let mut flat = Vec::with_capacity(4);
        for f in factors {
            self.expand_prod_factors(f, &mut flat);
        }
        if flat.len() > factors.len() && flat.len() <= 4 {
            self.add_mul_le_n(&flat, rhs);
        }
    }

    fn entails_eq(&self, a: &Atom<R>, b: &Atom<R>, offset: i128) -> bool {
        self.entails_le(a, b, offset)
            && offset
                .checked_neg()
                .is_some_and(|neg| self.entails_le(b, a, neg))
    }

    /// Finds an existing atom `p` recorded as `prod_eq(p) == (a, b)` (mod DBM equality & commutativity).
    pub fn find_prod_target(&self, a: &Atom<R>, b: &Atom<R>) -> Option<Atom<R>> {
        for (target, (pa, pb)) in &self.prod_eq {
            let direct = self.entails_eq(a, pa, 0) && self.entails_eq(b, pb, 0);
            let swapped = self.entails_eq(a, pb, 0) && self.entails_eq(b, pa, 0);
            if direct || swapped {
                return Some(target.clone());
            }
        }
        None
    }

    /// Checks whether `Π factors == rhs` is entailed via constants or recorded `prod_eq` / equivalence.
    pub fn entails_mul_eq(&self, factors: &[Atom<R>], rhs: &Atom<R>) -> bool {
        if self.unsat {
            return true;
        }
        if factors.len() < 2 || factors.len() > 4 {
            return false;
        }
        // 1. Constant product check.
        let mut exact_prod: Option<i128> = Some(1);
        for f in factors {
            exact_prod = exact_prod.and_then(|acc| self.exact(f).and_then(|c| acc.checked_mul(c)));
        }
        if let Some(p) = exact_prod
            && self.entails_eq(rhs, &Atom::Zero, p)
        {
            return true;
        }
        // 2. Match any recorded `prod_eq` target equal to `rhs` (expanding up to 4 factors).
        for (target, (pa, pb)) in &self.prod_eq {
            if !self.entails_eq(target, rhs, 0) {
                continue;
            }
            if let [a, b] = factors
                && ((self.entails_eq(a, pa, 0) && self.entails_eq(b, pb, 0))
                    || (self.entails_eq(a, pb, 0) && self.entails_eq(b, pa, 0)))
            {
                return true;
            }
            let mut flat = Vec::with_capacity(4);
            self.expand_prod_factors(pa, &mut flat);
            self.expand_prod_factors(pb, &mut flat);
            if flat.len() == factors.len()
                && self.match_eq_factors(factors, &flat, 0, &mut [false; 4])
            {
                return true;
            }
        }
        // 3. Direct equality if `rhs` itself is in `mul_le` with matching exact factors AND an exact prod target exists.
        if let [a, b] = factors
            && let Some(p) = self.find_prod_target(a, b)
            && self.entails_eq(&p, rhs, 0)
        {
            return true;
        }
        false
    }

    fn match_eq_factors(
        &self,
        lhs: &[Atom<R>],
        rhs: &[Atom<R>],
        pos: usize,
        used: &mut [bool; 4],
    ) -> bool {
        if pos == lhs.len() {
            return true;
        }
        let Some(a) = lhs.get(pos) else {
            return false;
        };
        for (j, b) in rhs.iter().enumerate() {
            if let Some(slot) = used.get_mut(j)
                && !*slot
                && self.entails_eq(a, b, 0)
            {
                *slot = true;
                if self.match_eq_factors(lhs, rhs, pos + 1, used) {
                    return true;
                }
                if let Some(slot) = used.get_mut(j) {
                    *slot = false;
                }
            }
        }
        false
    }

    fn prod_eq_reaches(&self, start: &Atom<R>, goal: &Atom<R>, depth: usize) -> bool {
        if start == goal {
            return true;
        }
        if depth >= 4 {
            return false;
        }
        if let Some((a, b)) = self.prod_eq.get(start) {
            self.prod_eq_reaches(a, goal, depth + 1) || self.prod_eq_reaches(b, goal, depth + 1)
        } else {
            false
        }
    }

    pub fn add_prod_eq(&mut self, target: Atom<R>, a: Atom<R>, b: Atom<R>) {
        if self.unsat
            || target == a
            || target == b
            || self.prod_eq_reaches(&a, &target, 0)
            || self.prod_eq_reaches(&b, &target, 0)
        {
            return;
        }
        let prev = self.prod_eq.insert(target.clone(), (a.clone(), b.clone()));
        self.log_undo(|| crate::graph::trail::UndoEntry::ProdEq(target.clone(), prev));
        // Also expand ND product chains (e.g. `(d * r) * c` -> `mul_le([d, r, c], target)`).
        if self.is_nonneg(&a) && self.is_nonneg(&b) {
            self.add_mul_le_n(&[a.clone(), b.clone()], target.clone());
            let mut flat = Vec::with_capacity(4);
            self.expand_prod_factors(&a, &mut flat);
            self.expand_prod_factors(&b, &mut flat);
            if flat.len() > 2 && flat.len() <= 4 && flat.iter().all(|f| self.is_nonneg(f)) {
                self.add_mul_le_n(&flat, target);
            }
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
        for (mf, mr) in &self.mul_le {
            if let [ma, mb] = mf.as_slice() {
                let match_a = self.exact_diff(us, *ma) == Some(0)
                    && self.get(uy, *mb).is_some_and(|d| d <= -1);
                let match_b = self.exact_diff(us, *mb) == Some(0)
                    && self.get(uy, *ma).is_some_and(|d| d <= -1);
                if (match_a || match_b)
                    && let Some(cap) = self.atoms.get(*mr).cloned()
                {
                    caps.push(cap);
                }
            }
        }
        caps
    }

    /// Inductive ND stride step (`k = 3..=4`): given `target == y * stride + off` with `0 <= y` and `0 <= off < stride`,
    /// if `mul_le` contains `[f_0, ..., f_{k-1}] <= cap` (`k >= 3`) where `stride == f_s` and `y < f_h`,
    /// introduces/reuses `p_hs == f_h * stride`, asserts `target < p_hs`, and records `[p_hs, remaining...] <= cap`!
    pub fn apply_nd_stride_step(&mut self, target: &Atom<R>, y: &Atom<R>, stride: &Atom<R>) {
        if self.unsat {
            return;
        }
        let (Some(uy), Some(us)) = (self.atom_idx(y), self.atom_idx(stride)) else {
            return;
        };
        struct NdStrideStep<R> {
            fh: Atom<R>,
            fs: Atom<R>,
            rem: Vec<Atom<R>>,
            cap: Atom<R>,
        }
        let mut steps: Vec<NdStrideStep<R>> = Vec::new();
        for (mf, mr) in &self.mul_le {
            if mf.len() < 3 {
                continue;
            }
            let Some(cap) = self.atoms.get(*mr).cloned() else {
                continue;
            };
            let mut s_idx = None;
            for (i, &fi) in mf.iter().enumerate() {
                if self.exact_diff(us, fi) == Some(0) {
                    s_idx = Some(i);
                    break;
                }
            }
            let Some(si) = s_idx else {
                continue;
            };
            let mut h_idx = None;
            for (i, &fi) in mf.iter().enumerate() {
                if i != si && self.get(uy, fi).is_some_and(|d| d <= -1) {
                    h_idx = Some(i);
                    break;
                }
            }
            let Some(hi) = h_idx else {
                continue;
            };
            let Some(fh) = mf.get(hi).and_then(|&idx| self.atoms.get(idx)).cloned() else {
                continue;
            };
            let Some(fs) = mf.get(si).and_then(|&idx| self.atoms.get(idx)).cloned() else {
                continue;
            };
            let mut rem = Vec::with_capacity(mf.len() - 1);
            for (i, &fi) in mf.iter().enumerate() {
                if i != si
                    && i != hi
                    && let Some(at) = self.atoms.get(fi).cloned()
                {
                    rem.push(at);
                }
            }
            steps.push(NdStrideStep { fh, fs, rem, cap });
            if steps.len() >= 4 {
                break;
            }
        }
        for NdStrideStep {
            fh,
            fs,
            mut rem,
            cap,
        } in steps
        {
            let p_hs = self
                .find_prod_target(&fh, &fs)
                .unwrap_or_else(|| self.fresh_temp());
            self.add_le(Atom::Zero, p_hs.clone(), 0);
            self.add_le(target.clone(), p_hs.clone(), -1);
            let prev = self.prod_eq.insert(p_hs.clone(), (fh, fs));
            self.log_undo(|| crate::graph::trail::UndoEntry::ProdEq(p_hs.clone(), prev));
            rem.push(p_hs);
            self.add_mul_le_n(&rem, cap);
        }
    }

    /// Returns the refined `Tnum` known-bits abstraction for `atom` (combining stored `tnum`,
    /// current DBM `[lb, ub]` bounds, and exact-offset DBM neighbors `atom == other + uv`).
    pub fn tnum_of(&self, atom: &Atom<R>) -> Tnum {
        if *atom == Atom::Zero {
            return Tnum::from_const(0);
        }
        let base = self.tnum.get(atom).copied().unwrap_or_else(Tnum::any);
        let range = Tnum::from_range(self.lb(atom), self.ub(atom));
        let mut best = base.meet(range).unwrap_or(base);
        if !self.tnum.is_empty()
            && let Some(u) = self.atom_idx(atom)
        {
            // Resolve every exact alias in one traversal for a batch of
            // known-bit facts. Preserve the existing order of the meets.
            let offsets = (self.tnum.len() > 1).then(|| self.exact_offsets_from(u));
            for (other, &t_other) in &self.tnum {
                if other == atom {
                    continue;
                }
                let Some(v) = self.atom_idx(other) else {
                    continue;
                };
                let difference = match &offsets {
                    Some(offsets) => offsets(v),
                    None => self.exact_diff(u, v),
                };
                if let Some(uv) = difference {
                    let shifted = if uv == 0 {
                        t_other
                    } else {
                        t_other.add(Tnum::from_const(uv))
                    };
                    if let Some(m) = best.meet(shifted) {
                        best = m;
                    }
                }
            }
        }
        best
    }

    /// Records a known-bits (`Tnum`) fact on `atom`, meeting with any existing bits/bounds,
    /// marking `unsat` on contradiction, and bridging derived bounds back to Layer 1 DBM.
    pub fn add_tnum(&mut self, atom: Atom<R>, t: Tnum) {
        if self.unsat {
            return;
        }
        if atom == Atom::Zero {
            if t.meet(Tnum::from_const(0)).is_none() {
                self.unsat = true;
            }
            return;
        }
        let existing = self.tnum.get(&atom).copied().unwrap_or_else(Tnum::any);
        let range = Tnum::from_range(self.lb(&atom), self.ub(&atom));
        let Some(merged) = existing.meet(range).and_then(|m| m.meet(t)) else {
            self.unsat = true;
            return;
        };
        if !merged.is_top() {
            let prev = self.tnum.insert(atom.clone(), merged);
            self.log_undo(|| crate::graph::trail::UndoEntry::Tnum(atom.clone(), prev));
        }
        if let Some(c) = merged.exact_i128() {
            self.add_eq(atom, Atom::Zero, c);
            return;
        }
        if let Some(lb) = merged.lb_i128()
            && let Some(neg) = lb.checked_neg()
        {
            self.add_le(Atom::Zero, atom.clone(), neg);
        }
        if let Some(ub) = merged.ub_i128() {
            self.add_le(atom.clone(), Atom::Zero, ub);
        }
        if merged.is_nonzero() {
            self.add_ne(atom.clone(), Atom::Zero, 0);
        }
        // Snap existing DBM `lb`/`ub` past endpoints excluded by known bits (e.g. `n >= 1` + even => `n >= 2`).
        for _ in 0..4 {
            if let Some(lo) = self.lb(&atom)
                && merged.meet(Tnum::from_const(lo)).is_none()
                && let Some(next_lo) = lo.checked_add(1)
                && let Some(neg) = next_lo.checked_neg()
            {
                self.add_le(Atom::Zero, atom.clone(), neg);
                if self.unsat {
                    return;
                }
            } else {
                break;
            }
        }
        for _ in 0..4 {
            if let Some(hi) = self.ub(&atom)
                && merged.meet(Tnum::from_const(hi)).is_none()
                && let Some(next_hi) = hi.checked_sub(1)
            {
                self.add_le(atom.clone(), Atom::Zero, next_hi);
                if self.unsat {
                    return;
                }
            } else {
                break;
            }
        }
    }

    /// Checks whether a newly tightened DBM bound on vertex `idx` contradicts its stored `Tnum`.
    /// Must stay strictly non-recursive (never re-enters `add_le_idx`) to prevent stack overflow
    /// on wide bit-masked gaps over arbitrary-precision integers.
    pub(crate) fn check_tnum_consistency_idx(&mut self, idx: usize) {
        let Some(atom) = self.atoms.get(idx).cloned() else {
            return;
        };
        let Some(&stored) = self.tnum.get(&atom) else {
            return;
        };
        let range = Tnum::from_range(self.lb(&atom), self.ub(&atom));
        match stored.meet(range) {
            None => {
                self.unsat = true;
            }
            Some(refined) => {
                if refined != stored {
                    let prev = self.tnum.insert(atom.clone(), refined);
                    self.log_undo(|| crate::graph::trail::UndoEntry::Tnum(atom, prev));
                }
            }
        }
    }

    // -------------------------------------------------------------------------
    // Quantified Container Element Facts (`ForallFact`, Track 3D)
    // -------------------------------------------------------------------------

    pub fn add_forall(
        &mut self,
        container: Place<R>,
        lo: Atom<R>,
        hi: Atom<R>,
        pred: ProofPred<Atom<R>>,
    ) {
        if self.unsat || self.foralls.len() >= crate::MAX_FORALLS {
            return;
        }
        let fact = crate::ForallFact {
            container,
            lo,
            hi,
            pred,
        };
        if !self.foralls.contains(&fact) {
            self.foralls.push(fact);
        }
    }

    pub fn substitute_quant_pred(
        pred: &ProofPred<Atom<R>>,
        elem: &Atom<R>,
        idx: Option<&Atom<R>>,
    ) -> Option<ProofPred<Atom<R>>> {
        pred.map_atoms(&mut |a| match a {
            Atom::QuantElem => Some(elem.clone()),
            Atom::QuantIdx => idx.cloned(),
            other => Some(other.clone()),
        })
    }

    pub fn instantiate_foralls_at(
        &mut self,
        container: &Place<R>,
        idx: &Atom<R>,
        target: &Atom<R>,
    ) {
        if self.unsat || self.foralls.is_empty() {
            return;
        }
        let matching: Vec<crate::ForallFact<R>> = self
            .foralls
            .iter()
            .filter(|f| &f.container == container)
            .cloned()
            .collect();
        for f in matching {
            if self.entails_le(&f.lo, idx, 0)
                && self.entails_le(idx, &f.hi, -1)
                && let Some(inst) = Self::substitute_quant_pred(&f.pred, target, Some(idx))
            {
                self.assume(&inst);
                if self.unsat {
                    return;
                }
            }
        }
    }

    pub fn entails_forall(
        &self,
        container: &Place<R>,
        lo: &Atom<R>,
        hi: &Atom<R>,
        pred: &ProofPred<Atom<R>>,
    ) -> bool {
        if self.unsat {
            return true;
        }
        // Vacuously true on empty range (`hi <= lo`, e.g. `Len(xs) == 0`).
        if self.entails_le(hi, lo, 0) {
            return true;
        }
        for f in &self.foralls {
            if &f.container != container {
                continue;
            }
            if self.entails_le(&f.lo, lo, 0) && self.entails_le(hi, &f.hi, 0) {
                if &f.pred == pred {
                    return true;
                }
                let mut check = self.clone();
                check.assume(&f.pred);
                if check.entails(pred) {
                    return true;
                }
            }
        }
        false
    }

    /// Atomically updates `ForallFact`s on `Array::push(mut xs, v)` AND bumps `Len(xs)` by 1,
    /// preserving all surviving `ForallFact`s across the `assign_via_temp` length update.
    pub fn bump_len_and_update_foralls_on_push(
        &mut self,
        container: &Place<R>,
        val: Option<&Atom<R>>,
    ) {
        let len_atom = Atom::Len(container.clone());
        if !self.unsat && !self.foralls.is_empty() {
            self.record_foralls_before_mut();
            let old = std::mem::take(&mut self.foralls);
            let mut surviving_for_container = Vec::new();
            let mut other_foralls = Vec::new();
            for f in old {
                if &f.container != container {
                    other_foralls.push(f);
                    continue;
                }
                if f.hi == len_atom {
                    let val_ok = val.is_some_and(|v| {
                        Self::substitute_quant_pred(&f.pred, v, Some(&len_atom))
                            .is_some_and(|p| self.entails(&p))
                    });
                    if val_ok {
                        surviving_for_container.push(f);
                    }
                } else if self.entails_le(&f.hi, &len_atom, 0) {
                    surviving_for_container.push(f);
                }
            }
            self.foralls = other_foralls;
            self.assign_via_temp(len_atom.clone(), |d, t| {
                d.add_eq(t.clone(), len_atom, 1);
            });
            for f in surviving_for_container {
                self.add_forall(f.container, f.lo, f.hi, f.pred);
            }
        } else {
            self.assign_via_temp(len_atom.clone(), |d, t| {
                d.add_eq(t.clone(), len_atom, 1);
            });
        }
    }

    /// Update `ForallFact`s on `Array::push(mut xs, v)` BEFORE `Len(xs)` is incremented by 1.
    pub fn on_array_push_foralls(
        &mut self,
        container: &Place<R>,
        old_len: &Atom<R>,
        val: Option<&Atom<R>>,
    ) {
        if self.unsat || self.foralls.is_empty() {
            return;
        }
        let len_atom = Atom::Len(container.clone());
        self.record_foralls_before_mut();
        let old = std::mem::take(&mut self.foralls);
        let mut kept = Vec::with_capacity(old.len());
        for f in old {
            if &f.container != container {
                kept.push(f);
                continue;
            }
            if f.hi == len_atom || &f.hi == old_len {
                let val_ok = val.is_some_and(|v| {
                    Self::substitute_quant_pred(&f.pred, v, Some(old_len))
                        .is_some_and(|p| self.entails(&p))
                });
                if val_ok {
                    kept.push(crate::ForallFact {
                        container: f.container,
                        lo: f.lo,
                        hi: len_atom.clone(),
                        pred: f.pred,
                    });
                } else if f.hi != len_atom {
                    // Range did not track live `Len(container)` — prefix `[lo, old_len)` still holds.
                    kept.push(f);
                }
            } else {
                // Static/fixed upper bound `f.hi <= old_len` is unaffected by appending at `old_len`.
                if self.entails_le(&f.hi, old_len, 0) {
                    kept.push(f);
                }
            }
        }
        self.foralls = kept;
    }

    /// Update `ForallFact`s on `xs[idx] = val`.
    pub fn on_array_store_foralls(
        &mut self,
        container: &Place<R>,
        idx: Option<&Atom<R>>,
        val: Option<&Atom<R>>,
    ) {
        if self.unsat || self.foralls.is_empty() {
            return;
        }
        self.record_foralls_before_mut();
        let old = std::mem::take(&mut self.foralls);
        let mut kept = Vec::with_capacity(old.len());
        for f in old {
            if &f.container != container {
                kept.push(f);
                continue;
            }
            let outside =
                idx.is_some_and(|i| self.entails_le(i, &f.lo, -1) || self.entails_le(&f.hi, i, 0));
            let val_ok = outside
                || val.is_some_and(|v| {
                    Self::substitute_quant_pred(&f.pred, v, idx).is_some_and(|p| self.entails(&p))
                });
            if val_ok {
                kept.push(f);
            }
        }
        self.foralls = kept;
    }

    /// Update `ForallFact`s on permutation operations (`swap`, `reverse`, `sort`, `sort_by`).
    pub fn on_array_permutation_foralls(&mut self, container: &Place<R>) {
        if self.unsat || self.foralls.is_empty() {
            return;
        }
        self.record_foralls_before_mut();
        self.foralls.retain(|f| {
            &f.container != container || !f.pred.any_atom(&mut |a| matches!(a, Atom::QuantIdx))
        });
    }
}
