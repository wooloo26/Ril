use crate::{
    MAX_FLOAT_RELS, RootId,
    graph::Dbm,
    pred::{Atom, FloatConstraint, KeyConst, ProofAtom},
};

/// Isolated IEEE-754 `f64` classification and constant-interval abstract domain per atom.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct FloatFacts {
    pub non_nan: bool,
    pub finite: bool,
    pub non_zero: bool,
    pub is_nan: bool,
    pub not_finite: bool,
    pub lo: Option<(f64, bool)>,
    pub hi: Option<(f64, bool)>,
}

impl FloatFacts {
    fn is_unsat(&self) -> bool {
        if self.is_nan && (self.non_nan || self.finite) {
            return true;
        }
        if self.not_finite
            && (self.finite
                || (self.lo.is_some_and(|(l, _)| l.is_finite())
                    && self.hi.is_some_and(|(h, _)| h.is_finite())))
        {
            return true;
        }
        if let (Some((l, li)), Some((h, hi))) = (self.lo, self.hi) {
            if l > h || (l == h && (!li || !hi)) {
                return true;
            }
            if l == 0.0 && h == 0.0 && self.non_zero {
                return true;
            }
        }
        false
    }

    fn apply(&mut self, c: FloatConstraint, rhs_val: Option<f64>) {
        match c {
            FloatConstraint::NonNaN => {
                self.non_nan = true;
            }
            FloatConstraint::Finite => {
                self.finite = true;
                self.non_nan = true;
            }
            FloatConstraint::NonZero => {
                self.non_nan = true;
                self.non_zero = true;
            }
            FloatConstraint::Ge => {
                let Some(v) = rhs_val else {
                    return;
                };
                if !v.is_nan() {
                    self.non_nan = true;
                    if v > 0.0 {
                        self.non_zero = true;
                    }
                    self.lo = Some(match self.lo {
                        None => (v, true),
                        Some((cur, _)) if v > cur => (v, true),
                        Some((cur, ci)) if v == cur => (cur, ci),
                        Some(other) => other,
                    });
                }
            }
            FloatConstraint::Gt => {
                let Some(v) = rhs_val else {
                    return;
                };
                if !v.is_nan() {
                    self.non_nan = true;
                    if v >= 0.0 {
                        self.non_zero = true;
                    }
                    self.lo = Some(match self.lo {
                        None => (v, false),
                        Some((cur, _)) if v >= cur => (v, false),
                        Some(other) => other,
                    });
                }
            }
            FloatConstraint::Le => {
                let Some(v) = rhs_val else {
                    return;
                };
                if !v.is_nan() {
                    self.non_nan = true;
                    if v < 0.0 {
                        self.non_zero = true;
                    }
                    self.hi = Some(match self.hi {
                        None => (v, true),
                        Some((cur, _)) if v < cur => (v, true),
                        Some((cur, ci)) if v == cur => (cur, ci),
                        Some(other) => other,
                    });
                }
            }
            FloatConstraint::Lt => {
                let Some(v) = rhs_val else {
                    return;
                };
                if !v.is_nan() {
                    self.non_nan = true;
                    if v <= 0.0 {
                        self.non_zero = true;
                    }
                    self.hi = Some(match self.hi {
                        None => (v, false),
                        Some((cur, _)) if v <= cur => (v, false),
                        Some(other) => other,
                    });
                }
            }
        }
    }

    fn entails(&self, c: FloatConstraint, rhs_val: Option<f64>) -> bool {
        match c {
            FloatConstraint::NonNaN => self.non_nan || self.finite,
            FloatConstraint::Finite => {
                self.finite
                    || (self.lo.is_some_and(|(l, _)| l.is_finite())
                        && self.hi.is_some_and(|(h, _)| h.is_finite()))
            }
            FloatConstraint::NonZero => self.non_zero,
            FloatConstraint::Ge => rhs_val.is_some_and(|v| self.lo.is_some_and(|(l, _)| l >= v)),
            FloatConstraint::Gt => {
                rhs_val.is_some_and(|v| self.lo.is_some_and(|(l, inc)| l > v || (l == v && !inc)))
            }
            FloatConstraint::Le => rhs_val.is_some_and(|v| self.hi.is_some_and(|(h, _)| h <= v)),
            FloatConstraint::Lt => {
                rhs_val.is_some_and(|v| self.hi.is_some_and(|(h, inc)| h < v || (h == v && !inc)))
            }
        }
    }

    pub(crate) fn join(a: &Self, b: &Self) -> Self {
        let lo = match (a.lo, b.lo) {
            (Some((la, ia)), Some((lb, ib))) => {
                if la < lb {
                    Some((la, ia))
                } else if lb < la {
                    Some((lb, ib))
                } else {
                    Some((la, ia || ib))
                }
            }
            _ => None,
        };
        let hi = match (a.hi, b.hi) {
            (Some((ha, ia)), Some((hb, ib))) => {
                if ha > hb {
                    Some((ha, ia))
                } else if hb > ha {
                    Some((hb, ib))
                } else {
                    Some((ha, ia || ib))
                }
            }
            _ => None,
        };
        Self {
            non_nan: a.non_nan && b.non_nan,
            finite: a.finite && b.finite,
            non_zero: a.non_zero && b.non_zero,
            is_nan: a.is_nan && b.is_nan,
            not_finite: a.not_finite && b.not_finite,
            lo,
            hi,
        }
    }
}

impl<R: RootId> Dbm<R> {
    pub(crate) fn resolve_float_const(&self, atom: &Atom<R>) -> Option<f64> {
        match atom {
            Atom::KeyConst(KeyConst::F64(bits))
            | Atom::Proof(ProofAtom::Const(KeyConst::F64(bits))) => Some(f64::from_bits(*bits)),
            _ => {
                let f = self.float_facts.get(atom)?;
                if let (Some((l, true)), Some((h, true))) = (f.lo, f.hi)
                    && l == h
                {
                    Some(l)
                } else {
                    None
                }
            }
        }
    }

    pub fn add_float_bound(
        &mut self,
        atom: Atom<R>,
        constraint: FloatConstraint,
        rhs: Option<&Atom<R>>,
        negated: bool,
    ) {
        if self.unsat {
            return;
        }
        let rhs_val = rhs.and_then(|r| self.resolve_float_const(r));
        if negated {
            if self.entails_float_bound(&atom, constraint, rhs, false) {
                self.unsat = true;
                return;
            }
            match constraint {
                FloatConstraint::NonNaN => {
                    let entry = self.float_facts.entry(atom).or_default();
                    entry.is_nan = true;
                    entry.not_finite = true;
                    if entry.is_unsat() {
                        self.unsat = true;
                    }
                    return;
                }
                FloatConstraint::Finite => {
                    let entry = self.float_facts.entry(atom).or_default();
                    entry.not_finite = true;
                    if entry.is_unsat() {
                        self.unsat = true;
                    }
                    return;
                }
                _ => {}
            }
            // Sound IEEE-754 negation flip ONLY when both operands are known NonNaN.
            let lhs_non_nan = self.entails_float_bound(&atom, FloatConstraint::NonNaN, None, false);
            let rhs_non_nan = rhs_val.is_some_and(|v| !v.is_nan())
                || rhs.is_some_and(|r| {
                    self.entails_float_bound(r, FloatConstraint::NonNaN, None, false)
                });
            if lhs_non_nan && rhs_non_nan {
                let flipped = match constraint {
                    FloatConstraint::Lt => Some(FloatConstraint::Ge),
                    FloatConstraint::Le => Some(FloatConstraint::Gt),
                    FloatConstraint::Gt => Some(FloatConstraint::Le),
                    FloatConstraint::Ge => Some(FloatConstraint::Lt),
                    _ => None,
                };
                if let Some(fc) = flipped {
                    self.add_float_bound(atom, fc, rhs, false);
                }
            }
            return;
        }
        let entry = self.float_facts.entry(atom.clone()).or_default();
        entry.apply(constraint, rhs_val);
        if entry.is_unsat() {
            self.unsat = true;
            return;
        }
        // Propagate newly acquired constant interval endpoints along existing relational edges.
        if rhs_val.is_some() && !self.float_rel.is_empty() {
            let cur_lo = self.float_facts.get(&atom).and_then(|f| f.lo);
            let cur_hi = self.float_facts.get(&atom).and_then(|f| f.hi);
            let rels: Vec<(Atom<R>, Atom<R>, bool)> = self.float_rel.iter().cloned().collect();
            for (a, b, strict) in rels {
                if a == atom
                    && let Some((l, l_inc)) = cur_lo
                {
                    let target = self.float_facts.entry(b).or_default();
                    target.apply(
                        if l_inc && !strict {
                            FloatConstraint::Ge
                        } else {
                            FloatConstraint::Gt
                        },
                        Some(l),
                    );
                    if target.is_unsat() {
                        self.unsat = true;
                        return;
                    }
                } else if b == atom
                    && let Some((h, h_inc)) = cur_hi
                {
                    let target = self.float_facts.entry(a).or_default();
                    target.apply(
                        if h_inc && !strict {
                            FloatConstraint::Le
                        } else {
                            FloatConstraint::Lt
                        },
                        Some(h),
                    );
                    if target.is_unsat() {
                        self.unsat = true;
                        return;
                    }
                }
            }
        }
        // Relational float ordering `lo <= hi` / `lo < hi` between two symbolic float atoms.
        if let Some(rhs_atom) = rhs
            && rhs_val.is_none()
            && matches!(
                constraint,
                FloatConstraint::Le
                    | FloatConstraint::Lt
                    | FloatConstraint::Ge
                    | FloatConstraint::Gt
            )
        {
            self.float_facts
                .entry(rhs_atom.clone())
                .or_default()
                .apply(FloatConstraint::NonNaN, None);
            let (lo_a, hi_a, strict) = match constraint {
                FloatConstraint::Le => (atom, rhs_atom.clone(), false),
                FloatConstraint::Lt => (atom, rhs_atom.clone(), true),
                FloatConstraint::Ge => (rhs_atom.clone(), atom, false),
                FloatConstraint::Gt => (rhs_atom.clone(), atom, true),
                _ => return,
            };
            self.add_float_rel_edge(lo_a, hi_a, strict);
        }
        if !self.unsat && !self.clauses.is_empty() {
            self.propagate_clauses();
        }
    }

    fn add_float_rel_edge(&mut self, lo: Atom<R>, hi: Atom<R>, strict: bool) {
        if self.unsat {
            return;
        }
        if lo == hi {
            if strict {
                self.unsat = true;
            }
            return;
        }
        if self.float_rel.contains(&(hi.clone(), lo.clone(), true))
            || (strict && self.float_rel.contains(&(hi.clone(), lo.clone(), false)))
        {
            self.unsat = true;
            return;
        }
        // Propagate constant interval endpoints across `lo <= hi` / `lo < hi`.
        if let Some((l, l_inc)) = self.float_facts.get(&lo).and_then(|f| f.lo) {
            let entry = self.float_facts.entry(hi.clone()).or_default();
            entry.apply(
                if l_inc && !strict {
                    FloatConstraint::Ge
                } else {
                    FloatConstraint::Gt
                },
                Some(l),
            );
            if entry.is_unsat() {
                self.unsat = true;
                return;
            }
        }
        if let Some((h, h_inc)) = self.float_facts.get(&hi).and_then(|f| f.hi) {
            let entry = self.float_facts.entry(lo.clone()).or_default();
            entry.apply(
                if h_inc && !strict {
                    FloatConstraint::Le
                } else {
                    FloatConstraint::Lt
                },
                Some(h),
            );
            if entry.is_unsat() {
                self.unsat = true;
                return;
            }
        }
        if self.float_rel.len() >= MAX_FLOAT_RELS {
            return;
        }
        if !self.float_rel.insert((lo.clone(), hi.clone(), strict)) {
            return;
        }
        // Bounded 1-step transitive closure (`x <= lo <= hi` and `lo <= hi <= y`).
        let mut derived = Vec::new();
        for (a, b, s) in &self.float_rel {
            if b == &lo && a != &hi {
                derived.push((a.clone(), hi.clone(), *s || strict));
            }
            if a == &hi && b != &lo {
                derived.push((lo.clone(), b.clone(), strict || *s));
            }
        }
        for (a, b, s) in derived {
            if self.float_rel.len() >= MAX_FLOAT_RELS || self.unsat {
                break;
            }
            if self.float_rel.contains(&(b.clone(), a.clone(), true))
                || (s && self.float_rel.contains(&(b.clone(), a.clone(), false)))
            {
                self.unsat = true;
                return;
            }
            self.float_rel.insert((a, b, s));
        }
    }

    pub fn entails_float_bound(
        &self,
        atom: &Atom<R>,
        constraint: FloatConstraint,
        rhs: Option<&Atom<R>>,
        negated: bool,
    ) -> bool {
        if self.unsat {
            return true;
        }
        if negated {
            if let Atom::KeyConst(KeyConst::F64(bits))
            | Atom::Proof(ProofAtom::Const(KeyConst::F64(bits))) = atom
            {
                let v = f64::from_bits(*bits);
                return match constraint {
                    FloatConstraint::NonNaN => v.is_nan(),
                    FloatConstraint::Finite => !v.is_finite(),
                    FloatConstraint::NonZero => v.is_nan() || v == 0.0,
                    _ => false,
                };
            }
            return self
                .float_facts
                .get(atom)
                .is_some_and(|f| match constraint {
                    FloatConstraint::NonNaN => f.is_nan,
                    FloatConstraint::Finite => f.not_finite || f.is_nan,
                    _ => false,
                });
        }
        let rhs_val = rhs.and_then(|r| self.resolve_float_const(r));
        if let Atom::KeyConst(KeyConst::F64(bits))
        | Atom::Proof(ProofAtom::Const(KeyConst::F64(bits))) = atom
        {
            let v = f64::from_bits(*bits);
            return match constraint {
                FloatConstraint::NonNaN => !v.is_nan(),
                FloatConstraint::Finite => v.is_finite(),
                FloatConstraint::NonZero => !v.is_nan() && v != 0.0,
                FloatConstraint::Ge => rhs_val.is_some_and(|r| v >= r),
                FloatConstraint::Gt => rhs_val.is_some_and(|r| v > r),
                FloatConstraint::Le => rhs_val.is_some_and(|r| v <= r),
                FloatConstraint::Lt => rhs_val.is_some_and(|r| v < r),
            };
        }
        if self
            .float_facts
            .get(atom)
            .is_some_and(|f| f.entails(constraint, rhs_val))
        {
            return true;
        }
        if let Some(rhs_atom) = rhs
            && rhs_val.is_none()
        {
            let (lo, hi, strict) = match constraint {
                FloatConstraint::Le => (atom, rhs_atom, false),
                FloatConstraint::Lt => (atom, rhs_atom, true),
                FloatConstraint::Ge => (rhs_atom, atom, false),
                FloatConstraint::Gt => (rhs_atom, atom, true),
                _ => return false,
            };
            if !strict && lo == hi && self.float_facts.get(lo).is_some_and(|f| f.non_nan) {
                return true;
            }
            if self.float_rel.contains(&(lo.clone(), hi.clone(), true))
                || (!strict && self.float_rel.contains(&(lo.clone(), hi.clone(), false)))
            {
                return true;
            }
            if let (Some((hi_lo, hi_lo_inc)), Some((lo_hi, lo_hi_inc))) = (
                self.float_facts.get(hi).and_then(|f| f.lo),
                self.float_facts.get(lo).and_then(|f| f.hi),
            ) {
                if strict {
                    if lo_hi < hi_lo || (lo_hi == hi_lo && (!lo_hi_inc || !hi_lo_inc)) {
                        return true;
                    }
                } else if lo_hi <= hi_lo {
                    return true;
                }
            }
        }
        false
    }

    pub fn copy_float_facts(&mut self, dst: &Atom<R>, src: &Atom<R>) {
        if !self.unsat
            && let Some(facts) = self.float_facts.get(src).cloned()
        {
            self.float_facts.insert(dst.clone(), facts);
        }
    }
}
