use crate::{
    MAX_FLOAT_RELS, RootId,
    graph::Dbm,
    pred::{Atom, FloatConstraint, KeyConst, ProofAtom},
};

#[inline]
fn canon_zero(v: f64) -> f64 {
    if v == 0.0 { 0.0 } else { v }
}

#[inline]
fn round_down(v: f64) -> f64 {
    if v.is_finite() {
        canon_zero(v.next_down())
    } else {
        v
    }
}

#[inline]
fn round_up(v: f64) -> f64 {
    if v.is_finite() {
        canon_zero(v.next_up())
    } else {
        v
    }
}

/// IEEE-754 floating-point precision width for Layer 3 abstract interval reasoning.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub enum FloatWidth {
    /// IEEE-754 binary32 (`f32`, exact integer range `±2^24`, finite max `f32::MAX`).
    F32,
    /// IEEE-754 binary64 (`f64`, exact integer range `±2^53`, finite max `f64::MAX`).
    #[default]
    F64,
}

impl FloatWidth {
    #[inline]
    const fn exact_int_max(self) -> u128 {
        match self {
            Self::F32 => 1u128 << 24,
            Self::F64 => 1u128 << 53,
        }
    }

    #[inline]
    fn round_down(self, v: f64) -> f64 {
        match self {
            Self::F32 => {
                if !v.is_finite() {
                    return v;
                }
                let f = v as f32;
                if !f.is_finite() {
                    f64::from(f)
                } else {
                    canon_zero(f64::from(f.next_down()))
                }
            }
            Self::F64 => round_down(v),
        }
    }

    #[inline]
    fn round_up(self, v: f64) -> f64 {
        match self {
            Self::F32 => {
                if !v.is_finite() {
                    return v;
                }
                let f = v as f32;
                if !f.is_finite() {
                    f64::from(f)
                } else {
                    canon_zero(f64::from(f.next_up()))
                }
            }
            Self::F64 => round_up(v),
        }
    }

    #[inline]
    fn is_finite_at(self, v: f64) -> bool {
        match self {
            Self::F32 => v.is_finite() && (v as f32).is_finite(),
            Self::F64 => v.is_finite(),
        }
    }
}

/// Isolated IEEE-754 classification and constant-interval abstract domain per atom.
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
    pub fn nan() -> Self {
        Self {
            is_nan: true,
            not_finite: true,
            ..Self::default()
        }
    }

    pub fn from_const(v: f64) -> Self {
        if v.is_nan() {
            return Self::nan();
        }
        let v = canon_zero(v);
        Self {
            non_nan: true,
            finite: v.is_finite(),
            non_zero: v != 0.0,
            is_nan: false,
            not_finite: !v.is_finite(),
            lo: Some((v, true)),
            hi: Some((v, true)),
        }
    }

    pub fn from_const_f32(v: f32) -> Self {
        Self::from_const(f64::from(v))
    }

    /// Sound `int -> f64` interval conversion (default `FloatWidth::F64`).
    pub fn from_int_range(lo: Option<i128>, hi: Option<i128>) -> Self {
        Self::from_int_range_with(FloatWidth::F64, lo, hi)
    }

    /// Sound `int -> float` interval conversion parameterized by `FloatWidth`:
    /// - Never `NaN`.
    /// - `Finite` ONLY when BOTH `lo` and `hi` are bounded `Some(i128)` and finite at `width`.
    /// - Outward-rounded via `next_down`/`next_up` whenever `|n| > 2^24` (`f32`) or `|n| > 2^53` (`f64`).
    pub fn from_int_range_with(width: FloatWidth, lo: Option<i128>, hi: Option<i128>) -> Self {
        let exact_max = width.exact_int_max();
        let to_lo = |n: i128| -> f64 {
            let f = match width {
                FloatWidth::F32 => f64::from(n as f32),
                FloatWidth::F64 => n as f64,
            };
            if n.unsigned_abs() <= exact_max {
                canon_zero(f)
            } else {
                width.round_down(f)
            }
        };
        let to_hi = |n: i128| -> f64 {
            let f = match width {
                FloatWidth::F32 => f64::from(n as f32),
                FloatWidth::F64 => n as f64,
            };
            if n.unsigned_abs() <= exact_max {
                canon_zero(f)
            } else {
                width.round_up(f)
            }
        };
        let flo = lo.map(|l| (to_lo(l), true));
        let fhi = hi.map(|h| (to_hi(h), true));
        let finite = flo.is_some_and(|(l, _)| width.is_finite_at(l))
            && fhi.is_some_and(|(h, _)| width.is_finite_at(h));
        let non_zero = flo.is_some_and(|(l, _)| l > 0.0) || fhi.is_some_and(|(h, _)| h < 0.0);
        Self {
            non_nan: true,
            finite,
            non_zero,
            is_nan: false,
            not_finite: false,
            lo: flo,
            hi: fhi,
        }
    }

    /// Sound `f64 -> f32` narrowing conversion: checks `f32::MAX` overflow and widens endpoints to `f32`.
    pub fn narrow_to_f32(&self) -> Self {
        if self.is_nan {
            return Self::nan();
        }
        if !self.is_non_nan_known() {
            return Self::default();
        }
        let lo = self.lo.map(|(l, _)| (FloatWidth::F32.round_down(l), true));
        let hi = self.hi.map(|(h, _)| (FloatWidth::F32.round_up(h), true));
        let finite = lo.is_some_and(|(l, _)| FloatWidth::F32.is_finite_at(l))
            && hi.is_some_and(|(h, _)| FloatWidth::F32.is_finite_at(h));
        let non_zero = lo.is_some_and(|(l, _)| l > 0.0) || hi.is_some_and(|(h, _)| h < 0.0);
        Self {
            non_nan: true,
            finite,
            non_zero,
            is_nan: false,
            not_finite: false,
            lo,
            hi,
        }
    }

    #[inline]
    pub fn is_finite_known(&self) -> bool {
        self.finite
            || (self.lo.is_some_and(|(l, _)| l.is_finite())
                && self.hi.is_some_and(|(h, _)| h.is_finite()))
    }

    #[inline]
    pub fn is_non_nan_known(&self) -> bool {
        self.non_nan || self.is_finite_known()
    }

    pub fn neg(&self) -> Self {
        Self {
            non_nan: self.non_nan,
            finite: self.finite,
            non_zero: self.non_zero,
            is_nan: self.is_nan,
            not_finite: self.not_finite,
            lo: self.hi.map(|(h, inc)| (canon_zero(-h), inc)),
            hi: self.lo.map(|(l, inc)| (canon_zero(-l), inc)),
        }
    }

    pub fn abs(&self) -> Self {
        if self.is_nan {
            return Self::nan();
        }
        if !self.is_non_nan_known() {
            return Self::default();
        }
        let lo = match (self.lo, self.hi) {
            (Some((l, li)), _) if l >= 0.0 => Some((canon_zero(l), li)),
            (_, Some((h, hi))) if h <= 0.0 => Some((canon_zero(-h), hi)),
            _ => Some((0.0, true)),
        };
        let hi = match (self.lo, self.hi) {
            (Some((l, li)), Some((h, hi))) => {
                let la = canon_zero(l.abs());
                let ha = canon_zero(h.abs());
                let inc = if la > ha {
                    li
                } else if ha > la {
                    hi
                } else {
                    li || hi
                };
                Some((la.max(ha), inc))
            }
            _ => None,
        };
        let finite = self.is_finite_known()
            || (lo.is_some_and(|(l, _)| l.is_finite()) && hi.is_some_and(|(h, _)| h.is_finite()));
        let non_zero = self.non_zero || lo.is_some_and(|(l, inc)| l > 0.0 || (l == 0.0 && !inc));
        Self {
            non_nan: true,
            finite,
            non_zero,
            is_nan: false,
            not_finite: self.not_finite,
            lo,
            hi,
        }
    }

    pub fn add(&self, other: &Self) -> Self {
        self.add_with(FloatWidth::F64, other)
    }

    pub fn add_with(&self, width: FloatWidth, other: &Self) -> Self {
        if self.is_nan || other.is_nan {
            return Self::nan();
        }
        let both_finite = self.is_finite_known() && other.is_finite_known();
        let both_nonneg = self.is_non_nan_known()
            && other.is_non_nan_known()
            && self.lo.is_some_and(|(l, _)| l >= 0.0)
            && other.lo.is_some_and(|(l, _)| l >= 0.0);
        let both_nonpos = self.is_non_nan_known()
            && other.is_non_nan_known()
            && self.hi.is_some_and(|(h, _)| h <= 0.0)
            && other.hi.is_some_and(|(h, _)| h <= 0.0);
        if !both_finite && !both_nonneg && !both_nonpos {
            return Self::default();
        }
        let lo = match (self.lo, other.lo) {
            (Some((la, _)), Some((lb, _))) => {
                let s = la + lb;
                if s.is_nan() {
                    None
                } else {
                    Some((width.round_down(s), true))
                }
            }
            _ => None,
        };
        let hi = match (self.hi, other.hi) {
            (Some((ha, _)), Some((hb, _))) => {
                let s = ha + hb;
                if s.is_nan() {
                    None
                } else {
                    Some((width.round_up(s), true))
                }
            }
            _ => None,
        };
        // Explicit overflow guard: `Finite` only when BOTH resulting endpoints are finite at `width`.
        let finite = lo.is_some_and(|(l, _)| width.is_finite_at(l))
            && hi.is_some_and(|(h, _)| width.is_finite_at(h));
        let non_zero = lo.is_some_and(|(l, _)| l > 0.0) || hi.is_some_and(|(h, _)| h < 0.0);
        Self {
            non_nan: true,
            finite,
            non_zero,
            is_nan: false,
            not_finite: false,
            lo,
            hi,
        }
    }

    pub fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }

    pub fn sub_with(&self, width: FloatWidth, other: &Self) -> Self {
        self.add_with(width, &other.neg())
    }

    pub fn mul(&self, other: &Self) -> Self {
        self.mul_with(FloatWidth::F64, other)
    }

    pub fn mul_with(&self, width: FloatWidth, other: &Self) -> Self {
        if self.is_nan || other.is_nan {
            return Self::nan();
        }
        if !self.is_finite_known() || !other.is_finite_known() {
            return Self::default();
        }
        if let (Some((la, _)), Some((ha, _)), Some((lb, _)), Some((hb, _))) =
            (self.lo, self.hi, other.lo, other.hi)
            && la.is_finite()
            && ha.is_finite()
            && lb.is_finite()
            && hb.is_finite()
        {
            let ps = [la * lb, la * hb, ha * lb, ha * hb];
            if ps.iter().any(|v| v.is_nan()) {
                return Self::default();
            }
            let min_p = ps.iter().copied().fold(f64::INFINITY, f64::min);
            let max_p = ps.iter().copied().fold(f64::NEG_INFINITY, f64::max);
            let lo_v = width.round_down(min_p);
            let hi_v = width.round_up(max_p);
            let finite = width.is_finite_at(lo_v) && width.is_finite_at(hi_v);
            // Do NOT blindly propagate `non_zero` through `*`: tiny subnormals can underflow to 0.0.
            let non_zero = lo_v > 0.0 || hi_v < 0.0;
            return Self {
                non_nan: true,
                finite,
                non_zero,
                is_nan: false,
                not_finite: false,
                lo: Some((lo_v, true)),
                hi: Some((hi_v, true)),
            };
        }
        // Sign-only sound fallback for finite inputs.
        let mut out = Self {
            non_nan: true,
            ..Self::default()
        };
        if (self.lo.is_some_and(|(l, _)| l >= 0.0) && other.lo.is_some_and(|(l, _)| l >= 0.0))
            || (self.hi.is_some_and(|(h, _)| h <= 0.0) && other.hi.is_some_and(|(h, _)| h <= 0.0))
        {
            out.lo = Some((0.0, true));
        } else if (self.lo.is_some_and(|(l, _)| l >= 0.0)
            && other.hi.is_some_and(|(h, _)| h <= 0.0))
            || (self.hi.is_some_and(|(h, _)| h <= 0.0) && other.lo.is_some_and(|(l, _)| l >= 0.0))
        {
            out.hi = Some((0.0, true));
        }
        out
    }

    pub fn div(&self, other: &Self) -> Self {
        self.div_with(FloatWidth::F64, other)
    }

    pub fn div_with(&self, width: FloatWidth, other: &Self) -> Self {
        if self.is_nan || other.is_nan {
            return Self::nan();
        }
        if !self.is_finite_known() || !other.is_finite_known() {
            return Self::default();
        }
        // Strictly bounded away from zero on divisor avoids `0/0` NaN and `/0` infinity.
        let div_pos = other
            .lo
            .is_some_and(|(l, inc)| l > 0.0 || (l == 0.0 && !inc));
        let div_neg = other
            .hi
            .is_some_and(|(h, inc)| h < 0.0 || (h == 0.0 && !inc));
        if !div_pos && !div_neg {
            return Self::default();
        }
        if let (Some((la, _)), Some((ha, _)), Some((lb, _)), Some((hb, _))) =
            (self.lo, self.hi, other.lo, other.hi)
            && la.is_finite()
            && ha.is_finite()
            && lb.is_finite()
            && hb.is_finite()
            && ((lb > 0.0 && hb > 0.0) || (lb < 0.0 && hb < 0.0))
        {
            let qs = [la / lb, la / hb, ha / lb, ha / hb];
            if qs.iter().any(|v| v.is_nan()) {
                return Self::default();
            }
            let min_q = qs.iter().copied().fold(f64::INFINITY, f64::min);
            let max_q = qs.iter().copied().fold(f64::NEG_INFINITY, f64::max);
            let lo_v = width.round_down(min_q);
            let hi_v = width.round_up(max_q);
            let finite = width.is_finite_at(lo_v) && width.is_finite_at(hi_v);
            let non_zero = lo_v > 0.0 || hi_v < 0.0;
            return Self {
                non_nan: true,
                finite,
                non_zero,
                is_nan: false,
                not_finite: false,
                lo: Some((lo_v, true)),
                hi: Some((hi_v, true)),
            };
        }
        let mut out = Self {
            non_nan: true,
            ..Self::default()
        };
        if (self.lo.is_some_and(|(l, _)| l >= 0.0) && div_pos)
            || (self.hi.is_some_and(|(h, _)| h <= 0.0) && div_neg)
        {
            out.lo = Some((0.0, true));
        } else if (self.lo.is_some_and(|(l, _)| l >= 0.0) && div_neg)
            || (self.hi.is_some_and(|(h, _)| h <= 0.0) && div_pos)
        {
            out.hi = Some((0.0, true));
        }
        out
    }

    pub fn sqrt(&self) -> Self {
        self.sqrt_with(FloatWidth::F64)
    }

    pub fn sqrt_with(&self, width: FloatWidth) -> Self {
        if self.is_nan {
            return Self::nan();
        }
        if !self.is_non_nan_known() || !self.lo.is_some_and(|(l, _)| l >= 0.0) {
            return Self::default();
        }
        let lo = self.lo.map(|(l, li)| {
            if l <= 0.0 {
                (0.0, li)
            } else {
                (width.round_down(l.sqrt()).max(0.0), true)
            }
        });
        let hi = self.hi.map(|(h, _)| (width.round_up(h.sqrt()), true));
        let finite = self.is_finite_known() || hi.is_some_and(|(h, _)| width.is_finite_at(h));
        let non_zero = self.non_zero || lo.is_some_and(|(l, inc)| l > 0.0 || (l == 0.0 && !inc));
        Self {
            non_nan: true,
            finite,
            non_zero,
            is_nan: false,
            not_finite: false,
            lo,
            hi,
        }
    }

    pub fn min(&self, other: &Self) -> Self {
        if !self.is_non_nan_known() || !other.is_non_nan_known() {
            return Self::default();
        }
        let lo = match (self.lo, other.lo) {
            (Some((la, lia)), Some((lb, lib))) => {
                if la < lb {
                    Some((la, lia))
                } else if lb < la {
                    Some((lb, lib))
                } else {
                    Some((la, lia || lib))
                }
            }
            _ => None,
        };
        let hi = match (self.hi, other.hi) {
            (Some((ha, hia)), Some((hb, hib))) => {
                if ha < hb {
                    Some((ha, hia))
                } else if hb < ha {
                    Some((hb, hib))
                } else {
                    Some((ha, hia && hib))
                }
            }
            (Some(h), None) | (None, Some(h)) => Some(h),
            (None, None) => None,
        };
        let finite = (self.is_finite_known() && other.is_finite_known())
            || (lo.is_some_and(|(l, _)| l.is_finite()) && hi.is_some_and(|(h, _)| h.is_finite()));
        let non_zero = (self.non_zero && other.non_zero)
            || lo.is_some_and(|(l, inc)| l > 0.0 || (l == 0.0 && !inc))
            || hi.is_some_and(|(h, inc)| h < 0.0 || (h == 0.0 && !inc));
        Self {
            non_nan: true,
            finite,
            non_zero,
            is_nan: false,
            not_finite: false,
            lo,
            hi,
        }
    }

    pub fn max(&self, other: &Self) -> Self {
        if !self.is_non_nan_known() || !other.is_non_nan_known() {
            return Self::default();
        }
        let lo = match (self.lo, other.lo) {
            (Some((la, lia)), Some((lb, lib))) => {
                if la > lb {
                    Some((la, lia))
                } else if lb > la {
                    Some((lb, lib))
                } else {
                    Some((la, lia && lib))
                }
            }
            (Some(l), None) | (None, Some(l)) => Some(l),
            (None, None) => None,
        };
        let hi = match (self.hi, other.hi) {
            (Some((ha, hia)), Some((hb, hib))) => {
                if ha > hb {
                    Some((ha, hia))
                } else if hb > ha {
                    Some((hb, hib))
                } else {
                    Some((ha, hia || hib))
                }
            }
            _ => None,
        };
        let finite = (self.is_finite_known() && other.is_finite_known())
            || (lo.is_some_and(|(l, _)| l.is_finite()) && hi.is_some_and(|(h, _)| h.is_finite()));
        let non_zero = (self.non_zero && other.non_zero)
            || lo.is_some_and(|(l, inc)| l > 0.0 || (l == 0.0 && !inc))
            || hi.is_some_and(|(h, inc)| h < 0.0 || (h == 0.0 && !inc));
        Self {
            non_nan: true,
            finite,
            non_zero,
            is_nan: false,
            not_finite: false,
            lo,
            hi,
        }
    }

    pub fn clamp(&self, lo_f: &Self, hi_f: &Self) -> Self {
        self.max(lo_f).min(hi_f)
    }

    pub fn meet(&mut self, other: &Self) {
        self.non_nan |= other.non_nan;
        self.finite |= other.finite;
        if self.finite {
            self.non_nan = true;
        }
        self.non_zero |= other.non_zero;
        self.is_nan |= other.is_nan;
        self.not_finite |= other.not_finite;
        if let Some((v, inc)) = other.lo {
            self.apply(
                if inc {
                    FloatConstraint::Ge
                } else {
                    FloatConstraint::Gt
                },
                Some(v),
            );
        }
        if let Some((v, inc)) = other.hi {
            self.apply(
                if inc {
                    FloatConstraint::Le
                } else {
                    FloatConstraint::Lt
                },
                Some(v),
            );
        }
    }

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
                    let v = canon_zero(v);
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
                    let v = canon_zero(v);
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
                    let v = canon_zero(v);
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
                    let v = canon_zero(v);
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
            Atom::KeyConst(KeyConst::F32(bits))
            | Atom::Proof(ProofAtom::Const(KeyConst::F32(bits))) => {
                Some(f64::from(f32::from_bits(*bits)))
            }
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
        self.record_floats_before_mut();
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
        self.record_floats_before_mut();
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
        // Full worklist transitive closure up to `MAX_FLOAT_RELS = 128`,
        // propagating constant interval endpoints along every newly derived edge.
        let mut worklist = vec![(lo, hi, strict)];
        while let Some((cur_lo, cur_hi, cur_strict)) = worklist.pop() {
            if self.unsat || self.float_rel.len() >= MAX_FLOAT_RELS {
                break;
            }
            let existing: Vec<(Atom<R>, Atom<R>, bool)> = self.float_rel.iter().cloned().collect();
            let mut derived = Vec::new();
            for (a, b, s) in existing {
                if b == cur_lo && a != cur_hi {
                    derived.push((a.clone(), cur_hi.clone(), s || cur_strict));
                }
                if a == cur_hi && b != cur_lo {
                    derived.push((cur_lo.clone(), b.clone(), cur_strict || s));
                }
            }
            for (a, b, s) in derived {
                if self.unsat || self.float_rel.len() >= MAX_FLOAT_RELS {
                    break;
                }
                if a == b {
                    if s {
                        self.unsat = true;
                        return;
                    }
                    continue;
                }
                if self.float_rel.contains(&(b.clone(), a.clone(), true))
                    || (s && self.float_rel.contains(&(b.clone(), a.clone(), false)))
                {
                    self.unsat = true;
                    return;
                }
                if self.float_rel.insert((a.clone(), b.clone(), s)) {
                    if let Some((l, l_inc)) = self.float_facts.get(&a).and_then(|f| f.lo) {
                        let entry = self.float_facts.entry(b.clone()).or_default();
                        entry.apply(
                            if l_inc && !s {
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
                    if let Some((h, h_inc)) = self.float_facts.get(&b).and_then(|f| f.hi) {
                        let entry = self.float_facts.entry(a.clone()).or_default();
                        entry.apply(
                            if h_inc && !s {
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
                    worklist.push((a, b, s));
                }
            }
        }
    }

    pub fn float_facts_of(&self, atom: &Atom<R>) -> FloatFacts {
        match atom {
            Atom::KeyConst(KeyConst::F32(bits))
            | Atom::Proof(ProofAtom::Const(KeyConst::F32(bits))) => {
                return FloatFacts::from_const_f32(f32::from_bits(*bits));
            }
            Atom::KeyConst(KeyConst::F64(bits))
            | Atom::Proof(ProofAtom::Const(KeyConst::F64(bits))) => {
                return FloatFacts::from_const(f64::from_bits(*bits));
            }
            _ => {}
        }
        self.float_facts.get(atom).cloned().unwrap_or_default()
    }

    pub fn add_float_facts(&mut self, atom: Atom<R>, facts: FloatFacts) {
        if self.unsat || facts == FloatFacts::default() {
            return;
        }
        self.record_floats_before_mut();
        let entry = self.float_facts.entry(atom.clone()).or_default();
        entry.meet(&facts);
        if entry.is_unsat() {
            self.unsat = true;
            return;
        }
        if !self.float_rel.is_empty() {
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
        if !self.unsat && !self.clauses.is_empty() {
            self.propagate_clauses();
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
            let const_val = match atom {
                Atom::KeyConst(KeyConst::F32(bits))
                | Atom::Proof(ProofAtom::Const(KeyConst::F32(bits))) => {
                    Some(f64::from(f32::from_bits(*bits)))
                }
                Atom::KeyConst(KeyConst::F64(bits))
                | Atom::Proof(ProofAtom::Const(KeyConst::F64(bits))) => Some(f64::from_bits(*bits)),
                _ => None,
            };
            if let Some(v) = const_val {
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
        let const_val = match atom {
            Atom::KeyConst(KeyConst::F32(bits))
            | Atom::Proof(ProofAtom::Const(KeyConst::F32(bits))) => {
                Some(f64::from(f32::from_bits(*bits)))
            }
            Atom::KeyConst(KeyConst::F64(bits))
            | Atom::Proof(ProofAtom::Const(KeyConst::F64(bits))) => Some(f64::from_bits(*bits)),
            _ => None,
        };
        if let Some(v) = const_val {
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
            self.record_floats_before_mut();
            self.float_facts.insert(dst.clone(), facts);
        }
    }
}
