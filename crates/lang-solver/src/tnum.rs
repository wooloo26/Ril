//! Infinite-prefix signed `Tnum` known-bits abstract domain for arbitrary-precision `int`.
//!
//! Represents every integer `x ∈ ℤ` in infinite two's complement:
//! - Bits `0..128` via `(val, mask)` with invariant `val & mask == 0`
//!   (`mask` bit `1` = unknown; `mask` bit `0` = known to equal `val` bit).
//! - Bits `128..∞` via [`TailBits`], soundly modeling arbitrary-precision signed `BigInt`s.
//! - Exact power-of-two tracking (`known_pow2`) for power-of-two mask bounds `y & (p - 1) < p`.

/// Abstract state of the infinite bit prefix `[128..∞)` of a two's-complement integer.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TailBits {
    /// Every bit `k >= 128` is `0` (`0 <= x <= 2^128 - 1`).
    AllZero,
    /// Every bit `k >= 128` is `1` (`-2^128 <= x <= -1`).
    AllOne,
    /// `x >= 0` (eventually all `0`, but bits `>= 128` may contain unknown `1`s).
    NonNegUnknown,
    /// `x < 0` (eventually all `1`, but bits `>= 128` may contain unknown `0`s).
    NegUnknown,
    /// Unrestricted signed integer.
    Any,
}

impl TailBits {
    #[inline]
    pub const fn is_nonneg(self) -> bool {
        matches!(self, Self::AllZero | Self::NonNegUnknown)
    }

    #[inline]
    pub const fn is_neg(self) -> bool {
        matches!(self, Self::AllOne | Self::NegUnknown)
    }

    #[inline]
    pub const fn flip(self) -> Self {
        match self {
            Self::AllZero => Self::AllOne,
            Self::AllOne => Self::AllZero,
            Self::NonNegUnknown => Self::NegUnknown,
            Self::NegUnknown => Self::NonNegUnknown,
            Self::Any => Self::Any,
        }
    }

    #[inline]
    pub const fn meet(self, other: Self) -> Option<Self> {
        match (self, other) {
            (Self::Any, x) | (x, Self::Any) => Some(x),
            (Self::AllZero, Self::AllZero | Self::NonNegUnknown)
            | (Self::NonNegUnknown, Self::AllZero) => Some(Self::AllZero),
            (Self::NonNegUnknown, Self::NonNegUnknown) => Some(Self::NonNegUnknown),
            (Self::AllOne, Self::AllOne | Self::NegUnknown) | (Self::NegUnknown, Self::AllOne) => {
                Some(Self::AllOne)
            }
            (Self::NegUnknown, Self::NegUnknown) => Some(Self::NegUnknown),
            _ => None,
        }
    }

    #[inline]
    pub const fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::AllZero, Self::AllZero) => Self::AllZero,
            (Self::AllOne, Self::AllOne) => Self::AllOne,
            (Self::AllZero | Self::NonNegUnknown, Self::AllZero | Self::NonNegUnknown) => {
                Self::NonNegUnknown
            }
            (Self::AllOne | Self::NegUnknown, Self::AllOne | Self::NegUnknown) => Self::NegUnknown,
            _ => Self::Any,
        }
    }
}

/// Known-bits abstract value over arbitrary-precision signed integers.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Tnum {
    /// Known `1`-bits in positions `0..128` (invariant: `val & mask == 0`).
    pub val: u128,
    /// Unknown bits in positions `0..128` (`1` = unknown, `0` = known).
    pub mask: u128,
    /// Infinite bit prefix `[128..∞)`.
    pub tail: TailBits,
    /// `true` iff `x` is statically known to be `2^k` for some integer `k >= 0`.
    pub known_pow2: bool,
}

impl Default for Tnum {
    fn default() -> Self {
        Self::any()
    }
}

impl Tnum {
    #[inline]
    pub const fn any() -> Self {
        Self {
            val: 0,
            mask: u128::MAX,
            tail: TailBits::Any,
            known_pow2: false,
        }
    }

    #[inline]
    pub const fn nonneg() -> Self {
        Self {
            val: 0,
            mask: u128::MAX,
            tail: TailBits::NonNegUnknown,
            known_pow2: false,
        }
    }

    #[inline]
    pub const fn neg() -> Self {
        Self {
            val: 0,
            mask: u128::MAX,
            tail: TailBits::NegUnknown,
            known_pow2: false,
        }
    }

    #[inline]
    pub const fn from_const(c: i128) -> Self {
        let bits = c as u128;
        if c >= 0 {
            Self {
                val: bits,
                mask: 0,
                tail: TailBits::AllZero,
                known_pow2: bits.is_power_of_two(),
            }
        } else {
            Self {
                val: bits,
                mask: 0,
                tail: TailBits::AllOne,
                known_pow2: false,
            }
        }
    }

    /// Constructs a sound `Tnum` over-approximation of the integer interval `[lo, hi]`.
    pub fn from_range(lo: Option<i128>, hi: Option<i128>) -> Self {
        if let (Some(l), Some(h)) = (lo, hi) {
            if l == h {
                return Self::from_const(l);
            }
            if l >= 0 && h >= l {
                let lu = l as u128;
                let hu = h as u128;
                let diff = lu ^ hu;
                let mask = if diff == 0 {
                    0
                } else {
                    let lead = diff.leading_zeros();
                    u128::MAX >> lead
                };
                return Self {
                    val: lu & !mask,
                    mask,
                    tail: TailBits::AllZero,
                    known_pow2: false,
                };
            }
            if h < 0 && l <= h {
                let lu = l as u128;
                let hu = h as u128;
                let diff = lu ^ hu;
                let mask = if diff == 0 {
                    0
                } else {
                    let lead = diff.leading_zeros();
                    u128::MAX >> lead
                };
                return Self {
                    val: lu & !mask,
                    mask,
                    tail: TailBits::AllOne,
                    known_pow2: false,
                };
            }
        }
        let tail = match (lo, hi) {
            (Some(l), _) if l >= 0 => TailBits::NonNegUnknown,
            (_, Some(h)) if h < 0 => TailBits::NegUnknown,
            _ => TailBits::Any,
        };
        Self {
            val: 0,
            mask: u128::MAX,
            tail,
            known_pow2: false,
        }
    }

    #[inline]
    pub const fn is_top(&self) -> bool {
        self.val == 0
            && self.mask == u128::MAX
            && matches!(self.tail, TailBits::Any)
            && !self.known_pow2
    }

    #[inline]
    pub const fn is_nonneg(&self) -> bool {
        self.tail.is_nonneg()
    }

    #[inline]
    pub const fn is_neg(&self) -> bool {
        self.tail.is_neg()
    }

    #[inline]
    pub const fn is_nonzero(&self) -> bool {
        self.val != 0 || self.tail.is_neg() || self.known_pow2
    }

    #[inline]
    pub const fn is_even(&self) -> bool {
        (self.mask & 1) == 0 && (self.val & 1) == 0
    }

    #[inline]
    pub const fn is_odd(&self) -> bool {
        (self.mask & 1) == 0 && (self.val & 1) == 1
    }

    /// Exact `i128` value if fully determined and representable in `i128`.
    pub fn exact_i128(&self) -> Option<i128> {
        if self.mask != 0 {
            return None;
        }
        match self.tail {
            TailBits::AllZero => i128::try_from(self.val).ok(),
            TailBits::AllOne => {
                if (self.val >> 127) == 1 {
                    Some(self.val as i128)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    /// Sound `i128` lower bound `x >= lb` if finite and representable.
    pub fn lb_i128(&self) -> Option<i128> {
        match self.tail {
            TailBits::AllZero | TailBits::NonNegUnknown => {
                let min_u = if self.known_pow2 && self.val == 0 {
                    1u128
                } else {
                    self.val
                };
                i128::try_from(min_u).ok()
            }
            TailBits::AllOne => {
                if (self.val >> 127) == 1 {
                    Some(self.val as i128)
                } else {
                    None
                }
            }
            TailBits::NegUnknown | TailBits::Any => None,
        }
    }

    /// Sound `i128` upper bound `x <= ub` if finite and representable.
    pub fn ub_i128(&self) -> Option<i128> {
        match self.tail {
            TailBits::AllZero => i128::try_from(self.val | self.mask).ok(),
            TailBits::AllOne => {
                let max_u = self.val | self.mask;
                if (max_u >> 127) == 1 {
                    Some(max_u as i128)
                } else {
                    Some(-1)
                }
            }
            TailBits::NegUnknown => Some(-1),
            TailBits::NonNegUnknown | TailBits::Any => None,
        }
    }

    #[inline]
    pub const fn bitnot(self) -> Self {
        Self {
            val: (!self.val) & !self.mask,
            mask: self.mask,
            tail: self.tail.flip(),
            known_pow2: false,
        }
    }

    #[inline]
    pub const fn bitand(self, other: Self) -> Self {
        let alpha = self.val | self.mask;
        let beta = other.val | other.mask;
        let val = self.val & other.val;
        let mask = (alpha & beta) & !val;
        let tail = match (self.tail, other.tail) {
            (TailBits::AllZero, _) | (_, TailBits::AllZero) => TailBits::AllZero,
            (TailBits::AllOne, t) | (t, TailBits::AllOne) => t,
            (TailBits::NonNegUnknown, _) | (_, TailBits::NonNegUnknown) => TailBits::NonNegUnknown,
            (TailBits::NegUnknown, TailBits::NegUnknown) => TailBits::NegUnknown,
            _ => TailBits::Any,
        };
        let known_pow2 = matches!(tail, TailBits::AllZero) && mask == 0 && val.is_power_of_two();
        Self {
            val,
            mask,
            tail,
            known_pow2,
        }
    }

    #[inline]
    pub const fn bitor(self, other: Self) -> Self {
        let val = self.val | other.val;
        let mask = (self.mask | other.mask) & !val;
        let tail = match (self.tail, other.tail) {
            (TailBits::AllOne, _) | (_, TailBits::AllOne) => TailBits::AllOne,
            (TailBits::AllZero, t) | (t, TailBits::AllZero) => t,
            (TailBits::NegUnknown, _) | (_, TailBits::NegUnknown) => TailBits::NegUnknown,
            (TailBits::NonNegUnknown, TailBits::NonNegUnknown) => TailBits::NonNegUnknown,
            _ => TailBits::Any,
        };
        let known_pow2 = matches!(tail, TailBits::AllZero) && mask == 0 && val.is_power_of_two();
        Self {
            val,
            mask,
            tail,
            known_pow2,
        }
    }

    #[inline]
    pub const fn bitxor(self, other: Self) -> Self {
        let mask = self.mask | other.mask;
        let val = (self.val ^ other.val) & !mask;
        let tail = match (self.tail, other.tail) {
            (TailBits::AllZero, t) | (t, TailBits::AllZero) => t,
            (TailBits::AllOne, t) | (t, TailBits::AllOne) => t.flip(),
            (TailBits::NonNegUnknown, TailBits::NonNegUnknown)
            | (TailBits::NegUnknown, TailBits::NegUnknown) => TailBits::NonNegUnknown,
            (TailBits::NonNegUnknown, TailBits::NegUnknown)
            | (TailBits::NegUnknown, TailBits::NonNegUnknown) => TailBits::NegUnknown,
            _ => TailBits::Any,
        };
        let known_pow2 = matches!(tail, TailBits::AllZero) && mask == 0 && val.is_power_of_two();
        Self {
            val,
            mask,
            tail,
            known_pow2,
        }
    }

    /// Sound addition `a + b` over arbitrary-precision signed integers.
    pub const fn add(self, other: Self) -> Self {
        let sm = self.mask.wrapping_add(other.mask);
        let sv = self.val.wrapping_add(other.val);
        let sigma = sm.wrapping_add(sv);
        let chi = sigma ^ sv;
        let mu = chi | self.mask | other.mask;
        let val = sv & !mu;
        let mask = mu;
        let tail = match (self.tail, other.tail) {
            (TailBits::AllZero, TailBits::AllZero) => {
                let max_a = self.val | self.mask;
                let max_b = other.val | other.mask;
                if max_a.checked_add(max_b).is_some() {
                    TailBits::AllZero
                } else {
                    TailBits::NonNegUnknown
                }
            }
            (a, b) if a.is_nonneg() && b.is_nonneg() => TailBits::NonNegUnknown,
            (a, b) if a.is_neg() && b.is_neg() => TailBits::NegUnknown,
            _ => TailBits::Any,
        };
        let known_pow2 = matches!(tail, TailBits::AllZero) && mask == 0 && val.is_power_of_two();
        Self {
            val,
            mask,
            tail,
            known_pow2,
        }
    }

    /// Exact left shift `a << s` for constant non-negative `s`.
    pub const fn shl(self, s: u32) -> Self {
        if s == 0 {
            return self;
        }
        if s >= 128 {
            let tail = if self.is_nonneg() {
                TailBits::NonNegUnknown
            } else if self.is_neg() {
                TailBits::NegUnknown
            } else {
                TailBits::Any
            };
            return Self {
                val: 0,
                mask: 0,
                tail,
                known_pow2: self.known_pow2,
            };
        }
        let val = self.val << s;
        let mask = self.mask << s;
        let tail = match self.tail {
            TailBits::AllZero => {
                if ((self.val | self.mask) >> (128 - s)) == 0 {
                    TailBits::AllZero
                } else {
                    TailBits::NonNegUnknown
                }
            }
            TailBits::AllOne => {
                let top_known_ones = (self.val & !self.mask) >> (128 - s);
                let all_ones = (1u128 << s) - 1;
                if top_known_ones == all_ones {
                    TailBits::AllOne
                } else {
                    TailBits::NegUnknown
                }
            }
            TailBits::NonNegUnknown => TailBits::NonNegUnknown,
            TailBits::NegUnknown => TailBits::NegUnknown,
            TailBits::Any => TailBits::Any,
        };
        let known_pow2 = self.known_pow2
            || (matches!(tail, TailBits::AllZero) && mask == 0 && val.is_power_of_two());
        Self {
            val,
            mask,
            tail,
            known_pow2,
        }
    }

    /// Exact arithmetic floor right shift `a >> s` for constant non-negative `s`.
    pub const fn shr(self, s: u32) -> Self {
        if s == 0 {
            return self;
        }
        if s >= 128 {
            return match self.tail {
                TailBits::AllZero => Self::from_const(0),
                TailBits::AllOne => Self::from_const(-1),
                TailBits::NonNegUnknown => Self::nonneg(),
                TailBits::NegUnknown => Self::neg(),
                TailBits::Any => Self::any(),
            };
        }
        let hi_ones = !0u128 << (128 - s);
        let (val, mask, tail) = match self.tail {
            TailBits::AllZero => (self.val >> s, self.mask >> s, TailBits::AllZero),
            TailBits::AllOne => ((self.val >> s) | hi_ones, self.mask >> s, TailBits::AllOne),
            TailBits::NonNegUnknown => (
                self.val >> s,
                (self.mask >> s) | hi_ones,
                TailBits::NonNegUnknown,
            ),
            TailBits::NegUnknown => (
                self.val >> s,
                (self.mask >> s) | hi_ones,
                TailBits::NegUnknown,
            ),
            TailBits::Any => (self.val >> s, (self.mask >> s) | hi_ones, TailBits::Any),
        };
        let known_pow2 = matches!(tail, TailBits::AllZero) && mask == 0 && val.is_power_of_two();
        Self {
            val,
            mask,
            tail,
            known_pow2,
        }
    }

    /// Exact intersection (`meet`) of two known-bits abstractions; returns `None` iff empty (unsat).
    pub const fn meet(self, other: Self) -> Option<Self> {
        let known_both = !self.mask & !other.mask;
        if (self.val & known_both) != (other.val & known_both) {
            return None;
        }
        let Some(mut tail) = self.tail.meet(other.tail) else {
            return None;
        };
        let val = self.val | other.val;
        let mask = self.mask & other.mask;
        let known_pow2 = self.known_pow2
            || other.known_pow2
            || (matches!(tail, TailBits::AllZero) && mask == 0 && val.is_power_of_two());
        if known_pow2 {
            if tail.is_neg() {
                return None;
            }
            if matches!(tail, TailBits::Any) {
                tail = TailBits::NonNegUnknown;
            }
            if val.count_ones() > 1 {
                return None;
            }
            if matches!(tail, TailBits::AllZero) && (val | mask) == 0 {
                return None;
            }
        }
        Some(Self {
            val,
            mask,
            tail,
            known_pow2,
        })
    }

    /// Least upper bound (`join`) of two known-bits abstractions.
    pub const fn join(self, other: Self) -> Self {
        let diff = self.val ^ other.val;
        let mask = self.mask | other.mask | diff;
        let val = (self.val & other.val) & !mask;
        let tail = self.tail.join(other.tail);
        let known_pow2 = self.known_pow2 && other.known_pow2;
        Self {
            val,
            mask,
            tail,
            known_pow2,
        }
    }

    /// Returns `true` iff every concrete integer in `other` is also in `self` (`other ⊑ self`).
    pub const fn subsumes(&self, other: &Self) -> bool {
        let tail_ok = matches!(
            (self.tail, other.tail),
            (TailBits::Any, _)
                | (
                    TailBits::NonNegUnknown,
                    TailBits::NonNegUnknown | TailBits::AllZero
                )
                | (
                    TailBits::NegUnknown,
                    TailBits::NegUnknown | TailBits::AllOne
                )
                | (TailBits::AllZero, TailBits::AllZero)
                | (TailBits::AllOne, TailBits::AllOne)
        );
        if !tail_ok {
            return false;
        }
        if self.known_pow2 && !other.known_pow2 {
            return false;
        }
        let self_known = !self.mask;
        (other.mask & self_known) == 0 && (other.val & self_known) == (self.val & self_known)
    }
}
