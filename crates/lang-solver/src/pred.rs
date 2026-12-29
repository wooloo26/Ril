use lang_source::symbol::{Symbol, intern};
use serde::{Deserialize, Serialize};

use crate::path::{Place, ProofPlace};

/// Canonical constant key used in symbolic `Contains` predicates (`In(m)` / `In(s)`).
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub enum KeyConst {
    Int(i128),
    F32(u32),
    F64(u64),
    Str(Symbol),
    Bool(bool),
    Bytes(Vec<u8>),
    Unit,
}

impl KeyConst {
    pub fn str(text: &str) -> Self {
        Self::Str(intern(text))
    }
}

/// IEEE-754 `f64` classification / interval constraint kind stored in `ProofPred::FloatBound`.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub enum FloatConstraint {
    NonNaN,
    Finite,
    NonZero,
    Ge,
    Gt,
    Le,
    Lt,
}

/// Symbolic integer/key/container atom in a lowered Type-Function predicate.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub enum ProofAtom {
    Val(ProofPlace),
    Len(ProofPlace),
    Const(KeyConst),
    /// Universally quantified element placeholder inside `All<xs, P>` / `ForallFact`.
    QuantElem,
    /// Universally quantified index placeholder inside `ForallFact`.
    QuantIdx,
}

/// Negation-normal-form difference-logic + membership predicate parameterized by atom type `A`.
/// `None` in `lhs`/`rhs` denotes the constant `0` (`Atom::Zero`).
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub enum ProofPred<A> {
    True,
    False,
    /// `lhs - rhs <= bound` (`None` = 0).
    DiffLe {
        lhs: Option<A>,
        rhs: Option<A>,
        bound: i128,
    },
    /// `lhs - rhs != offset` (`None` = 0).
    DiffNe {
        lhs: Option<A>,
        rhs: Option<A>,
        offset: i128,
    },
    /// 3-variable difference equality `target == hi - lo + bonus` (when `!negated`)
    /// or `target != hi - lo + bonus` (when `negated`).
    DiffEq3 {
        target: A,
        hi: A,
        lo: A,
        bonus: i128,
        #[serde(default)]
        negated: bool,
    },
    /// `key ∈ container` (when `!negated`) or `key ∉ container` (when `negated`).
    Contains {
        container: A,
        key: A,
        #[serde(default)]
        negated: bool,
    },
    /// General linear integer inequality `Σ coeff_i * atom_i <= bound` (Layer 2 Dual Simplex).
    LinLe {
        terms: Vec<(A, i128)>,
        bound: i128,
    },
    /// Targeted 2D stride / rectangle product bound `a * b <= rhs` (with `a >= 0, b >= 0`).
    MulLe {
        a: A,
        b: A,
        rhs: A,
        #[serde(default)]
        negated: bool,
    },
    /// ND product equality `Π factors == rhs` (2 <= factors.len() <= 4, non-negative factors).
    MulEq {
        factors: Vec<A>,
        rhs: A,
        #[serde(default)]
        negated: bool,
    },
    /// IEEE-754 `f64` classification or constant interval bound on `atom`.
    FloatBound {
        atom: A,
        constraint: FloatConstraint,
        rhs: Option<A>,
        #[serde(default)]
        negated: bool,
    },
    /// Propositional boolean atom (`atom == true` when `!negated`, `atom == false` when `negated`).
    Bool {
        atom: A,
        #[serde(default)]
        negated: bool,
    },
    /// Sum-type constructor tag predicate (`IsTag<target, tag>` when `!negated`, `!IsTag<target, tag>` when `negated`).
    IsTag {
        target: A,
        tag: Symbol,
        #[serde(default)]
        negated: bool,
    },
    /// Bitwise low-bit alignment predicate: `(atom & mask) == 0` when `!negated`
    /// or `(atom & mask) != 0` when `negated` (where `mask = 2^k - 1 > 0`).
    Aligned {
        atom: A,
        mask: u64,
        #[serde(default)]
        negated: bool,
    },
    /// Universally quantified container element predicate: `∀ i ∈ [lo, hi), pred[QuantElem -> container[i], QuantIdx -> i]`.
    Forall {
        container: A,
        lo: A,
        hi: A,
        pred: Box<ProofPred<A>>,
    },
    And(Vec<ProofPred<A>>),
    Or(Vec<ProofPred<A>>),
}

impl<A: Clone + Eq> ProofPred<A> {
    pub fn diff_le(lhs: Option<A>, rhs: Option<A>, bound: i128) -> Self {
        if lhs == rhs {
            return if 0 <= bound { Self::True } else { Self::False };
        }
        Self::DiffLe { lhs, rhs, bound }
    }

    pub fn diff_ne(lhs: Option<A>, rhs: Option<A>, offset: i128) -> Self {
        if lhs == rhs {
            return if 0 != offset { Self::True } else { Self::False };
        }
        Self::DiffNe { lhs, rhs, offset }
    }

    pub fn try_diff_eq(lhs: Option<A>, rhs: Option<A>, offset: i128) -> Option<Self> {
        let neg = offset.checked_neg()?;
        Some(Self::and(vec![
            Self::diff_le(lhs.clone(), rhs.clone(), offset),
            Self::diff_le(rhs, lhs, neg),
        ]))
    }

    pub fn diff_eq(lhs: Option<A>, rhs: Option<A>, offset: i128) -> Self {
        Self::try_diff_eq(lhs, rhs, offset).unwrap_or(Self::True)
    }

    pub fn try_lin_le(terms: Vec<(A, i128)>, bound: i128) -> Option<Self>
    where
        A: Ord,
    {
        let (canon, rhs) = crate::simplex::try_canonicalize_lin_le(terms, bound)?;
        Some(match canon.as_slice() {
            [] => {
                if 0 <= rhs {
                    Self::True
                } else {
                    Self::False
                }
            }
            [(a, 1)] => Self::diff_le(Some(a.clone()), None, rhs),
            [(a, -1)] => Self::diff_le(None, Some(a.clone()), rhs),
            [(a, 1), (b, -1)] => Self::diff_le(Some(a.clone()), Some(b.clone()), rhs),
            [(a, -1), (b, 1)] => Self::diff_le(Some(b.clone()), Some(a.clone()), rhs),
            _ => Self::LinLe {
                terms: canon,
                bound: rhs,
            },
        })
    }

    pub fn lin_le(terms: Vec<(A, i128)>, bound: i128) -> Self
    where
        A: Ord,
    {
        Self::try_lin_le(terms, bound).unwrap_or(Self::True)
    }

    pub fn and(items: Vec<Self>) -> Self {
        let mut flat = Vec::with_capacity(items.len());
        for item in items {
            match item {
                Self::True => {}
                Self::False => return Self::False,
                Self::And(inner) => {
                    for sub in inner {
                        if !flat.contains(&sub) {
                            flat.push(sub);
                        }
                    }
                }
                other => {
                    if !flat.contains(&other) {
                        flat.push(other);
                    }
                }
            }
        }
        match flat.len() {
            0 => Self::True,
            1 => flat.pop().unwrap_or(Self::True),
            _ => Self::And(flat),
        }
    }

    pub fn or(items: Vec<Self>) -> Self {
        let mut flat = Vec::with_capacity(items.len());
        for item in items {
            match item {
                Self::False => {}
                Self::True => return Self::True,
                Self::Or(inner) => {
                    for sub in inner {
                        if !flat.contains(&sub) {
                            flat.push(sub);
                        }
                    }
                }
                other => {
                    if !flat.contains(&other) {
                        flat.push(other);
                    }
                }
            }
        }
        match flat.len() {
            0 => Self::False,
            1 => flat.pop().unwrap_or(Self::False),
            _ => Self::Or(flat),
        }
    }

    /// Exact logical negation over Z in negation normal form.
    /// Returns `None` if integer bound/coefficient negation overflows `i128`.
    pub fn try_negate(&self) -> Option<Self> {
        Some(match self {
            Self::True => Self::False,
            Self::False => Self::True,
            Self::DiffLe { lhs, rhs, bound } => {
                let neg = bound.checked_neg()?.checked_sub(1)?;
                Self::diff_le(rhs.clone(), lhs.clone(), neg)
            }
            Self::DiffNe { lhs, rhs, offset } => {
                Self::try_diff_eq(lhs.clone(), rhs.clone(), *offset)?
            }
            Self::DiffEq3 {
                target,
                hi,
                lo,
                bonus,
                negated,
            } => Self::DiffEq3 {
                target: target.clone(),
                hi: hi.clone(),
                lo: lo.clone(),
                bonus: *bonus,
                negated: !negated,
            },
            Self::Contains {
                container,
                key,
                negated,
            } => Self::Contains {
                container: container.clone(),
                key: key.clone(),
                negated: !negated,
            },
            Self::Bool { atom, negated } => Self::Bool {
                atom: atom.clone(),
                negated: !negated,
            },
            Self::IsTag {
                target,
                tag,
                negated,
            } => Self::IsTag {
                target: target.clone(),
                tag: *tag,
                negated: !negated,
            },
            Self::Aligned {
                atom,
                mask,
                negated,
            } => Self::Aligned {
                atom: atom.clone(),
                mask: *mask,
                negated: !negated,
            },
            Self::Forall { .. } => return None,
            Self::MulLe { a, b, rhs, negated } => Self::MulLe {
                a: a.clone(),
                b: b.clone(),
                rhs: rhs.clone(),
                negated: !negated,
            },
            Self::MulEq {
                factors,
                rhs,
                negated,
            } => Self::MulEq {
                factors: factors.clone(),
                rhs: rhs.clone(),
                negated: !negated,
            },
            Self::FloatBound {
                atom,
                constraint,
                rhs,
                negated,
            } => Self::FloatBound {
                atom: atom.clone(),
                constraint: *constraint,
                rhs: rhs.clone(),
                negated: !negated,
            },
            Self::LinLe { terms, bound } => {
                let mut neg_terms = Vec::with_capacity(terms.len());
                for (a, c) in terms {
                    neg_terms.push((a.clone(), c.checked_neg()?));
                }
                let nb = bound.checked_neg()?.checked_sub(1)?;
                Self::LinLe {
                    terms: neg_terms,
                    bound: nb,
                }
            }
            Self::And(ps) => {
                let mut out = Vec::with_capacity(ps.len());
                for p in ps {
                    out.push(p.try_negate()?);
                }
                Self::or(out)
            }
            Self::Or(ps) => {
                let mut out = Vec::with_capacity(ps.len());
                for p in ps {
                    out.push(p.try_negate()?);
                }
                Self::and(out)
            }
        })
    }

    /// Exact logical negation over Z in negation normal form (conservative `True` on overflow;
    /// use `try_negate` in goal/clause-elimination positions).
    pub fn negate(&self) -> Self {
        self.try_negate().unwrap_or(Self::True)
    }

    pub fn map_atoms<B: Clone + Eq, F>(&self, f: &mut F) -> Option<ProofPred<B>>
    where
        F: FnMut(&A) -> Option<B>,
    {
        Some(match self {
            Self::True => ProofPred::True,
            Self::False => ProofPred::False,
            Self::DiffLe { lhs, rhs, bound } => ProofPred::diff_le(
                match lhs {
                    Some(a) => Some(f(a)?),
                    None => None,
                },
                match rhs {
                    Some(b) => Some(f(b)?),
                    None => None,
                },
                *bound,
            ),
            Self::DiffNe { lhs, rhs, offset } => ProofPred::diff_ne(
                match lhs {
                    Some(a) => Some(f(a)?),
                    None => None,
                },
                match rhs {
                    Some(b) => Some(f(b)?),
                    None => None,
                },
                *offset,
            ),
            Self::DiffEq3 {
                target,
                hi,
                lo,
                bonus,
                negated,
            } => ProofPred::DiffEq3 {
                target: f(target)?,
                hi: f(hi)?,
                lo: f(lo)?,
                bonus: *bonus,
                negated: *negated,
            },
            Self::Contains {
                container,
                key,
                negated,
            } => ProofPred::Contains {
                container: f(container)?,
                key: f(key)?,
                negated: *negated,
            },
            Self::Bool { atom, negated } => ProofPred::Bool {
                atom: f(atom)?,
                negated: *negated,
            },
            Self::IsTag {
                target,
                tag,
                negated,
            } => ProofPred::IsTag {
                target: f(target)?,
                tag: *tag,
                negated: *negated,
            },
            Self::Aligned {
                atom,
                mask,
                negated,
            } => ProofPred::Aligned {
                atom: f(atom)?,
                mask: *mask,
                negated: *negated,
            },
            Self::Forall {
                container,
                lo,
                hi,
                pred,
            } => ProofPred::Forall {
                container: f(container)?,
                lo: f(lo)?,
                hi: f(hi)?,
                pred: Box::new(pred.map_atoms(f)?),
            },
            Self::MulLe { a, b, rhs, negated } => ProofPred::MulLe {
                a: f(a)?,
                b: f(b)?,
                rhs: f(rhs)?,
                negated: *negated,
            },
            Self::MulEq {
                factors,
                rhs,
                negated,
            } => {
                let mut mapped = Vec::with_capacity(factors.len());
                for fac in factors {
                    mapped.push(f(fac)?);
                }
                ProofPred::MulEq {
                    factors: mapped,
                    rhs: f(rhs)?,
                    negated: *negated,
                }
            }
            Self::FloatBound {
                atom,
                constraint,
                rhs,
                negated,
            } => ProofPred::FloatBound {
                atom: f(atom)?,
                constraint: *constraint,
                rhs: match rhs {
                    Some(r) => Some(f(r)?),
                    None => None,
                },
                negated: *negated,
            },
            Self::LinLe { terms, bound } => {
                let mut mapped = Vec::with_capacity(terms.len());
                for (a, c) in terms {
                    mapped.push((f(a)?, *c));
                }
                ProofPred::LinLe {
                    terms: mapped,
                    bound: *bound,
                }
            }
            Self::And(ps) => {
                let mut out = Vec::with_capacity(ps.len());
                for p in ps {
                    out.push(p.map_atoms(f)?);
                }
                ProofPred::and(out)
            }
            Self::Or(ps) => {
                let mut out = Vec::with_capacity(ps.len());
                for p in ps {
                    out.push(p.map_atoms(f)?);
                }
                ProofPred::or(out)
            }
        })
    }

    pub fn any_atom<F>(&self, f: &mut F) -> bool
    where
        F: FnMut(&A) -> bool,
    {
        match self {
            Self::True | Self::False => false,
            Self::DiffLe { lhs, rhs, .. } | Self::DiffNe { lhs, rhs, .. } => {
                lhs.as_ref().is_some_and(&mut *f) || rhs.as_ref().is_some_and(f)
            }
            Self::DiffEq3 { target, hi, lo, .. } => f(target) || f(hi) || f(lo),
            Self::Contains { container, key, .. } => f(container) || f(key),
            Self::Bool { atom, .. } => f(atom),
            Self::IsTag { target, .. } => f(target),
            Self::Aligned { atom, .. } => f(atom),
            Self::Forall {
                container,
                lo,
                hi,
                pred,
            } => f(container) || f(lo) || f(hi) || pred.any_atom(f),
            Self::MulLe { a, b, rhs, .. } => f(a) || f(b) || f(rhs),
            Self::MulEq { factors, rhs, .. } => factors.iter().any(&mut *f) || f(rhs),
            Self::FloatBound { atom, rhs, .. } => f(atom) || rhs.as_ref().is_some_and(f),
            Self::LinLe { terms, .. } => terms.iter().any(|(a, _)| f(a)),
            Self::And(ps) | Self::Or(ps) => ps.iter().any(|p| p.any_atom(f)),
        }
    }

    pub fn any_bool_atom<F>(&self, f: &mut F) -> bool
    where
        F: FnMut(&A) -> bool,
    {
        match self {
            Self::Bool { atom, .. } => f(atom),
            Self::And(ps) | Self::Or(ps) => ps.iter().any(|p| p.any_bool_atom(f)),
            _ => false,
        }
    }

    pub fn subst_bool_atom<F>(&self, f: &mut F, truth: bool) -> Self
    where
        F: FnMut(&A) -> bool,
    {
        match self {
            Self::Bool { atom, negated } if f(atom) => {
                if truth ^ *negated {
                    Self::True
                } else {
                    Self::False
                }
            }
            Self::And(ps) => Self::and(ps.iter().map(|p| p.subst_bool_atom(f, truth)).collect()),
            Self::Or(ps) => Self::or(ps.iter().map(|p| p.subst_bool_atom(f, truth)).collect()),
            other => other.clone(),
        }
    }
}

impl ProofPred<ProofAtom> {
    pub fn mentions_param0(&self) -> bool {
        self.any_atom(&mut |a| match a {
            ProofAtom::Val(pp) | ProofAtom::Len(pp) => pp.param_idx == 0,
            ProofAtom::Const(_) | ProofAtom::QuantElem | ProofAtom::QuantIdx => false,
        })
    }

    pub fn mentions_param0_as_bool(&self) -> bool {
        self.any_bool_atom(
            &mut |a| matches!(a, ProofAtom::Val(pp) if pp.param_idx == 0 && pp.path.is_empty()),
        )
    }

    pub fn subst_param0_bool(&self, truth: bool) -> Self {
        self.subst_bool_atom(
            &mut |a| matches!(a, ProofAtom::Val(pp) if pp.param_idx == 0 && pp.path.is_empty()),
            truth,
        )
    }
}

/// Concrete DBM node in a function's flow-sensitive refinement environment.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Atom<R> {
    Zero,
    Val(Place<R>),
    Len(Place<R>),
    EntryVal(Place<R>),
    EntryLen(Place<R>),
    KeyConst(KeyConst),
    Proof(ProofAtom),
    Temp(u32),
    /// Loop-scoped immutable snapshot of a `recur` range endpoint (survives `forget_temps`,
    /// projected out when the owning `recur` loop exits).
    LoopBound(u32),
    /// Iteration-start length snapshot of a tracked exclusive-`mut` container in a `recur` loop.
    /// NOT loop-invariant (excluded from `has_upper_bound_atom`), survives `forget_temps`,
    /// projected out when the owning `recur` loop exits.
    IterLen(u32),
    /// Iteration-start value snapshot of a tracked confined `var` or exclusive `mut` integer field
    /// in a `recur` loop. NOT loop-invariant, survives `forget_temps`, projected out on loop exit.
    IterVal(u32),
    /// Pre-`pop`/`pop_entry` length snapshot bridged into the immediate `Some`/`None` branch,
    /// survives `forget_temps`, projected out immediately on branch consumption.
    PopPreLen(u32),
    /// Call-entry value/length snapshot referenced by postconditions (including deferred clauses),
    /// survives `forget_temps`.
    CallSnap(u32),
    /// Universally quantified element placeholder inside `ForallFact` predicates.
    QuantElem,
    /// Universally quantified index placeholder inside `ForallFact` predicates.
    QuantIdx,
}
