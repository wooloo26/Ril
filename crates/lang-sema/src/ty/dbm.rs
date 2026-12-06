use std::{
    cmp::Reverse,
    collections::{BinaryHeap, HashMap, HashSet},
};

use lang_hir::DefinitionId;
use serde::{Deserialize, Serialize};

use super::simplex::{DualSimplex, SatResult, canonicalize_lin_le};

pub(super) const MAX_DBM_ATOMS: usize = 2048;
const MAX_FM_PAIRS: usize = 256;
const MAX_CLAUSES: usize = 24;
const MAX_CLAUSE_WIDTH: usize = 4;
const MAX_FLOAT_RELS: usize = 128;

/// A typed projection step inside a statically tracked [`Place`] or [`ProofPlace`].
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub enum PathStep {
    Field(String),
    Tuple(usize),
    Index(i128),
    Key(String),
    Inner,
    TupleCall,
}

impl PathStep {
    pub fn append_display(&self, out: &mut String) {
        use std::fmt::Write;
        match self {
            Self::Field(name) => {
                out.push('.');
                out.push_str(name);
            }
            Self::Tuple(idx) => {
                let _ = write!(out, ".{idx}");
            }
            Self::Index(idx) => {
                let _ = write!(out, "[{idx}]");
            }
            Self::Key(key) => {
                let _ = write!(out, "[{key:?}]");
            }
            Self::Inner => out.push_str("::_"),
            Self::TupleCall => {}
        }
    }
}

/// A statically tracked variable or nested field/tuple/inner path.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Place {
    pub root: DefinitionId,
    pub path: Vec<PathStep>,
}

impl Place {
    pub(super) fn local(root: DefinitionId) -> Self {
        Self {
            root,
            path: Vec::new(),
        }
    }

    pub(super) fn extends(&self, prefix: &Place) -> bool {
        self.root == prefix.root && self.path.starts_with(&prefix.path)
    }

    pub(super) fn format_with(&self, root_name: &str) -> String {
        let mut out = root_name.to_owned();
        for step in &self.path {
            step.append_display(&mut out);
        }
        out
    }
}

/// Positional parameter path used in lowered Type-Function predicates and `.rili` interfaces.
/// `param_idx == 0` is the piped subject (`x |> Pred(...)` or return value `-> R |> Pred(...)`).
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub(crate) struct ProofPlace {
    pub(crate) param_idx: usize,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub(crate) path: Vec<PathStep>,
    /// True when referring to call-entry state via `pre(place)` in a postcondition.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub(crate) is_entry: bool,
}

/// Canonical constant key used in symbolic `Contains` predicates (`In(m)` / `In(s)`).
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub(crate) enum KeyConst {
    Int(i128),
    F64(u64),
    Str(String),
    Bool(bool),
    Bytes(Vec<u8>),
    Unit,
}

/// IEEE-754 `f64` classification / interval constraint kind stored in `ProofPred::FloatBound`.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub(crate) enum FloatConstraint {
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
pub(crate) enum ProofAtom {
    Val(ProofPlace),
    Len(ProofPlace),
    Const(KeyConst),
}

/// Negation-normal-form difference-logic + membership predicate parameterized by atom type `A`.
/// `None` in `lhs`/`rhs` denotes the constant `0` (`Atom::Zero`).
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub(crate) enum ProofPred<A> {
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
    And(Vec<ProofPred<A>>),
    Or(Vec<ProofPred<A>>),
}

impl<A: Clone + Eq> ProofPred<A> {
    pub(crate) fn diff_le(lhs: Option<A>, rhs: Option<A>, bound: i128) -> Self {
        if lhs == rhs {
            return if 0 <= bound { Self::True } else { Self::False };
        }
        Self::DiffLe { lhs, rhs, bound }
    }

    pub(crate) fn diff_ne(lhs: Option<A>, rhs: Option<A>, offset: i128) -> Self {
        if lhs == rhs {
            return if 0 != offset { Self::True } else { Self::False };
        }
        Self::DiffNe { lhs, rhs, offset }
    }

    pub(crate) fn diff_eq(lhs: Option<A>, rhs: Option<A>, offset: i128) -> Self {
        let Some(neg) = offset.checked_neg() else {
            return Self::True;
        };
        Self::and(vec![
            Self::diff_le(lhs.clone(), rhs.clone(), offset),
            Self::diff_le(rhs, lhs, neg),
        ])
    }

    pub(crate) fn lin_le(terms: Vec<(A, i128)>, bound: i128) -> Self
    where
        A: Ord,
    {
        let (canon, rhs) = canonicalize_lin_le(terms, bound);
        match canon.as_slice() {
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
        }
    }

    pub(crate) fn and(items: Vec<Self>) -> Self {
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

    pub(crate) fn or(items: Vec<Self>) -> Self {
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
    pub(crate) fn negate(&self) -> Self {
        match self {
            Self::True => Self::False,
            Self::False => Self::True,
            Self::DiffLe { lhs, rhs, bound } => {
                match bound.checked_neg().and_then(|n| n.checked_sub(1)) {
                    Some(neg) => Self::diff_le(rhs.clone(), lhs.clone(), neg),
                    None => Self::True,
                }
            }
            Self::DiffNe { lhs, rhs, offset } => Self::diff_eq(lhs.clone(), rhs.clone(), *offset),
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
            Self::MulLe { a, b, rhs, negated } => Self::MulLe {
                a: a.clone(),
                b: b.clone(),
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
                    let Some(nc) = c.checked_neg() else {
                        return Self::True;
                    };
                    neg_terms.push((a.clone(), nc));
                }
                match bound.checked_neg().and_then(|n| n.checked_sub(1)) {
                    Some(nb) => Self::LinLe {
                        terms: neg_terms,
                        bound: nb,
                    },
                    None => Self::True,
                }
            }
            Self::And(ps) => Self::or(ps.iter().map(Self::negate).collect()),
            Self::Or(ps) => Self::and(ps.iter().map(Self::negate).collect()),
        }
    }

    pub(crate) fn map_atoms<B: Clone + Eq, F>(&self, f: &mut F) -> Option<ProofPred<B>>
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
            Self::MulLe { a, b, rhs, negated } => ProofPred::MulLe {
                a: f(a)?,
                b: f(b)?,
                rhs: f(rhs)?,
                negated: *negated,
            },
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

    pub(crate) fn any_atom<F>(&self, f: &mut F) -> bool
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
            Self::MulLe { a, b, rhs, .. } => f(a) || f(b) || f(rhs),
            Self::FloatBound { atom, rhs, .. } => f(atom) || rhs.as_ref().is_some_and(f),
            Self::LinLe { terms, .. } => terms.iter().any(|(a, _)| f(a)),
            Self::And(ps) | Self::Or(ps) => ps.iter().any(|p| p.any_atom(f)),
        }
    }

    pub(crate) fn any_bool_atom<F>(&self, f: &mut F) -> bool
    where
        F: FnMut(&A) -> bool,
    {
        match self {
            Self::Bool { atom, .. } => f(atom),
            Self::And(ps) | Self::Or(ps) => ps.iter().any(|p| p.any_bool_atom(f)),
            _ => false,
        }
    }

    pub(crate) fn subst_bool_atom<F>(&self, f: &mut F, truth: bool) -> Self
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

/// Concrete DBM node in a function's flow-sensitive refinement environment.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(super) enum Atom {
    Zero,
    Val(Place),
    Len(Place),
    EntryVal(Place),
    EntryLen(Place),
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
    /// Pre-`pop`/`pop_entry` length snapshot bridged into the immediate `Some`/`None` branch,
    /// survives `forget_temps`, projected out immediately on branch consumption.
    PopPreLen(u32),
}

/// Isolated IEEE-754 `f64` classification and constant-interval abstract domain per atom.
#[derive(Clone, Debug, Default, PartialEq)]
pub(super) struct FloatFacts {
    pub(super) non_nan: bool,
    pub(super) finite: bool,
    pub(super) non_zero: bool,
    pub(super) is_nan: bool,
    pub(super) not_finite: bool,
    pub(super) lo: Option<(f64, bool)>,
    pub(super) hi: Option<(f64, bool)>,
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

    fn join(a: &Self, b: &Self) -> Self {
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

/// Sparse Potential-Maintained Difference Graph over `{Zero} ∪ active integer/length atoms`,
/// augmented with canonical disequalities `(u, v, k)` (`u - v != k`, `u < v`),
/// sum bounds, 3-variable difference equalities, container membership facts, and boolean facts.
#[derive(Clone, Debug)]
pub(super) struct Dbm {
    atoms: Vec<Atom>,
    index: HashMap<Atom, usize>,
    /// Outgoing edges: `(v, c)` in `out_edges[u]` means `atoms[u] - atoms[v] <= c`.
    out_edges: Vec<Vec<(usize, i128)>>,
    /// Incoming edges mirror: `(u, c)` in `in_edges[v]` means `atoms[u] - atoms[v] <= c`.
    in_edges: Vec<Vec<(usize, i128)>>,
    /// Feasible vertex potentials: `pot[u] - pot[v] <= c` for every edge `(u -> v, c)`, with `pot[0] == 0`.
    pot: Vec<i128>,
    /// Canonical disequalities `(u, v, k)` with `u < v` meaning `atoms[u] - atoms[v] != k`.
    non_equal: HashSet<(usize, usize, i128)>,
    /// Canonical sum upper bounds `(a, b, c, k)` with `a <= b` meaning `atoms[a] + atoms[b] <= atoms[c] + k`.
    sum_le: HashSet<(usize, usize, usize, i128)>,
    /// Exact 3-variable difference equalities `(target, hi, lo, bonus)` meaning `atoms[target] == atoms[hi] - atoms[lo] + bonus`.
    diff_eq: HashSet<(usize, usize, usize, i128)>,
    /// Proven membership facts: `(container_atom, key_atom)` meaning `key ∈ container`.
    contains: HashSet<(Atom, Atom)>,
    /// Proven absence facts: `(container_atom, key_atom)` meaning `key ∉ container`.
    not_contains: HashSet<(Atom, Atom)>,
    /// Proven boolean facts on boolean atoms: `atom -> bool`.
    bool_facts: HashMap<Atom, bool>,
    /// Layer 2 general linear integer inequalities: `Σ coeff_i * atoms[idx_i] <= rhs`.
    lin_le: Vec<(Vec<(usize, i128)>, i128)>,
    /// Layer 0 EUF pure function applications: `(def_id, args, result_atom)`.
    pure_apps: Vec<(DefinitionId, Vec<Atom>, Atom)>,
    /// Layer 3 targeted 2D stride / rectangle product bounds `(a, b, rhs)` with `a <= b`: `a * b <= rhs`.
    mul_le: HashSet<(usize, usize, usize)>,
    /// Recorded product equalities `target == a * b` for 2D stride indexing (`row = y * stride; row + x`).
    prod_eq: HashMap<Atom, (Atom, Atom)>,
    /// Isolated IEEE-754 `f64` classification / interval facts per atom.
    float_facts: HashMap<Atom, FloatFacts>,
    /// Relational IEEE-754 `f64` orderings `(lo, hi, strict)` meaning `lo < hi` or `lo <= hi` (both NonNaN).
    float_rel: HashSet<(Atom, Atom, bool)>,
    /// Bounded disjunctive clauses retained for unit propagation and depth-1 case splitting.
    clauses: Vec<Vec<ProofPred<Atom>>>,
    pub(super) unsat: bool,
    next_temp: u32,
}

impl Default for Dbm {
    fn default() -> Self {
        Self::new()
    }
}

impl Dbm {
    pub(super) fn new() -> Self {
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

    pub(super) fn atom_count(&self) -> usize {
        self.atoms.len()
    }

    #[inline]
    fn n(&self) -> usize {
        self.atoms.len()
    }

    #[inline]
    fn direct_edge(&self, u: usize, v: usize) -> Option<i128> {
        self.out_edges
            .get(u)?
            .iter()
            .find_map(|&(dst, w)| (dst == v).then_some(w))
    }

    fn upsert_edge(&mut self, u: usize, v: usize, c: i128) {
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
    fn get(&self, u: usize, v: usize) -> Option<i128> {
        self.shortest_dist(u, v)
    }

    pub(super) fn fresh_temp_id(&mut self) -> u32 {
        let id = self.next_temp;
        self.next_temp = self.next_temp.wrapping_add(1);
        id
    }

    pub(super) fn fresh_temp(&mut self) -> Atom {
        Atom::Temp(self.fresh_temp_id())
    }

    pub(super) fn fresh_loop_bound(&mut self) -> (u32, Atom) {
        let id = self.fresh_temp_id();
        (id, Atom::LoopBound(id))
    }

    pub(super) fn fresh_iter_len(&mut self) -> (u32, Atom) {
        let id = self.fresh_temp_id();
        (id, Atom::IterLen(id))
    }

    pub(super) fn fresh_pop_pre_len(&mut self) -> (u32, Atom) {
        let id = self.fresh_temp_id();
        (id, Atom::PopPreLen(id))
    }

    pub(super) fn ensure_atom(&mut self, atom: Atom) -> Option<usize> {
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

    fn atom_idx(&self, atom: &Atom) -> Option<usize> {
        self.index.get(atom).copied()
    }

    /// Incremental Cotton-Maler potential-maintaining edge insertion `atoms[u] - atoms[v] <= c`.
    pub(super) fn add_le_idx(&mut self, u: usize, v: usize, c: i128) {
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
            for (x, d) in settled {
                let inc = delta - d;
                if let Some(slot) = self.pot.get_mut(x)
                    && let Some(new_pot) = slot.checked_add(inc)
                {
                    *slot = new_pot;
                }
            }
            // Re-anchor `pot[0] == 0` if vertex 0 shifted.
            if let Some(&p0) = self.pot.first()
                && p0 != 0
            {
                for p in &mut self.pot {
                    if let Some(shifted) = p.checked_sub(p0) {
                        *p = shifted;
                    }
                }
            }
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

    pub(super) fn add_ne_idx(&mut self, u: usize, v: usize, k: i128) {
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

    fn clauses_mention_any(&self, a: &Atom, b: &Atom) -> bool {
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

    pub(super) fn add_le(&mut self, lhs: Atom, rhs: Atom, bound: i128) {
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

    pub(super) fn add_eq(&mut self, lhs: Atom, rhs: Atom, offset: i128) {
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

    pub(super) fn add_ne(&mut self, lhs: Atom, rhs: Atom, offset: i128) {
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

    pub(super) fn assume(&mut self, pred: &ProofPred<Atom>) {
        self.assume_inner(pred);
        if !self.unsat && !self.clauses.is_empty() {
            self.propagate_clauses();
        }
    }

    fn assume_inner(&mut self, pred: &ProofPred<Atom>) {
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
                let mut acc: Option<Dbm> = None;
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

    fn propagate_clauses(&mut self) {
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
                    if !self.entails_direct(&disjunct.negate()) {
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

    pub(super) fn entails(&self, pred: &ProofPred<Atom>) -> bool {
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

    fn entails_direct(&self, pred: &ProofPred<Atom>) -> bool {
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
                self.is_refuted(&pred.negate(), &mut budget)
            }
        }
    }

    /// Checks whether `self ∧ assumption |= goal`, splitting disjunctive assumptions with a bounded budget.
    pub(super) fn entails_under(
        &self,
        assumption: &ProofPred<Atom>,
        goal: &ProofPred<Atom>,
    ) -> bool {
        let mut dbm = self.clone();
        let mut queue = vec![assumption.clone()];
        preds_entail_rec(&mut dbm, &mut queue, goal, 8)
    }

    fn is_refuted(&self, neg_pred: &ProofPred<Atom>, budget: &mut usize) -> bool {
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
                    let rest_vec: Vec<ProofPred<Atom>> = rest.iter().copied().cloned().collect();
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

    pub(super) fn entails_le(&self, lhs: &Atom, rhs: &Atom, bound: i128) -> bool {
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
        if !self.lin_le.is_empty() {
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
    pub(super) fn has_upper_bound_atom(
        &self,
        lhs: &Atom,
        varying_roots: &std::collections::HashSet<DefinitionId>,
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
    pub(super) fn zero_len_roots(&self) -> Vec<DefinitionId> {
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

    pub(super) fn entails_ne(&self, lhs: &Atom, rhs: &Atom, offset: i128) -> bool {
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
    pub(super) fn lb(&self, atom: &Atom) -> Option<i128> {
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

    pub(super) fn ub(&self, atom: &Atom) -> Option<i128> {
        if *atom == Atom::Zero {
            return Some(0);
        }
        self.atom_idx(atom).and_then(|idx| self.get(idx, 0))
    }

    pub(super) fn exact(&self, atom: &Atom) -> Option<i128> {
        let lo = self.lb(atom)?;
        let hi = self.ub(atom)?;
        (lo == hi).then_some(lo)
    }

    pub(super) fn diff_ub(&self, lhs: &Atom, rhs: &Atom) -> Option<i128> {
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

    pub(super) fn is_nonzero(&self, atom: &Atom) -> bool {
        self.entails_ne(atom, &Atom::Zero, 0)
    }

    pub(super) fn is_nonneg(&self, atom: &Atom) -> bool {
        self.entails_le(&Atom::Zero, atom, 0)
    }

    pub(super) fn is_pos(&self, atom: &Atom) -> bool {
        self.entails_le(&Atom::Zero, atom, -1)
    }

    /// Exact branch merge using Johnson's algorithm over common atoms.
    pub(super) fn join(a: &Dbm, b: &Dbm) -> Dbm {
        if a.unsat {
            return b.clone();
        }
        if b.unsat {
            return a.clone();
        }
        let mut out = Dbm::new();
        out.next_temp = a.next_temp.max(b.next_temp);
        let mut common: Vec<(Atom, usize, usize)> = vec![(Atom::Zero, 0, 0)];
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
        for &(au, av, aw, k) in &a.sum_le {
            if let (Some(at_u), Some(at_v), Some(at_w)) =
                (a.atoms.get(au), a.atoms.get(av), a.atoms.get(aw))
                && let (Some(&ou), Some(&ov), Some(&ow)) = (
                    out.index.get(at_u),
                    out.index.get(at_v),
                    out.index.get(at_w),
                )
                && b.has_sum_le(at_u, at_v, at_w, k)
            {
                let (x, y) = if ou <= ov { (ou, ov) } else { (ov, ou) };
                out.sum_le.insert((x, y, ow, k));
            }
        }
        for &(at, ahi, alo, bonus) in &a.diff_eq {
            if let (Some(at_t), Some(at_hi), Some(at_lo)) =
                (a.atoms.get(at), a.atoms.get(ahi), a.atoms.get(alo))
                && let (Some(&ot), Some(&ohi), Some(&olo)) = (
                    out.index.get(at_t),
                    out.index.get(at_hi),
                    out.index.get(at_lo),
                )
                && b.has_diff_eq(at_t, at_hi, at_lo, bonus)
            {
                out.diff_eq.insert((ot, ohi, olo, bonus));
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
        for (terms, rhs) in &a.lin_le {
            let mut mapped_out = Vec::with_capacity(terms.len());
            let mut mapped_atoms = Vec::with_capacity(terms.len());
            let mut all_present = true;
            for &(au, c) in terms {
                if let Some(at) = a.atoms.get(au)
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
                && b.entails(&ProofPred::lin_le(mapped_atoms, *rhs))
            {
                let (canon, crhs) = canonicalize_lin_le(mapped_out, *rhs);
                if !out.lin_le.contains(&(canon.clone(), crhs)) {
                    out.lin_le.push((canon, crhs));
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
        for &(au, av, aw) in &a.mul_le {
            if let (Some(at_u), Some(at_v), Some(at_w)) =
                (a.atoms.get(au), a.atoms.get(av), a.atoms.get(aw))
                && let (Some(&ou), Some(&ov), Some(&ow)) = (
                    out.index.get(at_u),
                    out.index.get(at_v),
                    out.index.get(at_w),
                )
                && b.entails_mul_le(at_u, at_v, at_w)
            {
                let (x, y) = if ou <= ov { (ou, ov) } else { (ov, ou) };
                out.mul_le.insert((x, y, ow));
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
        for &(ref lo, ref hi, strict) in &a.float_rel {
            let c = if strict {
                FloatConstraint::Lt
            } else {
                FloatConstraint::Le
            };
            if b.entails_float_bound(lo, c, Some(hi), false) {
                out.float_rel.insert((lo.clone(), hi.clone(), strict));
            } else if strict && b.entails_float_bound(lo, FloatConstraint::Le, Some(hi), false) {
                out.float_rel.insert((lo.clone(), hi.clone(), false));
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

    fn key_const_int(&self, atom: &Atom) -> Option<i128> {
        match atom {
            Atom::Zero => Some(0),
            Atom::KeyConst(KeyConst::Int(c)) | Atom::Proof(ProofAtom::Const(KeyConst::Int(c))) => {
                Some(*c)
            }
            _ => self.exact(atom),
        }
    }

    fn key_const_non_int(atom: &Atom) -> Option<&KeyConst> {
        match atom {
            Atom::KeyConst(k) | Atom::Proof(ProofAtom::Const(k)) => Some(k),
            _ => None,
        }
    }

    fn atom_same_key(&self, a: &Atom, b: &Atom) -> bool {
        if a == b {
            return true;
        }
        if let (Some(ca), Some(cb)) = (self.key_const_int(a), self.key_const_int(b)) {
            return ca == cb;
        }
        if let (Some(ka), Some(kb)) = (Self::key_const_non_int(a), Self::key_const_non_int(b)) {
            return ka == kb;
        }
        if self.atom_idx(a).is_some() && self.atom_idx(b).is_some() {
            return self.entails_le(a, b, 0) && self.entails_le(b, a, 0);
        }
        false
    }

    fn atom_distinct_key(&self, a: &Atom, b: &Atom) -> bool {
        if a == b {
            return false;
        }
        if let (Some(ka), Some(kb)) = (Self::key_const_non_int(a), Self::key_const_non_int(b)) {
            return ka != kb;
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

    fn len_atom_for_container(container: &Atom) -> Option<Atom> {
        match container {
            Atom::Val(p) => Some(Atom::Len(p.clone())),
            Atom::Proof(ProofAtom::Val(p)) => Some(Atom::Proof(ProofAtom::Len(p.clone()))),
            _ => None,
        }
    }

    fn same_container_atom(a: &Atom, b: &Atom) -> bool {
        if a == b {
            return true;
        }
        fn strip_inner(p: &Place) -> (DefinitionId, &[PathStep]) {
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

    pub(super) fn add_contains(&mut self, container: Atom, key: Atom) {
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
    }

    pub(super) fn add_not_contains(&mut self, container: Atom, key: Atom) {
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
    }

    pub(super) fn entails_contains(&self, container: &Atom, key: &Atom) -> bool {
        if self.unsat {
            return true;
        }
        self.contains
            .iter()
            .any(|(c, k)| Self::same_container_atom(c, container) && self.atom_same_key(k, key))
    }

    pub(super) fn entails_not_contains(&self, container: &Atom, key: &Atom) -> bool {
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
    pub(super) fn invalidate_container_insert(
        &mut self,
        container: &Atom,
        key: Option<&Atom>,
        seed_key: bool,
    ) {
        if self.unsat {
            return;
        }
        let keep: Vec<(Atom, Atom)> = self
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
    pub(super) fn invalidate_container_remove(
        &mut self,
        container: &Atom,
        key: Option<&Atom>,
        seed_absent: bool,
    ) {
        if self.unsat {
            return;
        }
        let keep: Vec<(Atom, Atom)> = self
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

    pub(super) fn invalidate_container_clear(&mut self, container: &Atom) {
        self.contains
            .retain(|(c, _)| !Self::same_container_atom(c, container));
    }

    pub(super) fn copy_container_membership(&mut self, dst: &Atom, src: &Atom) {
        if self.unsat || dst == src {
            return;
        }
        let new_in: Vec<Atom> = self
            .contains
            .iter()
            .filter(|(c, _)| Self::same_container_atom(c, src))
            .map(|(_, k)| k.clone())
            .collect();
        let new_out: Vec<Atom> = self
            .not_contains
            .iter()
            .filter(|(c, _)| c == src)
            .map(|(_, k)| k.clone())
            .collect();
        for k in new_in {
            self.contains.insert((dst.clone(), k));
        }
        for k in new_out {
            self.not_contains.insert((dst.clone(), k));
        }
    }

    pub(super) fn add_bool(&mut self, place: Place, val: bool) {
        self.add_bool_atom(Atom::Val(place), val);
    }

    pub(super) fn add_bool_atom(&mut self, atom: Atom, val: bool) {
        if self.unsat {
            return;
        }
        if self.bool_facts.get(&atom) == Some(&!val) {
            self.unsat = true;
            return;
        }
        self.bool_facts.insert(atom, val);
    }

    pub(super) fn entails_bool_atom(&self, atom: &Atom, val: bool) -> bool {
        if self.unsat {
            return true;
        }
        self.bool_facts.get(atom) == Some(&val)
    }

    fn exact_diff(&self, u: usize, v: usize) -> Option<i128> {
        if u == v {
            return Some(0);
        }
        let d = self.get(u, v)?;
        let neg = d.checked_neg()?;
        (self.get(v, u) == Some(neg)).then_some(d)
    }

    /// Records exact 3-variable difference equality `target == hi - lo + bonus` (i.e. `target + lo == hi + bonus`),
    /// cross-links `target + lo <= hi + bonus` into `sum_le`, and runs congruence closure against existing `diff_eq` facts.
    pub(super) fn add_diff_eq(&mut self, target: Atom, hi: Atom, lo: Atom, bonus: i128) {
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

    pub(super) fn entails_diff_eq(&self, target: &Atom, hi: &Atom, lo: &Atom, bonus: i128) -> bool {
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

    pub(super) fn entails_not_diff_eq(
        &self,
        target: &Atom,
        hi: &Atom,
        lo: &Atom,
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

    pub(super) fn has_diff_eq(&self, target: &Atom, hi: &Atom, lo: &Atom, bonus: i128) -> bool {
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
    pub(super) fn find_diff_eq_sum(&self, a: &Atom, b: &Atom) -> Option<(Atom, i128)> {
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
    pub(super) fn add_sum_le(&mut self, a: Atom, b: Atom, c: Atom, k: i128) {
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

    pub(super) fn has_sum_le(&self, a: &Atom, b: &Atom, c: &Atom, k: i128) -> bool {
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

    pub(super) fn sum_upper_bounds(&self, a: &Atom, b: &Atom) -> Vec<(Atom, i128)> {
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
    fn eliminate_vertex(&mut self, idx: usize) {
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

    /// Existential projection: forgets all constraints on `atom` while preserving all
    /// transitive relations among remaining atoms via sparse Fourier-Motzkin elimination.
    pub(super) fn forget(&mut self, atom: &Atom) {
        if self.unsat || *atom == Atom::Zero {
            return;
        }
        // Always filter non-matrix facts BEFORE `atom_idx` early return (Map/Set/str/bool places are not in `atoms`).
        self.contains.retain(|(c, k)| c != atom && k != atom);
        self.not_contains.retain(|(c, k)| c != atom && k != atom);
        self.bool_facts.remove(atom);
        self.pure_apps
            .retain(|(_, args, res)| res != atom && !args.iter().any(|a| a == atom));
        self.prod_eq
            .retain(|k, (a, b)| k != atom && a != atom && b != atom);
        self.float_facts.remove(atom);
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
    pub(super) fn project_out<F>(&mut self, mut pred: F)
    where
        F: FnMut(&Atom) -> bool,
    {
        if self.unsat {
            return;
        }
        self.contains.retain(|(c, k)| !pred(c) && !pred(k));
        self.not_contains.retain(|(c, k)| !pred(c) && !pred(k));
        self.bool_facts.retain(|a, _| !pred(a));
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

    pub(super) fn forget_temps(&mut self) {
        self.project_out(|a| matches!(a, Atom::Temp(_)));
    }

    pub(super) fn forget_matching<F>(&mut self, mut pred: F)
    where
        F: FnMut(&Atom) -> bool,
    {
        if self.unsat {
            return;
        }
        self.contains.retain(|(c, k)| !pred(c) && !pred(k));
        self.not_contains.retain(|(c, k)| !pred(c) && !pred(k));
        self.bool_facts.retain(|a, _| !pred(a));
        self.pure_apps
            .retain(|(_, args, res)| !pred(res) && !args.iter().any(&mut pred));
        self.prod_eq
            .retain(|k, (a, b)| !pred(k) && !pred(a) && !pred(b));
        self.float_facts.retain(|a, _| !pred(a));
        self.float_rel.retain(|(a, b, _)| !pred(a) && !pred(b));
        self.clauses
            .retain(|c| !c.iter().any(|p| p.any_atom(&mut pred)));
        let targets: Vec<Atom> = self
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

    /// Atomic update `target := rhs(pre_state)`:
    /// constrains a fresh `Temp` against the pre-update DBM, forgets `target`, then copies `Temp -> target`.
    pub(super) fn assign_via_temp<F>(&mut self, target: Atom, build: F)
    where
        F: FnOnce(&mut Dbm, &Atom),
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

    /// Records a Layer 2 general linear inequality `Σ coeff_i * atom_i <= bound`.
    pub(super) fn add_lin_le(&mut self, terms: &[(Atom, i128)], bound: i128) {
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
        let (canon, rhs) = canonicalize_lin_le(idx_terms, bound);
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
    pub(super) fn add_pure_app(&mut self, def: DefinitionId, args: Vec<Atom>, res: Atom) {
        if self.unsat {
            return;
        }
        let mut matched: Vec<Atom> = Vec::new();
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
    fn check_simplex_unsat(&self, extra_le: &[(Vec<(usize, i128)>, i128)]) -> bool {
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
    fn entails_via_simplex(&self, goal: &ProofPred<Atom>) -> bool {
        if self.unsat {
            return true;
        }
        let neg = goal.negate();
        let mut extra = Vec::new();
        let mut push_pred = |p: &ProofPred<Atom>| -> bool {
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
                    let (canon, crhs) = canonicalize_lin_le(idx_terms, *bound);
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
    pub(super) fn add_mul_le(&mut self, a: Atom, b: Atom, rhs: Atom) {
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

    pub(super) fn entails_mul_le(&self, a: &Atom, b: &Atom, rhs: &Atom) -> bool {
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

    pub(super) fn add_prod_eq(&mut self, target: Atom, a: Atom, b: Atom) {
        if !self.unsat {
            self.prod_eq.insert(target, (a, b));
        }
    }

    pub(super) fn find_prod_eq(&self, target: &Atom) -> Option<(Atom, Atom)> {
        self.prod_eq.get(target).cloned()
    }

    /// Returns all capacity atoms `cap` such that `h * stride <= cap` is proved and `y < h` (`y <= h - 1`).
    /// Used by the 2D stride lemma: `0 <= y < h && 0 <= x < stride && h * stride <= cap => y * stride + x < cap`.
    pub(super) fn find_mul_le_for_stride(&self, y: &Atom, stride: &Atom) -> Vec<Atom> {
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

    fn resolve_float_const(&self, atom: &Atom) -> Option<f64> {
        match atom {
            Atom::KeyConst(KeyConst::F64(bits)) => Some(f64::from_bits(*bits)),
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

    pub(super) fn add_float_bound(
        &mut self,
        atom: Atom,
        constraint: FloatConstraint,
        rhs: Option<&Atom>,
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
            let rels: Vec<(Atom, Atom, bool)> = self.float_rel.iter().cloned().collect();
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
    }

    fn add_float_rel_edge(&mut self, lo: Atom, hi: Atom, strict: bool) {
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

    pub(super) fn entails_float_bound(
        &self,
        atom: &Atom,
        constraint: FloatConstraint,
        rhs: Option<&Atom>,
        negated: bool,
    ) -> bool {
        if self.unsat {
            return true;
        }
        if negated {
            if let Atom::KeyConst(KeyConst::F64(bits)) = atom {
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
        if let Atom::KeyConst(KeyConst::F64(bits)) = atom {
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

    pub(super) fn copy_float_facts(&mut self, dst: &Atom, src: &Atom) {
        if !self.unsat
            && let Some(facts) = self.float_facts.get(src).cloned()
        {
            self.float_facts.insert(dst.clone(), facts);
        }
    }

    /// Returns true if the solver reached its internal atom capacity cap.
    pub(super) fn at_atom_budget(&self) -> bool {
        self.atoms.len() >= MAX_DBM_ATOMS
    }

    /// Collects all user-visible atoms appearing in `pred`, lengths first then values.
    fn collect_pred_atoms(pred: &ProofPred<Atom>, out: &mut Vec<Atom>) {
        let mut push_unique = |a: &Atom| {
            if matches!(
                a,
                Atom::Val(_) | Atom::Len(_) | Atom::EntryVal(_) | Atom::EntryLen(_)
            ) && !out.contains(a)
            {
                out.push(a.clone());
            }
        };
        pred.any_atom(&mut |a| {
            push_unique(a);
            false
        });
        out.sort_by_key(|a| match a {
            Atom::Len(_) | Atom::EntryLen(_) => 0u8,
            _ => 1u8,
        });
    }

    /// Slow-path zero-seeking counterexample extraction for a failed proof obligation `goal`.
    /// Returns a minimal human-readable integer assignment satisfying `self ∧ ¬goal`.
    pub(super) fn extract_counterexample(
        &self,
        goal: &ProofPred<Atom>,
    ) -> Option<Vec<(Atom, i128)>> {
        if self.unsat {
            return None;
        }
        // Pick the first failed conjunct so the negation is a clean atomic/conjunctive constraint.
        let failed = match goal {
            ProofPred::And(items) => items.iter().find(|p| !self.entails(p)).unwrap_or(goal),
            other => other,
        };
        let neg = failed.negate();
        let mut model_dbm = self.clone();
        match &neg {
            ProofPred::Or(alts) => {
                // Pick the first satisfiable disjunct of `¬goal`.
                let mut found = None;
                for alt in alts {
                    let mut cand = self.clone();
                    cand.assume(alt);
                    if !cand.unsat {
                        found = Some(cand);
                        break;
                    }
                }
                model_dbm = found?;
            }
            _ => {
                model_dbm.assume(&neg);
                if model_dbm.unsat {
                    return None;
                }
            }
        }
        let mut atoms = Vec::new();
        Self::collect_pred_atoms(failed, &mut atoms);
        if atoms.is_empty() {
            return None;
        }
        let mut assigned = Vec::with_capacity(atoms.len());
        for atom in atoms {
            model_dbm.ensure_atom(atom.clone());
            let lo = model_dbm
                .lb(&atom)
                .or_else(|| matches!(atom, Atom::Len(_) | Atom::EntryLen(_)).then_some(0));
            let hi = model_dbm.ub(&atom);
            // Zero-seeking preference: pick integer in `[lo, hi]` closest to 0 (preferring non-negative ties).
            let seed = match (lo, hi) {
                (Some(l), Some(h)) if l <= h => {
                    if l <= 0 && 0 <= h {
                        0
                    } else if l > 0 {
                        l
                    } else {
                        h
                    }
                }
                (Some(l), None) => l.max(0),
                (None, Some(h)) => h.min(0),
                _ => 0,
            };
            let mut chosen = None;
            // Probe small offsets around `seed` to avoid single-point `non_equal` holes.
            for step in 0..8i128 {
                let candidates = if step == 0 {
                    [Some(seed), None]
                } else {
                    [seed.checked_add(step), seed.checked_sub(step)]
                };
                for cand in candidates.into_iter().flatten() {
                    if lo.is_some_and(|l| cand < l) || hi.is_some_and(|h| cand > h) {
                        continue;
                    }
                    let mut probe = model_dbm.clone();
                    probe.add_eq(atom.clone(), Atom::Zero, cand);
                    if !probe.unsat {
                        model_dbm = probe;
                        chosen = Some(cand);
                        break;
                    }
                }
                if chosen.is_some() {
                    break;
                }
            }
            if let Some(val) = chosen {
                assigned.push((atom, val));
            }
        }
        (!assigned.is_empty()).then_some(assigned)
    }

    /// Formats a minimal 1-hop context slice of known bounds for the atoms mentioned in `goal`.
    pub(super) fn relevant_facts<F>(&self, goal: &ProofPred<Atom>, fmt_atom: F) -> Vec<String>
    where
        F: Fn(&Atom) -> Option<String>,
    {
        let mut atoms = Vec::new();
        Self::collect_pred_atoms(goal, &mut atoms);
        let mut facts = Vec::new();
        for atom in &atoms {
            let Some(name) = fmt_atom(atom) else {
                continue;
            };
            let lo = self.lb(atom);
            let hi = self.ub(atom);
            match (lo, hi) {
                (Some(l), Some(h)) if l == h => facts.push(format!("{name} == {l}")),
                (Some(l), Some(h)) => facts.push(format!("{l} <= {name} <= {h}")),
                (Some(l), None) => facts.push(format!("{name} >= {l}")),
                (None, Some(h)) => facts.push(format!("{name} <= {h}")),
                (None, None) => {}
            }
        }
        for i in 0..atoms.len() {
            for j in (i + 1)..atoms.len() {
                let (Some(a), Some(b)) = (atoms.get(i), atoms.get(j)) else {
                    continue;
                };
                let (Some(na), Some(nb)) = (fmt_atom(a), fmt_atom(b)) else {
                    continue;
                };
                let ab = self.diff_ub(a, b);
                let ba = self.diff_ub(b, a);
                if ab == Some(0) && ba == Some(0) {
                    facts.push(format!("{na} == {nb}"));
                } else if ab == Some(-1) {
                    facts.push(format!("{na} < {nb}"));
                } else if ab == Some(0) {
                    facts.push(format!("{na} <= {nb}"));
                } else if ba == Some(-1) {
                    facts.push(format!("{nb} < {na}"));
                } else if ba == Some(0) {
                    facts.push(format!("{nb} <= {na}"));
                }
            }
        }
        facts
    }

    /// Copies all constraints on `src` onto `dst` (equivalence `dst == src`), then projects out `src` if temporary.
    pub(super) fn copy_atom_eq(&mut self, dst: Atom, src: Atom) {
        if dst != src {
            self.add_eq(dst, src, 0);
        }
    }
}

/// Checks whether a conjunction of `assumptions` semantically entails `target` over difference logic
/// (including `len(p) >= 0` axioms for all `ProofAtom::Len` atoms).
pub(crate) fn preds_entail(
    assumptions: &[ProofPred<ProofAtom>],
    target: &ProofPred<ProofAtom>,
) -> bool {
    let mapped_assumptions: Vec<ProofPred<Atom>> = assumptions
        .iter()
        .filter_map(|p| p.map_atoms(&mut |a| Some(Atom::Proof(a.clone()))))
        .collect();
    let Some(mapped_target) = target.map_atoms(&mut |a| Some(Atom::Proof(a.clone()))) else {
        return false;
    };
    let mut dbm = Dbm::new();
    let mut queue: Vec<ProofPred<Atom>> = mapped_assumptions;
    preds_entail_rec(&mut dbm, &mut queue, &mapped_target, 8)
}

fn preds_entail_rec(
    dbm: &mut Dbm,
    queue: &mut Vec<ProofPred<Atom>>,
    target: &ProofPred<Atom>,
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
