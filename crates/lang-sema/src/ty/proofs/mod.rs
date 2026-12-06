mod calls;
mod export;
mod lower;
mod refinements;

use lang_hir::DefinitionId;
use lang_source::span::{FileId, Span};
use lang_syntax::syntax::ExprId;
use serde::{Deserialize, Serialize};

use super::{
    ProofAstArg,
    dbm::{
        Atom, Dbm, FloatConstraint, KeyConst, PathStep, Place, ProofAtom, ProofPlace, ProofPred,
        preds_entail,
    },
};

/// Canonical static proof recorded in `.rili` function exports for ABI hashing and variance checking.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ExportProof {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) pred: Option<ProofPred<ProofAtom>>,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub(crate) fallback: String,
    /// True when the proof constrains only the `Some`/`Ok` payload of a fallible return (`?T`/`!<T, E>`).
    #[serde(default)]
    pub(crate) is_payload: bool,
}

/// Checks whether a set of exported static proofs semantically entails every target exported proof.
pub(crate) fn export_proofs_entail(assumptions: &[ExportProof], targets: &[ExportProof]) -> bool {
    let uncond_assumptions: Vec<ProofPred<ProofAtom>> = assumptions
        .iter()
        .filter(|p| !p.is_payload)
        .filter_map(|p| p.pred.clone())
        .collect();
    let all_assumptions: Vec<ProofPred<ProofAtom>> =
        assumptions.iter().filter_map(|p| p.pred.clone()).collect();
    for target in targets {
        if let Some(ref pred) = target.pred {
            let pool = if target.is_payload {
                &all_assumptions
            } else {
                &uncond_assumptions
            };
            if !preds_entail(pool, pred) {
                return false;
            }
        } else if !assumptions.iter().any(|a| {
            a.pred.is_none()
                && (!a.is_payload || target.is_payload)
                && a.fallback == target.fallback
        }) {
            return false;
        }
    }
    true
}

fn remap_pre_to_post_entry(pred: &ProofPred<ProofAtom>) -> Option<ProofPred<ProofAtom>> {
    pred.map_atoms(&mut |a| {
        Some(match a {
            ProofAtom::Val(pp) => ProofAtom::Val(ProofPlace {
                param_idx: pp.param_idx + 1,
                path: pp.path.clone(),
                is_entry: true,
            }),
            ProofAtom::Len(pp) => ProofAtom::Len(ProofPlace {
                param_idx: pp.param_idx + 1,
                path: pp.path.clone(),
                is_entry: true,
            }),
            ProofAtom::Const(c) => ProofAtom::Const(c.clone()),
        })
    })
}

/// Checks covariant postcondition entailment conditioned on `preconditions[Param -> Entry]`
/// and immutable-parameter frame equalities (`Param(i) == Entry(i)` for `Mode::Plain`).
pub(crate) fn export_proofs_entail_post(
    preconditions: &[ExportProof],
    param_modes: &[lang_syntax::syntax::Mode],
    assumptions: &[ExportProof],
    targets: &[ExportProof],
) -> bool {
    if targets.is_empty() {
        return true;
    }
    let mut base: Vec<ProofPred<ProofAtom>> = preconditions
        .iter()
        .filter_map(|p| p.pred.as_ref().and_then(remap_pre_to_post_entry))
        .collect();
    for (idx, &mode) in param_modes.iter().enumerate() {
        if mode == lang_syntax::syntax::Mode::Plain {
            let post_p = ProofPlace {
                param_idx: idx + 1,
                path: Vec::new(),
                is_entry: false,
            };
            let entry_p = ProofPlace {
                param_idx: idx + 1,
                path: Vec::new(),
                is_entry: true,
            };
            base.push(ProofPred::diff_eq(
                Some(ProofAtom::Val(post_p.clone())),
                Some(ProofAtom::Val(entry_p.clone())),
                0,
            ));
            base.push(ProofPred::diff_eq(
                Some(ProofAtom::Len(post_p)),
                Some(ProofAtom::Len(entry_p)),
                0,
            ));
        }
    }
    let mut uncond = base.clone();
    uncond.extend(
        assumptions
            .iter()
            .filter(|p| !p.is_payload)
            .filter_map(|p| p.pred.clone()),
    );
    let mut all = base;
    all.extend(assumptions.iter().filter_map(|p| p.pred.clone()));
    for target in targets {
        if let Some(ref pred) = target.pred {
            let pool = if target.is_payload { &all } else { &uncond };
            if !preds_entail(pool, pred) {
                return false;
            }
        } else if !assumptions.iter().any(|a| {
            a.pred.is_none()
                && (!a.is_payload || target.is_payload)
                && a.fallback == target.fallback
        }) {
            return false;
        }
    }
    true
}

impl ProofPred<ProofAtom> {
    pub(super) fn mentions_param0(&self) -> bool {
        self.any_atom(&mut |a| match a {
            ProofAtom::Val(pp) | ProofAtom::Len(pp) => pp.param_idx == 0,
            ProofAtom::Const(_) => false,
        })
    }

    pub(super) fn mentions_param0_as_bool(&self) -> bool {
        self.any_bool_atom(
            &mut |a| matches!(a, ProofAtom::Val(pp) if pp.param_idx == 0 && pp.path.is_empty()),
        )
    }

    pub(super) fn subst_param0_bool(&self, truth: bool) -> Self {
        self.subst_bool_atom(
            &mut |a| matches!(a, ProofAtom::Val(pp) if pp.param_idx == 0 && pp.path.is_empty()),
            truth,
        )
    }
}

impl ProofPred<ReturnAtom> {
    pub(super) fn mentions_subject(&self) -> bool {
        self.any_atom(&mut |a| matches!(a, ReturnAtom::SubjectVal(_) | ReturnAtom::SubjectLen(_)))
    }

    pub(super) fn mentions_subject_as_bool(&self) -> bool {
        self.any_bool_atom(&mut |a| matches!(a, ReturnAtom::SubjectVal(p) if p.is_empty()))
    }

    pub(super) fn subst_subject_bool(&self, truth: bool) -> Self {
        self.subst_bool_atom(
            &mut |a| matches!(a, ReturnAtom::SubjectVal(p) if p.is_empty()),
            truth,
        )
    }
}

/// Cached lowered representation of a decidable proof Type Function.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct LoweredTypeFn {
    pub(crate) pred: ProofPred<ProofAtom>,
    pub(crate) value_param_count: usize,
}

#[derive(Clone, Debug)]
pub(super) struct LowerError {
    pub(super) span: Span,
    pub(super) reason: &'static str,
}

/// An atom inside a call's instantiated return postcondition (stored per call `ExprId`).
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(super) enum ReturnAtom {
    /// Refers to the call's return value (or its `Some`/`Ok` payload when `is_payload` is true).
    SubjectVal(Vec<PathStep>),
    SubjectLen(Vec<PathStep>),
    /// Refers to an already-resolved caller DBM atom (e.g., `xs` in `SameLen(xs)`).
    Caller(Atom),
}

#[derive(Clone, Debug)]
pub(super) struct CallReturnProof {
    pub(super) pred: ProofPred<ReturnAtom>,
    /// True when the proof constrains the `Some(v)` / `Ok(v)` payload of `?T` / `!<T, E>`.
    pub(super) is_payload: bool,
}

/// Linear expression used when lowering Type-Function bodies and runtime guards.
#[derive(Clone, Debug)]
pub(super) enum LinExpr<A> {
    Const(i128),
    Pos { atom: A, offset: i128 },
    Neg { atom: A, offset: i128 },
    Diff { pos: A, neg: A, offset: i128 },
    General { terms: Vec<(A, i128)>, offset: i128 },
}

impl<A: Clone + Ord> LinExpr<A> {
    fn into_terms(self) -> (Vec<(A, i128)>, i128) {
        match self {
            Self::Const(c) => (Vec::new(), c),
            Self::Pos { atom, offset } => (vec![(atom, 1)], offset),
            Self::Neg { atom, offset } => (vec![(atom, -1)], offset),
            Self::Diff { pos, neg, offset } => (vec![(pos, 1), (neg, -1)], offset),
            Self::General { terms, offset } => (terms, offset),
        }
    }

    fn from_terms(mut terms: Vec<(A, i128)>, offset: i128) -> Option<Self> {
        terms.sort_by(|(a, _), (b, _)| a.cmp(b));
        let mut merged: Vec<(A, i128)> = Vec::with_capacity(terms.len());
        for (a, c) in terms {
            if c == 0 {
                continue;
            }
            if let Some(last) = merged.last_mut()
                && last.0 == a
            {
                last.1 = last.1.checked_add(c)?;
                if last.1 == 0 {
                    merged.pop();
                }
            } else {
                merged.push((a, c));
            }
        }
        Some(match merged.as_slice() {
            [] => Self::Const(offset),
            [(a, 1)] => Self::Pos {
                atom: a.clone(),
                offset,
            },
            [(a, -1)] => Self::Neg {
                atom: a.clone(),
                offset,
            },
            [(a, 1), (b, -1)] => Self::Diff {
                pos: a.clone(),
                neg: b.clone(),
                offset,
            },
            [(a, -1), (b, 1)] => Self::Diff {
                pos: b.clone(),
                neg: a.clone(),
                offset,
            },
            _ => Self::General {
                terms: merged,
                offset,
            },
        })
    }

    pub(super) fn scale(self, factor: i128) -> Option<Self> {
        if factor == 0 {
            return Some(Self::Const(0));
        }
        if factor == 1 {
            return Some(self);
        }
        if factor == -1 {
            return self.neg();
        }
        let (terms, offset) = self.into_terms();
        let new_offset = offset.checked_mul(factor)?;
        let mut scaled = Vec::with_capacity(terms.len());
        for (a, c) in terms {
            scaled.push((a, c.checked_mul(factor)?));
        }
        Self::from_terms(scaled, new_offset)
    }

    pub(super) fn add(self, other: Self) -> Option<Self> {
        use LinExpr::*;
        match (self, other) {
            (Const(a), Const(b)) => Some(Const(a.checked_add(b)?)),
            (Pos { atom, offset }, Const(c)) | (Const(c), Pos { atom, offset }) => Some(Pos {
                atom,
                offset: offset.checked_add(c)?,
            }),
            (Neg { atom, offset }, Const(c)) | (Const(c), Neg { atom, offset }) => Some(Neg {
                atom,
                offset: offset.checked_add(c)?,
            }),
            (Diff { pos, neg, offset }, Const(c)) | (Const(c), Diff { pos, neg, offset }) => {
                Some(Diff {
                    pos,
                    neg,
                    offset: offset.checked_add(c)?,
                })
            }
            (
                Pos {
                    atom: a,
                    offset: oa,
                },
                Neg {
                    atom: b,
                    offset: ob,
                },
            )
            | (
                Neg {
                    atom: b,
                    offset: ob,
                },
                Pos {
                    atom: a,
                    offset: oa,
                },
            ) => {
                let offset = oa.checked_add(ob)?;
                if a == b {
                    Some(Const(offset))
                } else {
                    Some(Diff {
                        pos: a,
                        neg: b,
                        offset,
                    })
                }
            }
            (lhs, rhs) => {
                let (mut t1, o1) = lhs.into_terms();
                let (t2, o2) = rhs.into_terms();
                t1.extend(t2);
                Self::from_terms(t1, o1.checked_add(o2)?)
            }
        }
    }

    pub(super) fn neg(self) -> Option<Self> {
        use LinExpr::*;
        match self {
            Const(c) => Some(Const(c.checked_neg()?)),
            Pos { atom, offset } => Some(Neg {
                atom,
                offset: offset.checked_neg()?,
            }),
            Neg { atom, offset } => Some(Pos {
                atom,
                offset: offset.checked_neg()?,
            }),
            Diff { pos, neg, offset } => Some(Diff {
                pos: neg,
                neg: pos,
                offset: offset.checked_neg()?,
            }),
            General { terms, offset } => {
                let mut neg_terms = Vec::with_capacity(terms.len());
                for (a, c) in terms {
                    neg_terms.push((a, c.checked_neg()?));
                }
                Some(General {
                    terms: neg_terms,
                    offset: offset.checked_neg()?,
                })
            }
        }
    }

    pub(super) fn sub(self, other: Self) -> Option<Self> {
        self.add(other.neg()?)
    }

    /// Lower `lhs op rhs` into an NNF `ProofPred<A>`.
    pub(super) fn compare(op: &str, lhs: Self, rhs: Self) -> Option<ProofPred<A>> {
        // Fast path: preserve exact `DiffEq3` (`target == hi - lo + bonus`) for slice-length conservation.
        if matches!(op, "==" | "!=") {
            let negated = op == "!=";
            match (&lhs, &rhs) {
                (
                    LinExpr::Pos {
                        atom: target,
                        offset: ot,
                    },
                    LinExpr::Diff {
                        pos: hi,
                        neg: lo,
                        offset: od,
                    },
                )
                | (
                    LinExpr::Diff {
                        pos: hi,
                        neg: lo,
                        offset: od,
                    },
                    LinExpr::Pos {
                        atom: target,
                        offset: ot,
                    },
                ) => {
                    return Some(ProofPred::DiffEq3 {
                        target: target.clone(),
                        hi: hi.clone(),
                        lo: lo.clone(),
                        bonus: od.checked_sub(*ot)?,
                        negated,
                    });
                }
                (
                    LinExpr::Neg {
                        atom: target,
                        offset: ot,
                    },
                    LinExpr::Diff {
                        pos: hi,
                        neg: lo,
                        offset: od,
                    },
                )
                | (
                    LinExpr::Diff {
                        pos: hi,
                        neg: lo,
                        offset: od,
                    },
                    LinExpr::Neg {
                        atom: target,
                        offset: ot,
                    },
                ) => {
                    return Some(ProofPred::DiffEq3 {
                        target: target.clone(),
                        hi: lo.clone(),
                        lo: hi.clone(),
                        bonus: ot.checked_sub(*od)?,
                        negated,
                    });
                }
                _ => {}
            }
        }
        let delta = lhs.sub(rhs)?;
        // `delta op 0`
        let (a, b, offset) = match delta {
            LinExpr::Const(k) => {
                let holds = match op {
                    "==" => k == 0,
                    "!=" => k != 0,
                    "<" => k < 0,
                    "<=" => k <= 0,
                    ">" => k > 0,
                    ">=" => k >= 0,
                    _ => return None,
                };
                return Some(if holds {
                    ProofPred::True
                } else {
                    ProofPred::False
                });
            }
            LinExpr::Pos { atom, offset } => (Some(atom), None, offset),
            LinExpr::Neg { atom, offset } => (None, Some(atom), offset),
            LinExpr::Diff { pos, neg, offset } => (Some(pos), Some(neg), offset),
            LinExpr::General { terms, offset } => {
                let rhs_c = offset.checked_neg()?;
                let mut neg_terms = Vec::with_capacity(terms.len());
                for (atom, c) in &terms {
                    neg_terms.push((atom.clone(), c.checked_neg()?));
                }
                return Some(match op {
                    "<=" => ProofPred::lin_le(terms, rhs_c),
                    "<" => ProofPred::lin_le(terms, rhs_c.checked_sub(1)?),
                    ">=" => ProofPred::lin_le(neg_terms, offset),
                    ">" => ProofPred::lin_le(neg_terms, offset.checked_sub(1)?),
                    "==" => ProofPred::and(vec![
                        ProofPred::lin_le(terms, rhs_c),
                        ProofPred::lin_le(neg_terms, offset),
                    ]),
                    "!=" => ProofPred::or(vec![
                        ProofPred::lin_le(terms, rhs_c.checked_sub(1)?),
                        ProofPred::lin_le(neg_terms, offset.checked_sub(1)?),
                    ]),
                    _ => return None,
                });
            }
        };
        // We have `(a - b) + offset op 0`, i.e., `a - b op -offset`.
        let rhs_c = offset.checked_neg()?;
        Some(match op {
            "<=" => ProofPred::diff_le(a, b, rhs_c),
            "<" => ProofPred::diff_le(a, b, rhs_c.checked_sub(1)?),
            ">=" => ProofPred::diff_le(b, a, offset),
            ">" => ProofPred::diff_le(b, a, offset.checked_sub(1)?),
            "==" => ProofPred::diff_eq(a, b, rhs_c),
            "!=" => ProofPred::diff_ne(a, b, rhs_c),
            _ => return None,
        })
    }
}

#[derive(Clone)]
pub(in crate::ty) enum TfLocal {
    Place(ProofPlace),
    FloatPlace(ProofPlace),
    Lin(LinExpr<ProofAtom>),
    Pred(ProofPred<ProofAtom>),
    Const(KeyConst),
    Range {
        lo: Option<Box<TfLocal>>,
        hi: Option<Box<TfLocal>>,
        inclusive: bool,
        is_float: bool,
    },
    TypeFnRef(DefinitionId),
    Closure(FileId, ExprId),
}

/// An argument supplied to a static proof during instantiation.
#[derive(Clone)]
pub(super) enum ProofArgVal {
    Place(Place),
    Atom(Atom),
    Expr(ExprId),
    TupleExprs(Vec<ExprId>),
    Const(i128),
    KeyConst(KeyConst),
    Range {
        lo: Option<Box<ProofArgVal>>,
        hi: Option<Box<ProofArgVal>>,
        inclusive: bool,
        is_float: bool,
    },
    TypeFnRef(DefinitionId),
    Closure(FileId, ExprId),
}

pub(super) fn ast_arg_to_proof_val(opt: Option<ProofAstArg>) -> ProofArgVal {
    match opt {
        Some(ProofAstArg::Expr(e)) => ProofArgVal::Expr(e),
        Some(ProofAstArg::TypeFnRef(id)) => ProofArgVal::TypeFnRef(id),
        None => ProofArgVal::Const(0),
    }
}

fn lower_range_pred(
    subject: &TfLocal,
    lo: Option<&TfLocal>,
    hi: Option<&TfLocal>,
    inclusive: bool,
    is_float: bool,
    span: Span,
) -> Result<ProofPred<ProofAtom>, LowerError> {
    let treat_as_float = is_float
        || matches!(subject, TfLocal::FloatPlace(_))
        || matches!(
            lo,
            Some(TfLocal::FloatPlace(_) | TfLocal::Const(KeyConst::F64(_)))
        )
        || matches!(
            hi,
            Some(TfLocal::FloatPlace(_) | TfLocal::Const(KeyConst::F64(_)))
        );
    if treat_as_float {
        let to_atom = |v: &TfLocal| -> Option<ProofAtom> {
            match v {
                TfLocal::Place(p) | TfLocal::FloatPlace(p) => Some(ProofAtom::Val(p.clone())),
                TfLocal::Const(kc) => Some(ProofAtom::Const(kc.clone())),
                _ => None,
            }
        };
        let subj_atom = to_atom(subject).ok_or(LowerError {
            span,
            reason: "float range subject is outside the decidable proof fragment",
        })?;
        let mut parts = vec![ProofPred::FloatBound {
            atom: subj_atom.clone(),
            constraint: FloatConstraint::Finite,
            rhs: None,
            negated: false,
        }];
        if let Some(lo_v) = lo {
            let lo_atom = to_atom(lo_v).ok_or(LowerError {
                span,
                reason: "float range lower bound is outside the decidable proof fragment",
            })?;
            parts.push(ProofPred::FloatBound {
                atom: subj_atom.clone(),
                constraint: FloatConstraint::Ge,
                rhs: Some(lo_atom),
                negated: false,
            });
        }
        if let Some(hi_v) = hi {
            let hi_atom = to_atom(hi_v).ok_or(LowerError {
                span,
                reason: "float range upper bound is outside the decidable proof fragment",
            })?;
            parts.push(ProofPred::FloatBound {
                atom: subj_atom,
                constraint: if inclusive {
                    FloatConstraint::Le
                } else {
                    FloatConstraint::Lt
                },
                rhs: Some(hi_atom),
                negated: false,
            });
        }
        return Ok(ProofPred::and(parts));
    }
    let to_lin = |v: &TfLocal| -> Option<LinExpr<ProofAtom>> {
        match v {
            TfLocal::Place(p) => Some(LinExpr::Pos {
                atom: ProofAtom::Val(p.clone()),
                offset: 0,
            }),
            TfLocal::Lin(l) => Some(l.clone()),
            TfLocal::Const(KeyConst::Int(c)) => Some(LinExpr::Const(*c)),
            _ => None,
        }
    };
    let subj_lin = to_lin(subject).ok_or(LowerError {
        span,
        reason: "integer range subject is outside the decidable proof fragment",
    })?;
    let mut parts = Vec::new();
    if let Some(lo_v) = lo {
        let lo_lin = to_lin(lo_v).ok_or(LowerError {
            span,
            reason: "integer range lower bound is outside the decidable proof fragment",
        })?;
        parts.push(
            LinExpr::compare(">=", subj_lin.clone(), lo_lin).ok_or(LowerError {
                span,
                reason: "non-linear range comparison",
            })?,
        );
    }
    if let Some(hi_v) = hi {
        let hi_lin = to_lin(hi_v).ok_or(LowerError {
            span,
            reason: "integer range upper bound is outside the decidable proof fragment",
        })?;
        let op = if inclusive { "<=" } else { "<" };
        parts.push(LinExpr::compare(op, subj_lin, hi_lin).ok_or(LowerError {
            span,
            reason: "non-linear range comparison",
        })?);
    }
    Ok(ProofPred::and(parts))
}

enum FalliblePayload {
    Vacuous,
    Payload(ExprId),
    PassThrough(ExprId),
}

enum CallerArgRef {
    Place(Place),
    Const(i128),
    KeyConst(KeyConst),
    Atom(Atom),
}

fn instantiate_return_proof_pred(
    dbm: &mut Dbm,
    pred: &ProofPred<ProofAtom>,
    extra_resolved: &[Option<CallerArgRef>],
) -> Option<ProofPred<ReturnAtom>> {
    fn map_atom(
        dbm: &mut Dbm,
        atom: &ProofAtom,
        extra_resolved: &[Option<CallerArgRef>],
    ) -> Option<ReturnAtom> {
        match atom {
            ProofAtom::Val(pp) if pp.param_idx == 0 => {
                Some(ReturnAtom::SubjectVal(pp.path.clone()))
            }
            ProofAtom::Len(pp) if pp.param_idx == 0 => {
                Some(ReturnAtom::SubjectLen(pp.path.clone()))
            }
            ProofAtom::Val(pp) => {
                let arg = extra_resolved.get(pp.param_idx - 1)?.as_ref()?;
                match arg {
                    CallerArgRef::Place(base) => {
                        let mut p = base.clone();
                        p.path.extend(pp.path.iter().cloned());
                        Some(ReturnAtom::Caller(Atom::Val(p)))
                    }
                    CallerArgRef::Const(c) if pp.path.is_empty() => {
                        let t = dbm.fresh_temp();
                        dbm.add_eq(t.clone(), Atom::Zero, *c);
                        Some(ReturnAtom::Caller(t))
                    }
                    CallerArgRef::KeyConst(kc) if pp.path.is_empty() => {
                        Some(ReturnAtom::Caller(Atom::KeyConst(kc.clone())))
                    }
                    CallerArgRef::Atom(a) if pp.path.is_empty() => {
                        Some(ReturnAtom::Caller(a.clone()))
                    }
                    _ => None,
                }
            }
            ProofAtom::Len(pp) => {
                let arg = extra_resolved.get(pp.param_idx - 1)?.as_ref()?;
                match arg {
                    CallerArgRef::Place(base) => {
                        let mut p = base.clone();
                        p.path.extend(pp.path.iter().cloned());
                        Some(ReturnAtom::Caller(Atom::Len(p)))
                    }
                    _ => None,
                }
            }
            ProofAtom::Const(kc) => Some(ReturnAtom::Caller(Atom::KeyConst(kc.clone()))),
        }
    }
    Some(match pred {
        ProofPred::True => ProofPred::True,
        ProofPred::False => ProofPred::False,
        ProofPred::DiffLe { lhs, rhs, bound } => ProofPred::diff_le(
            match lhs {
                Some(a) => Some(map_atom(dbm, a, extra_resolved)?),
                None => None,
            },
            match rhs {
                Some(b) => Some(map_atom(dbm, b, extra_resolved)?),
                None => None,
            },
            *bound,
        ),
        ProofPred::DiffNe { lhs, rhs, offset } => ProofPred::diff_ne(
            match lhs {
                Some(a) => Some(map_atom(dbm, a, extra_resolved)?),
                None => None,
            },
            match rhs {
                Some(b) => Some(map_atom(dbm, b, extra_resolved)?),
                None => None,
            },
            *offset,
        ),
        ProofPred::DiffEq3 {
            target,
            hi,
            lo,
            bonus,
            negated,
        } => ProofPred::DiffEq3 {
            target: map_atom(dbm, target, extra_resolved)?,
            hi: map_atom(dbm, hi, extra_resolved)?,
            lo: map_atom(dbm, lo, extra_resolved)?,
            bonus: *bonus,
            negated: *negated,
        },
        ProofPred::Contains {
            container,
            key,
            negated,
        } => ProofPred::Contains {
            container: map_atom(dbm, container, extra_resolved)?,
            key: map_atom(dbm, key, extra_resolved)?,
            negated: *negated,
        },
        ProofPred::Bool { atom, negated } => match atom {
            ProofAtom::Const(KeyConst::Bool(b)) => {
                if *b ^ *negated {
                    ProofPred::True
                } else {
                    ProofPred::False
                }
            }
            ProofAtom::Val(pp) if pp.param_idx > 0 && pp.path.is_empty() => {
                let arg = extra_resolved.get(pp.param_idx - 1)?.as_ref()?;
                match arg {
                    CallerArgRef::KeyConst(KeyConst::Bool(b)) => {
                        if *b ^ *negated {
                            ProofPred::True
                        } else {
                            ProofPred::False
                        }
                    }
                    _ => ProofPred::Bool {
                        atom: map_atom(dbm, atom, extra_resolved)?,
                        negated: *negated,
                    },
                }
            }
            _ => ProofPred::Bool {
                atom: map_atom(dbm, atom, extra_resolved)?,
                negated: *negated,
            },
        },
        ProofPred::LinLe { terms, bound } => {
            let mut mapped = Vec::with_capacity(terms.len());
            for (a, c) in terms {
                mapped.push((map_atom(dbm, a, extra_resolved)?, *c));
            }
            ProofPred::LinLe {
                terms: mapped,
                bound: *bound,
            }
        }
        ProofPred::MulLe { a, b, rhs, negated } => ProofPred::MulLe {
            a: map_atom(dbm, a, extra_resolved)?,
            b: map_atom(dbm, b, extra_resolved)?,
            rhs: map_atom(dbm, rhs, extra_resolved)?,
            negated: *negated,
        },
        ProofPred::FloatBound {
            atom,
            constraint,
            rhs,
            negated,
        } => ProofPred::FloatBound {
            atom: map_atom(dbm, atom, extra_resolved)?,
            constraint: *constraint,
            rhs: match rhs {
                Some(r) => Some(map_atom(dbm, r, extra_resolved)?),
                None => None,
            },
            negated: *negated,
        },
        ProofPred::And(ps) => {
            let mut out = Vec::with_capacity(ps.len());
            for p in ps {
                out.push(instantiate_return_proof_pred(dbm, p, extra_resolved)?);
            }
            ProofPred::and(out)
        }
        ProofPred::Or(ps) => {
            let mut out = Vec::with_capacity(ps.len());
            for p in ps {
                out.push(instantiate_return_proof_pred(dbm, p, extra_resolved)?);
            }
            ProofPred::or(out)
        }
    })
}

pub(super) fn instantiate_call_return_pred(
    pred: &ProofPred<ReturnAtom>,
    target: &Place,
) -> Option<ProofPred<Atom>> {
    pred.map_atoms(&mut |ra| match ra {
        ReturnAtom::SubjectVal(path) => {
            let mut p = target.clone();
            p.path.extend(path.iter().cloned());
            Some(Atom::Val(p))
        }
        ReturnAtom::SubjectLen(path) => {
            let mut p = target.clone();
            p.path.extend(path.iter().cloned());
            Some(Atom::Len(p))
        }
        ReturnAtom::Caller(a) => Some(a.clone()),
    })
}

fn combine_if_pred(
    c: ProofPred<ProofAtom>,
    y: ProofPred<ProofAtom>,
    n: ProofPred<ProofAtom>,
) -> ProofPred<ProofAtom> {
    match (&y, &n) {
        (ProofPred::True, ProofPred::False) => c,
        (ProofPred::False, ProofPred::True) => c.negate(),
        (ProofPred::True, _) => ProofPred::or(vec![c, n]),
        (_, ProofPred::False) => ProofPred::and(vec![c, y]),
        (ProofPred::False, _) => ProofPred::and(vec![c.negate(), n]),
        (_, ProofPred::True) => ProofPred::or(vec![c.negate(), y]),
        _ => ProofPred::or(vec![
            ProofPred::and(vec![c.clone(), y]),
            ProofPred::and(vec![c.negate(), n]),
        ]),
    }
}

fn substitute_tf_pred(
    pred: &ProofPred<ProofAtom>,
    args: &[TfLocal],
) -> Option<ProofPred<ProofAtom>> {
    fn subst_atom(opt: &Option<ProofAtom>, args: &[TfLocal]) -> Option<LinExpr<ProofAtom>> {
        let Some(atom) = opt else {
            return Some(LinExpr::Const(0));
        };
        match atom {
            ProofAtom::Val(pp) => match args.get(pp.param_idx)? {
                TfLocal::Place(base) => {
                    let mut p = base.clone();
                    p.path.extend(pp.path.iter().cloned());
                    Some(LinExpr::Pos {
                        atom: ProofAtom::Val(p),
                        offset: 0,
                    })
                }
                TfLocal::Lin(lin) if pp.path.is_empty() => Some(lin.clone()),
                TfLocal::Const(KeyConst::Int(c)) if pp.path.is_empty() => Some(LinExpr::Const(*c)),
                _ => None,
            },
            ProofAtom::Len(pp) => match args.get(pp.param_idx)? {
                TfLocal::Place(base) => {
                    let mut p = base.clone();
                    p.path.extend(pp.path.iter().cloned());
                    Some(LinExpr::Pos {
                        atom: ProofAtom::Len(p),
                        offset: 0,
                    })
                }
                _ => None,
            },
            ProofAtom::Const(KeyConst::Int(c)) => Some(LinExpr::Const(*c)),
            ProofAtom::Const(_) => None,
        }
    }
    fn subst_raw_atom(atom: &ProofAtom, args: &[TfLocal]) -> Option<ProofAtom> {
        match atom {
            ProofAtom::Const(kc) => Some(ProofAtom::Const(kc.clone())),
            ProofAtom::Val(pp) => match args.get(pp.param_idx)? {
                TfLocal::Place(base) | TfLocal::FloatPlace(base) => {
                    let mut p = base.clone();
                    p.path.extend(pp.path.iter().cloned());
                    Some(ProofAtom::Val(p))
                }
                TfLocal::Const(kc) if pp.path.is_empty() => Some(ProofAtom::Const(kc.clone())),
                TfLocal::Lin(LinExpr::Const(c)) if pp.path.is_empty() => {
                    Some(ProofAtom::Const(KeyConst::Int(*c)))
                }
                TfLocal::Lin(LinExpr::Pos {
                    atom: ProofAtom::Val(p),
                    offset: 0,
                }) if pp.path.is_empty() => Some(ProofAtom::Val(p.clone())),
                _ => None,
            },
            ProofAtom::Len(pp) => match args.get(pp.param_idx)? {
                TfLocal::Place(base) => {
                    let mut p = base.clone();
                    p.path.extend(pp.path.iter().cloned());
                    Some(ProofAtom::Len(p))
                }
                _ => None,
            },
        }
    }
    Some(match pred {
        ProofPred::True => ProofPred::True,
        ProofPred::False => ProofPred::False,
        ProofPred::DiffLe { lhs, rhs, bound } => {
            let l = subst_atom(lhs, args)?;
            let r = subst_atom(rhs, args)?.add(LinExpr::Const(*bound))?;
            LinExpr::compare("<=", l, r)?
        }
        ProofPred::DiffNe { lhs, rhs, offset } => {
            let l = subst_atom(lhs, args)?;
            let r = subst_atom(rhs, args)?.add(LinExpr::Const(*offset))?;
            LinExpr::compare("!=", l, r)?
        }
        ProofPred::DiffEq3 {
            target,
            hi,
            lo,
            bonus,
            negated,
        } => {
            let l = subst_atom(&Some(target.clone()), args)?;
            let h = subst_atom(&Some(hi.clone()), args)?;
            let lo_e = subst_atom(&Some(lo.clone()), args)?;
            let r = h.sub(lo_e)?.add(LinExpr::Const(*bonus))?;
            LinExpr::compare(if *negated { "!=" } else { "==" }, l, r)?
        }
        ProofPred::Contains {
            container,
            key,
            negated,
        } => ProofPred::Contains {
            container: subst_raw_atom(container, args)?,
            key: subst_raw_atom(key, args)?,
            negated: *negated,
        },
        ProofPred::Bool { atom, negated } => match atom {
            ProofAtom::Const(KeyConst::Bool(b)) => {
                if *b ^ *negated {
                    ProofPred::True
                } else {
                    ProofPred::False
                }
            }
            ProofAtom::Val(pp) => match args.get(pp.param_idx)? {
                TfLocal::Pred(p) if pp.path.is_empty() => {
                    if *negated {
                        p.negate()
                    } else {
                        p.clone()
                    }
                }
                TfLocal::Const(KeyConst::Bool(b)) if pp.path.is_empty() => {
                    if *b ^ *negated {
                        ProofPred::True
                    } else {
                        ProofPred::False
                    }
                }
                TfLocal::Place(base) => {
                    let mut p = base.clone();
                    p.path.extend(pp.path.iter().cloned());
                    ProofPred::Bool {
                        atom: ProofAtom::Val(p),
                        negated: *negated,
                    }
                }
                _ => return None,
            },
            _ => return None,
        },
        ProofPred::LinLe { terms, bound } => {
            let mut acc = LinExpr::Const(0);
            for (a, c) in terms {
                let scaled = subst_atom(&Some(a.clone()), args)?.scale(*c)?;
                acc = acc.add(scaled)?;
            }
            LinExpr::compare("<=", acc, LinExpr::Const(*bound))?
        }
        ProofPred::MulLe { a, b, rhs, negated } => ProofPred::MulLe {
            a: subst_raw_atom(a, args)?,
            b: subst_raw_atom(b, args)?,
            rhs: subst_raw_atom(rhs, args)?,
            negated: *negated,
        },
        ProofPred::FloatBound {
            atom,
            constraint,
            rhs,
            negated,
        } => ProofPred::FloatBound {
            atom: subst_raw_atom(atom, args)?,
            constraint: *constraint,
            rhs: match rhs {
                Some(r) => Some(subst_raw_atom(r, args)?),
                None => None,
            },
            negated: *negated,
        },
        ProofPred::And(ps) => {
            let mut out = Vec::with_capacity(ps.len());
            for p in ps {
                out.push(substitute_tf_pred(p, args)?);
            }
            ProofPred::and(out)
        }
        ProofPred::Or(ps) => {
            let mut out = Vec::with_capacity(ps.len());
            for p in ps {
                out.push(substitute_tf_pred(p, args)?);
            }
            ProofPred::or(out)
        }
    })
}
