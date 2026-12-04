use std::collections::{HashMap, HashSet};

use lang_hir::{DefinitionId, Intrinsic};
use lang_source::{
    diag::{Code, Diagnostic},
    span::{FileId, Span},
};
use lang_syntax::syntax::{self, Expr, ExprId, Member, Pattern, StmtKind, Type, TypeDefinition};
use num_traits::ToPrimitive;
use serde::{Deserialize, Serialize};

use super::{
    GenericValue, ProofAstArg, Ty, Value,
    check::{Checker, Env, Phase},
    dbm::{
        Atom, Dbm, FloatConstraint, KeyConst, Place, ProofAtom, ProofPlace, ProofPred, preds_entail,
    },
    forms::partition_type_fn_params,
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
    SubjectVal(Vec<String>),
    SubjectLen(Vec<String>),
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

impl Checker<'_> {
    // -------------------------------------------------------------------------
    // 1. Type-Function AST -> NNF ProofPred Lowering (cached per DefinitionId)
    // -------------------------------------------------------------------------

    pub(crate) fn tf_needs_call_specialization(&self, tf_id: DefinitionId) -> bool {
        let def = self.hir.definition(tf_id);
        let Some(stmt) = def.stmt else {
            return false;
        };
        let file = def.name.span.file;
        let StmtKind::Type(decl) = &self.ast(file).stmt(stmt).value.kind else {
            return false;
        };
        let TypeDefinition::Function(params, body) = &decl.definition else {
            return false;
        };
        let has_tf_param = params.iter().any(|p| {
            p.bound
                .iter()
                .any(|&b| matches!(self.ast(file).ty(b).value, Type::TypeFn { .. }))
        });
        if has_tf_param {
            return true;
        }
        self.expr_needs_tf_specialization(file, *body)
    }

    fn expr_needs_tf_specialization(&self, file: FileId, expr: ExprId) -> bool {
        let ast = self.ast(file);
        match &ast.expr(expr).value {
            Expr::Match { value, arms, .. } => {
                matches!(ast.expr(*value).value, Expr::Quote(_))
                    || self.expr_needs_tf_specialization(file, *value)
                    || arms
                        .iter()
                        .any(|a| self.expr_needs_tf_specialization(file, a.body))
            }
            Expr::Path(path) => {
                if path
                    .segments
                    .last()
                    .is_some_and(|s| !s.arguments.is_empty())
                    && let Some(id) = self.resolve(path.span)
                    && self.hir.definition(id).kind != lang_hir::DefinitionKind::Type
                {
                    return true;
                }
                false
            }
            Expr::Block { statements, .. } => {
                statements.iter().any(|&s| match &ast.stmt(s).value.kind {
                    StmtKind::Expr(e) => self.expr_needs_tf_specialization(file, *e),
                    StmtKind::Binding { value: Some(e), .. } => {
                        self.expr_needs_tf_specialization(file, *e)
                    }
                    _ => false,
                })
            }
            Expr::If {
                condition, yes, no, ..
            } => {
                condition
                    .as_single_expr()
                    .is_some_and(|c| self.expr_needs_tf_specialization(file, c))
                    || self.expr_needs_tf_specialization(file, *yes)
                    || no.is_some_and(|n| self.expr_needs_tf_specialization(file, n))
            }
            Expr::Unary { value, .. } => self.expr_needs_tf_specialization(file, *value),
            Expr::Binary { left, right, .. } => {
                self.expr_needs_tf_specialization(file, *left)
                    || self.expr_needs_tf_specialization(file, *right)
            }
            _ => false,
        }
    }

    fn proof_arg_is_f64(&self, env: &Env, arg: &ProofArgVal) -> bool {
        match arg {
            ProofArgVal::Expr(e) => self
                .types
                .get(&self.ast(env.file).expr(*e).span)
                .is_some_and(|t| t.erased_base() == Ty::F64),
            ProofArgVal::Place(p) => {
                p.path.is_empty()
                    && self
                        .bindings
                        .get(&p.root)
                        .is_some_and(|t| t.erased_base() == Ty::F64)
            }
            ProofArgVal::KeyConst(KeyConst::F64(_)) => true,
            _ => false,
        }
    }

    pub(super) fn lower_and_instantiate_proof(
        &mut self,
        env: &Env,
        dbm: &mut Dbm,
        tf_id: DefinitionId,
        arg_vals: &[ProofArgVal],
    ) -> Result<Option<ProofPred<Atom>>, LowerError> {
        if !self.tf_needs_call_specialization(tf_id) {
            let lowered = self.lower_type_fn(tf_id)?;
            return Ok(self.instantiate_proof_pred(env, dbm, &lowered.pred, arg_vals));
        }
        let mut extended = arg_vals.to_vec();
        let mut tf_args = Vec::with_capacity(arg_vals.len());
        let subject_is_f64 = arg_vals
            .first()
            .is_some_and(|a| self.proof_arg_is_f64(env, a));
        for (idx, arg) in arg_vals.iter().enumerate() {
            match arg {
                ProofArgVal::TypeFnRef(pred_id) => {
                    tf_args.push(TfLocal::TypeFnRef(*pred_id));
                }
                ProofArgVal::Closure(cfile, cexpr) => {
                    tf_args.push(TfLocal::Closure(*cfile, *cexpr));
                }
                ProofArgVal::Expr(e)
                    if matches!(self.ast(env.file).expr(*e).value, Expr::Closure { .. }) =>
                {
                    tf_args.push(TfLocal::Closure(env.file, *e));
                }
                ProofArgVal::Range {
                    lo,
                    hi,
                    inclusive,
                    is_float,
                } => {
                    let treat_float = *is_float || subject_is_f64;
                    let lo_tf = lo.as_deref().map(|v| {
                        let slot = extended.len();
                        extended.push(v.clone());
                        let place = ProofPlace {
                            param_idx: slot,
                            path: Vec::new(),
                            is_entry: false,
                        };
                        Box::new(if treat_float {
                            TfLocal::FloatPlace(place)
                        } else {
                            TfLocal::Place(place)
                        })
                    });
                    let hi_tf = hi.as_deref().map(|v| {
                        let slot = extended.len();
                        extended.push(v.clone());
                        let place = ProofPlace {
                            param_idx: slot,
                            path: Vec::new(),
                            is_entry: false,
                        };
                        Box::new(if treat_float {
                            TfLocal::FloatPlace(place)
                        } else {
                            TfLocal::Place(place)
                        })
                    });
                    tf_args.push(TfLocal::Range {
                        lo: lo_tf,
                        hi: hi_tf,
                        inclusive: *inclusive,
                        is_float: treat_float,
                    });
                }
                ProofArgVal::Expr(e)
                    if let Expr::Range {
                        start,
                        end,
                        inclusive,
                    } = self.ast(env.file).expr(*e).value =>
                {
                    let treat_float = subject_is_f64
                        || start.into_iter().chain(end).any(|b| {
                            self.types
                                .get(&self.ast(env.file).expr(b).span)
                                .is_some_and(|t| t.erased_base() == Ty::F64)
                        });
                    let lo_tf = start.map(|lo_e| {
                        let slot = extended.len();
                        extended.push(ProofArgVal::Expr(lo_e));
                        let place = ProofPlace {
                            param_idx: slot,
                            path: Vec::new(),
                            is_entry: false,
                        };
                        Box::new(if treat_float {
                            TfLocal::FloatPlace(place)
                        } else {
                            TfLocal::Place(place)
                        })
                    });
                    let hi_tf = end.map(|hi_e| {
                        let slot = extended.len();
                        extended.push(ProofArgVal::Expr(hi_e));
                        let place = ProofPlace {
                            param_idx: slot,
                            path: Vec::new(),
                            is_entry: false,
                        };
                        Box::new(if treat_float {
                            TfLocal::FloatPlace(place)
                        } else {
                            TfLocal::Place(place)
                        })
                    });
                    tf_args.push(TfLocal::Range {
                        lo: lo_tf,
                        hi: hi_tf,
                        inclusive,
                        is_float: treat_float,
                    });
                }
                _ => {
                    let place = ProofPlace {
                        param_idx: idx,
                        path: Vec::new(),
                        is_entry: false,
                    };
                    if self.proof_arg_is_f64(env, arg) {
                        tf_args.push(TfLocal::FloatPlace(place));
                    } else {
                        tf_args.push(TfLocal::Place(place));
                    }
                }
            }
        }
        let mut stack = HashSet::new();
        let pred = self.lower_type_fn_with_tf_args(tf_id, &tf_args, &mut stack)?;
        Ok(self.instantiate_proof_pred(env, dbm, &pred, &extended))
    }

    pub(crate) fn lower_type_fn_with_tf_args(
        &mut self,
        tf_id: DefinitionId,
        tf_args: &[TfLocal],
        stack: &mut HashSet<DefinitionId>,
    ) -> Result<ProofPred<ProofAtom>, LowerError> {
        let span = self.hir.definition(tf_id).name.span;
        if !self.tf_needs_call_specialization(tf_id) {
            let lowered = if stack.is_empty() {
                self.lower_type_fn(tf_id)?
            } else {
                self.lower_type_fn_inner(tf_id, stack)?
            };
            return substitute_tf_pred(&lowered.pred, tf_args).ok_or(LowerError {
                span,
                reason: "could not substitute arguments into proof type function",
            });
        }
        if !stack.insert(tf_id) {
            return Err(LowerError {
                span,
                reason: "recursive type function cannot be lowered to a symbolic runtime proof",
            });
        }
        let result = (|| {
            let def = self.hir.definition(tf_id);
            let Some(stmt) = def.stmt else {
                return Err(LowerError {
                    span,
                    reason: "type function has no body",
                });
            };
            let file = def.name.span.file;
            let scope = def.scope;
            let StmtKind::Type(decl) = &self.ast(file).stmt(stmt).value.kind else {
                return Err(LowerError {
                    span,
                    reason: "expected a type function declaration",
                });
            };
            let TypeDefinition::Function(params, body) = &decl.definition else {
                return Err(LowerError {
                    span,
                    reason: "expected a type function",
                });
            };
            let params = params.clone();
            let body = *body;
            let (_, Some(subject), trailing) = partition_type_fn_params(&params) else {
                return Err(LowerError {
                    span,
                    reason: "proof type function requires a value subject parameter",
                });
            };
            let mut value_params: Vec<&syntax::GenericParam> =
                Vec::with_capacity(1 + trailing.len());
            value_params.push(subject);
            value_params.extend(trailing.iter());

            let mut locals: HashMap<DefinitionId, TfLocal> = HashMap::new();
            let mut type_bindings: HashMap<DefinitionId, Ty> = HashMap::new();
            let def_env = Env::new(file, scope);
            for (idx, vp) in value_params.iter().enumerate() {
                let Some(arg) = tf_args.get(idx) else {
                    return Err(LowerError {
                        span,
                        reason: "missing argument for higher-order proof type function",
                    });
                };
                if let Some(id) = self.resolve(vp.name.span) {
                    let param_base = vp.bound.first().map(|&ty_id| {
                        let mut tenv = def_env.clone();
                        tenv.phase = Phase::TypeEval;
                        tenv.shadow = true;
                        let ty = self.type_expr(&mut tenv, ty_id);
                        self.normalize(&ty).erased_base()
                    });
                    let is_bool = param_base == Some(Ty::Bool);
                    let is_f64 = param_base == Some(Ty::F64);
                    let bound_local = match arg {
                        TfLocal::Place(p) if is_bool => TfLocal::Pred(ProofPred::Bool {
                            atom: ProofAtom::Val(p.clone()),
                            negated: false,
                        }),
                        TfLocal::Place(p) if is_f64 => TfLocal::FloatPlace(p.clone()),
                        other => other.clone(),
                    };
                    locals.insert(id, bound_local);
                }
                if let Some(&ty_id) = vp.bound.first()
                    && let Type::Named(path) = &self.ast(file).ty(ty_id).value
                    && let Some(tp_id) = self.resolve(path.span)
                    && self.hir.definition(tp_id).kind == lang_hir::DefinitionKind::Generic
                {
                    let deduced = match arg {
                        TfLocal::Range { is_float, .. } => Ty::TypeFn {
                            params: vec![if *is_float { Ty::F64 } else { Ty::Int }],
                            result: Box::new(Ty::Bool),
                        },
                        TfLocal::TypeFnRef(pred_id) => self
                            .type_fn_as_value_ty(&def_env, *pred_id)
                            .unwrap_or(Ty::TypeFn {
                                params: vec![Ty::Unknown],
                                result: Box::new(Ty::Bool),
                            }),
                        TfLocal::Closure(cfile, cexpr) => {
                            let cspan = self.ast(*cfile).expr(*cexpr).span;
                            self.types.get(&cspan).map(|t| self.normalize(t)).unwrap_or(
                                Ty::TypeFn {
                                    params: vec![Ty::Unknown],
                                    result: Box::new(Ty::Bool),
                                },
                            )
                        }
                        _ => Ty::Unknown,
                    };
                    type_bindings.insert(tp_id, deduced);
                }
            }

            let mut conjuncts = Vec::new();
            for (idx, vp) in value_params.iter().enumerate() {
                for guard_path in &vp.guards {
                    if let Some(sub_id) = self.resolve(guard_path.span)
                        && let Some(subj_local) = tf_args.get(idx)
                    {
                        let mut extra_places: Vec<TfLocal> = vec![subj_local.clone()];
                        if let Some(seg) = guard_path.segments.last() {
                            for arg in &seg.arguments {
                                if let Some(val) = self.lower_tf_generic_arg(
                                    file,
                                    arg,
                                    &locals,
                                    &type_bindings,
                                    stack,
                                )? {
                                    extra_places.push(val);
                                }
                            }
                        }
                        conjuncts.push(self.lower_type_fn_with_tf_args(
                            sub_id,
                            &extra_places,
                            stack,
                        )?);
                    }
                }
            }
            let body_pred =
                self.lower_tf_body_with_types(file, body, &locals, &type_bindings, stack)?;
            conjuncts.push(body_pred);
            Ok(ProofPred::and(conjuncts))
        })();
        stack.remove(&tf_id);
        result
    }

    pub(crate) fn lower_type_fn(
        &mut self,
        tf_id: DefinitionId,
    ) -> Result<LoweredTypeFn, LowerError> {
        if let Some(cached) = self.lowered_proof_preds.get(&tf_id) {
            return cached.clone();
        }
        let mut stack = HashSet::new();
        let res = self.lower_type_fn_inner(tf_id, &mut stack);
        self.lowered_proof_preds.insert(tf_id, res.clone());
        res
    }

    fn lower_type_fn_inner(
        &mut self,
        tf_id: DefinitionId,
        stack: &mut HashSet<DefinitionId>,
    ) -> Result<LoweredTypeFn, LowerError> {
        let def = self.hir.definition(tf_id);
        let span = def.name.span;
        if !stack.insert(tf_id) {
            return Err(LowerError {
                span,
                reason: "recursive type function cannot be lowered to a symbolic runtime proof",
            });
        }
        let result = (|| {
            let Some(stmt) = def.stmt else {
                return Err(LowerError {
                    span,
                    reason: "type function has no body",
                });
            };
            let file = def.name.span.file;
            let StmtKind::Type(decl) = &self.ast(file).stmt(stmt).value.kind else {
                return Err(LowerError {
                    span,
                    reason: "expected a type function declaration",
                });
            };
            if let TypeDefinition::Data(ty_id) = &decl.definition
                && decl.kind == syntax::TypeKind::Alias
                && let Type::Range {
                    start: lo,
                    end: hi,
                    inclusive,
                } = &self.ast(file).ty(*ty_id).value
            {
                let lo = *lo;
                let hi = *hi;
                let inclusive = *inclusive;
                let subj = ProofAtom::Val(ProofPlace {
                    param_idx: 0,
                    path: Vec::new(),
                    is_entry: false,
                });
                let mut parts = Vec::new();
                let is_float = lo
                    .and_then(|e| self.eval_const_f64_bound(file, e))
                    .is_some()
                    || hi
                        .and_then(|e| self.eval_const_f64_bound(file, e))
                        .is_some();
                if is_float {
                    if let Some(lo_e) = lo
                        && let Some(lo_f) = self.eval_const_f64_bound(file, lo_e)
                    {
                        parts.push(ProofPred::FloatBound {
                            atom: subj.clone(),
                            constraint: super::dbm::FloatConstraint::Ge,
                            rhs: Some(ProofAtom::Const(KeyConst::F64(lo_f.to_bits()))),
                            negated: false,
                        });
                    }
                    if let Some(hi_e) = hi
                        && let Some(hi_f) = self.eval_const_f64_bound(file, hi_e)
                    {
                        parts.push(ProofPred::FloatBound {
                            atom: subj,
                            constraint: if inclusive {
                                super::dbm::FloatConstraint::Le
                            } else {
                                super::dbm::FloatConstraint::Lt
                            },
                            rhs: Some(ProofAtom::Const(KeyConst::F64(hi_f.to_bits()))),
                            negated: false,
                        });
                    }
                } else {
                    if let Some(lo_e) = lo
                        && let Some(lo_c) = self
                            .eval_const_int_bound(file, lo_e)
                            .and_then(|n| n.to_i128())
                    {
                        parts.push(ProofPred::DiffLe {
                            lhs: None,
                            rhs: Some(subj.clone()),
                            bound: -lo_c,
                        });
                    }
                    if let Some(hi_e) = hi
                        && let Some(hi_c) = self
                            .eval_const_int_bound(file, hi_e)
                            .and_then(|n| n.to_i128())
                    {
                        parts.push(ProofPred::DiffLe {
                            lhs: Some(subj),
                            rhs: None,
                            bound: if inclusive { hi_c } else { hi_c - 1 },
                        });
                    }
                }
                return Ok(LoweredTypeFn {
                    pred: ProofPred::and(parts),
                    value_param_count: 1,
                });
            }
            if let TypeDefinition::Data(ty_id) = &decl.definition
                && decl.kind == syntax::TypeKind::Alias
                && let Type::Refined(_, preds) = &self.ast(file).ty(*ty_id).value
            {
                let preds = preds.clone();
                let subj = ProofAtom::Val(ProofPlace {
                    param_idx: 0,
                    path: Vec::new(),
                    is_entry: false,
                });
                let mut parts = Vec::new();
                for pred in &preds {
                    match pred {
                        syntax::RefinementPred::Named(path) => {
                            if let Some(inner_tf) = self.hir.resolve_static_proof_guard(path)
                                && inner_tf != tf_id
                                && let Ok(lowered) = self.lower_type_fn(inner_tf)
                            {
                                parts.push(lowered.pred);
                            }
                        }
                        syntax::RefinementPred::Range {
                            start: lo,
                            end: hi,
                            inclusive,
                            ..
                        } => {
                            let is_float = lo
                                .and_then(|e| self.eval_const_f64_bound(file, e))
                                .is_some()
                                || hi
                                    .and_then(|e| self.eval_const_f64_bound(file, e))
                                    .is_some();
                            if is_float {
                                if let Some(lo_e) = lo
                                    && let Some(lo_f) = self.eval_const_f64_bound(file, *lo_e)
                                {
                                    parts.push(ProofPred::FloatBound {
                                        atom: subj.clone(),
                                        constraint: super::dbm::FloatConstraint::Ge,
                                        rhs: Some(ProofAtom::Const(KeyConst::F64(lo_f.to_bits()))),
                                        negated: false,
                                    });
                                }
                                if let Some(hi_e) = hi
                                    && let Some(hi_f) = self.eval_const_f64_bound(file, *hi_e)
                                {
                                    parts.push(ProofPred::FloatBound {
                                        atom: subj.clone(),
                                        constraint: if *inclusive {
                                            super::dbm::FloatConstraint::Le
                                        } else {
                                            super::dbm::FloatConstraint::Lt
                                        },
                                        rhs: Some(ProofAtom::Const(KeyConst::F64(hi_f.to_bits()))),
                                        negated: false,
                                    });
                                }
                            } else {
                                if let Some(lo_e) = lo
                                    && let Some(lo_c) = self
                                        .eval_const_int_bound(file, *lo_e)
                                        .and_then(|n| n.to_i128())
                                {
                                    parts.push(ProofPred::DiffLe {
                                        lhs: None,
                                        rhs: Some(subj.clone()),
                                        bound: -lo_c,
                                    });
                                }
                                if let Some(hi_e) = hi
                                    && let Some(hi_c) = self
                                        .eval_const_int_bound(file, *hi_e)
                                        .and_then(|n| n.to_i128())
                                {
                                    parts.push(ProofPred::DiffLe {
                                        lhs: Some(subj.clone()),
                                        rhs: None,
                                        bound: if *inclusive { hi_c } else { hi_c - 1 },
                                    });
                                }
                            }
                        }
                        syntax::RefinementPred::Expr(expr_id) => {
                            let empty_locals = HashMap::new();
                            if let Ok(p) = self.lower_tf_bool(file, *expr_id, &empty_locals, stack)
                            {
                                parts.push(p);
                            }
                        }
                    }
                }
                return Ok(LoweredTypeFn {
                    pred: ProofPred::and(parts),
                    value_param_count: 1,
                });
            }
            if let TypeDefinition::BuiltinFunction(params, _) = &decl.definition {
                let param_count = params.iter().filter(|p| !p.bound.is_empty()).count();
                let pred = match self.hir.intrinsic(tf_id) {
                    Some(Intrinsic::KeyIn) if param_count >= 2 => ProofPred::Contains {
                        container: ProofAtom::Val(ProofPlace {
                            param_idx: 1,
                            path: Vec::new(),
                            is_entry: false,
                        }),
                        key: ProofAtom::Val(ProofPlace {
                            param_idx: 0,
                            path: Vec::new(),
                            is_entry: false,
                        }),
                        negated: false,
                    },
                    _ => {
                        return Err(LowerError {
                            span,
                            reason: "builtin type function is not a boolean proof predicate",
                        });
                    }
                };
                return Ok(LoweredTypeFn {
                    value_param_count: param_count,
                    pred,
                });
            }
            let TypeDefinition::Function(params, body) = &decl.definition else {
                return Err(LowerError {
                    span,
                    reason: "expected a type function",
                });
            };
            let params = params.clone();
            let body = *body;
            let (_, Some(subject), trailing) = partition_type_fn_params(&params) else {
                return Err(LowerError {
                    span,
                    reason: "proof type function requires a value subject parameter",
                });
            };
            let mut value_params: Vec<&syntax::GenericParam> =
                Vec::with_capacity(1 + trailing.len());
            value_params.push(subject);
            value_params.extend(trailing.iter());

            let mut locals: HashMap<DefinitionId, TfLocal> = HashMap::new();
            for (idx, vp) in value_params.iter().enumerate() {
                if let Some(id) = self.resolve(vp.name.span) {
                    let place = ProofPlace {
                        param_idx: idx,
                        path: Vec::new(),
                        is_entry: false,
                    };
                    let param_base = vp.bound.first().map(|&ty_id| {
                        let mut tenv = Env::new(file, self.hir.definition(id).scope);
                        tenv.phase = Phase::TypeEval;
                        tenv.shadow = true;
                        let ty = self.type_expr(&mut tenv, ty_id);
                        self.normalize(&ty).erased_base()
                    });
                    let is_bool = param_base == Some(Ty::Bool);
                    let is_f64 = param_base == Some(Ty::F64);
                    if is_bool {
                        locals.insert(
                            id,
                            TfLocal::Pred(ProofPred::Bool {
                                atom: ProofAtom::Val(place),
                                negated: false,
                            }),
                        );
                    } else if is_f64 {
                        locals.insert(id, TfLocal::FloatPlace(place));
                    } else {
                        locals.insert(id, TfLocal::Place(place));
                    }
                }
            }

            // Conjoin any `|>` static checks attached directly to the TF's own value parameters.
            let empty_types = HashMap::new();
            let mut conjuncts = Vec::new();
            for (idx, vp) in value_params.iter().enumerate() {
                for guard_path in &vp.guards {
                    if let Some(sub_id) = self.resolve(guard_path.span) {
                        let mut extra_places: Vec<TfLocal> = Vec::new();
                        extra_places.push(TfLocal::Place(ProofPlace {
                            param_idx: idx,
                            path: Vec::new(),
                            is_entry: false,
                        }));
                        if let Some(seg) = guard_path.segments.last() {
                            for arg in &seg.arguments {
                                if let Some(val) = self.lower_tf_generic_arg(
                                    file,
                                    arg,
                                    &locals,
                                    &empty_types,
                                    stack,
                                )? {
                                    extra_places.push(val);
                                }
                            }
                        }
                        conjuncts.push(self.lower_type_fn_with_tf_args(
                            sub_id,
                            &extra_places,
                            stack,
                        )?);
                    }
                }
            }

            let body_pred =
                self.lower_tf_body_with_types(file, body, &locals, &empty_types, stack)?;
            conjuncts.push(body_pred);
            Ok(LoweredTypeFn {
                pred: ProofPred::and(conjuncts),
                value_param_count: value_params.len(),
            })
        })();
        stack.remove(&tf_id);
        result
    }

    fn lower_tf_body_with_types(
        &mut self,
        file: FileId,
        expr: ExprId,
        locals: &HashMap<DefinitionId, TfLocal>,
        type_bindings: &HashMap<DefinitionId, Ty>,
        stack: &mut HashSet<DefinitionId>,
    ) -> Result<ProofPred<ProofAtom>, LowerError> {
        let ast = self.ast(file);
        let node = ast.expr(expr);
        let span = node.span;
        match &node.value {
            Expr::Block { statements, .. } => {
                let mut local_env = locals.clone();
                let mut tail_pred = None;
                for (idx, &stmt_id) in statements.iter().enumerate() {
                    let is_last = idx + 1 == statements.len();
                    let stmt = self.ast(file).stmt(stmt_id);
                    match &stmt.value.kind {
                        StmtKind::Binding {
                            pattern,
                            value: Some(rhs),
                            fallback: None,
                            storage,
                            ..
                        } if !storage.variable => {
                            let pat = self.ast(file).pattern(*pattern).value.clone();
                            self.bind_tf_pattern(
                                file,
                                &pat,
                                *rhs,
                                &mut local_env,
                                type_bindings,
                                stack,
                                stmt.span,
                            )?;
                        }
                        StmtKind::Expr(e) if is_last => {
                            tail_pred = Some(self.lower_tf_body_with_types(
                                file,
                                *e,
                                &local_env,
                                type_bindings,
                                stack,
                            )?);
                        }
                        _ => {
                            return Err(LowerError {
                                span: stmt.span,
                                reason: "statement is outside the decidable symbolic proof fragment; use a 'meta' parameter for arbitrary compile-time checks",
                            });
                        }
                    }
                }
                tail_pred.ok_or(LowerError {
                    span,
                    reason: "proof type function block must end with a boolean expression",
                })
            }
            Expr::If {
                condition,
                yes,
                no: Some(no),
                ..
            } if let Some(cond) = condition.as_single_expr() => {
                let c = self.lower_tf_bool_with_types(file, cond, locals, type_bindings, stack)?;
                let y = self.lower_tf_body_with_types(file, *yes, locals, type_bindings, stack)?;
                let n = self.lower_tf_body_with_types(file, *no, locals, type_bindings, stack)?;
                Ok(combine_if_pred(c, y, n))
            }
            Expr::Match { value, arms, .. } => {
                let scrut = *value;
                let arms = arms.clone();
                // Static type dispatch `match <Target> { <Pat> -> ...; _ -> ... }`.
                if let Expr::Quote(quoted_ty) = self.ast(file).expr(scrut).value {
                    let actual_ty = self.resolve_tf_quoted_ty(file, quoted_ty, type_bindings);
                    for arm in &arms {
                        if arm.guard.is_some() {
                            return Err(LowerError {
                                span,
                                reason: "guarded match arm is outside the decidable proof fragment",
                            });
                        }
                        let mut arm_types = type_bindings.clone();
                        let matched = match &self.ast(file).pattern(arm.pattern).value.clone() {
                            Pattern::Wildcard => true,
                            Pattern::Binding(_, name) => {
                                if let Some(bid) = self.resolve(name.span) {
                                    arm_types.insert(bid, actual_ty.clone());
                                }
                                true
                            }
                            Pattern::Type(pat_ty) => self.match_tf_type_pattern(
                                file,
                                *pat_ty,
                                &actual_ty,
                                &mut arm_types,
                            ),
                            _ => false,
                        };
                        if matched {
                            return self.lower_tf_body_with_types(
                                file, arm.body, locals, &arm_types, stack,
                            );
                        }
                    }
                    return Err(LowerError {
                        span,
                        reason: "type match in proof type function had no matching arm",
                    });
                }
                if let Ok(scrut_pred) =
                    self.lower_tf_bool_with_types(file, scrut, locals, type_bindings, stack)
                {
                    // Compositional `match Positive<n> { true -> ..., false -> ... }`.
                    let mut true_branch = None;
                    let mut false_branch = None;
                    for arm in &arms {
                        if arm.guard.is_some() {
                            return Err(LowerError {
                                span,
                                reason: "guarded match arm is outside the decidable proof fragment",
                            });
                        }
                        let body_p = self.lower_tf_body_with_types(
                            file,
                            arm.body,
                            locals,
                            type_bindings,
                            stack,
                        )?;
                        match &self.ast(file).pattern(arm.pattern).value {
                            Pattern::Literal(lit) => match super::literal(lit) {
                                Ok(Value::Bool(true)) => {
                                    true_branch.get_or_insert(body_p);
                                }
                                Ok(Value::Bool(false)) => {
                                    false_branch.get_or_insert(body_p);
                                }
                                _ => {
                                    return Err(LowerError {
                                        span,
                                        reason: "unsupported literal pattern in boolean match",
                                    });
                                }
                            },
                            Pattern::Wildcard | Pattern::Binding(_, _) => {
                                true_branch.get_or_insert(body_p.clone());
                                false_branch.get_or_insert(body_p);
                            }
                            _ => {
                                return Err(LowerError {
                                    span,
                                    reason: "unsupported match pattern in proof type function",
                                });
                            }
                        }
                    }
                    let y = true_branch.unwrap_or(ProofPred::False);
                    let n = false_branch.unwrap_or(ProofPred::False);
                    return Ok(combine_if_pred(scrut_pred, y, n));
                }
                // Integer match scrutinee.
                if let Ok(lin) = self.lower_tf_lin(file, scrut, locals) {
                    let mut prior_neg = Vec::new();
                    let mut disj = Vec::new();
                    for arm in &arms {
                        if arm.guard.is_some() {
                            return Err(LowerError {
                                span,
                                reason: "guarded match arm is outside the decidable proof fragment",
                            });
                        }
                        let pat_pred =
                            self.lower_tf_int_pattern(file, arm.pattern, &lin, locals)?;
                        let body_p = self.lower_tf_body_with_types(
                            file,
                            arm.body,
                            locals,
                            type_bindings,
                            stack,
                        )?;
                        let mut branch = prior_neg.clone();
                        branch.push(pat_pred.clone());
                        branch.push(body_p);
                        disj.push(ProofPred::and(branch));
                        prior_neg.push(pat_pred.negate());
                    }
                    return Ok(ProofPred::or(disj));
                }
                Err(LowerError {
                    span,
                    reason: "match expression is outside the decidable symbolic proof fragment",
                })
            }
            Expr::Call { callee, .. } => {
                // `compile_error` / `compile_error_code` / `panic` / any `-> never` fn -> `False`.
                if let Expr::Path(path) = &self.ast(file).expr(*callee).value
                    && let Some(id) = self.resolve(path.span)
                {
                    let is_never_fn = matches!(
                        self.hir.intrinsic(id),
                        Some(Intrinsic::CompileErrorCode | Intrinsic::Panic)
                    ) || self.hir.definition(id).stmt.is_some_and(|stmt| {
                        let def_file = self.hir.definition(id).name.span.file;
                        matches!(
                            &self.ast(def_file).stmt(stmt).value.kind,
                            StmtKind::Function(fun)
                                if fun.signature.result.is_some_and(|res| {
                                    let (rf, rt) = self.hir.resolve_alias_ty(def_file, res);
                                    matches!(
                                        &self.ast(rf).ty(rt).value,
                                        Type::Named(p)
                                            if matches!(p.segments.as_slice(), [s] if s.name.value == "never")
                                    )
                                })
                        )
                    });
                    if is_never_fn {
                        return Ok(ProofPred::False);
                    }
                }
                self.lower_tf_bool_with_types(file, expr, locals, type_bindings, stack)
            }
            _ => self.lower_tf_bool_with_types(file, expr, locals, type_bindings, stack),
        }
    }

    fn lower_tf_generic_arg(
        &mut self,
        file: FileId,
        arg: &syntax::GenericArg,
        locals: &HashMap<DefinitionId, TfLocal>,
        type_bindings: &HashMap<DefinitionId, Ty>,
        stack: &mut HashSet<DefinitionId>,
    ) -> Result<Option<TfLocal>, LowerError> {
        match arg {
            syntax::GenericArg::Value(expr) => Ok(Some(self.lower_tf_arg_with_types(
                file,
                *expr,
                locals,
                type_bindings,
                stack,
            )?)),
            syntax::GenericArg::Type(ty_id) => {
                if let Some((sub_id, _)) = self.unapplied_type_fn_in_type_arg(file, *ty_id) {
                    return Ok(Some(TfLocal::TypeFnRef(sub_id)));
                }
                if let Some((sub_id, sub_path)) = self.value_type_fn_in_type_arg(file, *ty_id) {
                    if self.hir.intrinsic(sub_id) == Some(Intrinsic::ProofLen)
                        && let Some(seg) = sub_path.segments.last()
                        && let [syntax::GenericArg::Value(inner)] = seg.arguments.as_slice()
                        && let Some(place) = self.lower_tf_place(file, *inner, locals)
                    {
                        return Ok(Some(TfLocal::Lin(LinExpr::Pos {
                            atom: ProofAtom::Len(place),
                            offset: 0,
                        })));
                    }
                    if self.hir.intrinsic(sub_id) == Some(Intrinsic::Pre)
                        && let Some(seg) = sub_path.segments.last()
                        && let [syntax::GenericArg::Value(inner)] = seg.arguments.as_slice()
                        && let Some(mut place) = self.lower_tf_place(file, *inner, locals)
                    {
                        place.is_entry = true;
                        return Ok(Some(TfLocal::Place(place)));
                    }
                }
                Ok(None)
            }
            _ => Ok(None),
        }
    }

    fn lower_tf_arg_with_types(
        &mut self,
        file: FileId,
        expr: ExprId,
        locals: &HashMap<DefinitionId, TfLocal>,
        type_bindings: &HashMap<DefinitionId, Ty>,
        stack: &mut HashSet<DefinitionId>,
    ) -> Result<TfLocal, LowerError> {
        match &self.ast(file).expr(expr).value.clone() {
            Expr::Range {
                start,
                end,
                inclusive,
            } => {
                let lo = match start {
                    Some(e) => Some(Box::new(self.lower_tf_arg_with_types(
                        file,
                        *e,
                        locals,
                        type_bindings,
                        stack,
                    )?)),
                    None => None,
                };
                let hi = match end {
                    Some(e) => Some(Box::new(self.lower_tf_arg_with_types(
                        file,
                        *e,
                        locals,
                        type_bindings,
                        stack,
                    )?)),
                    None => None,
                };
                let is_float = matches!(
                    lo.as_deref(),
                    Some(TfLocal::FloatPlace(_) | TfLocal::Const(KeyConst::F64(_)))
                ) || matches!(
                    hi.as_deref(),
                    Some(TfLocal::FloatPlace(_) | TfLocal::Const(KeyConst::F64(_)))
                ) || (*start).into_iter().chain(*end).any(|b| {
                    self.types
                        .get(&self.ast(file).expr(b).span)
                        .is_some_and(|t| t.erased_base() == Ty::F64)
                });
                return Ok(TfLocal::Range {
                    lo,
                    hi,
                    inclusive: *inclusive,
                    is_float,
                });
            }
            Expr::Closure { .. } => {
                return Ok(TfLocal::Closure(file, expr));
            }
            Expr::Path(path) if path.segments.last().is_some_and(|s| s.arguments.is_empty()) => {
                if let Some(id) = self.resolve(path.span) {
                    if let Some(
                        val @ (TfLocal::Range { .. }
                        | TfLocal::TypeFnRef(_)
                        | TfLocal::Closure(..)
                        | TfLocal::FloatPlace(_)),
                    ) = locals.get(&id)
                    {
                        return Ok(val.clone());
                    }
                    if self.hir.definition(id).kind == lang_hir::DefinitionKind::Type
                        && self.is_value_type_fn_readonly(id)
                    {
                        return Ok(TfLocal::TypeFnRef(id));
                    }
                }
            }
            _ => {}
        }
        if let Some(place) = self.lower_tf_place(file, expr, locals) {
            return Ok(TfLocal::Place(place));
        }
        if let Ok(lin) = self.lower_tf_lin(file, expr, locals) {
            return Ok(TfLocal::Lin(lin));
        }
        if let Ok(pred) = self.lower_tf_bool_with_types(file, expr, locals, type_bindings, stack) {
            return Ok(TfLocal::Pred(pred));
        }
        if let Some(kc) = self.lower_tf_key_const(file, expr) {
            return Ok(TfLocal::Const(kc));
        }
        Err(LowerError {
            span: self.ast(file).expr(expr).span,
            reason: "expression is outside the decidable symbolic proof fragment",
        })
    }

    fn lower_tf_key_const(&self, file: FileId, expr: ExprId) -> Option<KeyConst> {
        let ast = self.ast(file);
        match &ast.expr(expr).value {
            Expr::Unit => Some(KeyConst::Unit),
            Expr::Literal(lit) => match super::literal(lit).ok()? {
                Value::Int(n) => n.to_i128().map(KeyConst::Int),
                Value::F64(bits) => Some(KeyConst::F64(bits)),
                Value::Str(s) => Some(KeyConst::Str(s)),
                Value::Bool(b) => Some(KeyConst::Bool(b)),
                Value::Bytes(b) => Some(KeyConst::Bytes(b)),
                _ => None,
            },
            Expr::Unary { op, value } if op.value == "-" => match self
                .lower_tf_key_const(file, *value)
            {
                Some(KeyConst::Int(c)) => c.checked_neg().map(KeyConst::Int),
                Some(KeyConst::F64(bits)) => Some(KeyConst::F64((-f64::from_bits(bits)).to_bits())),
                _ => None,
            },
            Expr::Path(path) => {
                let id = self.resolve(path.span)?;
                match self.static_constant_value(id)? {
                    Value::Int(n) => n.to_i128().map(KeyConst::Int),
                    Value::F64(bits) => Some(KeyConst::F64(*bits)),
                    Value::Str(s) => Some(KeyConst::Str(s.clone())),
                    Value::Bool(b) => Some(KeyConst::Bool(*b)),
                    Value::Bytes(b) => Some(KeyConst::Bytes(b.clone())),
                    Value::Unit => Some(KeyConst::Unit),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn lower_tf_key_atom(
        &self,
        file: FileId,
        expr: ExprId,
        locals: &HashMap<DefinitionId, TfLocal>,
    ) -> Option<ProofAtom> {
        if let Some(place) = self.lower_tf_place(file, expr, locals) {
            return Some(ProofAtom::Val(place));
        }
        if let Some(kc) = self.lower_tf_key_const(file, expr) {
            return Some(ProofAtom::Const(kc));
        }
        None
    }

    fn lower_tf_int_pattern(
        &self,
        file: FileId,
        pat: syntax::PatternId,
        scrut: &LinExpr<ProofAtom>,
        locals: &HashMap<DefinitionId, TfLocal>,
    ) -> Result<ProofPred<ProofAtom>, LowerError> {
        let ast = self.ast(file);
        let node = ast.pattern(pat);
        match &node.value {
            Pattern::Wildcard | Pattern::Binding(_, _) => Ok(ProofPred::True),
            Pattern::Literal(lit) => {
                let Value::Int(n) = super::literal(lit).map_err(|_| LowerError {
                    span: node.span,
                    reason: "non-integer literal pattern in proof type function",
                })?
                else {
                    return Err(LowerError {
                        span: node.span,
                        reason: "non-integer literal pattern in proof type function",
                    });
                };
                let c = n.to_i128().ok_or(LowerError {
                    span: node.span,
                    reason: "integer literal exceeds proof solver width",
                })?;
                LinExpr::compare("==", scrut.clone(), LinExpr::Const(c)).ok_or(LowerError {
                    span: node.span,
                    reason: "non-linear pattern comparison",
                })
            }
            Pattern::Range {
                start,
                end,
                inclusive,
            } => {
                let mut parts = Vec::new();
                if let Some(lo_expr) = start {
                    let lo_lin = self.lower_tf_lin(file, *lo_expr, locals)?;
                    parts.push(LinExpr::compare(">=", scrut.clone(), lo_lin).ok_or(
                        LowerError {
                            span: node.span,
                            reason: "non-linear range comparison",
                        },
                    )?);
                }
                if let Some(hi_expr) = end {
                    let hi_lin = self.lower_tf_lin(file, *hi_expr, locals)?;
                    let op = if *inclusive { "<=" } else { "<" };
                    parts.push(
                        LinExpr::compare(op, scrut.clone(), hi_lin).ok_or(LowerError {
                            span: node.span,
                            reason: "non-linear range comparison",
                        })?,
                    );
                }
                Ok(ProofPred::and(parts))
            }
            Pattern::Or(items) => {
                let mut alts = Vec::new();
                for &item in items {
                    alts.push(self.lower_tf_int_pattern(file, item, scrut, locals)?);
                }
                Ok(ProofPred::or(alts))
            }
            _ => Err(LowerError {
                span: node.span,
                reason: "unsupported pattern in proof type function",
            }),
        }
    }

    fn lower_tf_bool(
        &mut self,
        file: FileId,
        expr: ExprId,
        locals: &HashMap<DefinitionId, TfLocal>,
        stack: &mut HashSet<DefinitionId>,
    ) -> Result<ProofPred<ProofAtom>, LowerError> {
        let empty = HashMap::new();
        self.lower_tf_bool_with_types(file, expr, locals, &empty, stack)
    }

    fn lower_tf_bool_with_types(
        &mut self,
        file: FileId,
        expr: ExprId,
        locals: &HashMap<DefinitionId, TfLocal>,
        type_bindings: &HashMap<DefinitionId, Ty>,
        stack: &mut HashSet<DefinitionId>,
    ) -> Result<ProofPred<ProofAtom>, LowerError> {
        let node_val = self.ast(file).expr(expr).value.clone();
        let span = self.ast(file).expr(expr).span;
        match &node_val {
            Expr::Literal(lit) => match super::literal(lit) {
                Ok(Value::Bool(true)) => Ok(ProofPred::True),
                Ok(Value::Bool(false)) => Ok(ProofPred::False),
                _ => Err(LowerError {
                    span,
                    reason: "expected boolean condition in proof type function",
                }),
            },
            Expr::Path(path) => {
                if let Some(id) = self.resolve(path.span) {
                    if let Some(seg) = path.segments.last()
                        && !seg.arguments.is_empty()
                    {
                        match locals.get(&id).cloned() {
                            Some(TfLocal::Range {
                                lo,
                                hi,
                                inclusive,
                                is_float,
                            }) => {
                                let Some(arg0) = seg.arguments.first() else {
                                    return Err(LowerError {
                                        span,
                                        reason: "range type function requires 1 argument",
                                    });
                                };
                                let Some(subj) = self.lower_tf_generic_arg(
                                    file,
                                    arg0,
                                    locals,
                                    type_bindings,
                                    stack,
                                )?
                                else {
                                    return Err(LowerError {
                                        span,
                                        reason: "range argument is outside the decidable proof fragment",
                                    });
                                };
                                return lower_range_pred(
                                    &subj,
                                    lo.as_deref(),
                                    hi.as_deref(),
                                    inclusive,
                                    is_float,
                                    span,
                                );
                            }
                            Some(TfLocal::TypeFnRef(pred_tf_id)) => {
                                let mut call_args = Vec::with_capacity(seg.arguments.len());
                                for arg in &seg.arguments {
                                    if let Some(val) = self.lower_tf_generic_arg(
                                        file,
                                        arg,
                                        locals,
                                        type_bindings,
                                        stack,
                                    )? {
                                        call_args.push(val);
                                    }
                                }
                                return self
                                    .lower_type_fn_with_tf_args(pred_tf_id, &call_args, stack);
                            }
                            Some(TfLocal::Closure(cfile, cexpr)) => {
                                let mut call_args = Vec::with_capacity(seg.arguments.len());
                                for arg in &seg.arguments {
                                    if let Some(val) = self.lower_tf_generic_arg(
                                        file,
                                        arg,
                                        locals,
                                        type_bindings,
                                        stack,
                                    )? {
                                        call_args.push(val);
                                    }
                                }
                                return self.lower_tf_closure_call(
                                    cfile,
                                    cexpr,
                                    &call_args,
                                    type_bindings,
                                    stack,
                                    span,
                                );
                            }
                            _ => {}
                        }
                    }
                    match locals.get(&id) {
                        Some(TfLocal::Pred(p)) => return Ok(p.clone()),
                        Some(TfLocal::Place(p)) => {
                            return Ok(ProofPred::Bool {
                                atom: ProofAtom::Val(p.clone()),
                                negated: false,
                            });
                        }
                        _ => {}
                    }
                    if let Some(Value::Bool(b)) = self.static_constant_value(id) {
                        return Ok(if *b {
                            ProofPred::True
                        } else {
                            ProofPred::False
                        });
                    }
                    if let Some((_, intr, val_args)) = self.erased_type_fn_call(file, expr)
                        && intr == Intrinsic::KeyIn
                        && let [k_arg, c_arg] = val_args.as_slice()
                        && let Some(c_place) = self.lower_tf_place(file, *c_arg, locals)
                        && let Some(k_atom) = self.lower_tf_key_atom(file, *k_arg, locals)
                    {
                        return Ok(ProofPred::Contains {
                            container: ProofAtom::Val(c_place),
                            key: k_atom,
                            negated: false,
                        });
                    }
                    if self.hir.definition(id).kind == lang_hir::DefinitionKind::Type
                        && let Some(stmt) = self.hir.definition(id).stmt
                        && matches!(
                            &self
                                .ast(self.hir.definition(id).name.span.file)
                                .stmt(stmt)
                                .value
                                .kind,
                            StmtKind::Type(decl)
                                if matches!(
                                    decl.definition,
                                    TypeDefinition::Function(_, _)
                                        | TypeDefinition::BuiltinFunction(_, _)
                                ) || matches!(
                                    decl.definition,
                                    TypeDefinition::Data(ty_id)
                                        if decl.kind == syntax::TypeKind::Alias
                                            && matches!(
                                                self.ast(self.hir.definition(id).name.span.file)
                                                    .ty(ty_id)
                                                    .value,
                                                Type::Range { .. } | Type::Refined(..)
                                            )
                                )
                        )
                    {
                        let mut val_args = Vec::new();
                        if let Some(seg) = path.segments.last() {
                            for arg in &seg.arguments {
                                if let Some(val) = self.lower_tf_generic_arg(
                                    file,
                                    arg,
                                    locals,
                                    type_bindings,
                                    stack,
                                )? {
                                    val_args.push(val);
                                }
                            }
                        }
                        return self.lower_type_fn_with_tf_args(id, &val_args, stack);
                    }
                }
                Err(LowerError {
                    span,
                    reason: "boolean variable is outside the decidable proof fragment",
                })
            }
            Expr::Member { safe: false, .. } => {
                if let Some(p) = self.lower_tf_place(file, expr, locals) {
                    return Ok(ProofPred::Bool {
                        atom: ProofAtom::Val(p),
                        negated: false,
                    });
                }
                Err(LowerError {
                    span,
                    reason: "boolean field access is outside the decidable proof fragment",
                })
            }
            Expr::Unary { op, value } if op.value == "!" => Ok(self
                .lower_tf_bool_with_types(file, *value, locals, type_bindings, stack)?
                .negate()),
            Expr::Binary { op, left, right } => match op.value.as_str() {
                "&&" => Ok(ProofPred::and(vec![
                    self.lower_tf_bool_with_types(file, *left, locals, type_bindings, stack)?,
                    self.lower_tf_bool_with_types(file, *right, locals, type_bindings, stack)?,
                ])),
                "||" => Ok(ProofPred::or(vec![
                    self.lower_tf_bool_with_types(file, *left, locals, type_bindings, stack)?,
                    self.lower_tf_bool_with_types(file, *right, locals, type_bindings, stack)?,
                ])),
                "==" | "!=" | "<" | "<=" | ">" | ">=" => {
                    if let (Ok(l), Ok(r)) = (
                        self.lower_tf_lin(file, *left, locals),
                        self.lower_tf_lin(file, *right, locals),
                    ) {
                        return LinExpr::compare(&op.value, l, r).ok_or(LowerError {
                            span,
                            reason: "non-linear integer comparison is outside the decidable proof fragment",
                        });
                    }
                    // Targeted 2D stride / rectangle product bound: `a * b <= rhs` or `rhs >= a * b`.
                    if matches!(op.value.as_str(), "<=" | ">=") {
                        let (mul_side, rhs_side) = if op.value == "<=" {
                            (*left, *right)
                        } else {
                            (*right, *left)
                        };
                        if let Expr::Binary {
                            op: mop,
                            left: ma,
                            right: mb,
                        } = &self.ast(file).expr(mul_side).value
                            && mop.value == "*"
                            && let (
                                Ok(LinExpr::Pos { atom: a, offset: 0 }),
                                Ok(LinExpr::Pos { atom: b, offset: 0 }),
                                Ok(LinExpr::Pos {
                                    atom: rhs,
                                    offset: 0,
                                }),
                            ) = (
                                self.lower_tf_lin(file, *ma, locals),
                                self.lower_tf_lin(file, *mb, locals),
                                self.lower_tf_lin(file, rhs_side, locals),
                            )
                        {
                            return Ok(ProofPred::MulLe {
                                a,
                                b,
                                rhs,
                                negated: false,
                            });
                        }
                    }
                    // Isolated IEEE-754 `f64` identities:
                    // `(x - x) == 0.0` (or `0.0 == (x - x)`) <-> `Finite(x)`,
                    // `x == x` <-> `NonNaN(x)`.
                    if matches!(op.value.as_str(), "==" | "!=") {
                        let is_f64_zero = |e: ExprId| -> bool {
                            matches!(
                                self.lower_tf_key_atom(file, e, locals),
                                Some(ProofAtom::Const(KeyConst::F64(bits))) if f64::from_bits(bits) == 0.0
                            )
                        };
                        let self_sub_place = |e: ExprId| -> Option<ProofPlace> {
                            if let Expr::Binary {
                                op: sub_op,
                                left: sl,
                                right: sr,
                            } = &self.ast(file).expr(e).value
                                && sub_op.value == "-"
                                && let (Some(lp), Some(rp)) = (
                                    self.lower_tf_place(file, *sl, locals),
                                    self.lower_tf_place(file, *sr, locals),
                                )
                                && lp == rp
                            {
                                return Some(lp);
                            }
                            None
                        };
                        let finite_place = if is_f64_zero(*right) {
                            self_sub_place(*left)
                        } else if is_f64_zero(*left) {
                            self_sub_place(*right)
                        } else {
                            None
                        };
                        if let Some(fp) = finite_place {
                            return Ok(ProofPred::FloatBound {
                                atom: ProofAtom::Val(fp),
                                constraint: FloatConstraint::Finite,
                                rhs: None,
                                negated: op.value == "!=",
                            });
                        }
                        if let (Some(lp), Some(rp)) = (
                            self.lower_tf_place(file, *left, locals),
                            self.lower_tf_place(file, *right, locals),
                        ) && lp == rp
                        {
                            return Ok(ProofPred::FloatBound {
                                atom: ProofAtom::Val(lp),
                                constraint: FloatConstraint::NonNaN,
                                rhs: None,
                                negated: op.value == "!=",
                            });
                        }
                    }
                    // Isolated IEEE-754 `f64` comparison (`x != 0.0`, `x >= lo`, `x > lo`, `x <= hi`, `x < hi`).
                    if let Some(p) = self.lower_tf_place(file, *left, locals)
                        && let Some(rhs_atom) = self.lower_tf_key_atom(file, *right, locals)
                    {
                        let atom = ProofAtom::Val(p);
                        if op.value == "!="
                            && matches!(
                                rhs_atom,
                                ProofAtom::Const(KeyConst::F64(bits)) if f64::from_bits(bits) == 0.0
                            )
                        {
                            return Ok(ProofPred::FloatBound {
                                atom,
                                constraint: FloatConstraint::NonZero,
                                rhs: None,
                                negated: false,
                            });
                        }
                        let kind = match op.value.as_str() {
                            ">=" => Some(FloatConstraint::Ge),
                            ">" => Some(FloatConstraint::Gt),
                            "<=" => Some(FloatConstraint::Le),
                            "<" => Some(FloatConstraint::Lt),
                            _ => None,
                        };
                        if let Some(constraint) = kind {
                            return Ok(ProofPred::FloatBound {
                                atom,
                                constraint,
                                rhs: Some(rhs_atom),
                                negated: false,
                            });
                        }
                    }
                    if matches!(op.value.as_str(), "==" | "!=")
                        && let (Ok(l), Ok(r)) = (
                            self.lower_tf_bool_with_types(
                                file,
                                *left,
                                locals,
                                type_bindings,
                                stack,
                            ),
                            self.lower_tf_bool_with_types(
                                file,
                                *right,
                                locals,
                                type_bindings,
                                stack,
                            ),
                        )
                    {
                        return Ok(if op.value == "==" {
                            ProofPred::and(vec![
                                ProofPred::or(vec![l.negate(), r.clone()]),
                                ProofPred::or(vec![l, r.negate()]),
                            ])
                        } else {
                            ProofPred::and(vec![
                                ProofPred::or(vec![l.clone(), r.clone()]),
                                ProofPred::or(vec![l.negate(), r.negate()]),
                            ])
                        });
                    }
                    Err(LowerError {
                        span,
                        reason: "comparison is outside the decidable proof fragment",
                    })
                }
                _ => Err(LowerError {
                    span,
                    reason: "unsupported boolean operator in proof type function",
                }),
            },
            Expr::In { value, target, .. } => match target {
                syntax::InTarget::Range {
                    start,
                    end,
                    inclusive,
                    ..
                } => {
                    if let Ok(v_lin) = self.lower_tf_lin(file, *value, locals) {
                        let mut parts = Vec::new();
                        if let Some(lo) = start {
                            let lo_lin = self.lower_tf_lin(file, *lo, locals)?;
                            parts.push(LinExpr::compare(">=", v_lin.clone(), lo_lin).ok_or(
                                LowerError {
                                    span,
                                    reason: "non-linear range comparison in 'in(...)'",
                                },
                            )?);
                        }
                        if let Some(hi) = end {
                            let hi_lin = self.lower_tf_lin(file, *hi, locals)?;
                            let op = if *inclusive { "<=" } else { "<" };
                            parts.push(LinExpr::compare(op, v_lin, hi_lin).ok_or(LowerError {
                                span,
                                reason: "non-linear range comparison in 'in(...)'",
                            })?);
                        }
                        return Ok(ProofPred::and(parts));
                    }
                    if let Some(p) = self.lower_tf_place(file, *value, locals) {
                        let atom = ProofAtom::Val(p);
                        let mut parts = Vec::new();
                        if let Some(lo) = start
                            && let Some(lo_atom) = self.lower_tf_key_atom(file, *lo, locals)
                        {
                            parts.push(ProofPred::FloatBound {
                                atom: atom.clone(),
                                constraint: FloatConstraint::Ge,
                                rhs: Some(lo_atom),
                                negated: false,
                            });
                        }
                        if let Some(hi) = end
                            && let Some(hi_atom) = self.lower_tf_key_atom(file, *hi, locals)
                        {
                            parts.push(ProofPred::FloatBound {
                                atom,
                                constraint: if *inclusive {
                                    FloatConstraint::Le
                                } else {
                                    FloatConstraint::Lt
                                },
                                rhs: Some(hi_atom),
                                negated: false,
                            });
                        }
                        if !parts.is_empty() {
                            return Ok(ProofPred::and(parts));
                        }
                    }
                    Err(LowerError {
                        span,
                        reason: "range 'in(...)' is outside the decidable symbolic proof fragment",
                    })
                }
                syntax::InTarget::Expr(target_expr) => {
                    if let Some(c_place) = self.lower_tf_place(file, *target_expr, locals)
                        && let Some(k_atom) = self.lower_tf_key_atom(file, *value, locals)
                    {
                        return Ok(ProofPred::Contains {
                            container: ProofAtom::Val(c_place),
                            key: k_atom,
                            negated: false,
                        });
                    }
                    Err(LowerError {
                        span,
                        reason: "'in(...)' is outside the decidable symbolic proof fragment",
                    })
                }
            },
            Expr::Call { callee, args } => {
                if let Expr::Path(path) = &self.ast(file).expr(*callee).value
                    && let Some(id) = self.resolve(path.span)
                    && self.hir.intrinsic(id) == Some(Intrinsic::KeyIn)
                    && let [k_arg, c_arg] = args.as_slice()
                    && let Some(c_place) = self.lower_tf_place(file, c_arg.value, locals)
                    && let Some(k_atom) = self.lower_tf_key_atom(file, k_arg.value, locals)
                {
                    return Ok(ProofPred::Contains {
                        container: ProofAtom::Val(c_place),
                        key: k_atom,
                        negated: false,
                    });
                }
                Err(LowerError {
                    span,
                    reason: "condition is outside the decidable symbolic proof fragment",
                })
            }
            _ => Err(LowerError {
                span,
                reason: "condition is outside the decidable symbolic proof fragment",
            }),
        }
    }

    pub(super) fn erased_pre_in_len_call(&self, file: FileId, expr: ExprId) -> Option<ExprId> {
        let Expr::Path(path) = &self.ast(file).expr(expr).value else {
            return None;
        };
        let id = self.resolve(path.span)?;
        if self.hir.intrinsic(id) != Some(Intrinsic::ProofLen) {
            return None;
        }
        let seg = path.segments.last()?;
        let [arg] = seg.arguments.as_slice() else {
            return None;
        };
        match arg {
            syntax::GenericArg::Value(inner_expr) => {
                let (_, Intrinsic::Pre, inner_args) =
                    self.erased_type_fn_call(file, *inner_expr)?
                else {
                    return None;
                };
                inner_args.first().copied()
            }
            syntax::GenericArg::Type(ty_id) => {
                let Type::Named(inner_path) = &self.ast(file).ty(*ty_id).value else {
                    return None;
                };
                let inner_id = self.resolve(inner_path.span)?;
                if self.hir.intrinsic(inner_id) != Some(Intrinsic::Pre) {
                    return None;
                }
                let inner_seg = inner_path.segments.last()?;
                let [syntax::GenericArg::Value(inner_arg)] = inner_seg.arguments.as_slice() else {
                    return None;
                };
                Some(*inner_arg)
            }
            _ => None,
        }
    }

    pub(super) fn erased_type_fn_call(
        &self,
        file: FileId,
        expr: ExprId,
    ) -> Option<(DefinitionId, Intrinsic, Vec<ExprId>)> {
        let Expr::Path(path) = &self.ast(file).expr(expr).value else {
            return None;
        };
        let id = self.resolve(path.span)?;
        let intr = self.hir.intrinsic(id)?;
        if !matches!(
            intr,
            Intrinsic::ProofLen | Intrinsic::Pre | Intrinsic::KeyIn
        ) {
            return None;
        }
        let seg = path.segments.last()?;
        if seg.arguments.is_empty() {
            return None;
        }
        let mut args = Vec::new();
        for arg in &seg.arguments {
            if let syntax::GenericArg::Value(e) = arg {
                args.push(*e);
            }
        }
        Some((id, intr, args))
    }

    fn lower_tf_place(
        &self,
        file: FileId,
        expr: ExprId,
        locals: &HashMap<DefinitionId, TfLocal>,
    ) -> Option<ProofPlace> {
        let ast = self.ast(file);
        match &ast.expr(expr).value {
            Expr::Unary { op, value } if matches!(op.value.as_str(), "ref" | "^mut") => {
                self.lower_tf_place(file, *value, locals)
            }
            Expr::Path(path) => {
                if let Some((_, Intrinsic::Pre, val_args)) = self.erased_type_fn_call(file, expr)
                    && let [arg] = val_args.as_slice()
                {
                    let mut p = self.lower_tf_place(file, *arg, locals)?;
                    p.is_entry = true;
                    return Some(p);
                }
                let id = self.resolve(path.span)?;
                match locals.get(&id)? {
                    TfLocal::Place(p) | TfLocal::FloatPlace(p) => Some(p.clone()),
                    _ => None,
                }
            }
            Expr::Member {
                base,
                member,
                safe: false,
            } => {
                let mut p = self.lower_tf_place(file, *base, locals)?;
                match member {
                    Member::Name(n) | Member::Index(n) => p.path.push(n.value.clone()),
                    Member::Computed(_) => return None,
                }
                Some(p)
            }
            Expr::Call { callee, args } => {
                if let Expr::Path(path) = &ast.expr(*callee).value
                    && let Some(id) = self.resolve(path.span)
                    && self.hir.intrinsic(id) == Some(Intrinsic::Pre)
                    && let [arg] = args.as_slice()
                {
                    let mut p = self.lower_tf_place(file, arg.value, locals)?;
                    p.is_entry = true;
                    return Some(p);
                }
                None
            }
            Expr::Raw(base) => {
                let mut p = self.lower_tf_place(file, *base, locals)?;
                p.path.push("#inner".to_owned());
                Some(p)
            }
            _ => None,
        }
    }

    fn lower_tf_lin(
        &self,
        file: FileId,
        expr: ExprId,
        locals: &HashMap<DefinitionId, TfLocal>,
    ) -> Result<LinExpr<ProofAtom>, LowerError> {
        let ast = self.ast(file);
        let node = ast.expr(expr);
        let span = node.span;
        if let Some(Value::Int(n)) = self.static_values.get(&span)
            && let Some(c) = n.to_i128()
        {
            return Ok(LinExpr::Const(c));
        }
        match &node.value {
            Expr::Literal(lit) => match super::literal(lit) {
                Ok(Value::Int(n)) => n.to_i128().map(LinExpr::Const).ok_or(LowerError {
                    span,
                    reason: "integer literal exceeds proof solver width",
                }),
                _ => Err(LowerError {
                    span,
                    reason: "only integer arithmetic is supported in symbolic runtime proofs",
                }),
            },
            Expr::Path(path) => {
                if let Some(inner_arg) = self.erased_pre_in_len_call(file, expr)
                    && let Some(mut p) = self.lower_tf_place(file, inner_arg, locals)
                {
                    p.is_entry = true;
                    return Ok(LinExpr::Pos {
                        atom: ProofAtom::Len(p),
                        offset: 0,
                    });
                }
                if let Some((_, intr, val_args)) = self.erased_type_fn_call(file, expr) {
                    if intr == Intrinsic::ProofLen
                        && let [arg] = val_args.as_slice()
                        && let Some(p) = self.lower_tf_place(file, *arg, locals)
                    {
                        return Ok(LinExpr::Pos {
                            atom: ProofAtom::Len(p),
                            offset: 0,
                        });
                    }
                    if intr == Intrinsic::Pre
                        && let [arg] = val_args.as_slice()
                        && let Some(mut p) = self.lower_tf_place(file, *arg, locals)
                    {
                        p.is_entry = true;
                        return Ok(LinExpr::Pos {
                            atom: ProofAtom::Val(p),
                            offset: 0,
                        });
                    }
                }
                let Some(id) = self.resolve(path.span) else {
                    return Err(LowerError {
                        span,
                        reason: "unresolved identifier in proof type function",
                    });
                };
                if let Some(local) = locals.get(&id) {
                    return match local {
                        TfLocal::Place(p) => Ok(LinExpr::Pos {
                            atom: ProofAtom::Val(p.clone()),
                            offset: 0,
                        }),
                        TfLocal::Lin(l) => Ok(l.clone()),
                        TfLocal::Pred(_)
                        | TfLocal::Const(_)
                        | TfLocal::FloatPlace(_)
                        | TfLocal::Range { .. }
                        | TfLocal::TypeFnRef(_)
                        | TfLocal::Closure(..) => Err(LowerError {
                            span,
                            reason: "non-integer value used in integer expression",
                        }),
                    };
                }
                if let Some(Value::Int(n)) = self.static_constant_value(id)
                    && let Some(c) = n.to_i128()
                {
                    return Ok(LinExpr::Const(c));
                }
                Err(LowerError {
                    span,
                    reason: "unsupported identifier in proof type function",
                })
            }
            Expr::Member { safe: false, .. } | Expr::Raw(_) => {
                let p = self.lower_tf_place(file, expr, locals).ok_or(LowerError {
                    span,
                    reason: "unsupported field access in proof type function",
                })?;
                Ok(LinExpr::Pos {
                    atom: ProofAtom::Val(p),
                    offset: 0,
                })
            }
            Expr::Call { callee, args } => {
                if let Expr::Path(path) = &ast.expr(*callee).value
                    && let Some(id) = self.resolve(path.span)
                    && self.hir.intrinsic(id) == Some(Intrinsic::ProofLen)
                    && let [arg] = args.as_slice()
                    && let Some(p) = self.lower_tf_place(file, arg.value, locals)
                {
                    return Ok(LinExpr::Pos {
                        atom: ProofAtom::Len(p),
                        offset: 0,
                    });
                }
                Err(LowerError {
                    span,
                    reason: "call expression is outside the decidable symbolic proof fragment",
                })
            }
            Expr::Unary { op, value } if op.value == "-" => self
                .lower_tf_lin(file, *value, locals)?
                .neg()
                .ok_or(LowerError {
                    span,
                    reason: "arithmetic overflow in proof expression",
                }),
            Expr::Binary { op, left, right } if matches!(op.value.as_str(), "+" | "-") => {
                let l = self.lower_tf_lin(file, *left, locals)?;
                let r = self.lower_tf_lin(file, *right, locals)?;
                let combined = if op.value == "+" { l.add(r) } else { l.sub(r) };
                combined.ok_or(LowerError {
                    span,
                    reason: "arithmetic overflow in proof expression",
                })
            }
            Expr::Binary { op, left, right } if op.value == "*" => {
                let l = self.lower_tf_lin(file, *left, locals)?;
                let r = self.lower_tf_lin(file, *right, locals)?;
                let scaled = match (l, r) {
                    (LinExpr::Const(c), other) | (other, LinExpr::Const(c)) => other.scale(c),
                    _ => None,
                };
                scaled.ok_or(LowerError {
                    span,
                    reason: "non-linear multiplication is outside the decidable symbolic proof fragment",
                })
            }
            _ => Err(LowerError {
                span,
                reason: "non-linear arithmetic is outside the decidable symbolic proof fragment",
            }),
        }
    }
}

impl Checker<'_> {
    // -------------------------------------------------------------------------
    // 2. Guard Extraction & Instantiation Helpers
    // -------------------------------------------------------------------------

    pub(super) fn extract_static_proof_angle_args(
        &self,
        file: FileId,
        tf_id: DefinitionId,
        angle_args: &[syntax::GenericArg],
    ) -> Option<Vec<Option<ProofAstArg>>> {
        let def = self.hir.definition(tf_id);
        let stmt = def.stmt?;
        let StmtKind::Type(decl) = &self.ast(def.name.span.file).stmt(stmt).value.kind else {
            return None;
        };
        if let TypeDefinition::Data(ty_id) = &decl.definition
            && decl.kind == syntax::TypeKind::Alias
            && matches!(
                self.ast(def.name.span.file).ty(*ty_id).value,
                Type::Range { .. } | Type::Refined(..)
            )
        {
            return Some(Vec::new());
        }
        let (TypeDefinition::Function(tf_params, _)
        | TypeDefinition::BuiltinFunction(tf_params, _)) = &decl.definition
        else {
            return None;
        };
        let (_, Some(_), trailing) = partition_type_fn_params(tf_params) else {
            return None;
        };
        let mut bound: Vec<Option<ProofAstArg>> = vec![None; trailing.len()];
        for (idx, slot) in bound.iter_mut().enumerate() {
            match angle_args.get(idx) {
                Some(syntax::GenericArg::Value(expr)) => {
                    *slot = Some(ProofAstArg::Expr(*expr));
                }
                Some(syntax::GenericArg::Type(ty_id)) => {
                    if let Some((sub_id, _)) = self.unapplied_type_fn_in_type_arg(file, *ty_id) {
                        *slot = Some(ProofAstArg::TypeFnRef(sub_id));
                    }
                }
                _ => {}
            }
        }
        Some(bound)
    }

    /// Extract `(tf_id, extra_args_by_trailing_param_idx)` from a static proof guard AST node.
    pub(super) fn extract_static_proof_guard(
        &self,
        guard: &syntax::Path,
    ) -> Option<(DefinitionId, Vec<Option<ProofAstArg>>)> {
        let tf_id = self.hir.resolve_static_proof_guard(guard)?;
        let angle_args = guard
            .segments
            .last()
            .map(|s| s.arguments.as_slice())
            .unwrap_or(&[]);
        let bound = self.extract_static_proof_angle_args(guard.span.file, tf_id, angle_args)?;
        Some((tf_id, bound))
    }

    /// Extract `(tf_id, all_value_args)` from a standalone `where` static proof `Proof<arg0, arg1, ...>`.
    pub(super) fn extract_where_proof(
        &self,
        path: &syntax::Path,
    ) -> Option<(DefinitionId, Vec<Option<ProofAstArg>>)> {
        let tf_id = self.hir.resolve_static_proof_guard(path)?;
        let def = self.hir.definition(tf_id);
        let stmt = def.stmt?;
        let StmtKind::Type(decl) = &self.ast(def.name.span.file).stmt(stmt).value.kind else {
            return None;
        };
        let file = path.span.file;
        if let TypeDefinition::Data(ty_id) = &decl.definition
            && decl.kind == syntax::TypeKind::Alias
            && matches!(
                self.ast(def.name.span.file).ty(*ty_id).value,
                Type::Range { .. } | Type::Refined(..)
            )
        {
            let angle_args = path
                .segments
                .last()
                .map(|s| s.arguments.as_slice())
                .unwrap_or(&[]);
            let arg0 = match angle_args.first() {
                Some(syntax::GenericArg::Value(expr)) => Some(ProofAstArg::Expr(*expr)),
                _ => None,
            };
            return Some((tf_id, vec![arg0]));
        }
        let (TypeDefinition::Function(tf_params, _)
        | TypeDefinition::BuiltinFunction(tf_params, _)) = &decl.definition
        else {
            return None;
        };
        let (_, Some(_), trailing) = partition_type_fn_params(tf_params) else {
            return None;
        };
        let angle_args = path
            .segments
            .last()
            .map(|s| s.arguments.as_slice())
            .unwrap_or(&[]);
        let mut bound: Vec<Option<ProofAstArg>> = vec![None; 1 + trailing.len()];
        for (idx, slot) in bound.iter_mut().enumerate() {
            match angle_args.get(idx) {
                Some(syntax::GenericArg::Value(expr)) => {
                    *slot = Some(ProofAstArg::Expr(*expr));
                }
                Some(syntax::GenericArg::Type(ty_id)) => {
                    if let Some((sub_id, _)) = self.unapplied_type_fn_in_type_arg(file, *ty_id) {
                        *slot = Some(ProofAstArg::TypeFnRef(sub_id));
                    }
                }
                _ => {}
            }
        }
        Some((tf_id, bound))
    }

    fn where_proofs_of(
        &self,
        sig: &syntax::Signature,
        is_exit: bool,
    ) -> Vec<(DefinitionId, Vec<Option<ProofAstArg>>, Span)> {
        let mut out = Vec::new();
        for wp in &sig.where_proofs {
            if wp.is_exit == is_exit
                && let syntax::RefinementPred::Named(path) = &wp.pred
                && let Some((tf_id, args)) = self.extract_where_proof(path)
            {
                out.push((tf_id, args, wp.span));
            }
        }
        out
    }

    fn where_expr_proofs_of(&self, sig: &syntax::Signature, is_exit: bool) -> Vec<(ExprId, Span)> {
        let mut out = Vec::new();
        for wp in &sig.where_proofs {
            if wp.is_exit == is_exit
                && let syntax::RefinementPred::Expr(expr) = wp.pred
            {
                out.push((expr, wp.span));
            }
        }
        out
    }

    // -------------------------------------------------------------------------
    // 3. Callee Entry Seeding & Default Verification
    // -------------------------------------------------------------------------

    pub(super) fn param_static_proofs(
        &self,
        file: FileId,
        param: &syntax::Parameter,
    ) -> Vec<(DefinitionId, Vec<Option<ProofAstArg>>, Span)> {
        let mut out = Vec::new();
        for guard in &param.guards {
            if let Some((tf_id, extra)) = self.extract_static_proof_guard(guard) {
                out.push((tf_id, extra, guard.span));
            }
        }
        if let Some(ty_id) = param.ty
            && let Type::Refined(_, preds) = &self.ast(file).ty(ty_id).value
        {
            for pred in preds {
                if let syntax::RefinementPred::Named(guard) = pred
                    && let Some((tf_id, extra)) = self.extract_static_proof_guard(guard)
                {
                    out.push((tf_id, extra, guard.span));
                }
            }
        }
        out
    }

    fn return_static_proofs(
        &self,
        file: FileId,
        sig: &syntax::Signature,
    ) -> Vec<(DefinitionId, Vec<Option<ProofAstArg>>, Span)> {
        let mut out = Vec::new();
        for guard in &sig.guards {
            if let Some((tf_id, extra)) = self.extract_static_proof_guard(guard) {
                out.push((tf_id, extra, guard.span));
            }
        }
        if let Some(res_ty) = sig.result
            && let syntax::Type::Refined(_, preds) = &self.ast(file).ty(res_ty).value
        {
            for pred in preds {
                if let syntax::RefinementPred::Named(guard) = pred
                    && let Some((tf_id, extra)) = self.extract_static_proof_guard(guard)
                {
                    out.push((tf_id, extra, guard.span));
                }
            }
        }
        out
    }

    pub(super) fn seed_fn_param_proofs(&mut self, env: &mut Env, fun: &syntax::Function) {
        for p in &fun.signature.params {
            if p.is_meta {
                continue;
            }
            let Some(name) = &p.name else { continue };
            let Some(param_id) = self.resolve(name.span) else {
                continue;
            };
            if let Some(param_ty) = self.bindings.get(&param_id).cloned() {
                let param_place = Place::local(param_id);
                self.seed_ty_refinements(env, &param_place, &param_ty);
            }
            for (tf_id, extra, _) in self.param_static_proofs(env.file, p) {
                let mut arg_vals = Vec::with_capacity(1 + extra.len());
                arg_vals.push(ProofArgVal::Place(Place::local(param_id)));
                for opt in extra {
                    arg_vals.push(ast_arg_to_proof_val(opt));
                }
                let mut scratch = env.refinements.dbm.clone();
                if let Ok(Some(pred)) =
                    self.lower_and_instantiate_proof(env, &mut scratch, tf_id, &arg_vals)
                {
                    scratch.assume(&pred);
                    scratch.forget_temps();
                    env.refinements.dbm = scratch;
                }
            }
        }
        for (tf_id, args, _) in self.where_proofs_of(&fun.signature, false) {
            let arg_vals: Vec<ProofArgVal> = args.into_iter().map(ast_arg_to_proof_val).collect();
            let mut scratch = env.refinements.dbm.clone();
            if let Ok(Some(pred)) =
                self.lower_and_instantiate_proof(env, &mut scratch, tf_id, &arg_vals)
            {
                scratch.assume(&pred);
                scratch.forget_temps();
                env.refinements.dbm = scratch;
            }
        }
        for (expr, _) in self.where_expr_proofs_of(&fun.signature, false) {
            self.relate_proofs(env, expr, true);
        }
        // Seed call-entry ghost atoms (`EntryVal` / `EntryLen`) for parameters so `pre(...)`
        // postconditions can relate exit state to call-entry state at zero runtime cost.
        if !fun.signature.guards.is_empty()
            || fun.signature.where_proofs.iter().any(|wp| wp.is_exit)
        {
            for param in &fun.signature.params {
                if param.is_meta {
                    continue;
                }
                if let Some(name) = &param.name
                    && let Some(pid) = self.resolve(name.span)
                {
                    let place = Place::local(pid);
                    env.refinements.dbm.add_eq(
                        Atom::EntryVal(place.clone()),
                        Atom::Val(place.clone()),
                        0,
                    );
                    env.refinements
                        .dbm
                        .add_eq(Atom::EntryLen(place.clone()), Atom::Len(place), 0);
                }
            }
        }
    }

    pub(super) fn verify_binding_proofs(
        &mut self,
        env: &mut Env,
        guards: &[syntax::Path],
        value_expr: ExprId,
    ) {
        if env.shadow {
            return;
        }
        let val_span = self.ast(env.file).expr(value_expr).span;
        for guard in guards {
            let Some((tf_id, extra)) = self.extract_static_proof_guard(guard) else {
                continue;
            };
            let mut arg_vals = Vec::with_capacity(1 + extra.len());
            arg_vals.push(ProofArgVal::Expr(value_expr));
            for opt in extra {
                arg_vals.push(ast_arg_to_proof_val(opt));
            }
            self.verify_proof_obligation(
                env,
                tf_id,
                &arg_vals,
                val_span,
                guard.span,
                "binding value does not satisfy static proof",
            );
        }
    }

    pub(super) fn seed_binding_guard_proofs(
        &mut self,
        env: &mut Env,
        pattern: syntax::PatternId,
        guards: &[syntax::Path],
    ) {
        let Pattern::Binding(_, name) = &self.ast(env.file).pattern(pattern).value else {
            return;
        };
        let Some(local_id) = self.resolve(name.span) else {
            return;
        };
        for guard in guards {
            let Some((tf_id, extra)) = self.extract_static_proof_guard(guard) else {
                continue;
            };
            let mut arg_vals = Vec::with_capacity(1 + extra.len());
            arg_vals.push(ProofArgVal::Place(Place::local(local_id)));
            for opt in extra {
                arg_vals.push(ast_arg_to_proof_val(opt));
            }
            let mut scratch = env.refinements.dbm.clone();
            if let Ok(Some(pred)) =
                self.lower_and_instantiate_proof(env, &mut scratch, tf_id, &arg_vals)
            {
                scratch.assume(&pred);
                scratch.forget_temps();
                env.refinements.dbm = scratch;
            }
        }
    }

    pub(super) fn check_default_param_proofs(
        &mut self,
        env: &mut Env,
        fun: &syntax::Function,
        param_idx: usize,
        default_expr: ExprId,
    ) {
        let Some(p) = fun.signature.params.get(param_idx) else {
            return;
        };
        if p.is_meta || env.shadow {
            return;
        }
        let default_span = self.ast(env.file).expr(default_expr).span;
        for (tf_id, extra, guard_span) in self.param_static_proofs(env.file, p) {
            let mut arg_vals = Vec::with_capacity(1 + extra.len());
            arg_vals.push(ProofArgVal::Expr(default_expr));
            for opt in extra {
                arg_vals.push(ast_arg_to_proof_val(opt));
            }
            self.verify_proof_obligation(
                env,
                tf_id,
                &arg_vals,
                default_span,
                guard_span,
                "default argument does not satisfy static proof",
            );
        }
    }

    // -------------------------------------------------------------------------
    // 4. Callee Exit Return Proof Verification (with active `defer` invalidation!)
    // -------------------------------------------------------------------------

    pub(super) fn verify_fn_return_proofs(
        &mut self,
        env: &mut Env,
        expr: Option<ExprId>,
        report_span: Span,
    ) {
        if env.shadow {
            return;
        }
        if let Some(handler_ret) = env.active_handler_return_proofs.clone() {
            if let Some(e) = expr {
                let e_span = self.ast(env.file).expr(e).span;
                if self.types.get(&e_span).is_some_and(|t| *t == Ty::Never) {
                    return;
                }
                self.verify_op_return_proof_expr(
                    env,
                    &handler_ret,
                    e,
                    report_span,
                    "effect handler return value does not satisfy static proof",
                );
            }
            return;
        }
        let refined_return_ty = env.expected_return.as_ref().and_then(|r| {
            let norm = self.normalize(r);
            matches!(norm, Ty::Refined(..) | Ty::Literal(_)).then_some(norm)
        });
        if env.return_proofs.is_empty()
            && env.exit_where_proofs.is_empty()
            && refined_return_ty.is_none()
        {
            return;
        }
        if let Some(e) = expr {
            let e_span = self.ast(env.file).expr(e).span;
            if self.types.get(&e_span).is_some_and(|t| *t == Ty::Never) {
                return;
            }
        }
        // Apply active `defer` mutations onto a copy of `env` BEFORE checking return proofs,
        // because `defer` blocks execute after evaluating the return expression and before
        // returning to the caller.
        let mut exit_env = env.clone();
        let defers = exit_env.active_defers.clone();
        for defer_expr in defers {
            self.invalidate_loop_mutations(&mut exit_env, defer_expr);
        }

        let is_fallible_return = exit_env.expected_return.as_ref().is_some_and(|r| {
            let norm = self.normalize(r);
            norm.is_option(self.hir) || norm.is_result(self.hir)
        });

        let return_proofs = exit_env.return_proofs.clone();
        for guard in return_proofs {
            let Some((tf_id, extra)) = self.extract_static_proof_guard(&guard) else {
                continue;
            };
            let guard_span = guard.span;
            let lowered_opt = if !self.tf_needs_call_specialization(tf_id) {
                self.lower_type_fn(tf_id).ok()
            } else {
                None
            };
            // Case 1: Subject-independent unconditional postcondition (e.g. `Always<cond>`).
            // Checked unconditionally on every return path (including `None` / `Err` / implicit `()`).
            if let Some(ref lowered) = lowered_opt
                && !lowered.pred.mentions_param0()
            {
                let mut arg_vals = Vec::with_capacity(1 + extra.len());
                arg_vals.push(ProofArgVal::Const(0));
                for opt in extra {
                    arg_vals.push(ast_arg_to_proof_val(opt));
                }
                let mut scratch = exit_env.refinements.dbm.clone();
                let ok = self
                    .instantiate_proof_pred(&exit_env, &mut scratch, &lowered.pred, &arg_vals)
                    .is_some_and(|goal| scratch.entails(&goal));
                if !ok {
                    let tf_name = self.hir.definition(tf_id).name.value.clone();
                    let mut diag = Diagnostic::error(
                        Code::E0323,
                        report_span,
                        format!("function exit does not satisfy static proof '{tf_name}'"),
                    );
                    if !self.hir.is_stdlib_file(guard_span.file) {
                        diag = diag.with_label(guard_span, "required by this static proof");
                    }
                    self.diagnostics.push(diag);
                }
                continue;
            }
            let Some(ret_expr) = expr else { continue };
            // Case 2: Boolean-subject return proof (e.g. `Implies<cond>`, `Iff<cond>`, custom bool TFs).
            if let Some(ref lowered) = lowered_opt
                && lowered.pred.mentions_param0_as_bool()
            {
                let goal_true = lowered.pred.subst_param0_bool(true);
                let goal_false = lowered.pred.subst_param0_bool(false);
                let mut arg_vals = Vec::with_capacity(1 + extra.len());
                arg_vals.push(ProofArgVal::Const(0));
                for opt in extra {
                    arg_vals.push(ast_arg_to_proof_val(opt));
                }
                let tf_name = self.hir.definition(tf_id).name.value.clone();
                if goal_true != ProofPred::True {
                    let mut true_env = exit_env.clone();
                    self.relate(&mut true_env, ret_expr, true);
                    let mut true_scratch = true_env.refinements.dbm.clone();
                    let direct_true_ok = self
                        .instantiate_proof_pred(&true_env, &mut true_scratch, &goal_true, &arg_vals)
                        .is_some_and(|p| true_scratch.entails(&p));
                    let true_ok = if direct_true_ok {
                        true
                    } else {
                        let mut cp_scratch = exit_env.refinements.dbm.clone();
                        if let Some(inst_ret) =
                            self.lower_expr_to_pred(&exit_env, &mut cp_scratch, ret_expr)
                            && let Some(inst_true) = self.instantiate_proof_pred(
                                &exit_env,
                                &mut cp_scratch,
                                &goal_true,
                                &arg_vals,
                            )
                        {
                            cp_scratch.entails_under(&inst_ret, &inst_true)
                        } else {
                            false
                        }
                    };
                    if !true_ok {
                        let mut diag = Diagnostic::error(
                            Code::E0323,
                            report_span,
                            format!("true return path does not satisfy static proof '{tf_name}'"),
                        );
                        if !self.hir.is_stdlib_file(guard_span.file) {
                            diag = diag.with_label(guard_span, "required by this static proof");
                        }
                        self.diagnostics.push(diag);
                    }
                }
                if goal_false != ProofPred::True {
                    let mut false_env = exit_env.clone();
                    self.relate(&mut false_env, ret_expr, false);
                    let mut false_scratch = false_env.refinements.dbm.clone();
                    let direct_false_ok = self
                        .instantiate_proof_pred(
                            &false_env,
                            &mut false_scratch,
                            &goal_false,
                            &arg_vals,
                        )
                        .is_some_and(|p| false_scratch.entails(&p));
                    // Contrapositive check: `!ret => goal_false` is equivalent to `!goal_false => ret`,
                    // preserving conjunctive `&&` facts without lossy negation join.
                    let false_ok = if direct_false_ok {
                        true
                    } else {
                        let mut cp_scratch = exit_env.refinements.dbm.clone();
                        if let Some(inst_ret) =
                            self.lower_expr_to_pred(&exit_env, &mut cp_scratch, ret_expr)
                            && let Some(inst_false) = self.instantiate_proof_pred(
                                &exit_env,
                                &mut cp_scratch,
                                &goal_false,
                                &arg_vals,
                            )
                        {
                            cp_scratch.entails_under(&inst_false.negate(), &inst_ret)
                        } else {
                            false
                        }
                    };
                    if !false_ok {
                        let mut diag = Diagnostic::error(
                            Code::E0323,
                            report_span,
                            format!("false return path does not satisfy static proof '{tf_name}'"),
                        );
                        if !self.hir.is_stdlib_file(guard_span.file) {
                            diag = diag.with_label(guard_span, "required by this static proof");
                        }
                        self.diagnostics.push(diag);
                    }
                }
                continue;
            }
            let subject_expr = if is_fallible_return {
                match self.extract_fallible_return_payload(&exit_env, ret_expr) {
                    FalliblePayload::Vacuous => continue, // `None` / `Err(...)` satisfies payload proof vacuously
                    FalliblePayload::Payload(inner) => inner,
                    FalliblePayload::PassThrough(whole) => {
                        // Returning a fallible expression directly (e.g., `return other_fn()`):
                        // check if `whole` already carries the payload proof!
                        if self.fallible_expr_entails_return_proof(
                            &mut exit_env,
                            whole,
                            tf_id,
                            &extra,
                        ) {
                            continue;
                        }
                        whole
                    }
                }
            } else {
                ret_expr
            };
            let mut arg_vals = Vec::with_capacity(1 + extra.len());
            arg_vals.push(ProofArgVal::Expr(subject_expr));
            for opt in extra {
                arg_vals.push(ast_arg_to_proof_val(opt));
            }
            self.verify_proof_obligation(
                &mut exit_env,
                tf_id,
                &arg_vals,
                report_span,
                guard_span,
                "return value does not satisfy static proof",
            );
        }

        if let Some(expected_ret) = exit_env.expected_return.clone()
            && let Some(ret_expr) = expr
        {
            self.verify_ty_refinements(
                &mut exit_env,
                ret_expr,
                &expected_ret,
                report_span,
                "return value does not satisfy refined type",
            );
        }

        let exit_where_proofs = exit_env.exit_where_proofs.clone();
        for pred in exit_where_proofs {
            match pred {
                syntax::RefinementPred::Named(guard) => {
                    let Some((tf_id, args)) = self.extract_where_proof(&guard) else {
                        continue;
                    };
                    let arg_vals: Vec<ProofArgVal> =
                        args.into_iter().map(ast_arg_to_proof_val).collect();
                    self.verify_proof_obligation(
                        &mut exit_env,
                        tf_id,
                        &arg_vals,
                        report_span,
                        guard.span,
                        "function exit does not satisfy static proof",
                    );
                }
                syntax::RefinementPred::Expr(pred_expr) => {
                    let pred_span = self.ast(exit_env.file).expr(pred_expr).span;
                    self.verify_expr_predicate(
                        &mut exit_env,
                        pred_expr,
                        report_span,
                        pred_span,
                        "function exit does not satisfy where predicate",
                    );
                }
                syntax::RefinementPred::Range { .. } => {}
            }
        }
    }

    fn extract_fallible_return_payload(&self, env: &Env, expr: ExprId) -> FalliblePayload {
        let ast = self.ast(env.file);
        match &ast.expr(expr).value {
            Expr::Path(path) if path.segments.last().is_some_and(|s| s.name.value == "None") => {
                FalliblePayload::Vacuous
            }
            Expr::Call { callee, args } => {
                if let Expr::Path(path) = &ast.expr(*callee).value
                    && let Some(seg) = path.segments.last()
                {
                    match seg.name.value.as_str() {
                        "Err" => return FalliblePayload::Vacuous,
                        "Some" | "Ok" => {
                            if let [arg] = args.as_slice() {
                                return FalliblePayload::Payload(arg.value);
                            }
                        }
                        _ => {}
                    }
                }
                FalliblePayload::PassThrough(expr)
            }
            _ => FalliblePayload::PassThrough(expr),
        }
    }

    fn fallible_expr_entails_return_proof(
        &mut self,
        env: &mut Env,
        expr: ExprId,
        tf_id: DefinitionId,
        extra: &[Option<ProofAstArg>],
    ) -> bool {
        let Some(call_proofs) = env.refinements.call_proofs.get(&expr).cloned() else {
            return false;
        };
        let mut scratch = env.refinements.dbm.clone();
        let temp_atom = scratch.fresh_temp();
        for cp in &call_proofs {
            if !cp.is_payload {
                continue;
            }
            if let Some(pred) = cp.pred.map_atoms(&mut |ra| match ra {
                ReturnAtom::SubjectVal(p) if p.is_empty() => Some(temp_atom.clone()),
                ReturnAtom::SubjectLen(p) if p.is_empty() => Some(temp_atom.clone()),
                ReturnAtom::Caller(a) => Some(a.clone()),
                _ => None,
            }) {
                scratch.assume(&pred);
            }
        }
        let mut arg_vals = Vec::with_capacity(1 + extra.len());
        arg_vals.push(ProofArgVal::Atom(temp_atom));
        for opt in extra {
            arg_vals.push(ast_arg_to_proof_val(*opt));
        }
        self.lower_and_instantiate_proof(env, &mut scratch, tf_id, &arg_vals)
            .ok()
            .flatten()
            .is_some_and(|goal| scratch.entails(&goal))
    }

    // -------------------------------------------------------------------------
    // 5. Call-Site Precondition Checking & Postcondition Seeding
    // -------------------------------------------------------------------------

    pub(super) fn check_call_param_proofs(
        &mut self,
        env: &mut Env,
        callee_id: DefinitionId,
        arg_by_formal: &[Option<ExprId>],
        call_span: Span,
    ) {
        if env.shadow {
            return;
        }
        let def = self.hir.definition(callee_id);
        let Some(stmt) = def.stmt else { return };
        let def_file = def.name.span.file;
        let StmtKind::Function(fun) = &self.ast(def_file).stmt(stmt).value.kind else {
            return;
        };
        let params = fun.signature.params.clone();
        let entry_where_proofs = self.where_proofs_of(&fun.signature, false);

        // Build formal DefinitionId -> caller ExprId mapping (handles named arg reordering!).
        let mut formal_to_caller: HashMap<DefinitionId, ExprId> = HashMap::new();
        for (idx, param) in params.iter().enumerate() {
            if let Some(name) = &param.name
                && let Some(fid) = self.resolve(name.span)
                && let Some(Some(arg_expr)) = arg_by_formal.get(idx)
            {
                formal_to_caller.insert(fid, *arg_expr);
            }
        }

        let is_bounds_intrinsic = matches!(
            self.hir.intrinsic(callee_id),
            Some(Intrinsic::ArraySwap | Intrinsic::ArrayRemove | Intrinsic::StringAt)
        ) || self.is_array_stdlib_callee(callee_id, "insert");
        let failure_code = if is_bounds_intrinsic {
            Code::E0362
        } else {
            Code::E0323
        };
        let mut all_ok = true;
        let mut had_static_proof = false;
        for (idx, param) in params.iter().enumerate() {
            if param.is_meta {
                continue;
            }
            let Some(Some(subject_expr)) = arg_by_formal.get(idx) else {
                continue;
            };
            for (tf_id, extra, guard_span) in self.param_static_proofs(def_file, param) {
                had_static_proof = true;
                let arg_span = self.ast(env.file).expr(*subject_expr).span;
                let mut arg_vals = Vec::with_capacity(1 + extra.len());
                arg_vals.push(ProofArgVal::Expr(*subject_expr));
                // Lower extra guard expressions in `def_file` context, mapping formal params to caller exprs!
                let mut scratch = env.refinements.dbm.clone();
                let mut extra_ok = true;
                for opt in extra {
                    let Some(guard_arg_expr) = opt else {
                        arg_vals.push(ProofArgVal::Const(0));
                        continue;
                    };
                    match self.eval_callee_guard_arg(
                        env,
                        def_file,
                        guard_arg_expr,
                        &formal_to_caller,
                    ) {
                        Some(val) => arg_vals.push(val),
                        None => {
                            extra_ok = false;
                            break;
                        }
                    }
                }
                if !extra_ok {
                    all_ok = false;
                    let diag = Diagnostic::error(
                        failure_code,
                        arg_span,
                        format!(
                            "argument does not satisfy static proof '{}'",
                            self.hir.definition(tf_id).name.value
                        ),
                    )
                    .with_label(guard_span, "required by this static proof");
                    self.diagnostics.push(diag);
                    continue;
                }
                let ok = self.verify_proof_obligation_with_scratch_code(
                    env,
                    &mut scratch,
                    tf_id,
                    &arg_vals,
                    arg_span,
                    guard_span,
                    "argument does not satisfy static proof",
                    failure_code,
                );
                if !ok {
                    all_ok = false;
                }
            }
        }
        for (tf_id, args, guard_span) in entry_where_proofs {
            had_static_proof = true;
            let mut scratch = env.refinements.dbm.clone();
            let mut arg_vals = Vec::with_capacity(args.len());
            let mut args_ok = true;
            for opt in args {
                let Some(guard_arg_expr) = opt else {
                    arg_vals.push(ProofArgVal::Const(0));
                    continue;
                };
                match self.eval_callee_guard_arg(env, def_file, guard_arg_expr, &formal_to_caller) {
                    Some(val) => arg_vals.push(val),
                    None => {
                        args_ok = false;
                        break;
                    }
                }
            }
            if !args_ok {
                all_ok = false;
                let diag = Diagnostic::error(
                    failure_code,
                    call_span,
                    format!(
                        "call does not satisfy static proof '{}'",
                        self.hir.definition(tf_id).name.value
                    ),
                )
                .with_label(guard_span, "required by this static proof");
                self.diagnostics.push(diag);
                continue;
            }
            let ok = self.verify_proof_obligation_with_scratch_code(
                env,
                &mut scratch,
                tf_id,
                &arg_vals,
                call_span,
                guard_span,
                "call does not satisfy static proof",
                failure_code,
            );
            if !ok {
                all_ok = false;
            }
        }
        if had_static_proof && all_ok {
            self.proved_ops.insert(call_span);
        }
        // Check first-class `Ty::Refined` / `Ty::Literal` on parameters & `RefinementPred::Expr` in `where`.
        if let Some(call_sig) = self.callables.get(&callee_id).cloned() {
            let mut param_bound_subst: HashMap<DefinitionId, super::BoundExpr> = HashMap::new();
            // 1. Bind formal parameters to caller expressions/places.
            for (&fid, &caller_expr) in &formal_to_caller {
                if let Some(b) = self.caller_expr_to_bound(env, caller_expr) {
                    param_bound_subst.insert(fid, b);
                }
            }
            // 2. Bind implicit 0-quantity indices from determining parameter positions (e.g., `xs: [n]T` -> `n = Len(caller_xs)`).
            for (idx, param) in call_sig.parameters.iter().enumerate() {
                let Some(Some(caller_expr)) = arg_by_formal.get(idx) else {
                    continue;
                };
                self.extract_implicit_index_bindings(
                    env,
                    &param.ty,
                    *caller_expr,
                    &mut param_bound_subst,
                );
            }
            // 3. Verify each refined/literal parameter type against its caller argument!
            let mut ref_all_ok = true;
            let mut had_ref = false;
            for (idx, param) in call_sig.parameters.iter().enumerate() {
                let Some(Some(caller_expr)) = arg_by_formal.get(idx) else {
                    continue;
                };
                let norm_param = self.normalize(&param.ty);
                if Self::ty_contains_refinement(&norm_param) {
                    had_ref = true;
                    let arg_span = self.ast(env.file).expr(*caller_expr).span;
                    let subst_ty = self.substitute_ty_bounds(&norm_param, &param_bound_subst);
                    let prev_diags = self.diagnostics.len();
                    self.verify_ty_refinements_with_code(
                        env,
                        *caller_expr,
                        &subst_ty,
                        arg_span,
                        "argument does not satisfy refined type",
                        failure_code,
                    );
                    if self.diagnostics.len() > prev_diags {
                        ref_all_ok = false;
                    }
                }
            }
            // 4. Verify `where (expr)` entry predicates!
            for wp in &fun.signature.where_proofs {
                if !wp.is_exit
                    && let syntax::RefinementPred::Expr(pred_expr) = &wp.pred
                {
                    had_ref = true;
                    let mut scratch = env.refinements.dbm.clone();
                    if let Some(pred) = self.lower_callee_expr_pred(
                        env,
                        &mut scratch,
                        def_file,
                        *pred_expr,
                        &formal_to_caller,
                        &param_bound_subst,
                    ) && !scratch.entails(&pred)
                    {
                        ref_all_ok = false;
                        let mut diag = Diagnostic::error(
                            failure_code,
                            call_span,
                            "call does not satisfy static refinement predicate",
                        );
                        if !self.hir.is_stdlib_file(wp.span.file) {
                            diag = diag.with_label(wp.span, "required by this where clause");
                        }
                        self.attach_proof_failure_notes(&mut diag, &scratch, &pred);
                        self.diagnostics.push(diag);
                    }
                }
            }
            if had_ref && ref_all_ok {
                self.proved_ops.insert(call_span);
            }
        }
    }

    pub(super) fn seed_call_return_proofs(
        &mut self,
        env: &mut Env,
        callee_id: DefinitionId,
        arg_by_formal: &[Option<ExprId>],
        call_expr: ExprId,
    ) {
        if env.shadow {
            return;
        }
        let def = self.hir.definition(callee_id);
        let Some(stmt) = def.stmt else { return };
        let def_file = def.name.span.file;
        let StmtKind::Function(fun) = &self.ast(def_file).stmt(stmt).value.kind else {
            return;
        };
        let ret_proofs = self.return_static_proofs(def_file, &fun.signature);
        let exit_where_proofs = self.where_proofs_of(&fun.signature, true);
        let exit_where_exprs: Vec<ExprId> = fun
            .signature
            .where_proofs
            .iter()
            .filter_map(|wp| {
                if wp.is_exit
                    && let syntax::RefinementPred::Expr(e) = &wp.pred
                {
                    Some(*e)
                } else {
                    None
                }
            })
            .collect();
        let call_sig = self.callables.get(&callee_id).cloned();
        let ret_ty = call_sig.as_ref().map(|c| self.normalize(&c.result));
        let ret_has_refinement = ret_ty.as_ref().is_some_and(Self::ty_contains_refinement);
        if ret_proofs.is_empty()
            && exit_where_proofs.is_empty()
            && exit_where_exprs.is_empty()
            && !ret_has_refinement
        {
            return;
        }
        let params = fun.signature.params.clone();

        let is_fallible = ret_ty
            .as_ref()
            .is_some_and(|r| r.is_option(self.hir) || r.is_result(self.hir));

        let mut formal_to_caller: HashMap<DefinitionId, ExprId> = HashMap::new();
        for (idx, param) in params.iter().enumerate() {
            if let Some(name) = &param.name
                && let Some(fid) = self.resolve(name.span)
                && let Some(Some(arg_expr)) = arg_by_formal.get(idx)
            {
                formal_to_caller.insert(fid, *arg_expr);
            }
        }

        let mut instantiated = Vec::new();
        // Seed first-class return `Ty::Refined` / `Ty::Literal` (including `BoolSingleton` & `SingletonExpr`!).
        if let Some(ref sig) = call_sig
            && let Some(ref norm_ret) = ret_ty
            && ret_has_refinement
        {
            let mut param_bound_subst: HashMap<DefinitionId, super::BoundExpr> = HashMap::new();
            for (&fid, &caller_expr) in &formal_to_caller {
                if let Some(b) = self.caller_expr_to_bound(env, caller_expr) {
                    param_bound_subst.insert(fid, b);
                }
            }
            for (idx, param) in sig.parameters.iter().enumerate() {
                if let Some(Some(caller_expr)) = arg_by_formal.get(idx) {
                    self.extract_implicit_index_bindings(
                        env,
                        &param.ty,
                        *caller_expr,
                        &mut param_bound_subst,
                    );
                }
            }
            self.collect_return_ty_call_proofs(
                env,
                def_file,
                norm_ret,
                &formal_to_caller,
                &param_bound_subst,
                &mut instantiated,
            );
        }
        for e in exit_where_exprs {
            if let Expr::Path(p) = &self.ast(def_file).expr(e).value
                && let Some(fid) = self.resolve(p.span)
                && let Some(&caller_arg_expr) = formal_to_caller.get(&fid)
            {
                self.relate(env, caller_arg_expr, true);
                continue;
            }
            let mut param_bound_subst: HashMap<DefinitionId, super::BoundExpr> = HashMap::new();
            for (&fid, &caller_expr) in &formal_to_caller {
                if let Some(b) = self.caller_expr_to_bound(env, caller_expr) {
                    param_bound_subst.insert(fid, b);
                }
            }
            if let Some(ref sig) = call_sig {
                for (idx, param) in sig.parameters.iter().enumerate() {
                    if let Some(Some(caller_expr)) = arg_by_formal.get(idx) {
                        self.extract_implicit_index_bindings(
                            env,
                            &param.ty,
                            *caller_expr,
                            &mut param_bound_subst,
                        );
                    }
                }
            }
            let mut scratch = env.refinements.dbm.clone();
            if let Some(pred) = self.lower_callee_expr_pred(
                env,
                &mut scratch,
                def_file,
                e,
                &formal_to_caller,
                &param_bound_subst,
            ) {
                scratch.assume(&pred);
                scratch.forget_temps();
                env.refinements.dbm = scratch;
            }
        }
        for (tf_id, extra, _) in ret_proofs {
            let mut extra_resolved: Vec<Option<CallerArgRef>> = Vec::new();
            let mut tf_args: Vec<TfLocal> = Vec::with_capacity(1 + extra.len());
            let ret_is_f64 = self
                .types
                .get(&self.ast(env.file).expr(call_expr).span)
                .is_some_and(|t| t.erased_base() == Ty::F64);
            let subj_place = ProofPlace {
                param_idx: 0,
                path: Vec::new(),
                is_entry: false,
            };
            tf_args.push(if ret_is_f64 {
                TfLocal::FloatPlace(subj_place)
            } else {
                TfLocal::Place(subj_place)
            });
            for opt in extra {
                match opt {
                    Some(ProofAstArg::TypeFnRef(pred_id)) => {
                        tf_args.push(TfLocal::TypeFnRef(pred_id));
                    }
                    Some(ProofAstArg::Expr(e))
                        if matches!(self.ast(def_file).expr(e).value, Expr::Closure { .. }) =>
                    {
                        tf_args.push(TfLocal::Closure(def_file, e));
                    }
                    Some(ProofAstArg::Expr(e))
                        if let Expr::Range {
                            start,
                            end,
                            inclusive,
                        } = self.ast(def_file).expr(e).value =>
                    {
                        let is_float = ret_is_f64
                            || start.into_iter().chain(end).any(|b| {
                                self.types
                                    .get(&self.ast(def_file).expr(b).span)
                                    .is_some_and(|t| t.erased_base() == Ty::F64)
                            });
                        let lo_tf = start.map(|lo_e| {
                            let resolved = self.resolve_callee_guard_arg_for_return(
                                env,
                                def_file,
                                lo_e,
                                &formal_to_caller,
                            );
                            let slot = 1 + extra_resolved.len();
                            extra_resolved.push(resolved);
                            let place = ProofPlace {
                                param_idx: slot,
                                path: Vec::new(),
                                is_entry: false,
                            };
                            Box::new(if is_float {
                                TfLocal::FloatPlace(place)
                            } else {
                                TfLocal::Place(place)
                            })
                        });
                        let hi_tf = end.map(|hi_e| {
                            let resolved = self.resolve_callee_guard_arg_for_return(
                                env,
                                def_file,
                                hi_e,
                                &formal_to_caller,
                            );
                            let slot = 1 + extra_resolved.len();
                            extra_resolved.push(resolved);
                            let place = ProofPlace {
                                param_idx: slot,
                                path: Vec::new(),
                                is_entry: false,
                            };
                            Box::new(if is_float {
                                TfLocal::FloatPlace(place)
                            } else {
                                TfLocal::Place(place)
                            })
                        });
                        tf_args.push(TfLocal::Range {
                            lo: lo_tf,
                            hi: hi_tf,
                            inclusive,
                            is_float,
                        });
                    }
                    Some(ProofAstArg::Expr(e)) => {
                        let resolved = self.resolve_callee_guard_arg_for_return(
                            env,
                            def_file,
                            e,
                            &formal_to_caller,
                        );
                        let slot = 1 + extra_resolved.len();
                        extra_resolved.push(resolved);
                        tf_args.push(TfLocal::Place(ProofPlace {
                            param_idx: slot,
                            path: Vec::new(),
                            is_entry: false,
                        }));
                    }
                    None => {
                        let slot = 1 + extra_resolved.len();
                        extra_resolved.push(None);
                        tf_args.push(TfLocal::Place(ProofPlace {
                            param_idx: slot,
                            path: Vec::new(),
                            is_entry: false,
                        }));
                    }
                }
            }
            let Ok(lowered_pred) =
                self.lower_type_fn_with_tf_args(tf_id, &tf_args, &mut HashSet::new())
            else {
                continue;
            };
            if let Some(pred) = instantiate_return_proof_pred(
                &mut env.refinements.dbm,
                &lowered_pred,
                &extra_resolved,
            ) {
                if !pred.mentions_subject() {
                    if let Some(caller_pred) = pred.map_atoms(&mut |ra| match ra {
                        ReturnAtom::Caller(a) => Some(a.clone()),
                        _ => None,
                    }) {
                        env.refinements.dbm.assume(&caller_pred);
                        env.refinements.dbm.forget_temps();
                    }
                } else {
                    instantiated.push(CallReturnProof {
                        pred,
                        is_payload: is_fallible,
                    });
                }
            }
        }
        if !instantiated.is_empty() {
            env.refinements.call_proofs.insert(call_expr, instantiated);
        }
        for (tf_id, args, _) in exit_where_proofs {
            let mut arg_vals = Vec::with_capacity(args.len());
            let mut ok = true;
            for opt in args {
                if let Some(e) = opt {
                    if let Some(val) =
                        self.eval_callee_guard_arg(env, def_file, e, &formal_to_caller)
                    {
                        arg_vals.push(val);
                    } else {
                        ok = false;
                        break;
                    }
                } else {
                    arg_vals.push(ProofArgVal::Const(0));
                }
            }
            if ok {
                let mut scratch = env.refinements.dbm.clone();
                if let Ok(Some(pred)) =
                    self.lower_and_instantiate_proof(env, &mut scratch, tf_id, &arg_vals)
                {
                    scratch.assume(&pred);
                    scratch.forget_temps();
                    env.refinements.dbm = scratch;
                }
            }
        }
    }

    pub(super) fn apply_call_proof_to_place(
        &self,
        env: &mut Env,
        target: &Place,
        expr: ExprId,
        unwrapped_payload: bool,
    ) {
        let Some(proofs) = env.refinements.call_proofs.get(&expr).cloned() else {
            return;
        };
        for cp in proofs {
            if cp.is_payload != unwrapped_payload || cp.pred.mentions_subject_as_bool() {
                continue;
            }
            if let Some(pred) = instantiate_call_return_pred(&cp.pred, target) {
                env.refinements.dbm.assume(&pred);
            }
        }
    }

    // -------------------------------------------------------------------------
    // 6. Dual-Mode Verification Core
    // -------------------------------------------------------------------------

    fn verify_proof_obligation(
        &mut self,
        env: &mut Env,
        tf_id: DefinitionId,
        arg_vals: &[ProofArgVal],
        report_span: Span,
        guard_span: Span,
        msg_prefix: &str,
    ) -> bool {
        let mut scratch = env.refinements.dbm.clone();
        self.verify_proof_obligation_with_scratch(
            env,
            &mut scratch,
            tf_id,
            arg_vals,
            report_span,
            guard_span,
            msg_prefix,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn verify_proof_obligation_with_scratch(
        &mut self,
        env: &mut Env,
        scratch: &mut Dbm,
        tf_id: DefinitionId,
        arg_vals: &[ProofArgVal],
        report_span: Span,
        guard_span: Span,
        msg_prefix: &str,
    ) -> bool {
        self.verify_proof_obligation_with_scratch_code(
            env,
            scratch,
            tf_id,
            arg_vals,
            report_span,
            guard_span,
            msg_prefix,
            Code::E0323,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn verify_proof_obligation_with_scratch_code(
        &mut self,
        env: &mut Env,
        scratch: &mut Dbm,
        tf_id: DefinitionId,
        arg_vals: &[ProofArgVal],
        report_span: Span,
        guard_span: Span,
        msg_prefix: &str,
        failure_code: Code,
    ) -> bool {
        // Mode A: If all arguments resolve to compile-time constants, evaluate via static evaluator!
        if let Some(const_values) = self.try_const_proof_args(env, scratch, arg_vals) {
            return self.eval_type_fn_const(
                env,
                tf_id,
                const_values,
                report_span,
                guard_span,
                msg_prefix,
                failure_code,
            );
        }
        // Mode B: Symbolic DBM verification.
        let goal = match self.lower_and_instantiate_proof(env, scratch, tf_id, arg_vals) {
            Ok(g) => g,
            Err(err) => {
                let diag = Diagnostic::error(
                    Code::E0306,
                    report_span,
                    format!(
                        "static proof '{}' cannot be checked on a runtime value: {}",
                        self.hir.definition(tf_id).name.value,
                        err.reason
                    ),
                )
                .with_label(err.span, "non-decidable construct here");
                self.diagnostics.push(diag);
                return false;
            }
        };
        let satisfied = goal.as_ref().is_some_and(|g| scratch.entails(g));
        if !satisfied {
            let tf_name = self.hir.definition(tf_id).name.value.clone();
            let mut diag = Diagnostic::error(
                failure_code,
                report_span,
                format!("{msg_prefix} '{tf_name}'"),
            );
            if !self.hir.is_stdlib_file(guard_span.file) {
                diag = diag.with_label(guard_span, "required by this static proof");
            }
            if let Some(ref g) = goal {
                self.attach_proof_failure_notes(&mut diag, scratch, g);
            }
            self.diagnostics.push(diag);
        }
        satisfied
    }

    fn try_const_proof_args(
        &self,
        env: &Env,
        dbm: &Dbm,
        arg_vals: &[ProofArgVal],
    ) -> Option<Vec<Value>> {
        let mut out = Vec::with_capacity(arg_vals.len());
        for arg in arg_vals {
            match arg {
                ProofArgVal::Const(c) => out.push(Value::Int((*c).into())),
                ProofArgVal::KeyConst(kc) => out.push(match kc {
                    KeyConst::Int(c) => Value::Int((*c).into()),
                    KeyConst::Str(s) => Value::Str(s.clone()),
                    KeyConst::Bool(b) => Value::Bool(*b),
                    KeyConst::Bytes(b) => Value::Bytes(b.clone()),
                    KeyConst::Unit => Value::Unit,
                    KeyConst::F64(bits) => Value::F64(*bits),
                }),
                ProofArgVal::Atom(a) => {
                    let c = dbm.exact(a)?;
                    out.push(Value::Int(c.into()));
                }
                ProofArgVal::Place(p) => {
                    let c = dbm.exact(&Atom::Val(p.clone()))?;
                    out.push(Value::Int(c.into()));
                }
                ProofArgVal::TypeFnRef(id) => out.push(Value::TypeFnRef(*id)),
                ProofArgVal::Closure(..) => return None,
                ProofArgVal::Range {
                    lo, hi, inclusive, ..
                } => {
                    let lo_v = match lo.as_deref() {
                        Some(v) => Some(Box::new(
                            self.try_const_proof_args(env, dbm, std::slice::from_ref(v))?
                                .pop()?,
                        )),
                        None => None,
                    };
                    let hi_v = match hi.as_deref() {
                        Some(v) => Some(Box::new(
                            self.try_const_proof_args(env, dbm, std::slice::from_ref(v))?
                                .pop()?,
                        )),
                        None => None,
                    };
                    out.push(Value::Range {
                        lo: lo_v,
                        hi: hi_v,
                        inclusive: *inclusive,
                    });
                }
                ProofArgVal::Expr(e) => {
                    if let Expr::Range {
                        start,
                        end,
                        inclusive,
                    } = self.ast(env.file).expr(*e).value
                    {
                        let lo_v = match start {
                            Some(lo_e) => Some(Box::new(
                                self.try_const_proof_args(env, dbm, &[ProofArgVal::Expr(lo_e)])?
                                    .pop()?,
                            )),
                            None => None,
                        };
                        let hi_v = match end {
                            Some(hi_e) => Some(Box::new(
                                self.try_const_proof_args(env, dbm, &[ProofArgVal::Expr(hi_e)])?
                                    .pop()?,
                            )),
                            None => None,
                        };
                        out.push(Value::Range {
                            lo: lo_v,
                            hi: hi_v,
                            inclusive,
                        });
                    } else if let Some(c) = self.const_int_in_dbm(env, dbm, *e) {
                        out.push(Value::Int(c.into()));
                    } else if let Some(val) =
                        self.static_values.get(&self.ast(env.file).expr(*e).span)
                    {
                        out.push(val.clone());
                    } else if let Expr::Literal(lit) = &self.ast(env.file).expr(*e).value
                        && let Ok(val) = super::literal(lit)
                    {
                        out.push(val);
                    } else {
                        return None;
                    }
                }
                ProofArgVal::TupleExprs(exprs) => {
                    let mut elems = Vec::with_capacity(exprs.len());
                    for &e in exprs {
                        if let Some(c) = self.const_int_in_dbm(env, dbm, e) {
                            elems.push(Value::Int(c.into()));
                        } else if let Some(val) =
                            self.static_values.get(&self.ast(env.file).expr(e).span)
                        {
                            elems.push(val.clone());
                        } else if let Expr::Literal(lit) = &self.ast(env.file).expr(e).value
                            && let Ok(val) = super::literal(lit)
                        {
                            elems.push(val);
                        } else {
                            return None;
                        }
                    }
                    out.push(Value::Tuple(elems));
                }
            }
        }
        Some(out)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn eval_type_fn_const(
        &mut self,
        env: &Env,
        tf_id: DefinitionId,
        const_values: Vec<Value>,
        report_span: Span,
        guard_span: Span,
        msg_prefix: &str,
        failure_code: Code,
    ) -> bool {
        let def = self.hir.definition(tf_id);
        let Some(stmt) = def.stmt else { return true };
        let def_file = def.name.span.file;
        let StmtKind::Type(decl) = &self.ast(def_file).stmt(stmt).value.kind else {
            return true;
        };
        if let TypeDefinition::Data(ty_id) = &decl.definition
            && decl.kind == syntax::TypeKind::Alias
            && let Type::Range {
                start,
                end,
                inclusive,
            } = &self.ast(def_file).ty(*ty_id).value
        {
            let start = *start;
            let end = *end;
            let inclusive = *inclusive;
            let ok = match const_values.first() {
                Some(Value::Int(val)) => {
                    let lo_ok = start
                        .and_then(|e| self.eval_const_int_bound(def_file, e))
                        .is_none_or(|lo| val >= &lo);
                    let hi_ok = end
                        .and_then(|e| self.eval_const_int_bound(def_file, e))
                        .is_none_or(|hi| if inclusive { val <= &hi } else { val < &hi });
                    Some(lo_ok && hi_ok)
                }
                Some(Value::F64(bits)) => {
                    let val = f64::from_bits(*bits);
                    if val.is_nan() {
                        Some(false)
                    } else {
                        let lo_ok = start
                            .and_then(|e| self.eval_const_f64_bound(def_file, e))
                            .is_none_or(|lo| val >= lo);
                        let hi_ok = end
                            .and_then(|e| self.eval_const_f64_bound(def_file, e))
                            .is_none_or(|hi| if inclusive { val <= hi } else { val < hi });
                        Some(lo_ok && hi_ok)
                    }
                }
                _ => None,
            };
            if let Some(false) = ok {
                let tf_name = self.hir.definition(tf_id).name.value.clone();
                let mut diag = Diagnostic::error(
                    failure_code,
                    report_span,
                    format!("{msg_prefix} '{tf_name}'"),
                );
                if !self.hir.is_stdlib_file(guard_span.file) {
                    diag = diag.with_label(guard_span, "required by this static proof");
                }
                self.diagnostics.push(diag);
                return false;
            }
            return true;
        }
        if matches!(decl.definition, TypeDefinition::BuiltinFunction(_, _)) {
            let Some(intrinsic @ Intrinsic::KeyIn) = self.hir.intrinsic(tf_id) else {
                return true;
            };
            return match self.eval_primitive(env, intrinsic, const_values, report_span) {
                Ok(Value::Bool(true)) => true,
                Ok(Value::Bool(false)) => {
                    let tf_name = self.hir.definition(tf_id).name.value.clone();
                    let mut diag = Diagnostic::error(
                        failure_code,
                        report_span,
                        format!("{msg_prefix} '{tf_name}'"),
                    );
                    if !self.hir.is_stdlib_file(guard_span.file) {
                        diag = diag.with_label(guard_span, "required by this static proof");
                    }
                    self.diagnostics.push(diag);
                    false
                }
                _ => true,
            };
        }
        let TypeDefinition::Function(params, body) = &decl.definition else {
            return true;
        };
        let params = params.clone();
        let body = *body;
        let (type_params, Some(subject), trailing) = partition_type_fn_params(&params) else {
            return true;
        };
        let mut local = Env::new(def_file, def.scope);
        local.phase = Phase::TypeEval;
        local.caller_scope = Some(env.effective_scope());
        local.error_span = Some(report_span);
        let mut subst = HashMap::new();
        let mut type_param_ids = Vec::new();
        for tp in type_params {
            if let Some(pid) = self.resolve(tp.name.span) {
                let gv = GenericValue::Type(self.fresh());
                subst.insert(pid, gv.clone());
                local.generics.insert(pid, gv);
                type_param_ids.push(pid);
            }
        }
        let mut value_params: Vec<&syntax::GenericParam> = Vec::with_capacity(1 + trailing.len());
        value_params.push(subject);
        value_params.extend(trailing.iter());
        let mut bound_params: Vec<(&syntax::GenericParam, GenericValue)> = Vec::new();
        for (idx, param) in value_params.iter().enumerate() {
            if let Some(id) = self.resolve(param.name.span)
                && let Some(val) = const_values.get(idx)
            {
                if !type_param_ids.is_empty() {
                    let actual_ty = self.value_static_ty(env, val);
                    if actual_ty != Ty::Unknown {
                        let param_ty = self
                            .value_generic_param_type(&mut local, param)
                            .unwrap_or(Ty::Unknown);
                        let expected_ty = super::check::substitute(&param_ty, &subst);
                        let _ = self.fits(&local, &actual_ty, &expected_ty);
                    }
                }
                let gv = GenericValue::Data(val.clone());
                local.generics.insert(id, gv.clone());
                bound_params.push((param, gv));
            }
        }
        for pid in type_param_ids {
            if let Some(GenericValue::Type(actual)) = subst.get(&pid) {
                let norm = self.normalize(actual);
                if !matches!(norm, Ty::Infer(_)) {
                    local.generics.insert(pid, GenericValue::Type(norm));
                }
            }
        }
        let diags_before = self.diagnostics.len();
        for (param, val) in bound_params {
            self.validate_static_checks(&mut local, param, &val, report_span);
        }
        if self.diagnostics.len() > diags_before {
            return false;
        }
        self.stack.push(tf_id);
        let result = self.evaluate_static(&local, body);
        self.stack.pop();
        match result {
            Ok(Value::Bool(true)) | Err(super::eval::Signal::Return(Value::Bool(true))) => true,
            Ok(Value::Bool(false)) | Err(super::eval::Signal::Return(Value::Bool(false))) => {
                let tf_name = self.hir.definition(tf_id).name.value.clone();
                let mut diag = Diagnostic::error(
                    failure_code,
                    report_span,
                    format!("{msg_prefix} '{tf_name}'"),
                );
                if !self.hir.is_stdlib_file(guard_span.file) {
                    diag = diag.with_label(guard_span, "required by this static proof");
                }
                self.diagnostics.push(diag);
                false
            }
            Err(super::eval::Signal::Dependent(_)) => {
                // Fall back to Mode B if static eval hit a dependent type parameter.
                let mut scratch = env.refinements.dbm.clone();
                let arg_vals: Vec<ProofArgVal> = const_values
                    .iter()
                    .filter_map(|v| match v {
                        Value::Int(n) => n.to_i128().map(ProofArgVal::Const),
                        Value::F64(bits) => Some(ProofArgVal::KeyConst(KeyConst::F64(*bits))),
                        Value::Str(s) => Some(ProofArgVal::KeyConst(KeyConst::Str(s.clone()))),
                        Value::Bool(b) => Some(ProofArgVal::KeyConst(KeyConst::Bool(*b))),
                        Value::Bytes(b) => Some(ProofArgVal::KeyConst(KeyConst::Bytes(b.clone()))),
                        Value::Unit => Some(ProofArgVal::KeyConst(KeyConst::Unit)),
                        Value::TypeFnRef(id) => Some(ProofArgVal::TypeFnRef(*id)),
                        _ => None,
                    })
                    .collect();
                if arg_vals.len() != const_values.len() {
                    return true;
                }
                self.lower_and_instantiate_proof(env, &mut scratch, tf_id, &arg_vals)
                    .ok()
                    .flatten()
                    .is_some_and(|g| scratch.entails(&g))
            }
            other => {
                self.finish_eval_unrecorded(report_span, other, true);
                false
            }
        }
    }

    pub(super) fn instantiate_proof_pred(
        &self,
        env: &Env,
        dbm: &mut Dbm,
        pred: &ProofPred<ProofAtom>,
        arg_vals: &[ProofArgVal],
    ) -> Option<ProofPred<Atom>> {
        let mut cache: HashMap<ProofAtom, Atom> = HashMap::new();
        self.instantiate_proof_pred_rec(env, dbm, pred, arg_vals, &mut cache)
    }

    fn instantiate_proof_pred_rec(
        &self,
        env: &Env,
        dbm: &mut Dbm,
        pred: &ProofPred<ProofAtom>,
        arg_vals: &[ProofArgVal],
        cache: &mut HashMap<ProofAtom, Atom>,
    ) -> Option<ProofPred<Atom>> {
        Some(match pred {
            ProofPred::True => ProofPred::True,
            ProofPred::False => ProofPred::False,
            ProofPred::DiffLe { lhs, rhs, bound } => ProofPred::diff_le(
                match lhs {
                    Some(a) => Some(self.resolve_cached_proof_atom(env, dbm, a, arg_vals, cache)?),
                    None => None,
                },
                match rhs {
                    Some(b) => Some(self.resolve_cached_proof_atom(env, dbm, b, arg_vals, cache)?),
                    None => None,
                },
                *bound,
            ),
            ProofPred::DiffNe { lhs, rhs, offset } => ProofPred::diff_ne(
                match lhs {
                    Some(a) => Some(self.resolve_cached_proof_atom(env, dbm, a, arg_vals, cache)?),
                    None => None,
                },
                match rhs {
                    Some(b) => Some(self.resolve_cached_proof_atom(env, dbm, b, arg_vals, cache)?),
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
                target: self.resolve_cached_proof_atom(env, dbm, target, arg_vals, cache)?,
                hi: self.resolve_cached_proof_atom(env, dbm, hi, arg_vals, cache)?,
                lo: self.resolve_cached_proof_atom(env, dbm, lo, arg_vals, cache)?,
                bonus: *bonus,
                negated: *negated,
            },
            ProofPred::Contains {
                container,
                key,
                negated,
            } => ProofPred::Contains {
                container: self.resolve_proof_membership_atom(env, dbm, container, arg_vals)?,
                key: self.resolve_proof_membership_atom(env, dbm, key, arg_vals)?,
                negated: *negated,
            },
            ProofPred::Bool { atom, negated } => {
                let p = self.resolve_proof_bool_pred(env, dbm, atom, arg_vals)?;
                if *negated { p.negate() } else { p }
            }
            ProofPred::LinLe { terms, bound } => {
                let mut resolved = Vec::with_capacity(terms.len());
                for (a, c) in terms {
                    resolved.push((
                        self.resolve_cached_proof_atom(env, dbm, a, arg_vals, cache)?,
                        *c,
                    ));
                }
                ProofPred::lin_le(resolved, *bound)
            }
            ProofPred::MulLe { a, b, rhs, negated } => ProofPred::MulLe {
                a: self.resolve_cached_proof_atom(env, dbm, a, arg_vals, cache)?,
                b: self.resolve_cached_proof_atom(env, dbm, b, arg_vals, cache)?,
                rhs: self.resolve_cached_proof_atom(env, dbm, rhs, arg_vals, cache)?,
                negated: *negated,
            },
            ProofPred::FloatBound {
                atom,
                constraint,
                rhs,
                negated,
            } => ProofPred::FloatBound {
                atom: self.resolve_proof_membership_atom(env, dbm, atom, arg_vals)?,
                constraint: *constraint,
                rhs: match rhs {
                    Some(r) => Some(self.resolve_proof_membership_atom(env, dbm, r, arg_vals)?),
                    None => None,
                },
                negated: *negated,
            },
            ProofPred::And(ps) => {
                let mut out = Vec::with_capacity(ps.len());
                for p in ps {
                    out.push(self.instantiate_proof_pred_rec(env, dbm, p, arg_vals, cache)?);
                }
                ProofPred::and(out)
            }
            ProofPred::Or(ps) => {
                let mut out = Vec::with_capacity(ps.len());
                for p in ps {
                    out.push(self.instantiate_proof_pred_rec(env, dbm, p, arg_vals, cache)?);
                }
                ProofPred::or(out)
            }
        })
    }

    fn resolve_cached_proof_atom(
        &self,
        env: &Env,
        dbm: &mut Dbm,
        pa: &ProofAtom,
        arg_vals: &[ProofArgVal],
        cache: &mut HashMap<ProofAtom, Atom>,
    ) -> Option<Atom> {
        if let Some(a) = cache.get(pa) {
            return Some(a.clone());
        }
        let atom = match pa {
            ProofAtom::Val(pp) => self.resolve_proof_val_atom(env, dbm, pp, arg_vals)?,
            ProofAtom::Len(pp) => self.resolve_proof_len_atom(env, dbm, pp, arg_vals)?,
            ProofAtom::Const(KeyConst::Int(c)) => {
                let t = dbm.fresh_temp();
                dbm.add_eq(t.clone(), Atom::Zero, *c);
                t
            }
            ProofAtom::Const(kc) => Atom::KeyConst(kc.clone()),
        };
        cache.insert(pa.clone(), atom.clone());
        Some(atom)
    }

    fn resolve_proof_bool_pred(
        &self,
        env: &Env,
        dbm: &mut Dbm,
        pa: &ProofAtom,
        arg_vals: &[ProofArgVal],
    ) -> Option<ProofPred<Atom>> {
        match pa {
            ProofAtom::Const(KeyConst::Bool(b)) => Some(if *b {
                ProofPred::True
            } else {
                ProofPred::False
            }),
            ProofAtom::Val(pp) => {
                let arg = arg_vals.get(pp.param_idx)?;
                match arg {
                    ProofArgVal::KeyConst(KeyConst::Bool(b)) if pp.path.is_empty() => Some(if *b {
                        ProofPred::True
                    } else {
                        ProofPred::False
                    }),
                    ProofArgVal::Atom(a) if pp.path.is_empty() => Some(ProofPred::Bool {
                        atom: a.clone(),
                        negated: false,
                    }),
                    ProofArgVal::Place(base) => {
                        let mut p = base.clone();
                        p.path.extend(pp.path.iter().cloned());
                        Some(ProofPred::Bool {
                            atom: Atom::Val(p),
                            negated: false,
                        })
                    }
                    ProofArgVal::Expr(e) => {
                        if pp.path.is_empty() {
                            return self.lower_expr_to_pred(env, dbm, *e);
                        }
                        if let Some(p) = self.project_expr_to_place(env, *e, &pp.path) {
                            return Some(ProofPred::Bool {
                                atom: Atom::Val(p),
                                negated: false,
                            });
                        }
                        let projected = self.project_expr_path(env, *e, &pp.path)?;
                        self.lower_expr_to_pred(env, dbm, projected)
                    }
                    ProofArgVal::TupleExprs(items) => {
                        let (first_seg, rest) = pp.path.split_first()?;
                        let idx: usize = first_seg.parse().ok()?;
                        let item = *items.get(idx)?;
                        if rest.is_empty() {
                            return self.lower_expr_to_pred(env, dbm, item);
                        }
                        if let Some(p) = self.project_expr_to_place(env, item, rest) {
                            return Some(ProofPred::Bool {
                                atom: Atom::Val(p),
                                negated: false,
                            });
                        }
                        let projected = self.project_expr_path(env, item, rest)?;
                        self.lower_expr_to_pred(env, dbm, projected)
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn lower_expr_to_pred(
        &self,
        env: &Env,
        dbm: &mut Dbm,
        expr: ExprId,
    ) -> Option<ProofPred<Atom>> {
        let ast = self.ast(env.file);
        match &ast.expr(expr).value {
            Expr::Literal(lit) => match super::literal(lit).ok()? {
                Value::Bool(true) => Some(ProofPred::True),
                Value::Bool(false) => Some(ProofPred::False),
                _ => None,
            },
            Expr::Unary { op, value } if op.value == "!" => {
                Some(self.lower_expr_to_pred(env, dbm, *value)?.negate())
            }
            Expr::Binary { op, left, right } => match op.value.as_str() {
                "&&" => Some(ProofPred::and(vec![
                    self.lower_expr_to_pred(env, dbm, *left)?,
                    self.lower_expr_to_pred(env, dbm, *right)?,
                ])),
                "||" => Some(ProofPred::or(vec![
                    self.lower_expr_to_pred(env, dbm, *left)?,
                    self.lower_expr_to_pred(env, dbm, *right)?,
                ])),
                "==" | "!=" | "<" | "<=" | ">" | ">=" => {
                    if let (Some(l), Some(r)) = (
                        self.lower_proof_expr_to_lin(env, dbm, *left),
                        self.lower_proof_expr_to_lin(env, dbm, *right),
                    ) {
                        return LinExpr::compare(&op.value, l, r);
                    }
                    if matches!(op.value.as_str(), "==" | "!=") {
                        let is_f64_zero = |e: ExprId, dbm: &mut Dbm| -> bool {
                            matches!(
                                self.key_expr_to_atom(env, dbm, e),
                                Some(Atom::KeyConst(KeyConst::F64(bits))) if f64::from_bits(bits) == 0.0
                            )
                        };
                        let self_sub_place = |e: ExprId| -> Option<Place> {
                            if let Expr::Binary {
                                op: sub_op,
                                left: sl,
                                right: sr,
                            } = &ast.expr(e).value
                                && sub_op.value == "-"
                                && let (Some(lp), Some(rp)) =
                                    (self.resolve_place(env, *sl), self.resolve_place(env, *sr))
                                && lp == rp
                            {
                                return Some(lp);
                            }
                            None
                        };
                        let finite_place = if is_f64_zero(*right, dbm) {
                            self_sub_place(*left)
                        } else if is_f64_zero(*left, dbm) {
                            self_sub_place(*right)
                        } else {
                            None
                        };
                        if let Some(fp) = finite_place {
                            return Some(ProofPred::FloatBound {
                                atom: Atom::Val(fp),
                                constraint: FloatConstraint::Finite,
                                rhs: None,
                                negated: op.value == "!=",
                            });
                        }
                        if let (Some(lp), Some(rp)) = (
                            self.resolve_place(env, *left),
                            self.resolve_place(env, *right),
                        ) && lp == rp
                            && self
                                .types
                                .get(&ast.expr(*left).span)
                                .is_some_and(|t| matches!(self.normalize(t).erased_base(), Ty::F64))
                        {
                            return Some(ProofPred::FloatBound {
                                atom: Atom::Val(lp),
                                constraint: FloatConstraint::NonNaN,
                                rhs: None,
                                negated: op.value == "!=",
                            });
                        }
                    }
                    if matches!(op.value.as_str(), "==" | "!=")
                        && let (Some(l), Some(r)) = (
                            self.lower_expr_to_pred(env, dbm, *left),
                            self.lower_expr_to_pred(env, dbm, *right),
                        )
                    {
                        return Some(if op.value == "==" {
                            ProofPred::and(vec![
                                ProofPred::or(vec![l.negate(), r.clone()]),
                                ProofPred::or(vec![l, r.negate()]),
                            ])
                        } else {
                            ProofPred::and(vec![
                                ProofPred::or(vec![l.clone(), r.clone()]),
                                ProofPred::or(vec![l.negate(), r.negate()]),
                            ])
                        });
                    }
                    None
                }
                _ => None,
            },
            Expr::In { value, target, .. } => match target {
                syntax::InTarget::Range {
                    start,
                    end,
                    inclusive,
                    ..
                } => {
                    if let Some(v_lin) = self.lower_proof_expr_to_lin(env, dbm, *value) {
                        let mut parts = Vec::new();
                        if let Some(lo) = start {
                            let lo_lin = self.lower_proof_expr_to_lin(env, dbm, *lo)?;
                            parts.push(LinExpr::compare(">=", v_lin.clone(), lo_lin)?);
                        }
                        if let Some(hi) = end {
                            let hi_lin = self.lower_proof_expr_to_lin(env, dbm, *hi)?;
                            let op = if *inclusive { "<=" } else { "<" };
                            parts.push(LinExpr::compare(op, v_lin, hi_lin)?);
                        }
                        return Some(ProofPred::and(parts));
                    }
                    if let Some(v_place) = self.resolve_place(env, *value) {
                        let atom = Atom::Val(v_place);
                        let mut parts = Vec::new();
                        if let Some(lo) = start {
                            let lo_atom = self.key_expr_to_atom(env, dbm, *lo)?;
                            parts.push(ProofPred::FloatBound {
                                atom: atom.clone(),
                                constraint: FloatConstraint::Ge,
                                rhs: Some(lo_atom),
                                negated: false,
                            });
                        }
                        if let Some(hi) = end {
                            let hi_atom = self.key_expr_to_atom(env, dbm, *hi)?;
                            parts.push(ProofPred::FloatBound {
                                atom,
                                constraint: if *inclusive {
                                    FloatConstraint::Le
                                } else {
                                    FloatConstraint::Lt
                                },
                                rhs: Some(hi_atom),
                                negated: false,
                            });
                        }
                        if !parts.is_empty() {
                            return Some(ProofPred::and(parts));
                        }
                    }
                    None
                }
                syntax::InTarget::Expr(target_expr) => {
                    let c_place = self.resolve_place(env, *target_expr)?;
                    let k_atom = self.key_expr_to_atom(env, dbm, *value)?;
                    Some(ProofPred::Contains {
                        container: Atom::Val(c_place),
                        key: k_atom,
                        negated: false,
                    })
                }
            },
            Expr::Call { callee, args } => {
                if let Some(proofs) = env.refinements.call_proofs.get(&expr) {
                    for cp in proofs {
                        if cp.is_payload || !cp.pred.mentions_subject_as_bool() {
                            continue;
                        }
                        let p_true = cp.pred.subst_subject_bool(true);
                        let p_false = cp.pred.subst_subject_bool(false);
                        if p_true != ProofPred::True
                            && p_false == p_true.negate()
                            && let Some(pred) = p_true.map_atoms(&mut |ra| match ra {
                                ReturnAtom::Caller(a) => Some(a.clone()),
                                _ => None,
                            })
                        {
                            return Some(pred);
                        }
                    }
                }
                if let Expr::Path(path) = &ast.expr(*callee).value
                    && let Some(id) = self.resolve(path.span)
                    && self.hir.intrinsic(id) == Some(Intrinsic::KeyIn)
                    && let [k_arg, c_arg] = args.as_slice()
                    && let Some(c_place) = self.resolve_place(env, c_arg.value)
                    && let Some(k_atom) = self.key_expr_to_atom(env, dbm, k_arg.value)
                {
                    return Some(ProofPred::Contains {
                        container: Atom::Val(c_place),
                        key: k_atom,
                        negated: false,
                    });
                }
                None
            }
            Expr::Path(path) => {
                if let Some((_, intr, val_args)) = self.erased_type_fn_call(env.file, expr)
                    && intr == Intrinsic::KeyIn
                    && let [k_arg, c_arg] = val_args.as_slice()
                    && let Some(c_place) = self.resolve_place(env, *c_arg)
                    && let Some(k_atom) = self.key_expr_to_atom(env, dbm, *k_arg)
                {
                    return Some(ProofPred::Contains {
                        container: Atom::Val(c_place),
                        key: k_atom,
                        negated: false,
                    });
                }
                if let Some(id) = self.resolve(path.span)
                    && let Some(Value::Bool(b)) = self.static_constant_value(id)
                {
                    return Some(if *b {
                        ProofPred::True
                    } else {
                        ProofPred::False
                    });
                }
                self.resolve_place(env, expr).map(|p| ProofPred::Bool {
                    atom: Atom::Val(p),
                    negated: false,
                })
            }
            Expr::Member { safe: false, .. } => {
                self.resolve_place(env, expr).map(|p| ProofPred::Bool {
                    atom: Atom::Val(p),
                    negated: false,
                })
            }
            _ => None,
        }
    }

    fn lower_proof_expr_to_lin(
        &self,
        env: &Env,
        dbm: &mut Dbm,
        expr: ExprId,
    ) -> Option<LinExpr<Atom>> {
        let ast = self.ast(env.file);
        let span = ast.expr(expr).span;
        if let Some(Value::Int(n)) = self.static_values.get(&span)
            && let Some(c) = n.to_i128()
        {
            return Some(LinExpr::Const(c));
        }
        match &ast.expr(expr).value {
            Expr::Literal(lit) => match super::literal(lit).ok()? {
                Value::Int(n) => n.to_i128().map(LinExpr::Const),
                _ => None,
            },
            Expr::Path(path) => {
                if let Some(inner_arg) = self.erased_pre_in_len_call(env.file, expr)
                    && let Some(p) = self.resolve_place(env, inner_arg)
                {
                    dbm.ensure_atom(Atom::EntryLen(p.clone()));
                    return Some(LinExpr::Pos {
                        atom: Atom::EntryLen(p),
                        offset: 0,
                    });
                }
                if let Some((_, intr, val_args)) = self.erased_type_fn_call(env.file, expr) {
                    if intr == Intrinsic::Pre
                        && let [arg] = val_args.as_slice()
                        && let Some(p) = self.resolve_place(env, *arg)
                    {
                        dbm.ensure_atom(Atom::EntryVal(p.clone()));
                        return Some(LinExpr::Pos {
                            atom: Atom::EntryVal(p),
                            offset: 0,
                        });
                    }
                    if intr == Intrinsic::ProofLen
                        && let [arg] = val_args.as_slice()
                    {
                        if let Some((_, Intrinsic::Pre, inner_args)) =
                            self.erased_type_fn_call(env.file, *arg)
                            && let [inner_arg] = inner_args.as_slice()
                            && let Some(p) = self.resolve_place(env, *inner_arg)
                        {
                            dbm.ensure_atom(Atom::EntryLen(p.clone()));
                            return Some(LinExpr::Pos {
                                atom: Atom::EntryLen(p),
                                offset: 0,
                            });
                        }
                        if let Some(p) = self.resolve_place(env, *arg) {
                            dbm.ensure_atom(Atom::Len(p.clone()));
                            return Some(LinExpr::Pos {
                                atom: Atom::Len(p),
                                offset: 0,
                            });
                        }
                        let t = dbm.fresh_temp();
                        self.constrain_len_expr(env, dbm, &t, *arg);
                        return Some(LinExpr::Pos { atom: t, offset: 0 });
                    }
                }
                if let Some(id) = self.resolve(path.span)
                    && let Some(Value::Int(n)) = self.static_constant_value(id)
                    && let Some(c) = n.to_i128()
                {
                    return Some(LinExpr::Const(c));
                }
                if !self.is_int_expr(env, expr) {
                    return None;
                }
                let p = self.resolve_place(env, expr)?;
                dbm.ensure_atom(Atom::Val(p.clone()));
                Some(LinExpr::Pos {
                    atom: Atom::Val(p),
                    offset: 0,
                })
            }
            Expr::Member { safe: false, .. } => {
                if !self.is_int_expr(env, expr) {
                    return None;
                }
                let p = self.resolve_place(env, expr)?;
                dbm.ensure_atom(Atom::Val(p.clone()));
                Some(LinExpr::Pos {
                    atom: Atom::Val(p),
                    offset: 0,
                })
            }
            Expr::Call { callee, args } => {
                if let Expr::Path(path) = &ast.expr(*callee).value
                    && let Some(id) = self.resolve(path.span)
                {
                    if self.hir.intrinsic(id) == Some(Intrinsic::Pre)
                        && let [arg] = args.as_slice()
                        && let Some(p) = self.resolve_place(env, arg.value)
                    {
                        dbm.ensure_atom(Atom::EntryVal(p.clone()));
                        return Some(LinExpr::Pos {
                            atom: Atom::EntryVal(p),
                            offset: 0,
                        });
                    }
                    if matches!(
                        self.hir.intrinsic(id),
                        Some(Intrinsic::Len | Intrinsic::ProofLen)
                    ) && let [arg] = args.as_slice()
                    {
                        if let Expr::Call {
                            callee: inner_callee,
                            args: inner_args,
                        } = &ast.expr(arg.value).value
                            && let Expr::Path(inner_path) = &ast.expr(*inner_callee).value
                            && let Some(inner_id) = self.resolve(inner_path.span)
                            && self.hir.intrinsic(inner_id) == Some(Intrinsic::Pre)
                            && let [inner_arg] = inner_args.as_slice()
                            && let Some(p) = self.resolve_place(env, inner_arg.value)
                        {
                            dbm.ensure_atom(Atom::EntryLen(p.clone()));
                            return Some(LinExpr::Pos {
                                atom: Atom::EntryLen(p),
                                offset: 0,
                            });
                        }
                        if let Some(p) = self.resolve_place(env, arg.value) {
                            dbm.ensure_atom(Atom::Len(p.clone()));
                            return Some(LinExpr::Pos {
                                atom: Atom::Len(p),
                                offset: 0,
                            });
                        }
                        let t = dbm.fresh_temp();
                        self.constrain_len_expr(env, dbm, &t, arg.value);
                        return Some(LinExpr::Pos { atom: t, offset: 0 });
                    }
                }
                None
            }
            Expr::Raw(_) => {
                if self.is_int_expr(env, expr)
                    && let Some(p) = self.resolve_place(env, expr)
                {
                    dbm.ensure_atom(Atom::Val(p.clone()));
                    return Some(LinExpr::Pos {
                        atom: Atom::Val(p),
                        offset: 0,
                    });
                }
                None
            }
            Expr::Unary { op, value } if op.value == "-" => {
                self.lower_proof_expr_to_lin(env, dbm, *value)?.neg()
            }
            Expr::Binary { op, left, right } if matches!(op.value.as_str(), "+" | "-") => {
                let l = self.lower_proof_expr_to_lin(env, dbm, *left)?;
                let r = self.lower_proof_expr_to_lin(env, dbm, *right)?;
                if op.value == "+" { l.add(r) } else { l.sub(r) }
            }
            _ => None,
        }
    }

    /// Resolves container/key atoms for `ProofPred::Contains` without registering non-integer places in the DBM matrix.
    fn resolve_proof_membership_atom(
        &self,
        env: &Env,
        dbm: &mut Dbm,
        pa: &ProofAtom,
        arg_vals: &[ProofArgVal],
    ) -> Option<Atom> {
        match pa {
            ProofAtom::Const(kc) => Some(Atom::KeyConst(kc.clone())),
            ProofAtom::Len(pp) => self.resolve_proof_len_atom(env, dbm, pp, arg_vals),
            ProofAtom::Val(pp) => {
                let arg = arg_vals.get(pp.param_idx)?;
                match arg {
                    ProofArgVal::Const(c) if pp.path.is_empty() => {
                        Some(Atom::KeyConst(KeyConst::Int(*c)))
                    }
                    ProofArgVal::KeyConst(kc) if pp.path.is_empty() => {
                        Some(Atom::KeyConst(kc.clone()))
                    }
                    ProofArgVal::Atom(a) if pp.path.is_empty() => Some(a.clone()),
                    ProofArgVal::Place(base) => {
                        let mut p = base.clone();
                        p.path.extend(pp.path.iter().cloned());
                        Some(Atom::Val(p))
                    }
                    ProofArgVal::Expr(e) => {
                        if pp.path.is_empty()
                            && let Expr::Raw(base) = &self.ast(env.file).expr(*e).value
                            && let Some(p) = self.resolve_place(env, *base)
                        {
                            return Some(Atom::Val(p));
                        }
                        if pp.path.is_empty()
                            && let Expr::Call { callee, args } = &self.ast(env.file).expr(*e).value
                            && let Expr::Path(path) = &self.ast(env.file).expr(*callee).value
                            && let Some(id) = self.resolve(path.span)
                            && self.hir.intrinsic(id) == Some(Intrinsic::Clone)
                            && let [arg] = args.as_slice()
                            && let Some(p) = self.resolve_place(env, arg.value)
                        {
                            return Some(Atom::Val(p));
                        }
                        if let Some(p) = self.project_expr_to_place(env, *e, &pp.path) {
                            return Some(Atom::Val(p));
                        }
                        let projected = self.project_expr_path(env, *e, &pp.path)?;
                        self.key_expr_to_atom(env, dbm, projected)
                    }
                    ProofArgVal::TupleExprs(items) => {
                        let (first_seg, rest) = pp.path.split_first()?;
                        let idx: usize = first_seg.parse().ok()?;
                        let item = *items.get(idx)?;
                        if let Some(p) = self.project_expr_to_place(env, item, rest) {
                            return Some(Atom::Val(p));
                        }
                        let projected = self.project_expr_path(env, item, rest)?;
                        self.key_expr_to_atom(env, dbm, projected)
                    }
                    _ => None,
                }
            }
        }
    }

    fn resolve_proof_val_atom(
        &self,
        env: &Env,
        dbm: &mut Dbm,
        pp: &ProofPlace,
        arg_vals: &[ProofArgVal],
    ) -> Option<Atom> {
        let arg = arg_vals.get(pp.param_idx)?;
        match arg {
            ProofArgVal::Const(c) if pp.path.is_empty() => {
                let t = dbm.fresh_temp();
                dbm.add_eq(t.clone(), Atom::Zero, *c);
                Some(t)
            }
            ProofArgVal::Atom(a) if pp.path.is_empty() => {
                dbm.ensure_atom(a.clone());
                Some(a.clone())
            }
            ProofArgVal::Place(base) => {
                let mut p = base.clone();
                p.path.extend(pp.path.iter().cloned());
                let atom = if pp.is_entry {
                    Atom::EntryVal(p)
                } else {
                    Atom::Val(p)
                };
                dbm.ensure_atom(atom.clone());
                Some(atom)
            }
            ProofArgVal::Expr(e) => {
                if pp.path.is_empty()
                    && let Some((_, Intrinsic::Pre, val_args)) =
                        self.erased_type_fn_call(env.file, *e)
                    && let [arg] = val_args.as_slice()
                    && let Some(p) = self.resolve_place(env, *arg)
                {
                    dbm.ensure_atom(Atom::EntryVal(p.clone()));
                    return Some(Atom::EntryVal(p));
                }
                if pp.path.is_empty()
                    && let Expr::Call { callee, args } = &self.ast(env.file).expr(*e).value
                    && let Expr::Path(path) = &self.ast(env.file).expr(*callee).value
                    && let Some(id) = self.resolve(path.span)
                    && self.hir.intrinsic(id) == Some(Intrinsic::Pre)
                    && let [arg] = args.as_slice()
                    && let Some(p) = self.resolve_place(env, arg.value)
                {
                    dbm.ensure_atom(Atom::EntryVal(p.clone()));
                    return Some(Atom::EntryVal(p));
                }
                if let Some(p) = self.project_expr_to_place(env, *e, &pp.path) {
                    let atom = if pp.is_entry {
                        Atom::EntryVal(p)
                    } else {
                        Atom::Val(p)
                    };
                    dbm.ensure_atom(atom.clone());
                    return Some(atom);
                }
                let projected = self.project_expr_path(env, *e, &pp.path)?;
                if let Some(p) = self.resolve_place(env, projected) {
                    let atom = if pp.is_entry {
                        Atom::EntryVal(p)
                    } else {
                        Atom::Val(p)
                    };
                    dbm.ensure_atom(atom.clone());
                    return Some(atom);
                }
                let t = dbm.fresh_temp();
                self.constrain_expr(env, dbm, &t, projected);
                Some(t)
            }
            ProofArgVal::TupleExprs(items) => {
                let (first_seg, rest) = pp.path.split_first()?;
                let idx: usize = first_seg.parse().ok()?;
                let item = *items.get(idx)?;
                if let Some(p) = self.project_expr_to_place(env, item, rest) {
                    dbm.ensure_atom(Atom::Val(p.clone()));
                    return Some(Atom::Val(p));
                }
                let projected = self.project_expr_path(env, item, rest)?;
                if let Some(p) = self.resolve_place(env, projected) {
                    dbm.ensure_atom(Atom::Val(p.clone()));
                    return Some(Atom::Val(p));
                }
                let t = dbm.fresh_temp();
                self.constrain_expr(env, dbm, &t, projected);
                Some(t)
            }
            _ => None,
        }
    }

    fn resolve_proof_len_atom(
        &self,
        env: &Env,
        dbm: &mut Dbm,
        pp: &ProofPlace,
        arg_vals: &[ProofArgVal],
    ) -> Option<Atom> {
        let arg = arg_vals.get(pp.param_idx)?;
        match arg {
            ProofArgVal::Atom(a) if pp.path.is_empty() => {
                dbm.ensure_atom(a.clone());
                Some(a.clone())
            }
            ProofArgVal::Place(base) => {
                let mut p = base.clone();
                p.path.extend(pp.path.iter().cloned());
                let atom = if pp.is_entry {
                    Atom::EntryLen(p)
                } else {
                    Atom::Len(p)
                };
                dbm.ensure_atom(atom.clone());
                Some(atom)
            }
            ProofArgVal::Expr(e) => {
                if pp.path.is_empty()
                    && let Some((_, Intrinsic::Pre, val_args)) =
                        self.erased_type_fn_call(env.file, *e)
                    && let [arg] = val_args.as_slice()
                    && let Some(p) = self.resolve_place(env, *arg)
                {
                    dbm.ensure_atom(Atom::EntryLen(p.clone()));
                    return Some(Atom::EntryLen(p));
                }
                if pp.path.is_empty()
                    && let Expr::Call { callee, args } = &self.ast(env.file).expr(*e).value
                    && let Expr::Path(path) = &self.ast(env.file).expr(*callee).value
                    && let Some(id) = self.resolve(path.span)
                    && self.hir.intrinsic(id) == Some(Intrinsic::Pre)
                    && let [arg] = args.as_slice()
                    && let Some(p) = self.resolve_place(env, arg.value)
                {
                    dbm.ensure_atom(Atom::EntryLen(p.clone()));
                    return Some(Atom::EntryLen(p));
                }
                if pp.path.is_empty()
                    && let Expr::Raw(base) = &self.ast(env.file).expr(*e).value
                    && let Some(p) = self.resolve_place(env, *base)
                {
                    let atom = if pp.is_entry {
                        Atom::EntryLen(p)
                    } else {
                        Atom::Len(p)
                    };
                    dbm.ensure_atom(atom.clone());
                    return Some(atom);
                }
                if pp.path.is_empty()
                    && let Expr::Call { callee, args } = &self.ast(env.file).expr(*e).value
                    && let Expr::Path(path) = &self.ast(env.file).expr(*callee).value
                    && let Some(id) = self.resolve(path.span)
                    && self.hir.intrinsic(id) == Some(Intrinsic::Clone)
                    && let [arg] = args.as_slice()
                    && let Some(p) = self.resolve_place(env, arg.value)
                {
                    dbm.ensure_atom(Atom::Len(p.clone()));
                    return Some(Atom::Len(p));
                }
                if let Some(p) = self.project_expr_to_place(env, *e, &pp.path) {
                    dbm.ensure_atom(Atom::Len(p.clone()));
                    return Some(Atom::Len(p));
                }
                let projected = self.project_expr_path(env, *e, &pp.path)?;
                if let Some(p) = self.resolve_place(env, projected) {
                    dbm.ensure_atom(Atom::Len(p.clone()));
                    return Some(Atom::Len(p));
                }
                let t = dbm.fresh_temp();
                self.constrain_len_expr(env, dbm, &t, projected);
                Some(t)
            }
            ProofArgVal::TupleExprs(items) => {
                let (first_seg, rest) = pp.path.split_first()?;
                let idx: usize = first_seg.parse().ok()?;
                let item = *items.get(idx)?;
                if let Some(p) = self.project_expr_to_place(env, item, rest) {
                    dbm.ensure_atom(Atom::Len(p.clone()));
                    return Some(Atom::Len(p));
                }
                let projected = self.project_expr_path(env, item, rest)?;
                if let Some(p) = self.resolve_place(env, projected) {
                    dbm.ensure_atom(Atom::Len(p.clone()));
                    return Some(Atom::Len(p));
                }
                let t = dbm.fresh_temp();
                self.constrain_len_expr(env, dbm, &t, projected);
                Some(t)
            }
            _ => None,
        }
    }

    /// Resolves `expr` + `path` to a `Place` when `expr` is itself a `Place` (e.g. `s` + `["rows"]` -> `s.rows`)
    /// or a record constructor with shorthand field `{ rows }`!
    fn project_expr_to_place(&self, env: &Env, expr: ExprId, path: &[String]) -> Option<Place> {
        if let Some(mut base) = self.resolve_place(env, expr) {
            base.path.extend(path.iter().cloned());
            return Some(base);
        }
        let (first_seg, rest_path) = path.split_first()?;
        let ast = self.ast(env.file);
        match &ast.expr(expr).value {
            Expr::Record { fields, .. } => {
                let field = fields.iter().find(|f| f.name.value == *first_seg)?;
                if let Some(val) = field.value {
                    self.project_expr_to_place(env, val, rest_path)
                } else {
                    let id = self.resolve(field.name.span)?;
                    let mut p = Place::local(id);
                    p.path.extend(rest_path.iter().cloned());
                    Some(p)
                }
            }
            Expr::Wrap { args, .. } => {
                let [only] = args.as_slice() else {
                    return None;
                };
                let rest = if first_seg == "#inner" {
                    rest_path
                } else {
                    path
                };
                self.project_expr_to_place(env, only.value, rest)
            }
            Expr::Tuple(items) => {
                let idx: usize = first_seg.parse().ok()?;
                self.project_expr_to_place(env, *items.get(idx)?, rest_path)
            }
            Expr::Block { statements, .. } => {
                if let Some(&last) = statements.last()
                    && let StmtKind::Expr(tail) = ast.stmt(last).value.kind
                {
                    self.project_expr_to_place(env, tail, path)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    /// Structural projection through `Record`, `Tuple`, `Wrap::(...)`, `Block` tail, and shorthand fields!
    /// Enables `Shelf.{ rows: [r] }` or `let mut rows = []; Array::push(mut rows, r); Shelf.{ rows }`
    /// to directly satisfy `type HasRows = \s: Shelf -> if len(s.rows) > 0 { <()> } else { <never> }`.
    fn project_expr_path(&self, env: &Env, mut expr: ExprId, path: &[String]) -> Option<ExprId> {
        let ast = self.ast(env.file);
        for seg in path {
            loop {
                match &ast.expr(expr).value {
                    Expr::Unary { op, value } if matches!(op.value.as_str(), "ref" | "^mut") => {
                        expr = *value;
                    }
                    Expr::Block { statements, .. } => {
                        if let Some(&last) = statements.last()
                            && let StmtKind::Expr(tail) = ast.stmt(last).value.kind
                        {
                            expr = tail;
                        } else {
                            return None;
                        }
                    }
                    _ => break,
                }
            }
            if seg == "#inner" {
                match &ast.expr(expr).value {
                    Expr::Wrap { args, .. } => {
                        let [only] = args.as_slice() else {
                            return None;
                        };
                        expr = only.value;
                        continue;
                    }
                    _ => return None,
                }
            }
            match &ast.expr(expr).value {
                Expr::Wrap { args, .. } => {
                    let [only] = args.as_slice() else {
                        return None;
                    };
                    // Transparently step inside single-arg nominal wrap for field projection.
                    if let Some(inner) =
                        self.project_expr_path(env, only.value, std::slice::from_ref(seg))
                    {
                        expr = inner;
                        continue;
                    }
                    return None;
                }
                Expr::Record { fields, .. } => {
                    let field = fields.iter().find(|f| f.name.value == *seg)?;
                    expr = field.value?;
                }
                Expr::Tuple(items) => {
                    let idx: usize = seg.parse().ok()?;
                    expr = *items.get(idx)?;
                }
                _ => return None,
            }
        }
        Some(expr)
    }

    /// Evaluate a callee's whitelisted `GuardArg` expression (in `def_file`, referencing formal
    /// parameters, literals, constants, or field paths) into a caller-side `ProofArgVal`.
    pub(super) fn eval_callee_guard_arg(
        &self,
        env: &Env,
        def_file: FileId,
        guard_arg: ProofAstArg,
        formal_to_caller: &HashMap<DefinitionId, ExprId>,
    ) -> Option<ProofArgVal> {
        let guard_arg = match guard_arg {
            ProofAstArg::TypeFnRef(id) => return Some(ProofArgVal::TypeFnRef(id)),
            ProofAstArg::Expr(e) => e,
        };
        let ast = self.ast(def_file);
        match &ast.expr(guard_arg).value {
            Expr::Closure { .. } => Some(ProofArgVal::Closure(def_file, guard_arg)),
            Expr::Range {
                start,
                end,
                inclusive,
            } => {
                let is_float = (*start).into_iter().chain(*end).any(|b| {
                    self.types
                        .get(&ast.expr(b).span)
                        .is_some_and(|t| t.erased_base() == Ty::F64)
                });
                let lo = match start {
                    Some(e) => Some(Box::new(self.eval_callee_guard_arg(
                        env,
                        def_file,
                        ProofAstArg::Expr(*e),
                        formal_to_caller,
                    )?)),
                    None => None,
                };
                let hi = match end {
                    Some(e) => Some(Box::new(self.eval_callee_guard_arg(
                        env,
                        def_file,
                        ProofAstArg::Expr(*e),
                        formal_to_caller,
                    )?)),
                    None => None,
                };
                Some(ProofArgVal::Range {
                    lo,
                    hi,
                    inclusive: *inclusive,
                    is_float,
                })
            }
            Expr::Literal(lit) => match super::literal(lit).ok()? {
                Value::Int(n) => Some(ProofArgVal::Const(n.to_i128()?)),
                Value::F64(bits) => Some(ProofArgVal::KeyConst(KeyConst::F64(bits))),
                Value::Str(s) => Some(ProofArgVal::KeyConst(KeyConst::Str(s))),
                Value::Bool(b) => Some(ProofArgVal::KeyConst(KeyConst::Bool(b))),
                Value::Bytes(b) => Some(ProofArgVal::KeyConst(KeyConst::Bytes(b))),
                _ => None,
            },
            Expr::Unit => Some(ProofArgVal::KeyConst(KeyConst::Unit)),
            Expr::Path(path) => {
                let id = self.resolve(path.span)?;
                if let Some(&caller_expr) = formal_to_caller.get(&id) {
                    return Some(ProofArgVal::Expr(caller_expr));
                }
                if let Some(val) = self.static_constant_value(id) {
                    return match val {
                        Value::Int(n) => Some(ProofArgVal::Const(n.to_i128()?)),
                        Value::F64(bits) => Some(ProofArgVal::KeyConst(KeyConst::F64(*bits))),
                        Value::Str(s) => Some(ProofArgVal::KeyConst(KeyConst::Str(s.clone()))),
                        Value::Bool(b) => Some(ProofArgVal::KeyConst(KeyConst::Bool(*b))),
                        Value::Bytes(b) => Some(ProofArgVal::KeyConst(KeyConst::Bytes(b.clone()))),
                        Value::Unit => Some(ProofArgVal::KeyConst(KeyConst::Unit)),
                        _ => None,
                    };
                }
                if self.hir.definition(id).kind == lang_hir::DefinitionKind::Local {
                    return Some(ProofArgVal::Place(Place::local(id)));
                }
                None
            }
            Expr::Member {
                base,
                member,
                safe: false,
            } => {
                let base_val = self.eval_callee_guard_arg(
                    env,
                    def_file,
                    ProofAstArg::Expr(*base),
                    formal_to_caller,
                )?;
                let seg = match member {
                    Member::Name(n) | Member::Index(n) => n.value.clone(),
                    Member::Computed(_) => return None,
                };
                match base_val {
                    ProofArgVal::Place(mut p) => {
                        p.path.push(seg);
                        Some(ProofArgVal::Place(p))
                    }
                    ProofArgVal::Expr(e) => {
                        if let Some(mut p) = self.resolve_place(env, e) {
                            p.path.push(seg);
                            Some(ProofArgVal::Place(p))
                        } else {
                            self.project_expr_path(env, e, &[seg])
                                .map(ProofArgVal::Expr)
                        }
                    }
                    _ => None,
                }
            }
            Expr::Unary { op, value } if op.value == "-" => {
                let inner = self.eval_callee_guard_arg(
                    env,
                    def_file,
                    ProofAstArg::Expr(*value),
                    formal_to_caller,
                )?;
                match inner {
                    ProofArgVal::Const(c) => Some(ProofArgVal::Const(c.checked_neg()?)),
                    ProofArgVal::KeyConst(KeyConst::F64(bits)) => Some(ProofArgVal::KeyConst(
                        KeyConst::F64((-f64::from_bits(bits)).to_bits()),
                    )),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    pub(super) fn eval_mapped_guard_arg(
        &self,
        def_file: FileId,
        guard_arg: ProofAstArg,
        formal_to_local: &HashMap<DefinitionId, DefinitionId>,
    ) -> Option<ProofArgVal> {
        let guard_arg = match guard_arg {
            ProofAstArg::TypeFnRef(id) => return Some(ProofArgVal::TypeFnRef(id)),
            ProofAstArg::Expr(e) => e,
        };
        let ast = self.ast(def_file);
        match &ast.expr(guard_arg).value {
            Expr::Closure { .. } => Some(ProofArgVal::Closure(def_file, guard_arg)),
            Expr::Range {
                start,
                end,
                inclusive,
            } => {
                let is_float = (*start).into_iter().chain(*end).any(|b| {
                    self.types
                        .get(&ast.expr(b).span)
                        .is_some_and(|t| t.erased_base() == Ty::F64)
                });
                let lo = match start {
                    Some(e) => Some(Box::new(self.eval_mapped_guard_arg(
                        def_file,
                        ProofAstArg::Expr(*e),
                        formal_to_local,
                    )?)),
                    None => None,
                };
                let hi = match end {
                    Some(e) => Some(Box::new(self.eval_mapped_guard_arg(
                        def_file,
                        ProofAstArg::Expr(*e),
                        formal_to_local,
                    )?)),
                    None => None,
                };
                Some(ProofArgVal::Range {
                    lo,
                    hi,
                    inclusive: *inclusive,
                    is_float,
                })
            }
            Expr::Literal(lit) => match super::literal(lit).ok()? {
                Value::Int(n) => Some(ProofArgVal::Const(n.to_i128()?)),
                Value::F64(bits) => Some(ProofArgVal::KeyConst(KeyConst::F64(bits))),
                Value::Str(s) => Some(ProofArgVal::KeyConst(KeyConst::Str(s))),
                Value::Bool(b) => Some(ProofArgVal::KeyConst(KeyConst::Bool(b))),
                Value::Bytes(b) => Some(ProofArgVal::KeyConst(KeyConst::Bytes(b))),
                _ => None,
            },
            Expr::Unit => Some(ProofArgVal::KeyConst(KeyConst::Unit)),
            Expr::Path(path) => {
                let id = self.resolve(path.span)?;
                if let Some(&local_id) = formal_to_local.get(&id) {
                    return Some(ProofArgVal::Place(Place::local(local_id)));
                }
                match self.static_constant_value(id)? {
                    Value::Int(n) => Some(ProofArgVal::Const(n.to_i128()?)),
                    Value::F64(bits) => Some(ProofArgVal::KeyConst(KeyConst::F64(*bits))),
                    Value::Str(s) => Some(ProofArgVal::KeyConst(KeyConst::Str(s.clone()))),
                    Value::Bool(b) => Some(ProofArgVal::KeyConst(KeyConst::Bool(*b))),
                    Value::Bytes(b) => Some(ProofArgVal::KeyConst(KeyConst::Bytes(b.clone()))),
                    Value::Unit => Some(ProofArgVal::KeyConst(KeyConst::Unit)),
                    _ => None,
                }
            }
            Expr::Member {
                base,
                member,
                safe: false,
            } => {
                let base_val = self.eval_mapped_guard_arg(
                    def_file,
                    ProofAstArg::Expr(*base),
                    formal_to_local,
                )?;
                let seg = match member {
                    Member::Name(n) | Member::Index(n) => n.value.clone(),
                    Member::Computed(_) => return None,
                };
                match base_val {
                    ProofArgVal::Place(mut p) => {
                        p.path.push(seg);
                        Some(ProofArgVal::Place(p))
                    }
                    _ => None,
                }
            }
            Expr::Unary { op, value } if op.value == "-" => {
                let inner = self.eval_mapped_guard_arg(
                    def_file,
                    ProofAstArg::Expr(*value),
                    formal_to_local,
                )?;
                match inner {
                    ProofArgVal::Const(c) => Some(ProofArgVal::Const(c.checked_neg()?)),
                    ProofArgVal::KeyConst(KeyConst::F64(bits)) => Some(ProofArgVal::KeyConst(
                        KeyConst::F64((-f64::from_bits(bits)).to_bits()),
                    )),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    pub(super) fn seed_handler_closure_proofs(
        &mut self,
        local: &mut Env,
        pending: &super::check::PendingHandlerProofs,
        closure_param_ids: &[Option<DefinitionId>],
    ) {
        let Some(stmt) = self.hir.definition(pending.op_id).stmt else {
            return;
        };
        let StmtKind::Function(op_fun) = &self.ast(pending.op_file).stmt(stmt).value.kind else {
            return;
        };
        let op_fun = op_fun.clone();
        let mut formal_to_local = HashMap::new();
        let op_runtime_params: Vec<_> = op_fun
            .signature
            .params
            .iter()
            .filter(|p| !p.is_meta)
            .collect();
        for (idx, op_param) in op_runtime_params.iter().enumerate() {
            if let Some(op_name) = &op_param.name
                && let Some(op_param_id) = self.resolve(op_name.span)
                && let Some(Some(cl_param_id)) = closure_param_ids.get(idx)
            {
                formal_to_local.insert(op_param_id, *cl_param_id);
            }
        }
        // Seed operation parameter static proofs into the handler closure's entry DBM.
        for (idx, op_param) in op_runtime_params.iter().enumerate() {
            let Some(Some(cl_param_id)) = closure_param_ids.get(idx) else {
                continue;
            };
            for (tf_id, extra, _) in self.param_static_proofs(pending.op_file, op_param) {
                let mut scratch = local.refinements.dbm.clone();
                let mut arg_vals = Vec::with_capacity(1 + extra.len());
                arg_vals.push(ProofArgVal::Place(Place::local(*cl_param_id)));
                let mut ok = true;
                for opt in extra {
                    if let Some(e) = opt {
                        if let Some(v) =
                            self.eval_mapped_guard_arg(pending.op_file, e, &formal_to_local)
                        {
                            arg_vals.push(v);
                        } else {
                            ok = false;
                            break;
                        }
                    } else {
                        arg_vals.push(ProofArgVal::Const(0));
                    }
                }
                if ok
                    && let Ok(Some(pred)) =
                        self.lower_and_instantiate_proof(local, &mut scratch, tf_id, &arg_vals)
                {
                    scratch.assume(&pred);
                    scratch.forget_temps();
                    local.refinements.dbm = scratch;
                }
            }
        }
        for (tf_id, args, _) in self.where_proofs_of(&op_fun.signature, false) {
            let mut scratch = local.refinements.dbm.clone();
            let mut arg_vals = Vec::with_capacity(args.len());
            let mut ok = true;
            for opt in args {
                if let Some(e) = opt {
                    if let Some(v) =
                        self.eval_mapped_guard_arg(pending.op_file, e, &formal_to_local)
                    {
                        arg_vals.push(v);
                    } else {
                        ok = false;
                        break;
                    }
                } else {
                    arg_vals.push(ProofArgVal::Const(0));
                }
            }
            if ok
                && let Ok(Some(pred)) =
                    self.lower_and_instantiate_proof(local, &mut scratch, tf_id, &arg_vals)
            {
                scratch.assume(&pred);
                scratch.forget_temps();
                local.refinements.dbm = scratch;
            }
        }
        let ret_proofs = self.return_static_proofs(pending.op_file, &op_fun.signature);
        let exit_where_proofs = self.where_proofs_of(&op_fun.signature, true);
        if ret_proofs.is_empty() && exit_where_proofs.is_empty() {
            return;
        }
        let proof_ctx = super::check::CtlResumeProof {
            op_id: pending.op_id,
            op_file: pending.op_file,
            formal_to_local,
        };
        if pending.is_ctl {
            if let Some(Some(k_id)) = closure_param_ids.get(op_runtime_params.len()) {
                local.ctl_resume_proofs.insert(*k_id, proof_ctx);
            }
        } else {
            local.active_handler_return_proofs = Some(proof_ctx);
            local.checking_fn_tail = true;
        }
    }

    pub(super) fn verify_op_return_proof_expr(
        &mut self,
        env: &mut Env,
        proof_ctx: &super::check::CtlResumeProof,
        value_expr: ExprId,
        report_span: Span,
        message: &str,
    ) {
        let Some(stmt) = self.hir.definition(proof_ctx.op_id).stmt else {
            return;
        };
        let StmtKind::Function(op_fun) = &self.ast(proof_ctx.op_file).stmt(stmt).value.kind else {
            return;
        };
        let op_sig = op_fun.signature.clone();
        let ret_proofs = self.return_static_proofs(proof_ctx.op_file, &op_sig);
        let exit_where_proofs = self.where_proofs_of(&op_sig, true);
        if ret_proofs.is_empty() && exit_where_proofs.is_empty() {
            return;
        }
        let op_call = self.declare_function(proof_ctx.op_id);
        let norm_ret = self.normalize(&op_call.result);
        let is_fallible = norm_ret.is_option(self.hir) || norm_ret.is_result(self.hir);
        let mut exit_env = env.clone();
        let defers = exit_env.active_defers.clone();
        for defer_expr in defers {
            self.invalidate_loop_mutations(&mut exit_env, defer_expr);
        }
        for (tf_id, extra, guard_span) in ret_proofs {
            let mentions_p0 = if self.tf_needs_call_specialization(tf_id) {
                true
            } else {
                self.lower_type_fn(tf_id)
                    .ok()
                    .is_none_or(|l| l.pred.mentions_param0())
            };
            let subject_expr = if is_fallible && mentions_p0 {
                match self.extract_fallible_return_payload(&exit_env, value_expr) {
                    FalliblePayload::Vacuous => continue,
                    FalliblePayload::Payload(inner) => inner,
                    FalliblePayload::PassThrough(whole) => whole,
                }
            } else {
                value_expr
            };
            let mut scratch = exit_env.refinements.dbm.clone();
            let mut arg_vals = Vec::with_capacity(1 + extra.len());
            arg_vals.push(ProofArgVal::Expr(subject_expr));
            let mut ok = true;
            for opt in extra {
                if let Some(e) = opt {
                    if let Some(v) =
                        self.eval_mapped_guard_arg(proof_ctx.op_file, e, &proof_ctx.formal_to_local)
                    {
                        arg_vals.push(v);
                    } else {
                        ok = false;
                        break;
                    }
                } else {
                    arg_vals.push(ProofArgVal::Const(0));
                }
            }
            if !ok {
                let mut diag = Diagnostic::error(Code::E0323, report_span, message);
                diag =
                    diag.with_label(guard_span, "required by this effect operation static proof");
                self.diagnostics.push(diag);
                continue;
            }
            self.verify_proof_obligation_with_scratch_code(
                &mut exit_env,
                &mut scratch,
                tf_id,
                &arg_vals,
                report_span,
                guard_span,
                message,
                Code::E0323,
            );
        }
        for (tf_id, args, guard_span) in exit_where_proofs {
            let mut scratch = exit_env.refinements.dbm.clone();
            let mut arg_vals = Vec::with_capacity(args.len());
            let mut ok = true;
            for opt in args {
                if let Some(e) = opt {
                    if let Some(v) =
                        self.eval_mapped_guard_arg(proof_ctx.op_file, e, &proof_ctx.formal_to_local)
                    {
                        arg_vals.push(v);
                    } else {
                        ok = false;
                        break;
                    }
                } else {
                    arg_vals.push(ProofArgVal::Const(0));
                }
            }
            if !ok {
                let mut diag = Diagnostic::error(Code::E0323, report_span, message);
                diag =
                    diag.with_label(guard_span, "required by this effect operation static proof");
                self.diagnostics.push(diag);
                continue;
            }
            self.verify_proof_obligation_with_scratch_code(
                &mut exit_env,
                &mut scratch,
                tf_id,
                &arg_vals,
                report_span,
                guard_span,
                message,
                Code::E0323,
            );
        }
    }

    pub(super) fn verify_non_closure_handler_proofs(
        &mut self,
        env: &Env,
        op_id: DefinitionId,
        handler_expr: ExprId,
        is_ctl: bool,
    ) {
        let op_file = self.hir.definition(op_id).name.span.file;
        if !self.exported_return_proofs.contains_key(&op_id)
            && !self.exported_param_proofs.contains_key(&op_id)
            && let Some(stmt) = self.hir.definition(op_id).stmt
            && let StmtKind::Function(op_fun) = &self.ast(op_file).stmt(stmt).value.kind
        {
            let op_fun = op_fun.clone();
            self.collect_export_proofs(op_file, op_id, &op_fun);
        }
        let op_ret_proofs = self
            .exported_return_proofs
            .get(&op_id)
            .cloned()
            .unwrap_or_default();
        let op_param_proofs = self
            .exported_param_proofs
            .get(&op_id)
            .cloned()
            .unwrap_or_default();
        let handler_span = self.ast(env.file).expr(handler_expr).span;
        if let Expr::Path(path) = &self.ast(env.file).expr(handler_expr).value
            && let Some(fn_id) = self.resolve(path.span)
            && self.hir.definition(fn_id).kind == lang_hir::DefinitionKind::Function
        {
            let fn_file = self.hir.definition(fn_id).name.span.file;
            if !self.exported_return_proofs.contains_key(&fn_id)
                && !self.exported_param_proofs.contains_key(&fn_id)
                && let Some(stmt) = self.hir.definition(fn_id).stmt
                && let StmtKind::Function(fn_decl) = &self.ast(fn_file).stmt(stmt).value.kind
            {
                let fn_decl = fn_decl.clone();
                self.collect_export_proofs(fn_file, fn_id, &fn_decl);
            }
            let fn_param_proofs = self
                .exported_param_proofs
                .get(&fn_id)
                .cloned()
                .unwrap_or_default();
            if !fn_param_proofs.is_empty()
                && !export_proofs_entail(&op_param_proofs, &fn_param_proofs)
            {
                self.error(
                    Code::E0323,
                    handler_span,
                    "effect operation parameters do not satisfy handler static proof",
                );
            }
            if !is_ctl && !op_ret_proofs.is_empty() {
                let fn_ret_proofs = self
                    .exported_return_proofs
                    .get(&fn_id)
                    .cloned()
                    .unwrap_or_default();
                if !export_proofs_entail(&fn_ret_proofs, &op_ret_proofs) {
                    self.error(
                        Code::E0323,
                        handler_span,
                        "handler function does not satisfy effect operation return static proof",
                    );
                }
            }
            if is_ctl && !op_ret_proofs.is_empty() {
                self.error(
                    Code::E0323,
                    handler_span,
                    "ctl effect operation with return static proof requires an inline handler closure",
                );
            }
            return;
        }
        if !op_ret_proofs.is_empty() {
            self.error(
                Code::E0323,
                handler_span,
                "handler expression does not satisfy effect operation return static proof",
            );
        }
    }

    fn resolve_callee_guard_arg_for_return(
        &self,
        env: &mut Env,
        def_file: FileId,
        guard_arg: ExprId,
        formal_to_caller: &HashMap<DefinitionId, ExprId>,
    ) -> Option<CallerArgRef> {
        let ast = self.ast(def_file);
        match &ast.expr(guard_arg).value {
            Expr::Literal(lit) => match super::literal(lit).ok()? {
                Value::Int(n) => Some(CallerArgRef::Const(n.to_i128()?)),
                Value::Str(s) => Some(CallerArgRef::KeyConst(KeyConst::Str(s))),
                Value::Bool(b) => Some(CallerArgRef::KeyConst(KeyConst::Bool(b))),
                Value::Bytes(b) => Some(CallerArgRef::KeyConst(KeyConst::Bytes(b))),
                _ => None,
            },
            Expr::Unit => Some(CallerArgRef::KeyConst(KeyConst::Unit)),
            Expr::Path(path) => {
                let id = self.resolve(path.span)?;
                if let Some(&caller_expr) = formal_to_caller.get(&id) {
                    if let Some(p) = self.resolve_place(env, caller_expr) {
                        return Some(CallerArgRef::Place(p));
                    }
                    if let Expr::Raw(base) = &self.ast(env.file).expr(caller_expr).value
                        && let Some(p) = self.resolve_place(env, *base)
                    {
                        return Some(CallerArgRef::Place(p));
                    }
                    if let Expr::Call { callee, args } = &self.ast(env.file).expr(caller_expr).value
                        && let Expr::Path(cpath) = &self.ast(env.file).expr(*callee).value
                        && let Some(cid) = self.resolve(cpath.span)
                        && self.hir.intrinsic(cid) == Some(Intrinsic::Clone)
                        && let [carg] = args.as_slice()
                        && let Some(p) = self.resolve_place(env, carg.value)
                    {
                        return Some(CallerArgRef::Place(p));
                    }
                    if let Some(c) = self.const_int(env, caller_expr) {
                        return Some(CallerArgRef::Const(c));
                    }
                    if self.is_int_expr(env, caller_expr) {
                        let t = env.refinements.dbm.fresh_temp();
                        let mut dbm = std::mem::take(&mut env.refinements.dbm);
                        self.constrain_expr(env, &mut dbm, &t, caller_expr);
                        env.refinements.dbm = dbm;
                        return Some(CallerArgRef::Atom(t));
                    }
                    let mut dbm = std::mem::take(&mut env.refinements.dbm);
                    let key_atom = self.key_expr_to_atom(env, &mut dbm, caller_expr);
                    env.refinements.dbm = dbm;
                    if let Some(a) = key_atom {
                        return Some(CallerArgRef::Atom(a));
                    }
                } else if let Some(val) = self.static_constant_value(id) {
                    return match val {
                        Value::Int(n) => Some(CallerArgRef::Const(n.to_i128()?)),
                        Value::Str(s) => Some(CallerArgRef::KeyConst(KeyConst::Str(s.clone()))),
                        Value::Bool(b) => Some(CallerArgRef::KeyConst(KeyConst::Bool(*b))),
                        Value::Bytes(b) => Some(CallerArgRef::KeyConst(KeyConst::Bytes(b.clone()))),
                        Value::Unit => Some(CallerArgRef::KeyConst(KeyConst::Unit)),
                        _ => None,
                    };
                } else if self.hir.definition(id).kind == lang_hir::DefinitionKind::Local {
                    return Some(CallerArgRef::Place(Place::local(id)));
                }
                None
            }
            Expr::Member {
                base,
                member,
                safe: false,
            } => {
                let base_ref = self.resolve_callee_guard_arg_for_return(
                    env,
                    def_file,
                    *base,
                    formal_to_caller,
                )?;
                let seg = match member {
                    Member::Name(n) | Member::Index(n) => n.value.clone(),
                    Member::Computed(_) => return None,
                };
                match base_ref {
                    CallerArgRef::Place(mut p) => {
                        p.path.push(seg);
                        Some(CallerArgRef::Place(p))
                    }
                    _ => None,
                }
            }
            Expr::Unary { op, value } if op.value == "-" => {
                let CallerArgRef::Const(c) = self.resolve_callee_guard_arg_for_return(
                    env,
                    def_file,
                    *value,
                    formal_to_caller,
                )?
                else {
                    return None;
                };
                Some(CallerArgRef::Const(c.checked_neg()?))
            }
            _ => None,
        }
    }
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

impl Checker<'_> {
    /// Collects canonical `.rili` exported parameter and return static proofs for a function.
    pub(super) fn export_signature_proofs(
        &mut self,
        file: FileId,
        signature: &syntax::Signature,
        result_ty: &Ty,
    ) -> (Vec<ExportProof>, Vec<ExportProof>) {
        let mut param_locals: HashMap<DefinitionId, TfLocal> = HashMap::new();
        let mut return_locals: HashMap<DefinitionId, TfLocal> = HashMap::new();
        for (idx, param) in signature.params.iter().enumerate() {
            if let Some(name) = &param.name
                && let Some(def_id) = self.resolve(name.span)
            {
                let is_bool = param.ty.is_some_and(|ty_id| {
                    matches!(
                        &self.ast(file).ty(ty_id).value,
                        Type::Named(path)
                            if matches!(path.segments.as_slice(), [seg] if seg.name.value == "bool")
                    )
                });
                let p_place = ProofPlace {
                    param_idx: idx,
                    path: Vec::new(),
                    is_entry: false,
                };
                let r_place = ProofPlace {
                    param_idx: idx + 1,
                    path: Vec::new(),
                    is_entry: false,
                };
                if is_bool {
                    param_locals.insert(
                        def_id,
                        TfLocal::Pred(ProofPred::Bool {
                            atom: ProofAtom::Val(p_place),
                            negated: false,
                        }),
                    );
                    return_locals.insert(
                        def_id,
                        TfLocal::Pred(ProofPred::Bool {
                            atom: ProofAtom::Val(r_place),
                            negated: false,
                        }),
                    );
                } else {
                    param_locals.insert(def_id, TfLocal::Place(p_place));
                    return_locals.insert(def_id, TfLocal::Place(r_place));
                }
            }
        }

        let mut param_proofs = Vec::new();
        let resolved_params = signature
            .params
            .iter()
            .map(|p| {
                p.name
                    .as_ref()
                    .and_then(|n| self.resolve(n.span))
                    .and_then(|id| self.bindings.get(&id).cloned())
            })
            .collect::<Vec<_>>();
        for (idx, param) in signature.params.iter().enumerate() {
            let subject_place = ProofPlace {
                param_idx: idx,
                path: Vec::new(),
                is_entry: false,
            };
            let subject = TfLocal::Place(subject_place.clone());
            for guard in &param.guards {
                if self.hir.resolve_static_proof_guard(guard).is_none() {
                    continue;
                }
                param_proofs.push(self.export_single_guard(
                    file,
                    guard,
                    subject.clone(),
                    &param_locals,
                    false,
                ));
            }
            if let Some(Some(pty)) = resolved_params.get(idx) {
                self.export_ty_refinements(
                    pty,
                    &subject_place,
                    &param_locals,
                    false,
                    &mut param_proofs,
                );
            }
        }

        for wp in &signature.where_proofs {
            if !wp.is_exit
                && let syntax::RefinementPred::Named(path) = &wp.pred
                && self.hir.resolve_static_proof_guard(path).is_some()
            {
                param_proofs.push(self.export_where_proof(file, path, &param_locals));
            }
        }

        let norm_res = self.normalize(result_ty);
        let is_fallible_return = norm_res.is_option(self.hir)
            || norm_res.is_result(self.hir)
            || signature.result.is_some_and(|res| {
                matches!(
                    &self.ast(file).ty(res).value,
                    Type::Option(_) | Type::Result(_, _)
                )
            });

        let mut return_proofs = Vec::new();
        let ret_place = ProofPlace {
            param_idx: 0,
            path: Vec::new(),
            is_entry: false,
        };
        let ret_subject = TfLocal::Place(ret_place.clone());
        for guard in &signature.guards {
            if self.hir.resolve_static_proof_guard(guard).is_none() {
                continue;
            }
            return_proofs.push(self.export_single_guard(
                file,
                guard,
                ret_subject.clone(),
                &return_locals,
                is_fallible_return,
            ));
        }
        self.export_ty_refinements(
            &norm_res,
            &ret_place,
            &return_locals,
            false,
            &mut return_proofs,
        );
        for wp in &signature.where_proofs {
            if wp.is_exit
                && let syntax::RefinementPred::Named(path) = &wp.pred
                && self.hir.resolve_static_proof_guard(path).is_some()
            {
                return_proofs.push(self.export_where_proof(file, path, &return_locals));
            }
        }
        (param_proofs, return_proofs)
    }

    pub(super) fn collect_export_proofs(
        &mut self,
        file: FileId,
        fn_id: DefinitionId,
        fun: &syntax::Function,
    ) {
        let result_ty = self
            .callables
            .get(&fn_id)
            .map(|c| c.result.clone())
            .unwrap_or(Ty::Unknown);
        let (param_proofs, return_proofs) =
            self.export_signature_proofs(file, &fun.signature, &result_ty);
        if !param_proofs.is_empty() {
            self.exported_param_proofs.insert(fn_id, param_proofs);
        }
        if !return_proofs.is_empty() {
            self.exported_return_proofs.insert(fn_id, return_proofs);
        }
    }

    pub(super) fn collect_type_invariant_exports(
        &mut self,
        file: FileId,
        type_id: DefinitionId,
        decl: &syntax::TypeDecl,
    ) {
        let mut proofs = Vec::new();
        let empty = HashMap::new();
        let subject_place = ProofPlace {
            param_idx: 0,
            path: Vec::new(),
            is_entry: false,
        };
        for guard in &decl.guards {
            if self.hir.resolve_static_proof_guard(guard).is_none() {
                continue;
            }
            let subject = TfLocal::Place(subject_place.clone());
            proofs.push(self.export_single_guard(file, guard, subject, &empty, false));
        }
        if let Some(rep) = self.nominal_layouts.get(&type_id).cloned() {
            self.export_ty_refinements(&rep, &subject_place, &empty, false, &mut proofs);
        }
        if !proofs.is_empty() {
            self.exported_type_invariants.insert(type_id, proofs);
        }
    }

    /// Verifies every static invariant `|> Guard` (or refined payload representation) declared on `adt` against the constructor payload.
    pub(super) fn verify_type_invariants(
        &mut self,
        env: &mut Env,
        adt: &super::Adt,
        subject: ProofArgVal,
        report_span: Span,
    ) {
        if let ProofArgVal::Expr(expr_id) = subject
            && let Some(rep) = self.representation(env, adt)
            && matches!(self.normalize(&rep), Ty::Refined(..) | Ty::Literal(_))
        {
            self.verify_ty_refinements(
                env,
                expr_id,
                &rep,
                report_span,
                "constructor payload does not satisfy type invariant",
            );
        }
        let def = self.hir.definition(adt.definition);
        let Some(stmt) = def.stmt else { return };
        let def_file = def.name.span.file;
        let StmtKind::Type(decl) = &self.ast(def_file).stmt(stmt).value.kind else {
            return;
        };
        if decl.guards.is_empty() {
            return;
        }
        let guards = decl.guards.clone();
        let empty_formals = HashMap::new();
        let mut all_ok = true;
        for guard in guards {
            let Some((tf_id, extra)) = self.extract_static_proof_guard(&guard) else {
                continue;
            };
            let guard_span = guard.span;
            let mut scratch = env.refinements.dbm.clone();
            let mut arg_vals = Vec::with_capacity(1 + extra.len());
            arg_vals.push(subject.clone());
            let mut extra_ok = true;
            for opt in extra {
                let Some(guard_arg_expr) = opt else {
                    arg_vals.push(ProofArgVal::Const(0));
                    continue;
                };
                match self.eval_callee_guard_arg(env, def_file, guard_arg_expr, &empty_formals) {
                    Some(val) => arg_vals.push(val),
                    None => {
                        extra_ok = false;
                        break;
                    }
                }
            }
            if !extra_ok {
                all_ok = false;
                let diag = Diagnostic::error(
                    Code::E0323,
                    report_span,
                    format!(
                        "constructor payload does not satisfy type invariant '{}'",
                        self.hir.definition(tf_id).name.value
                    ),
                )
                .with_label(guard_span, "required by this type invariant");
                self.diagnostics.push(diag);
                continue;
            }
            let ok = self.verify_proof_obligation_with_scratch_code(
                env,
                &mut scratch,
                tf_id,
                &arg_vals,
                report_span,
                guard_span,
                "constructor payload does not satisfy type invariant",
                Code::E0323,
            );
            if !ok {
                all_ok = false;
            }
        }
        if all_ok {
            self.proved_ops.insert(report_span);
        }
    }

    /// Auto-seeds static type invariants into `env.refinements.dbm` when a value of type `ty`
    /// is bound or received (cycle-safe, depth-bounded, atom-cap-safe).
    pub(super) fn seed_type_invariants(&mut self, env: &mut Env, place: &Place, ty: &Ty) {
        let mut seen = HashSet::new();
        self.seed_type_invariants_rec(env, place, ty, 0, &mut seen);
    }

    fn seed_type_invariants_rec(
        &mut self,
        env: &mut Env,
        place: &Place,
        ty: &Ty,
        depth: usize,
        seen: &mut HashSet<DefinitionId>,
    ) {
        if depth > 4 || env.refinements.dbm.unsat || env.refinements.dbm.atom_count() >= 56 {
            return;
        }
        let norm = self.normalize(ty);
        match norm {
            Ty::Adt(adt) => {
                if adt.kind == super::AdtKind::Opaque && !adt.is_transparent_in(self.hir, env.scope)
                {
                    return;
                }
                let rep = if matches!(adt.kind, super::AdtKind::Nominal | super::AdtKind::Opaque) {
                    self.representation(env, &adt)
                } else {
                    None
                };
                if self.has_type_invariants(adt.definition) {
                    let is_composite_rep = matches!(
                        rep.as_ref().map(|r| self.normalize(r)),
                        Some(Ty::Record(..) | Ty::Tuple(_))
                    );
                    let mut inner_place = place.clone();
                    inner_place.path.push("#inner".to_owned());
                    let targets: Vec<Place> = if is_composite_rep {
                        vec![place.clone(), inner_place.clone()]
                    } else {
                        vec![inner_place.clone()]
                    };
                    let def = self.hir.definition(adt.definition);
                    if let Some(stmt) = def.stmt {
                        let def_file = def.name.span.file;
                        let guards = match &self.ast(def_file).stmt(stmt).value.kind {
                            StmtKind::Type(decl) => decl.guards.clone(),
                            _ => Vec::new(),
                        };
                        let empty_formals = HashMap::new();
                        for guard in guards {
                            let Some((tf_id, extra)) = self.extract_static_proof_guard(&guard)
                            else {
                                continue;
                            };
                            for target in &targets {
                                if env.refinements.dbm.atom_count() >= 56 {
                                    break;
                                }
                                let mut scratch = env.refinements.dbm.clone();
                                let mut arg_vals = Vec::with_capacity(1 + extra.len());
                                arg_vals.push(ProofArgVal::Place(target.clone()));
                                let mut ok = true;
                                for opt in &extra {
                                    if let Some(e) = opt {
                                        if let Some(v) = self.eval_callee_guard_arg(
                                            env,
                                            def_file,
                                            *e,
                                            &empty_formals,
                                        ) {
                                            arg_vals.push(v);
                                        } else {
                                            ok = false;
                                            break;
                                        }
                                    } else {
                                        arg_vals.push(ProofArgVal::Const(0));
                                    }
                                }
                                if ok
                                    && let Ok(Some(pred)) = self.lower_and_instantiate_proof(
                                        env,
                                        &mut scratch,
                                        tf_id,
                                        &arg_vals,
                                    )
                                {
                                    scratch.assume(&pred);
                                    scratch.forget_temps();
                                    env.refinements.dbm = scratch;
                                }
                            }
                        }
                    }
                }
                if let Some(rep_ty) = rep
                    && seen.insert(adt.definition)
                {
                    let rep_norm = self.normalize(&rep_ty);
                    match &rep_norm {
                        Ty::Record(fields, _) => {
                            for (fname, m) in fields {
                                let mut sub = place.clone();
                                sub.path.push(fname.clone());
                                self.seed_type_invariants_rec(env, &sub, &m.ty, depth + 1, seen);
                            }
                        }
                        Ty::Tuple(items) => {
                            for (i, m) in items.iter().enumerate() {
                                let mut sub = place.clone();
                                sub.path.push(i.to_string());
                                self.seed_type_invariants_rec(env, &sub, &m.ty, depth + 1, seen);
                            }
                        }
                        Ty::Adt(_) => {
                            let mut sub = place.clone();
                            sub.path.push("#inner".to_owned());
                            self.seed_type_invariants_rec(env, &sub, &rep_norm, depth + 1, seen);
                        }
                        Ty::Refined(..) | Ty::Literal(_) => {
                            let mut sub = place.clone();
                            sub.path.push("#inner".to_owned());
                            self.seed_ty_refinements(env, &sub, &rep_norm);
                        }
                        _ => {}
                    }
                    seen.remove(&adt.definition);
                }
            }
            Ty::Literal(_) => {
                self.seed_ty_refinements(env, place, &norm);
            }
            Ty::Refined(ref base, _) => {
                self.seed_ty_refinements(env, place, &norm);
                self.seed_type_invariants_rec(env, place, base, depth + 1, seen);
            }
            Ty::Record(fields, _) => {
                for (fname, m) in fields {
                    let mut sub = place.clone();
                    sub.path.push(fname);
                    self.seed_type_invariants_rec(env, &sub, &m.ty, depth + 1, seen);
                }
            }
            Ty::Tuple(items) => {
                for (i, m) in items.into_iter().enumerate() {
                    let mut sub = place.clone();
                    sub.path.push(i.to_string());
                    self.seed_type_invariants_rec(env, &sub, &m.ty, depth + 1, seen);
                }
            }
            _ => {}
        }
    }

    pub(in crate::ty) fn export_single_guard(
        &mut self,
        file: FileId,
        guard: &syntax::Path,
        subject: TfLocal,
        locals: &HashMap<DefinitionId, TfLocal>,
        is_fallible_return: bool,
    ) -> ExportProof {
        if let Some((tf_id, extra)) = self.extract_static_proof_guard(guard) {
            let mut tf_args = Vec::with_capacity(1 + extra.len());
            tf_args.push(subject);
            let mut all_lowered = true;
            for opt in extra {
                if let Some(arg) = opt
                    && let Some(val) = self.lower_export_arg_ast(file, arg, locals)
                {
                    tf_args.push(val);
                } else {
                    all_lowered = false;
                    break;
                }
            }
            if all_lowered
                && let Ok(pred) =
                    self.lower_type_fn_with_tf_args(tf_id, &tf_args, &mut HashSet::new())
            {
                let is_payload = is_fallible_return && pred.mentions_param0();
                return ExportProof {
                    pred: Some(pred),
                    fallback: String::new(),
                    is_payload,
                };
            }
        }
        let span = guard.span;
        let head = self
            .extract_static_proof_guard(guard)
            .map(|(tf_id, _)| self.hir.export_name(tf_id))
            .unwrap_or_default();
        let tokens: Vec<_> = self.hir.file(file).token_text(span).collect();
        ExportProof {
            pred: None,
            fallback: format!("{head}:{}", tokens.join(" ")),
            is_payload: is_fallible_return,
        }
    }

    fn export_where_proof(
        &mut self,
        file: FileId,
        path: &syntax::Path,
        locals: &HashMap<DefinitionId, TfLocal>,
    ) -> ExportProof {
        if let Some((tf_id, args)) = self.extract_where_proof(path) {
            let mut tf_args = Vec::with_capacity(args.len());
            let mut all_lowered = true;
            for opt in args {
                if let Some(arg) = opt
                    && let Some(val) = self.lower_export_arg_ast(file, arg, locals)
                {
                    tf_args.push(val);
                } else {
                    all_lowered = false;
                    break;
                }
            }
            if all_lowered
                && let Ok(pred) =
                    self.lower_type_fn_with_tf_args(tf_id, &tf_args, &mut HashSet::new())
            {
                return ExportProof {
                    pred: Some(pred),
                    fallback: String::new(),
                    is_payload: false,
                };
            }
        }
        let span = path.span;
        let head = self
            .extract_where_proof(path)
            .map(|(tf_id, _)| self.hir.export_name(tf_id))
            .unwrap_or_default();
        let tokens: Vec<_> = self.hir.file(file).token_text(span).collect();
        ExportProof {
            pred: None,
            fallback: format!("{head}:{}", tokens.join(" ")),
            is_payload: false,
        }
    }

    /// Verifies first-class `Callable::preconditions` at an indirect call site (`fn(...)` / `ctl(...)`).
    pub(super) fn verify_callable_preconditions(
        &mut self,
        env: &Env,
        call: &super::Callable,
        arg_by_formal: &[Option<ExprId>],
        call_span: Span,
    ) {
        if env.shadow || call.preconditions.is_empty() {
            return;
        }
        let arg_vals: Vec<ProofArgVal> = arg_by_formal
            .iter()
            .map(|opt| opt.map_or(ProofArgVal::Const(0), ProofArgVal::Expr))
            .collect();
        for pre in &call.preconditions {
            let Some(ref pred) = pre.pred else { continue };
            let mut scratch = env.refinements.dbm.clone();
            if let Some(goal) = self.instantiate_proof_pred(env, &mut scratch, pred, &arg_vals)
                && !scratch.entails(&goal)
            {
                self.error(
                    Code::E0323,
                    call_span,
                    "call arguments do not satisfy callable static precondition",
                );
            }
        }
    }

    /// Snapshots call-entry values/lengths for arguments before call-site mutation invalidation,
    /// returning `(formal_idx, entry_val_temp, entry_len_temp)`.
    pub(super) fn snapshot_call_entry_atoms(
        &self,
        env: &mut Env,
        arg_by_formal: &[Option<ExprId>],
    ) -> Vec<(usize, Atom, Atom)> {
        let mut snaps = Vec::new();
        for (idx, opt) in arg_by_formal.iter().enumerate() {
            let Some(expr) = opt else { continue };
            if let Some(p) = self.resolve_place(env, *expr) {
                let tv = env.refinements.dbm.fresh_temp();
                let tl = env.refinements.dbm.fresh_temp();
                env.refinements
                    .dbm
                    .add_eq(tv.clone(), Atom::Val(p.clone()), 0);
                env.refinements.dbm.add_eq(tl.clone(), Atom::Len(p), 0);
                snaps.push((idx, tv, tl));
            }
        }
        snaps
    }

    /// Seeds first-class `Callable::postconditions` after call-site invalidation and records
    /// return-value proofs on `call_span` for downstream `let r = cb(...)` bindings.
    pub(super) fn apply_callable_postconditions(
        &mut self,
        env: &mut Env,
        call: &super::Callable,
        arg_by_formal: &[Option<ExprId>],
        entry_snaps: &[(usize, Atom, Atom)],
        call_expr: ExprId,
    ) {
        if env.shadow || call.postconditions.is_empty() {
            return;
        }
        let mut return_proofs = Vec::new();
        for post in &call.postconditions {
            let Some(ref pred) = post.pred else { continue };
            // Instantiate `Param(i + 1)` -> caller arg, `Entry(i + 1)` -> entry snapshot temp,
            // and `Return(0)` -> `ReturnAtom::SubjectVal/SubjectLen`.
            let ret_pred = pred.map_atoms(&mut |a| match a {
                ProofAtom::Const(c) => Some(ReturnAtom::Caller(Atom::KeyConst(c.clone()))),
                ProofAtom::Val(pp) if pp.param_idx == 0 => {
                    Some(ReturnAtom::SubjectVal(pp.path.clone()))
                }
                ProofAtom::Len(pp) if pp.param_idx == 0 => {
                    Some(ReturnAtom::SubjectLen(pp.path.clone()))
                }
                ProofAtom::Val(pp) => {
                    let formal = pp.param_idx.checked_sub(1)?;
                    if pp.is_entry && pp.path.is_empty() {
                        return entry_snaps
                            .iter()
                            .find(|(i, _, _)| *i == formal)
                            .map(|(_, tv, _)| ReturnAtom::Caller(tv.clone()));
                    }
                    let expr = (*arg_by_formal.get(formal)?)?;
                    let p = self.project_expr_to_place(env, expr, &pp.path)?;
                    Some(ReturnAtom::Caller(Atom::Val(p)))
                }
                ProofAtom::Len(pp) => {
                    let formal = pp.param_idx.checked_sub(1)?;
                    if pp.is_entry && pp.path.is_empty() {
                        return entry_snaps
                            .iter()
                            .find(|(i, _, _)| *i == formal)
                            .map(|(_, _, tl)| ReturnAtom::Caller(tl.clone()));
                    }
                    let expr = (*arg_by_formal.get(formal)?)?;
                    let p = self.project_expr_to_place(env, expr, &pp.path)?;
                    Some(ReturnAtom::Caller(Atom::Len(p)))
                }
            });
            if let Some(rp) = ret_pred {
                if !rp.mentions_subject() {
                    if let Some(caller_pred) = rp.map_atoms(&mut |ra| match ra {
                        ReturnAtom::Caller(a) => Some(a.clone()),
                        _ => None,
                    }) {
                        env.refinements.dbm.assume(&caller_pred);
                    }
                } else {
                    return_proofs.push(CallReturnProof {
                        pred: rp,
                        is_payload: post.is_payload,
                    });
                }
            }
        }
        if !return_proofs.is_empty() {
            env.refinements.call_proofs.insert(call_expr, return_proofs);
        }
    }

    /// Seeds contextual `Callable::preconditions` into an anonymous closure body's DBM.
    pub(super) fn seed_closure_expected_preconditions(
        &self,
        env: &mut Env,
        expected: &super::Callable,
        param_ids: &[Option<DefinitionId>],
    ) {
        if expected.preconditions.is_empty() {
            return;
        }
        let arg_vals: Vec<ProofArgVal> = param_ids
            .iter()
            .map(|opt| {
                opt.map_or(ProofArgVal::Const(0), |id| {
                    ProofArgVal::Place(Place::local(id))
                })
            })
            .collect();
        for pre in &expected.preconditions {
            let Some(ref pred) = pre.pred else { continue };
            let mut scratch = env.refinements.dbm.clone();
            if let Some(inst) = self.instantiate_proof_pred(env, &mut scratch, pred, &arg_vals) {
                scratch.assume(&inst);
                scratch.forget_temps();
                env.refinements.dbm = scratch;
            }
        }
    }

    /// Verifies contextual `Callable::postconditions` at an anonymous closure's body exit.
    pub(super) fn verify_closure_expected_postconditions(
        &mut self,
        env: &Env,
        expected: &super::Callable,
        param_ids: &[Option<DefinitionId>],
        body_expr: ExprId,
    ) {
        if env.shadow || expected.postconditions.is_empty() {
            return;
        }
        // Split `if cond { yes } else { no }` so each branch is checked under its narrowed DBM.
        if let Expr::If {
            condition,
            yes,
            no: Some(no),
            ..
        } = self.ast(env.file).expr(body_expr).value.clone()
            && let Some(cond) = condition.as_single_expr()
        {
            let mut yes_env = env.clone();
            self.relate(&mut yes_env, cond, true);
            if !yes_env.refinements.dbm.unsat {
                self.verify_closure_expected_postconditions(&yes_env, expected, param_ids, yes);
            }
            let mut no_env = env.clone();
            self.relate(&mut no_env, cond, false);
            if !no_env.refinements.dbm.unsat {
                self.verify_closure_expected_postconditions(&no_env, expected, param_ids, no);
            }
            return;
        }
        if let Expr::Block { statements, .. } = self.ast(env.file).expr(body_expr).value.clone()
            && let Some(&last) = statements.last()
            && let StmtKind::Expr(tail) = self.ast(env.file).stmt(last).value.kind
        {
            self.verify_closure_expected_postconditions(env, expected, param_ids, tail);
            return;
        }
        let body_span = self.ast(env.file).expr(body_expr).span;
        let mut arg_vals = Vec::with_capacity(1 + param_ids.len());
        arg_vals.push(ProofArgVal::Expr(body_expr));
        for opt in param_ids {
            arg_vals.push(opt.map_or(ProofArgVal::Const(0), |id| {
                ProofArgVal::Place(Place::local(id))
            }));
        }
        for post in &expected.postconditions {
            if post.is_payload {
                continue;
            }
            let Some(ref pred) = post.pred else { continue };
            let mut scratch = env.refinements.dbm.clone();
            if let Some(goal) = self.instantiate_proof_pred(env, &mut scratch, pred, &arg_vals)
                && !scratch.entails(&goal)
            {
                self.error(
                    Code::E0323,
                    body_span,
                    "closure result does not satisfy expected callable static postcondition",
                );
            }
        }
    }

    /// Summarizes simple integer lower/upper bounds on a standalone closure's return expression
    /// into `Callable::postconditions` (e.g., `\x |> Positive -> x + 1` infers `Return >= 2` and `Return == Param(0) + 1`).
    pub(super) fn summarize_closure_postconditions(
        &self,
        env: &Env,
        param_ids: &[Option<DefinitionId>],
        body_expr: ExprId,
    ) -> Vec<ExportProof> {
        let mut out = Vec::new();
        if !self.is_int_expr(env, body_expr) {
            return out;
        }
        let mut scratch = env.refinements.dbm.clone();
        let ret_t = scratch.fresh_temp();
        self.constrain_expr(env, &mut scratch, &ret_t, body_expr);
        let mut conjuncts = Vec::new();
        let ret_atom = ProofAtom::Val(ProofPlace {
            param_idx: 0,
            path: Vec::new(),
            is_entry: false,
        });
        if let Some(lo) = scratch.lb(&ret_t)
            && let Some(neg_lo) = lo.checked_neg()
        {
            conjuncts.push(ProofPred::diff_le(None, Some(ret_atom.clone()), neg_lo));
        }
        if let Some(hi) = scratch.ub(&ret_t) {
            conjuncts.push(ProofPred::diff_le(Some(ret_atom.clone()), None, hi));
        }
        for (idx, opt) in param_ids.iter().enumerate() {
            let Some(pid) = opt else { continue };
            let p_atom = Atom::Val(Place::local(*pid));
            let pa = ProofAtom::Val(ProofPlace {
                param_idx: idx + 1,
                path: Vec::new(),
                is_entry: false,
            });
            if let Some(ub) = scratch.diff_ub(&ret_t, &p_atom) {
                conjuncts.push(ProofPred::diff_le(
                    Some(ret_atom.clone()),
                    Some(pa.clone()),
                    ub,
                ));
            }
            if let Some(lb) = scratch.diff_ub(&p_atom, &ret_t) {
                conjuncts.push(ProofPred::diff_le(Some(pa), Some(ret_atom.clone()), lb));
            }
        }
        if !conjuncts.is_empty() {
            out.push(ExportProof {
                pred: Some(ProofPred::and(conjuncts)),
                fallback: String::new(),
                is_payload: false,
            });
        }
        out
    }

    /// Verifies a list of loop-head invariants (`WhereProof`) against `dbm`, emitting `E0323` on failure.
    pub(super) fn verify_loop_invariants(
        &mut self,
        env: &mut Env,
        invariants: &[syntax::WhereProof],
        report_span: Span,
        msg_prefix: &str,
    ) {
        if env.shadow || invariants.is_empty() || env.refinements.dbm.unsat {
            return;
        }
        for wp in invariants {
            match &wp.pred {
                syntax::RefinementPred::Named(path) => {
                    let Some((tf_id, args)) = self.extract_where_proof(path) else {
                        continue;
                    };
                    let arg_vals: Vec<ProofArgVal> =
                        args.into_iter().map(ast_arg_to_proof_val).collect();
                    self.verify_proof_obligation(
                        env,
                        tf_id,
                        &arg_vals,
                        report_span,
                        wp.span,
                        msg_prefix,
                    );
                }
                syntax::RefinementPred::Expr(expr) => {
                    self.verify_expr_predicate(env, *expr, report_span, wp.span, msg_prefix);
                }
                syntax::RefinementPred::Range { .. } => {}
            }
        }
    }

    /// Seeds explicit loop-head invariants into `dbm` (hybrid widening / loop-head seeding).
    pub(super) fn seed_loop_invariants(
        &mut self,
        env: &Env,
        dbm: &mut Dbm,
        invariants: &[syntax::WhereProof],
    ) {
        if invariants.is_empty() || dbm.unsat {
            return;
        }
        for wp in invariants {
            match &wp.pred {
                syntax::RefinementPred::Named(path) => {
                    let Some((tf_id, args)) = self.extract_where_proof(path) else {
                        continue;
                    };
                    let arg_vals: Vec<ProofArgVal> =
                        args.into_iter().map(ast_arg_to_proof_val).collect();
                    let mut scratch = dbm.clone();
                    if let Ok(Some(pred)) =
                        self.lower_and_instantiate_proof(env, &mut scratch, tf_id, &arg_vals)
                    {
                        scratch.assume(&pred);
                        scratch.forget_temps();
                        *dbm = scratch;
                    }
                }
                syntax::RefinementPred::Expr(expr) => {
                    let mut scratch = dbm.clone();
                    if let Some(pred) = self.lower_expr_to_pred(env, &mut scratch, *expr) {
                        scratch.assume(&pred);
                        scratch.forget_temps();
                        *dbm = scratch;
                    }
                }
                syntax::RefinementPred::Range { .. } => {}
            }
        }
    }

    fn format_dbm_atom(&self, atom: &Atom) -> Option<String> {
        let fmt_place = |p: &Place| -> String {
            let mut out = self.hir.definition(p.root).name.value.clone();
            for seg in &p.path {
                if seg == "#inner" {
                    out.push_str("::_");
                } else {
                    out.push('.');
                    out.push_str(seg);
                }
            }
            out
        };
        match atom {
            Atom::Val(p) => Some(fmt_place(p)),
            Atom::Len(p) => Some(format!("len({})", fmt_place(p))),
            Atom::EntryVal(p) => Some(format!("pre({})", fmt_place(p))),
            Atom::EntryLen(p) => Some(format!("len(pre({}))", fmt_place(p))),
            _ => None,
        }
    }

    pub(super) fn attach_proof_failure_notes(
        &self,
        diag: &mut Diagnostic,
        dbm: &Dbm,
        goal: &ProofPred<Atom>,
    ) {
        if dbm.at_atom_budget() {
            *diag = diag.clone().with_note(format!(
                "solver atom budget reached ({}/{}); extract a helper or add a `let x |> ...` checkpoint",
                dbm.atom_count(),
                super::dbm::MAX_DBM_ATOMS,
            ));
            return;
        }
        if let Some(ce) = dbm.extract_counterexample(goal) {
            let parts: Vec<String> = ce
                .iter()
                .filter_map(|(a, v)| self.format_dbm_atom(a).map(|name| format!("{name} = {v}")))
                .collect();
            if !parts.is_empty() {
                *diag = diag
                    .clone()
                    .with_note(format!("counterexample: {}", parts.join(", ")));
            }
        }
        let known = dbm.relevant_facts(goal, |a| self.format_dbm_atom(a));
        if !known.is_empty() {
            *diag = diag
                .clone()
                .with_note(format!("known here: {}", known.join(", ")));
        }
    }

    fn lower_export_arg_ast(
        &mut self,
        file: FileId,
        arg: ProofAstArg,
        locals: &HashMap<DefinitionId, TfLocal>,
    ) -> Option<TfLocal> {
        match arg {
            ProofAstArg::TypeFnRef(id) => Some(TfLocal::TypeFnRef(id)),
            ProofAstArg::Expr(expr) => {
                if matches!(self.ast(file).expr(expr).value, Expr::Closure { .. }) {
                    return Some(TfLocal::Closure(file, expr));
                }
                if let Expr::Range {
                    start,
                    end,
                    inclusive,
                } = self.ast(file).expr(expr).value
                {
                    let is_float = start.into_iter().chain(end).any(|b| {
                        self.types
                            .get(&self.ast(file).expr(b).span)
                            .is_some_and(|t| t.erased_base() == Ty::F64)
                    });
                    let lo = match start {
                        Some(e) => Some(Box::new(self.lower_export_arg(file, e, locals)?)),
                        None => None,
                    };
                    let hi = match end {
                        Some(e) => Some(Box::new(self.lower_export_arg(file, e, locals)?)),
                        None => None,
                    };
                    return Some(TfLocal::Range {
                        lo,
                        hi,
                        inclusive,
                        is_float,
                    });
                }
                self.lower_export_arg(file, expr, locals)
            }
        }
    }

    fn lower_export_arg(
        &mut self,
        file: FileId,
        expr: ExprId,
        locals: &HashMap<DefinitionId, TfLocal>,
    ) -> Option<TfLocal> {
        if let Some(place) = self.lower_tf_place(file, expr, locals) {
            return Some(TfLocal::Place(place));
        }
        if let Ok(lin) = self.lower_tf_lin(file, expr, locals) {
            return Some(TfLocal::Lin(lin));
        }
        let mut stack = HashSet::new();
        if let Ok(pred) = self.lower_tf_bool(file, expr, locals, &mut stack) {
            return Some(TfLocal::Pred(pred));
        }
        self.lower_tf_key_const(file, expr).map(TfLocal::Const)
    }

    // -------------------------------------------------------------------------
    // 10. First-Class TypeRefinement Seeding, Verification & Decidable Lowering
    // -------------------------------------------------------------------------

    pub(in crate::ty) fn eval_const_int_bound(
        &self,
        file: FileId,
        expr: ExprId,
    ) -> Option<num_bigint::BigInt> {
        let node = self.ast(file).expr(expr);
        if let Some(Value::Int(n)) = self.static_values.get(&node.span) {
            return Some(n.clone());
        }
        match &node.value {
            Expr::Literal(lit) => match super::literal(lit).ok()? {
                Value::Int(n) => Some(n),
                _ => None,
            },
            Expr::Unary { op, value } if op.value == "-" => {
                self.eval_const_int_bound(file, *value).map(|n| -n)
            }
            Expr::Path(path) => {
                let id = self.resolve(path.span)?;
                if let Some(Value::Int(n)) = self.static_constant_value(id) {
                    return Some(n.clone());
                }
                None
            }
            Expr::Binary { op, left, right } => {
                let l = self.eval_const_int_bound(file, *left)?;
                let r = self.eval_const_int_bound(file, *right)?;
                match op.value.as_str() {
                    "+" => Some(l + r),
                    "-" => Some(l - r),
                    "*" => Some(l * r),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    pub(in crate::ty) fn eval_const_f64_bound(&self, file: FileId, expr: ExprId) -> Option<f64> {
        let node = self.ast(file).expr(expr);
        if let Some(Value::F64(bits)) = self.static_values.get(&node.span) {
            return Some(f64::from_bits(*bits));
        }
        match &node.value {
            Expr::Literal(lit) => match super::literal(lit).ok()? {
                Value::F64(bits) => Some(f64::from_bits(bits)),
                _ => None,
            },
            Expr::Unary { op, value } if op.value == "-" => {
                self.eval_const_f64_bound(file, *value).map(|v| -v)
            }
            Expr::Path(path) => {
                let id = self.resolve(path.span)?;
                if let Some(Value::F64(bits)) = self.static_constant_value(id) {
                    return Some(f64::from_bits(*bits));
                }
                None
            }
            _ => None,
        }
    }

    pub(super) fn float_bound_to_atom(
        &self,
        env: &Env,
        dbm: &mut Dbm,
        bound: &super::FloatBound,
    ) -> Option<Atom> {
        match bound {
            super::FloatBound::Const(bits) => Some(Atom::KeyConst(KeyConst::F64(*bits))),
            super::FloatBound::Place(p) => {
                let a = Atom::Val(p.clone());
                dbm.ensure_atom(a.clone());
                Some(a)
            }
            super::FloatBound::Expr(file, expr) => {
                if let Some(v) = self.eval_const_f64_bound(*file, *expr) {
                    return Some(Atom::KeyConst(KeyConst::F64(v.to_bits())));
                }
                if *file == env.file
                    && let Some(place) = self.resolve_place(env, *expr)
                {
                    let a = Atom::Val(place);
                    dbm.ensure_atom(a.clone());
                    return Some(a);
                }
                None
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn bind_tf_pattern(
        &mut self,
        file: FileId,
        pat: &Pattern,
        rhs: ExprId,
        locals: &mut HashMap<DefinitionId, TfLocal>,
        type_bindings: &HashMap<DefinitionId, Ty>,
        stack: &mut HashSet<DefinitionId>,
        span: Span,
    ) -> Result<(), LowerError> {
        match pat {
            Pattern::Wildcard => Ok(()),
            Pattern::Binding(_, name) => {
                if let Some(id) = self.resolve(name.span) {
                    let val =
                        self.lower_tf_arg_with_types(file, rhs, locals, type_bindings, stack)?;
                    locals.insert(id, val);
                }
                Ok(())
            }
            Pattern::Tuple(elems) => {
                if let Expr::Tuple(exprs) = self.ast(file).expr(rhs).value.clone()
                    && exprs.len() == elems.len()
                {
                    for (sub_pat_id, sub_expr) in elems.iter().zip(exprs) {
                        let sub_pat = self.ast(file).pattern(*sub_pat_id).value.clone();
                        self.bind_tf_pattern(
                            file,
                            &sub_pat,
                            sub_expr,
                            locals,
                            type_bindings,
                            stack,
                            span,
                        )?;
                    }
                    return Ok(());
                }
                let val = self.lower_tf_arg_with_types(file, rhs, locals, type_bindings, stack)?;
                let TfLocal::Place(base_place) = val else {
                    return Err(LowerError {
                        span,
                        reason: "tuple destructuring binding is outside the decidable proof fragment",
                    });
                };
                for (i, sub_pat_id) in elems.iter().enumerate() {
                    let mut elem_place = base_place.clone();
                    elem_place.path.push(i.to_string());
                    self.bind_tf_place_pattern(file, *sub_pat_id, elem_place, locals, span)?;
                }
                Ok(())
            }
            Pattern::Record { fields, .. } => {
                if let Expr::Record {
                    fields: rhs_fields, ..
                } = self.ast(file).expr(rhs).value.clone()
                {
                    for f in fields {
                        if let Some(rf) = rhs_fields.iter().find(|rf| rf.name.value == f.name.value)
                            && let Some(val_expr) = rf.value
                        {
                            if let Some(sub_pat_id) = f.pattern {
                                let sub_pat = self.ast(file).pattern(sub_pat_id).value.clone();
                                self.bind_tf_pattern(
                                    file,
                                    &sub_pat,
                                    val_expr,
                                    locals,
                                    type_bindings,
                                    stack,
                                    span,
                                )?;
                            } else if let Some(id) = self.resolve(f.name.span) {
                                let val = self.lower_tf_arg_with_types(
                                    file,
                                    val_expr,
                                    locals,
                                    type_bindings,
                                    stack,
                                )?;
                                locals.insert(id, val);
                            }
                        }
                    }
                    return Ok(());
                }
                let val = self.lower_tf_arg_with_types(file, rhs, locals, type_bindings, stack)?;
                let TfLocal::Place(base_place) = val else {
                    return Err(LowerError {
                        span,
                        reason: "record destructuring binding is outside the decidable proof fragment",
                    });
                };
                for f in fields {
                    let mut field_place = base_place.clone();
                    field_place.path.push(f.name.value.clone());
                    if let Some(sub_pat_id) = f.pattern {
                        self.bind_tf_place_pattern(file, sub_pat_id, field_place, locals, span)?;
                    } else if let Some(id) = self.resolve(f.name.span) {
                        locals.insert(id, TfLocal::Place(field_place));
                    }
                }
                Ok(())
            }
            _ => Err(LowerError {
                span,
                reason: "destructuring binding is outside the decidable proof fragment",
            }),
        }
    }

    fn bind_tf_place_pattern(
        &self,
        file: FileId,
        pat_id: syntax::PatternId,
        place: ProofPlace,
        locals: &mut HashMap<DefinitionId, TfLocal>,
        span: Span,
    ) -> Result<(), LowerError> {
        match &self.ast(file).pattern(pat_id).value {
            Pattern::Wildcard => Ok(()),
            Pattern::Binding(_, name) => {
                if let Some(id) = self.resolve(name.span) {
                    locals.insert(id, TfLocal::Place(place));
                }
                Ok(())
            }
            Pattern::Tuple(elems) => {
                for (i, &sub) in elems.iter().enumerate() {
                    let mut sub_place = place.clone();
                    sub_place.path.push(i.to_string());
                    self.bind_tf_place_pattern(file, sub, sub_place, locals, span)?;
                }
                Ok(())
            }
            Pattern::Record { fields, .. } => {
                for f in fields {
                    let mut sub_place = place.clone();
                    sub_place.path.push(f.name.value.clone());
                    if let Some(sub_pat) = f.pattern {
                        self.bind_tf_place_pattern(file, sub_pat, sub_place, locals, span)?;
                    } else if let Some(id) = self.resolve(f.name.span) {
                        locals.insert(id, TfLocal::Place(sub_place));
                    }
                }
                Ok(())
            }
            _ => Err(LowerError {
                span,
                reason: "nested pattern binding is outside the decidable proof fragment",
            }),
        }
    }

    fn resolve_tf_quoted_ty(
        &mut self,
        file: FileId,
        quoted_ty: syntax::TypeId,
        type_bindings: &HashMap<DefinitionId, Ty>,
    ) -> Ty {
        if let Type::Named(path) = &self.ast(file).ty(quoted_ty).value
            && path.segments.len() == 1
            && path
                .segments
                .first()
                .is_some_and(|s| s.arguments.is_empty())
            && let Some(pid) = self.resolve(path.span)
            && let Some(bound) = type_bindings.get(&pid)
        {
            return self.normalize(bound);
        }
        let mut tenv = Env::new(file, self.hir.module_scope(file));
        tenv.phase = Phase::TypeEval;
        tenv.shadow = true;
        for (&pid, ty) in type_bindings {
            tenv.generics.insert(pid, GenericValue::Type(ty.clone()));
        }
        let resolved = self.type_expr(&mut tenv, quoted_ty);
        self.normalize(&resolved)
    }

    fn match_tf_type_pattern(
        &mut self,
        file: FileId,
        pat_ty: syntax::TypeId,
        actual_ty: &Ty,
        type_bindings: &mut HashMap<DefinitionId, Ty>,
    ) -> bool {
        let actual = self.normalize(actual_ty);
        let pat_node = self.ast(file).ty(pat_ty).value.clone();
        match pat_node {
            Type::PatternWildcard => true,
            Type::PatternBinding(name) => {
                if let Some(bid) = self.resolve(name.span) {
                    type_bindings.insert(bid, actual);
                }
                true
            }
            Type::TypeFn {
                any_params,
                params: pat_params,
                result: pat_res,
            } => match &actual {
                Ty::TypeFn {
                    params: act_params,
                    result: act_res,
                } => {
                    if !any_params && pat_params.len() != act_params.len() {
                        return false;
                    }
                    if !any_params {
                        for (&pp, ap) in pat_params.iter().zip(act_params.iter()) {
                            if !self.match_tf_type_pattern(file, pp, ap, type_bindings) {
                                return false;
                            }
                        }
                    }
                    self.match_tf_type_pattern(file, pat_res, act_res, type_bindings)
                }
                _ => false,
            },
            Type::Array(_, pat_elem) => match &actual.erased_base() {
                Ty::Array(elem) => {
                    self.match_tf_type_pattern(file, pat_elem, &elem.ty, type_bindings)
                }
                _ => false,
            },
            Type::Map(pat_k, _, pat_v) => match &actual.erased_base() {
                Ty::Map(k, v) => {
                    self.match_tf_type_pattern(file, pat_k, k, type_bindings)
                        && self.match_tf_type_pattern(file, pat_v, &v.ty, type_bindings)
                }
                _ => false,
            },
            Type::Tuple(pat_items) => match &actual.erased_base() {
                Ty::Tuple(act_items) if act_items.len() == pat_items.len() => pat_items
                    .iter()
                    .zip(act_items.iter())
                    .all(|(p, a)| self.match_tf_type_pattern(file, p.1, &a.ty, type_bindings)),
                _ => false,
            },
            Type::Record { fields, tail } => match &actual.erased_base() {
                Ty::Record(act_fields, _) => {
                    if tail.is_none() && fields.len() != act_fields.len() {
                        return false;
                    }
                    fields.iter().all(|f| {
                        act_fields.get(&f.name.value).is_some_and(|am| {
                            self.match_tf_type_pattern(file, f.ty, &am.ty, type_bindings)
                        })
                    })
                }
                _ => false,
            },
            Type::Option(pat_inner) => match &actual.erased_base() {
                Ty::Adt(adt)
                    if self.hir.std_type(adt.definition) == Some(lang_hir::StdType::Option) =>
                {
                    if let Some(GenericValue::Type(inner)) = adt.arguments.first() {
                        self.match_tf_type_pattern(file, pat_inner, inner, type_bindings)
                    } else {
                        false
                    }
                }
                _ => false,
            },
            Type::Result(pat_ok, pat_err) => match &actual.erased_base() {
                Ty::Adt(adt)
                    if self.hir.std_type(adt.definition) == Some(lang_hir::StdType::Result) =>
                {
                    if let (Some(GenericValue::Type(ok)), Some(GenericValue::Type(err))) =
                        (adt.arguments.first(), adt.arguments.get(1))
                    {
                        self.match_tf_type_pattern(file, pat_ok, ok, type_bindings)
                            && self.match_tf_type_pattern(file, pat_err, err, type_bindings)
                    } else {
                        false
                    }
                }
                _ => false,
            },
            Type::Named(path) => {
                let mut tenv = Env::new(file, self.hir.module_scope(file));
                tenv.phase = Phase::TypeEval;
                tenv.shadow = true;
                let resolved = self.type_expr(&mut tenv, pat_ty);
                let base = self.normalize(&resolved).erased_base();
                if base == Ty::Unknown {
                    return false;
                }
                match (&base, &actual.erased_base()) {
                    (Ty::Adt(pa), Ty::Adt(aa)) if pa.definition == aa.definition => {
                        let args = path
                            .segments
                            .last()
                            .map(|s| s.arguments.as_slice())
                            .unwrap_or(&[]);
                        if args.is_empty() {
                            return true;
                        }
                        args.iter().zip(aa.arguments.iter()).all(|(ga, av)| {
                            if let (syntax::GenericArg::Type(pty), GenericValue::Type(aty)) =
                                (ga, av)
                            {
                                self.match_tf_type_pattern(file, *pty, aty, type_bindings)
                            } else {
                                true
                            }
                        })
                    }
                    _ => actual.erased_base() == base,
                }
            }
            _ => {
                let mut tenv = Env::new(file, self.hir.module_scope(file));
                tenv.phase = Phase::TypeEval;
                tenv.shadow = true;
                let resolved = self.type_expr(&mut tenv, pat_ty);
                let base = self.normalize(&resolved).erased_base();
                base != Ty::Unknown && actual.erased_base() == base
            }
        }
    }

    fn lower_tf_closure_call(
        &mut self,
        cfile: FileId,
        cexpr: ExprId,
        call_args: &[TfLocal],
        type_bindings: &HashMap<DefinitionId, Ty>,
        stack: &mut HashSet<DefinitionId>,
        span: Span,
    ) -> Result<ProofPred<ProofAtom>, LowerError> {
        let Expr::Closure { params, body, .. } = self.ast(cfile).expr(cexpr).value.clone() else {
            return Err(LowerError {
                span,
                reason: "expected static predicate closure",
            });
        };
        let mut closure_locals = HashMap::new();
        for (param, arg) in params.iter().zip(call_args.iter()) {
            if let Some(pname) = &param.name
                && let Some(id) = self.resolve(pname.span)
            {
                let param_base = param.ty.map(|ty_id| {
                    let mut tenv = Env::new(cfile, self.hir.module_scope(cfile));
                    tenv.phase = Phase::TypeEval;
                    tenv.shadow = true;
                    let ty = self.type_expr(&mut tenv, ty_id);
                    self.normalize(&ty).erased_base()
                });
                let is_bool = param_base == Some(Ty::Bool);
                let is_f64 = param_base == Some(Ty::F64);
                let bound = match arg {
                    TfLocal::Place(p) if is_bool => TfLocal::Pred(ProofPred::Bool {
                        atom: ProofAtom::Val(p.clone()),
                        negated: false,
                    }),
                    TfLocal::Place(p) if is_f64 => TfLocal::FloatPlace(p.clone()),
                    other => other.clone(),
                };
                closure_locals.insert(id, bound);
            }
        }
        self.lower_tf_body_with_types(cfile, body, &closure_locals, type_bindings, stack)
    }

    pub(super) fn bound_expr_to_lin(
        &self,
        env: &Env,
        dbm: &mut Dbm,
        bound: &super::BoundExpr,
    ) -> Option<LinExpr<Atom>> {
        match bound {
            super::BoundExpr::Const(c) => Some(LinExpr::Const(*c)),
            super::BoundExpr::Place(p, off) => {
                let a = Atom::Val(p.clone());
                dbm.ensure_atom(a.clone());
                Some(LinExpr::Pos {
                    atom: a,
                    offset: *off,
                })
            }
            super::BoundExpr::Len(p, off) => {
                let a = Atom::Len(p.clone());
                dbm.ensure_atom(a.clone());
                Some(LinExpr::Pos {
                    atom: a,
                    offset: *off,
                })
            }
            super::BoundExpr::EntryVal(p, off) => {
                let a = Atom::EntryVal(p.clone());
                dbm.ensure_atom(a.clone());
                Some(LinExpr::Pos {
                    atom: a,
                    offset: *off,
                })
            }
            super::BoundExpr::EntryLen(p, off) => {
                let a = Atom::EntryLen(p.clone());
                dbm.ensure_atom(a.clone());
                Some(LinExpr::Pos {
                    atom: a,
                    offset: *off,
                })
            }
            super::BoundExpr::Expr(file, expr) if *file == env.file => {
                self.lower_proof_expr_to_lin(env, dbm, *expr)
            }
            super::BoundExpr::Expr(..) => None,
        }
    }

    pub(super) fn ty_contains_refinement(ty: &Ty) -> bool {
        match ty {
            Ty::Refined(..) | Ty::Literal(_) => true,
            Ty::Tuple(items) => items.iter().any(|m| Self::ty_contains_refinement(&m.ty)),
            Ty::Record(fields, _) => fields.values().any(|m| Self::ty_contains_refinement(&m.ty)),
            Ty::Draft(inner) => Self::ty_contains_refinement(inner),
            _ => false,
        }
    }

    pub(super) fn guard_arg_for_env(
        &self,
        env: &Env,
        file: FileId,
        opt: Option<ProofAstArg>,
    ) -> Option<ProofArgVal> {
        if file == env.file {
            Some(ast_arg_to_proof_val(opt))
        } else {
            match opt {
                Some(arg) => self.eval_mapped_guard_arg(file, arg, &HashMap::new()),
                None => Some(ProofArgVal::Const(0)),
            }
        }
    }

    fn bound_expr_to_check_operand(
        &self,
        bound: &super::BoundExpr,
    ) -> Result<super::CheckOperand, Code> {
        match bound {
            super::BoundExpr::Const(c) => Ok(super::CheckOperand::Const(*c)),
            super::BoundExpr::Place(p, off) => {
                if self.hir.is_erased_index(p.root) {
                    return Err(Code::E0817);
                }
                if p.path.is_empty() {
                    Ok(super::CheckOperand::Local(p.root, *off))
                } else {
                    Ok(super::CheckOperand::Place(p.clone(), *off))
                }
            }
            super::BoundExpr::Len(p, off) => {
                if self.hir.is_erased_index(p.root) {
                    return Err(Code::E0817);
                }
                if p.path.is_empty() {
                    Ok(super::CheckOperand::LenLocal(p.root, *off))
                } else {
                    Ok(super::CheckOperand::LenPlace(p.clone(), *off))
                }
            }
            super::BoundExpr::Expr(file, expr) => Ok(super::CheckOperand::Expr(*file, *expr)),
            super::BoundExpr::EntryVal(..) | super::BoundExpr::EntryLen(..) => Err(Code::E0364),
        }
    }

    pub(super) fn seed_ty_refinements(&mut self, env: &mut Env, place: &Place, ty: &Ty) {
        use num_traits::ToPrimitive;
        let norm = self.normalize(ty);
        match &norm {
            Ty::Literal(Value::Int(n)) => {
                if let Some(c) = n.to_i128() {
                    let a = Atom::Val(place.clone());
                    env.refinements.dbm.add_eq(a, Atom::Zero, c);
                }
            }
            Ty::Literal(Value::Bool(b)) => {
                env.refinements.dbm.add_bool(place.clone(), *b);
            }
            Ty::Refined(base, refs) => {
                self.seed_ty_refinements(env, place, base);
                for r in refs {
                    match r {
                        super::TypeRefinement::IntRange { lo, hi, inclusive } => {
                            let mut scratch = env.refinements.dbm.clone();
                            let subj = LinExpr::Pos {
                                atom: Atom::Val(place.clone()),
                                offset: 0,
                            };
                            scratch.ensure_atom(Atom::Val(place.clone()));
                            if let Some(lo_b) = lo
                                && let Some(lo_lin) =
                                    self.bound_expr_to_lin(env, &mut scratch, lo_b)
                                && let Some(pred) = LinExpr::compare("<=", lo_lin, subj.clone())
                            {
                                scratch.assume(&pred);
                            }
                            if let Some(hi_b) = hi
                                && let Some(hi_lin) =
                                    self.bound_expr_to_lin(env, &mut scratch, hi_b)
                                && let Some(pred) = LinExpr::compare(
                                    if *inclusive { "<=" } else { "<" },
                                    subj,
                                    hi_lin,
                                )
                            {
                                scratch.assume(&pred);
                            }
                            scratch.forget_temps();
                            env.refinements.dbm = scratch;
                        }
                        super::TypeRefinement::FloatRange { lo, hi, inclusive } => {
                            let mut scratch = env.refinements.dbm.clone();
                            let subj = Atom::Val(place.clone());
                            scratch.ensure_atom(subj.clone());
                            if let Some(lo_b) = lo
                                && let Some(rhs) = self.float_bound_to_atom(env, &mut scratch, lo_b)
                            {
                                scratch.assume(&ProofPred::FloatBound {
                                    atom: subj.clone(),
                                    constraint: super::dbm::FloatConstraint::Ge,
                                    rhs: Some(rhs),
                                    negated: false,
                                });
                            }
                            if let Some(hi_b) = hi
                                && let Some(rhs) = self.float_bound_to_atom(env, &mut scratch, hi_b)
                            {
                                scratch.assume(&ProofPred::FloatBound {
                                    atom: subj,
                                    constraint: if *inclusive {
                                        super::dbm::FloatConstraint::Le
                                    } else {
                                        super::dbm::FloatConstraint::Lt
                                    },
                                    rhs: Some(rhs),
                                    negated: false,
                                });
                            }
                            scratch.forget_temps();
                            env.refinements.dbm = scratch;
                        }
                        super::TypeRefinement::ArrayLen { lo, hi, inclusive } => {
                            let mut scratch = env.refinements.dbm.clone();
                            let len_atom = Atom::Len(place.clone());
                            scratch.ensure_atom(len_atom.clone());
                            scratch.add_le(Atom::Zero, len_atom.clone(), 0);
                            let subj = LinExpr::Pos {
                                atom: len_atom,
                                offset: 0,
                            };
                            if let Some(lo_b) = lo
                                && let Some(lo_lin) =
                                    self.bound_expr_to_lin(env, &mut scratch, lo_b)
                                && let Some(pred) = LinExpr::compare("<=", lo_lin, subj.clone())
                            {
                                scratch.assume(&pred);
                            }
                            if let Some(hi_b) = hi
                                && let Some(hi_lin) =
                                    self.bound_expr_to_lin(env, &mut scratch, hi_b)
                                && let Some(pred) = LinExpr::compare(
                                    if *inclusive { "<=" } else { "<" },
                                    subj,
                                    hi_lin,
                                )
                            {
                                scratch.assume(&pred);
                            }
                            scratch.forget_temps();
                            env.refinements.dbm = scratch;
                        }
                        super::TypeRefinement::SingletonExpr(bound) => {
                            let mut scratch = env.refinements.dbm.clone();
                            let subj = LinExpr::Pos {
                                atom: Atom::Val(place.clone()),
                                offset: 0,
                            };
                            scratch.ensure_atom(Atom::Val(place.clone()));
                            if let Some(rhs) = self.bound_expr_to_lin(env, &mut scratch, bound)
                                && let Some(pred) = LinExpr::compare("==", subj, rhs)
                            {
                                scratch.assume(&pred);
                            }
                            scratch.forget_temps();
                            env.refinements.dbm = scratch;
                        }
                        super::TypeRefinement::ValueUnion(members) => {
                            let mut scratch = env.refinements.dbm.clone();
                            let subj = LinExpr::Pos {
                                atom: Atom::Val(place.clone()),
                                offset: 0,
                            };
                            let mut disj = Vec::new();
                            for m in members {
                                match m {
                                    super::ValueUnionMember::Literal(Value::Int(n)) => {
                                        if let Some(c) = n.to_i128()
                                            && let Some(p) = LinExpr::compare(
                                                "==",
                                                subj.clone(),
                                                LinExpr::Const(c),
                                            )
                                        {
                                            disj.push(p);
                                        }
                                    }
                                    super::ValueUnionMember::IntRange { lo, hi, inclusive } => {
                                        let mut parts = Vec::new();
                                        if let Some(lo_b) = lo
                                            && let Some(lo_lin) =
                                                self.bound_expr_to_lin(env, &mut scratch, lo_b)
                                            && let Some(p) =
                                                LinExpr::compare("<=", lo_lin, subj.clone())
                                        {
                                            parts.push(p);
                                        }
                                        if let Some(hi_b) = hi
                                            && let Some(hi_lin) =
                                                self.bound_expr_to_lin(env, &mut scratch, hi_b)
                                            && let Some(p) = LinExpr::compare(
                                                if *inclusive { "<=" } else { "<" },
                                                subj.clone(),
                                                hi_lin,
                                            )
                                        {
                                            parts.push(p);
                                        }
                                        if !parts.is_empty() {
                                            disj.push(ProofPred::and(parts));
                                        }
                                    }
                                    _ => {}
                                }
                            }
                            if !disj.is_empty() && disj.len() == members.len() {
                                scratch.assume(&ProofPred::or(disj));
                                scratch.forget_temps();
                                env.refinements.dbm = scratch;
                            }
                        }
                        super::TypeRefinement::BoolSingleton { file, pred } => {
                            let mut scratch = env.refinements.dbm.clone();
                            let inner_pred = match pred {
                                super::BoolSingletonPred::Has { container, key } => {
                                    let prev_file = env.file;
                                    let mut eval_env = env.clone();
                                    eval_env.file = *file;
                                    let key_atom =
                                        self.key_expr_to_atom(&eval_env, &mut scratch, *key);
                                    let _ = prev_file;
                                    key_atom.map(|ka| ProofPred::Contains {
                                        container: Atom::Val(container.clone()),
                                        key: ka,
                                        negated: false,
                                    })
                                }
                                super::BoolSingletonPred::Expr(expr_id) => {
                                    let mut eval_env = env.clone();
                                    eval_env.file = *file;
                                    self.lower_expr_to_pred(&eval_env, &mut scratch, *expr_id)
                                }
                                super::BoolSingletonPred::Named { tf_id, value_args } => {
                                    let mut arg_vals = Vec::with_capacity(value_args.len());
                                    let mut ok = true;
                                    for opt in value_args {
                                        if let Some(v) = self.guard_arg_for_env(env, *file, *opt) {
                                            arg_vals.push(v);
                                        } else {
                                            ok = false;
                                            break;
                                        }
                                    }
                                    if ok {
                                        self.lower_and_instantiate_proof(
                                            env,
                                            &mut scratch,
                                            *tf_id,
                                            &arg_vals,
                                        )
                                        .ok()
                                        .flatten()
                                    } else {
                                        None
                                    }
                                }
                            };
                            if let Some(p) = inner_pred {
                                let b_true = ProofPred::Bool {
                                    atom: Atom::Val(place.clone()),
                                    negated: false,
                                };
                                let b_false = ProofPred::Bool {
                                    atom: Atom::Val(place.clone()),
                                    negated: true,
                                };
                                let not_p = p.negate();
                                let iff = ProofPred::or(vec![
                                    ProofPred::and(vec![b_true, p]),
                                    ProofPred::and(vec![b_false, not_p]),
                                ]);
                                scratch.assume(&iff);
                                scratch.forget_temps();
                                env.refinements.dbm = scratch;
                            }
                        }
                        super::TypeRefinement::NamedGuard {
                            tf_id,
                            file,
                            value_args,
                            ..
                        } => {
                            let mut arg_vals = Vec::with_capacity(1 + value_args.len());
                            arg_vals.push(ProofArgVal::Place(place.clone()));
                            let mut ok = true;
                            for opt in value_args {
                                if let Some(v) = self.guard_arg_for_env(env, *file, *opt) {
                                    arg_vals.push(v);
                                } else {
                                    ok = false;
                                    break;
                                }
                            }
                            if ok {
                                let mut scratch = env.refinements.dbm.clone();
                                if let Ok(Some(pred)) = self.lower_and_instantiate_proof(
                                    env,
                                    &mut scratch,
                                    *tf_id,
                                    &arg_vals,
                                ) {
                                    scratch.assume(&pred);
                                    scratch.forget_temps();
                                    env.refinements.dbm = scratch;
                                }
                            }
                        }
                        super::TypeRefinement::ExprGuard { file, expr, .. } => {
                            let prev_file = std::mem::replace(&mut env.file, *file);
                            self.relate_proofs(env, *expr, true);
                            env.file = prev_file;
                        }
                    }
                }
            }
            Ty::Tuple(items) => {
                for (idx, member) in items.iter().enumerate() {
                    if Self::ty_contains_refinement(&member.ty) {
                        let mut sub = place.clone();
                        sub.path.push(idx.to_string());
                        self.seed_ty_refinements(env, &sub, &member.ty);
                    }
                }
            }
            Ty::Record(fields, _) => {
                for (name, member) in fields {
                    if Self::ty_contains_refinement(&member.ty) {
                        let mut sub = place.clone();
                        sub.path.push(name.clone());
                        self.seed_ty_refinements(env, &sub, &member.ty);
                    }
                }
            }
            _ => {}
        }
    }

    pub(super) fn verify_expr_predicate(
        &mut self,
        env: &mut Env,
        pred_expr: ExprId,
        report_span: Span,
        guard_span: Span,
        msg_prefix: &str,
    ) {
        if env.shadow || env.refinements.dbm.unsat {
            return;
        }
        let mut scratch = env.refinements.dbm.clone();
        if let Some(pred) = self.lower_expr_to_pred(env, &mut scratch, pred_expr)
            && !scratch.entails(&pred)
        {
            let mut diag = Diagnostic::error(Code::E0323, report_span, msg_prefix.to_owned());
            if !self.hir.is_stdlib_file(guard_span.file) {
                diag = diag.with_label(guard_span, "required by this refinement predicate");
            }
            self.attach_proof_failure_notes(&mut diag, &scratch, &pred);
            self.diagnostics.push(diag);
        }
    }

    pub(super) fn verify_ty_refinements(
        &mut self,
        env: &mut Env,
        expr: ExprId,
        expected_ty: &Ty,
        report_span: Span,
        msg_prefix: &str,
    ) {
        self.verify_ty_refinements_with_code(
            env,
            expr,
            expected_ty,
            report_span,
            msg_prefix,
            Code::E0323,
        );
    }

    pub(super) fn verify_ty_refinements_with_code(
        &mut self,
        env: &mut Env,
        expr: ExprId,
        expected_ty: &Ty,
        report_span: Span,
        msg_prefix: &str,
        failure_code: Code,
    ) {
        use num_traits::ToPrimitive;
        if env.shadow || env.refinements.dbm.unsat {
            return;
        }
        let norm = self.normalize(expected_ty);
        match &norm {
            Ty::Literal(expected_val) => {
                let expr_span = self.ast(env.file).expr(expr).span;
                if let Some(actual_val) = self.static_values.get(&expr_span) {
                    if actual_val != expected_val {
                        self.error(
                            failure_code,
                            report_span,
                            format!(
                                "{msg_prefix}: expected literal {}, got {}",
                                super::render(expected_val),
                                super::render(actual_val)
                            ),
                        );
                    }
                    return;
                }
                if let Expr::Literal(lit) = &self.ast(env.file).expr(expr).value
                    && let Ok(actual_val) = super::literal(lit)
                {
                    if &actual_val != expected_val {
                        self.error(
                            failure_code,
                            report_span,
                            format!(
                                "{msg_prefix}: expected literal {}, got {}",
                                super::render(expected_val),
                                super::render(&actual_val)
                            ),
                        );
                    }
                    return;
                }
                if let Value::Int(n) = expected_val
                    && let Some(c) = n.to_i128()
                {
                    let mut scratch = env.refinements.dbm.clone();
                    let a = self.expr_to_atom(env, &mut scratch, expr);
                    let goal = ProofPred::diff_eq(Some(a), None, c);
                    if !scratch.entails(&goal) {
                        let mut diag = Diagnostic::error(
                            failure_code,
                            report_span,
                            format!("{msg_prefix}: value is not proved equal to {c}"),
                        );
                        self.attach_proof_failure_notes(&mut diag, &scratch, &goal);
                        self.diagnostics.push(diag);
                    }
                    return;
                }
                if let Some(actual_ty) = self.types.get(&expr_span)
                    && matches!(self.normalize(actual_ty), Ty::Literal(v) if &v == expected_val)
                {
                    return;
                }
                self.error(
                    failure_code,
                    report_span,
                    format!(
                        "{msg_prefix}: value is not statically proved equal to {}",
                        super::render(expected_val)
                    ),
                );
            }
            Ty::Refined(base, refs) => {
                self.verify_ty_refinements_with_code(
                    env,
                    expr,
                    base,
                    report_span,
                    msg_prefix,
                    failure_code,
                );
                for r in refs {
                    match r {
                        super::TypeRefinement::IntRange { lo, hi, inclusive } => {
                            let mut scratch = env.refinements.dbm.clone();
                            let val_atom = self.expr_to_atom(env, &mut scratch, expr);
                            let subj = LinExpr::Pos {
                                atom: val_atom,
                                offset: 0,
                            };
                            let mut goals = Vec::new();
                            if let Some(lo_b) = lo
                                && let Some(lo_lin) =
                                    self.bound_expr_to_lin(env, &mut scratch, lo_b)
                                && let Some(p) = LinExpr::compare("<=", lo_lin, subj.clone())
                            {
                                goals.push(p);
                            }
                            if let Some(hi_b) = hi
                                && let Some(hi_lin) =
                                    self.bound_expr_to_lin(env, &mut scratch, hi_b)
                                && let Some(p) = LinExpr::compare(
                                    if *inclusive { "<=" } else { "<" },
                                    subj,
                                    hi_lin,
                                )
                            {
                                goals.push(p);
                            }
                            if !goals.is_empty() {
                                let goal = ProofPred::and(goals);
                                if !scratch.entails(&goal) {
                                    let mut diag = Diagnostic::error(
                                        failure_code,
                                        report_span,
                                        format!("{msg_prefix} '{}'", norm.display(self.hir)),
                                    );
                                    self.attach_proof_failure_notes(&mut diag, &scratch, &goal);
                                    self.diagnostics.push(diag);
                                }
                            }
                        }
                        super::TypeRefinement::FloatRange { lo, hi, inclusive } => {
                            let mut scratch = env.refinements.dbm.clone();
                            let val_atom = self.expr_to_atom(env, &mut scratch, expr);
                            let mut goals = Vec::new();
                            if let Some(lo_b) = lo
                                && let Some(rhs) = self.float_bound_to_atom(env, &mut scratch, lo_b)
                            {
                                goals.push(ProofPred::FloatBound {
                                    atom: val_atom.clone(),
                                    constraint: super::dbm::FloatConstraint::Ge,
                                    rhs: Some(rhs),
                                    negated: false,
                                });
                            }
                            if let Some(hi_b) = hi
                                && let Some(rhs) = self.float_bound_to_atom(env, &mut scratch, hi_b)
                            {
                                goals.push(ProofPred::FloatBound {
                                    atom: val_atom,
                                    constraint: if *inclusive {
                                        super::dbm::FloatConstraint::Le
                                    } else {
                                        super::dbm::FloatConstraint::Lt
                                    },
                                    rhs: Some(rhs),
                                    negated: false,
                                });
                            }
                            if !goals.is_empty() {
                                let goal = ProofPred::and(goals);
                                if !scratch.entails(&goal) {
                                    let mut diag = Diagnostic::error(
                                        failure_code,
                                        report_span,
                                        format!("{msg_prefix} '{}'", norm.display(self.hir)),
                                    );
                                    self.attach_proof_failure_notes(&mut diag, &scratch, &goal);
                                    self.diagnostics.push(diag);
                                }
                            }
                        }
                        super::TypeRefinement::ArrayLen { lo, hi, inclusive } => {
                            let mut scratch = env.refinements.dbm.clone();
                            let len_atom = scratch.fresh_temp();
                            self.constrain_len_expr(env, &mut scratch, &len_atom, expr);
                            let subj = LinExpr::Pos {
                                atom: len_atom,
                                offset: 0,
                            };
                            let mut goals = Vec::new();
                            if let Some(lo_b) = lo
                                && let Some(lo_lin) =
                                    self.bound_expr_to_lin(env, &mut scratch, lo_b)
                                && let Some(p) = LinExpr::compare("<=", lo_lin, subj.clone())
                            {
                                goals.push(p);
                            }
                            if let Some(hi_b) = hi
                                && let Some(hi_lin) =
                                    self.bound_expr_to_lin(env, &mut scratch, hi_b)
                                && let Some(p) = LinExpr::compare(
                                    if *inclusive { "<=" } else { "<" },
                                    subj,
                                    hi_lin,
                                )
                            {
                                goals.push(p);
                            }
                            if !goals.is_empty() {
                                let goal = ProofPred::and(goals);
                                if !scratch.entails(&goal) {
                                    let mut diag = Diagnostic::error(
                                        failure_code,
                                        report_span,
                                        format!(
                                            "{msg_prefix}: array length does not satisfy '{}'",
                                            norm.display(self.hir)
                                        ),
                                    );
                                    self.attach_proof_failure_notes(&mut diag, &scratch, &goal);
                                    self.diagnostics.push(diag);
                                }
                            }
                        }
                        super::TypeRefinement::ValueUnion(members) => {
                            let expr_span = self.ast(env.file).expr(expr).span;
                            // Fast path: literal value directly in the union.
                            let lit_val =
                                self.static_values.get(&expr_span).cloned().or_else(|| {
                                    if let Expr::Literal(lit) = &self.ast(env.file).expr(expr).value
                                    {
                                        super::literal(lit).ok()
                                    } else {
                                        None
                                    }
                                });
                            if let Some(val) = lit_val {
                                let matched = members.iter().any(|m| match m {
                                    super::ValueUnionMember::Literal(lv) => lv == &val,
                                    super::ValueUnionMember::IntRange { lo, hi, inclusive } => {
                                        let Value::Int(n) = &val else { return false };
                                        let Some(v) = n.to_i128() else { return false };
                                        let lo_ok = match lo {
                                            Some(super::BoundExpr::Const(l)) => v >= *l,
                                            None => true,
                                            _ => false,
                                        };
                                        let hi_ok = match hi {
                                            Some(super::BoundExpr::Const(h)) => {
                                                if *inclusive {
                                                    v <= *h
                                                } else {
                                                    v < *h
                                                }
                                            }
                                            None => true,
                                            _ => false,
                                        };
                                        lo_ok && hi_ok
                                    }
                                });
                                if !matched {
                                    self.error(
                                        failure_code,
                                        report_span,
                                        format!(
                                            "{msg_prefix}: literal {} is not in '{}'",
                                            super::render(&val),
                                            norm.display(self.hir)
                                        ),
                                    );
                                }
                                continue;
                            }
                            if let Some(actual_ty) = self.types.get(&expr_span)
                                && self.normalize(actual_ty) == norm
                            {
                                continue;
                            }
                            // Integer range/literal union via DBM.
                            if **base == Ty::Int {
                                let mut scratch = env.refinements.dbm.clone();
                                let val_atom = self.expr_to_atom(env, &mut scratch, expr);
                                let subj = LinExpr::Pos {
                                    atom: val_atom,
                                    offset: 0,
                                };
                                let mut disj = Vec::new();
                                for m in members {
                                    match m {
                                        super::ValueUnionMember::Literal(Value::Int(n)) => {
                                            if let Some(c) = n.to_i128()
                                                && let Some(p) = LinExpr::compare(
                                                    "==",
                                                    subj.clone(),
                                                    LinExpr::Const(c),
                                                )
                                            {
                                                disj.push(p);
                                            }
                                        }
                                        super::ValueUnionMember::IntRange { lo, hi, inclusive } => {
                                            let mut parts = Vec::new();
                                            if let Some(lo_b) = lo
                                                && let Some(lo_lin) =
                                                    self.bound_expr_to_lin(env, &mut scratch, lo_b)
                                                && let Some(p) =
                                                    LinExpr::compare("<=", lo_lin, subj.clone())
                                            {
                                                parts.push(p);
                                            }
                                            if let Some(hi_b) = hi
                                                && let Some(hi_lin) =
                                                    self.bound_expr_to_lin(env, &mut scratch, hi_b)
                                                && let Some(p) = LinExpr::compare(
                                                    if *inclusive { "<=" } else { "<" },
                                                    subj.clone(),
                                                    hi_lin,
                                                )
                                            {
                                                parts.push(p);
                                            }
                                            if !parts.is_empty() {
                                                disj.push(ProofPred::and(parts));
                                            }
                                        }
                                        _ => {}
                                    }
                                }
                                if !disj.is_empty() {
                                    let goal = ProofPred::or(disj);
                                    if !scratch.entails(&goal) {
                                        let mut diag = Diagnostic::error(
                                            failure_code,
                                            report_span,
                                            format!("{msg_prefix} '{}'", norm.display(self.hir)),
                                        );
                                        self.attach_proof_failure_notes(&mut diag, &scratch, &goal);
                                        self.diagnostics.push(diag);
                                    }
                                    continue;
                                }
                            }
                            self.error(
                                failure_code,
                                report_span,
                                format!(
                                    "{msg_prefix}: value is not statically proved in '{}'",
                                    norm.display(self.hir)
                                ),
                            );
                        }
                        super::TypeRefinement::SingletonExpr(bound) => {
                            let mut scratch = env.refinements.dbm.clone();
                            let val_atom = self.expr_to_atom(env, &mut scratch, expr);
                            let subj = LinExpr::Pos {
                                atom: val_atom,
                                offset: 0,
                            };
                            if let Some(rhs) = self.bound_expr_to_lin(env, &mut scratch, bound)
                                && let Some(goal) = LinExpr::compare("==", subj, rhs)
                                && !scratch.entails(&goal)
                            {
                                let mut diag = Diagnostic::error(
                                    failure_code,
                                    report_span,
                                    format!(
                                        "{msg_prefix}: value is not proved equal to '{}'",
                                        norm.display(self.hir)
                                    ),
                                );
                                self.attach_proof_failure_notes(&mut diag, &scratch, &goal);
                                self.diagnostics.push(diag);
                            }
                        }
                        super::TypeRefinement::BoolSingleton { file, pred } => {
                            let mut scratch = env.refinements.dbm.clone();
                            let expected_pred = match pred {
                                super::BoolSingletonPred::Has { container, key } => {
                                    let mut eval_env = env.clone();
                                    eval_env.file = *file;
                                    self.key_expr_to_atom(&eval_env, &mut scratch, *key)
                                        .map(|ka| ProofPred::Contains {
                                            container: Atom::Val(container.clone()),
                                            key: ka,
                                            negated: false,
                                        })
                                }
                                super::BoolSingletonPred::Expr(expr_id) => {
                                    let mut eval_env = env.clone();
                                    eval_env.file = *file;
                                    self.lower_expr_to_pred(&eval_env, &mut scratch, *expr_id)
                                }
                                super::BoolSingletonPred::Named { tf_id, value_args } => {
                                    let mut arg_vals = Vec::with_capacity(value_args.len());
                                    let mut ok = true;
                                    for opt in value_args {
                                        if let Some(v) = self.guard_arg_for_env(env, *file, *opt) {
                                            arg_vals.push(v);
                                        } else {
                                            ok = false;
                                            break;
                                        }
                                    }
                                    if ok {
                                        self.lower_and_instantiate_proof(
                                            env,
                                            &mut scratch,
                                            *tf_id,
                                            &arg_vals,
                                        )
                                        .ok()
                                        .flatten()
                                    } else {
                                        None
                                    }
                                }
                            };
                            if let Some(p) = expected_pred
                                && let Some(actual_pred) =
                                    self.lower_expr_to_pred(env, &mut scratch, expr)
                            {
                                let not_p = p.negate();
                                let not_actual = actual_pred.negate();
                                let goal = ProofPred::or(vec![
                                    ProofPred::and(vec![actual_pred, p]),
                                    ProofPred::and(vec![not_actual, not_p]),
                                ]);
                                if !scratch.entails(&goal) {
                                    let mut diag = Diagnostic::error(
                                        failure_code,
                                        report_span,
                                        format!("{msg_prefix} '{}'", norm.display(self.hir)),
                                    );
                                    self.attach_proof_failure_notes(&mut diag, &scratch, &goal);
                                    self.diagnostics.push(diag);
                                }
                            }
                        }
                        super::TypeRefinement::NamedGuard {
                            tf_id,
                            file,
                            value_args,
                            span,
                            ..
                        } => {
                            let mut arg_vals = Vec::with_capacity(1 + value_args.len());
                            arg_vals.push(ProofArgVal::Expr(expr));
                            let mut ok = true;
                            for opt in value_args {
                                if let Some(v) = self.guard_arg_for_env(env, *file, *opt) {
                                    arg_vals.push(v);
                                } else {
                                    ok = false;
                                    break;
                                }
                            }
                            if ok {
                                let mut scratch = env.refinements.dbm.clone();
                                self.verify_proof_obligation_with_scratch_code(
                                    env,
                                    &mut scratch,
                                    *tf_id,
                                    &arg_vals,
                                    report_span,
                                    *span,
                                    msg_prefix,
                                    failure_code,
                                );
                            }
                        }
                        super::TypeRefinement::ExprGuard {
                            file,
                            expr: pred_expr,
                            span,
                        } => {
                            let prev_file = std::mem::replace(&mut env.file, *file);
                            self.verify_expr_predicate(
                                env,
                                *pred_expr,
                                report_span,
                                *span,
                                msg_prefix,
                            );
                            env.file = prev_file;
                        }
                    }
                }
            }
            Ty::Tuple(expected_items) => {
                if let Expr::Tuple(expr_items) = self.ast(env.file).expr(expr).value.clone() {
                    for (item_expr, expected_member) in expr_items.iter().zip(expected_items) {
                        if Self::ty_contains_refinement(&expected_member.ty) {
                            let item_span = self.ast(env.file).expr(*item_expr).span;
                            self.verify_ty_refinements_with_code(
                                env,
                                *item_expr,
                                &expected_member.ty,
                                item_span,
                                msg_prefix,
                                failure_code,
                            );
                        }
                    }
                }
            }
            Ty::Record(expected_fields, _) => {
                if let Expr::Record { fields, .. } = self.ast(env.file).expr(expr).value.clone() {
                    for field in &fields {
                        if let Some(val_expr) = field.value
                            && let Some(expected_member) = expected_fields.get(&field.name.value)
                            && Self::ty_contains_refinement(&expected_member.ty)
                        {
                            let val_span = self.ast(env.file).expr(val_expr).span;
                            self.verify_ty_refinements_with_code(
                                env,
                                val_expr,
                                &expected_member.ty,
                                val_span,
                                msg_prefix,
                                failure_code,
                            );
                        }
                    }
                }
            }
            _ => {}
        }
    }

    pub(super) fn lower_ty_to_decidable_check(
        &mut self,
        env: &Env,
        ty: &Ty,
        span: Span,
    ) -> Result<super::DecidableCheck, Code> {
        let _ = span;
        let norm = self.normalize(ty);
        match &norm {
            Ty::Literal(v) => Ok(super::DecidableCheck::EqLit(v.clone())),
            Ty::Refined(base, refs) => {
                let mut checks = Vec::new();
                if matches!(
                    base.as_ref(),
                    Ty::Literal(_) | Ty::Refined(..) | Ty::Array(_)
                ) {
                    checks.push(self.lower_ty_to_decidable_check(env, base, span)?);
                }
                for r in refs {
                    match r {
                        super::TypeRefinement::IntRange { lo, hi, inclusive } => {
                            if let Some(lo_b) = lo {
                                checks.push(super::DecidableCheck::IntGe(
                                    self.bound_expr_to_check_operand(lo_b)?,
                                ));
                            }
                            if let Some(hi_b) = hi {
                                let op = self.bound_expr_to_check_operand(hi_b)?;
                                checks.push(if *inclusive {
                                    super::DecidableCheck::IntLe(op)
                                } else {
                                    super::DecidableCheck::IntLt(op)
                                });
                            }
                        }
                        super::TypeRefinement::FloatRange { lo, hi, inclusive } => {
                            if let Some(lo_b) = lo {
                                let super::FloatBound::Const(bits) = lo_b else {
                                    return Err(Code::E0364);
                                };
                                checks.push(super::DecidableCheck::FloatGe(*bits));
                            }
                            if let Some(hi_b) = hi {
                                let super::FloatBound::Const(bits) = hi_b else {
                                    return Err(Code::E0364);
                                };
                                checks.push(if *inclusive {
                                    super::DecidableCheck::FloatLe(*bits)
                                } else {
                                    super::DecidableCheck::FloatLt(*bits)
                                });
                            }
                        }
                        super::TypeRefinement::ArrayLen { lo, hi, inclusive } => {
                            if lo == hi
                                && *inclusive
                                && let Some(exact) = lo
                            {
                                checks.push(super::DecidableCheck::LenEq(
                                    self.bound_expr_to_check_operand(exact)?,
                                ));
                            } else {
                                if let Some(lo_b) = lo {
                                    checks.push(super::DecidableCheck::LenGe(
                                        self.bound_expr_to_check_operand(lo_b)?,
                                    ));
                                }
                                if let Some(hi_b) = hi {
                                    let op = self.bound_expr_to_check_operand(hi_b)?;
                                    checks.push(if *inclusive {
                                        super::DecidableCheck::LenLe(op)
                                    } else {
                                        super::DecidableCheck::LenLt(op)
                                    });
                                }
                            }
                        }
                        super::TypeRefinement::ValueUnion(members) => {
                            let mut disj = Vec::new();
                            for m in members {
                                match m {
                                    super::ValueUnionMember::Literal(v) => {
                                        disj.push(super::DecidableCheck::EqLit(v.clone()));
                                    }
                                    super::ValueUnionMember::IntRange { lo, hi, inclusive } => {
                                        let mut parts = Vec::new();
                                        if let Some(lo_b) = lo {
                                            parts.push(super::DecidableCheck::IntGe(
                                                self.bound_expr_to_check_operand(lo_b)?,
                                            ));
                                        }
                                        if let Some(hi_b) = hi {
                                            let op = self.bound_expr_to_check_operand(hi_b)?;
                                            parts.push(if *inclusive {
                                                super::DecidableCheck::IntLe(op)
                                            } else {
                                                super::DecidableCheck::IntLt(op)
                                            });
                                        }
                                        disj.push(super::DecidableCheck::And(parts));
                                    }
                                }
                            }
                            checks.push(super::DecidableCheck::Or(disj));
                        }
                        super::TypeRefinement::NamedGuard {
                            tf_id,
                            file,
                            value_args,
                            ..
                        } => {
                            checks.push(self.lower_named_guard_to_decidable_check(
                                env, *tf_id, *file, value_args,
                            )?);
                        }
                        _ => return Err(Code::E0364),
                    }
                }
                Ok(if checks.len() == 1 {
                    checks.pop().unwrap_or(super::DecidableCheck::True)
                } else {
                    super::DecidableCheck::And(checks)
                })
            }
            Ty::Array(item)
                if matches!(self.normalize(&item.ty), Ty::Refined(..) | Ty::Literal(_)) =>
            {
                Err(Code::E0364)
            }
            Ty::Adt(adt)
                if matches!(adt.kind, super::AdtKind::Nominal | super::AdtKind::Opaque) =>
            {
                if !adt.is_transparent_in(self.hir, env.effective_scope()) {
                    return Err(Code::E0364);
                }
                let mut checks = Vec::new();
                if let Some(rep) = self.representation(env, adt) {
                    let rep_check = self.lower_ty_to_decidable_check(env, &rep, span)?;
                    if !matches!(rep_check, super::DecidableCheck::True) {
                        checks.push(rep_check);
                    }
                }
                let def = self.hir.definition(adt.definition);
                if let Some(stmt) = def.stmt {
                    let def_file = def.name.span.file;
                    let guards = match &self.ast(def_file).stmt(stmt).value.kind {
                        StmtKind::Type(decl) => decl.guards.clone(),
                        _ => Vec::new(),
                    };
                    for g in &guards {
                        let Some(tf_id) = self.hir.resolve_static_proof_guard(g) else {
                            return Err(Code::E0364);
                        };
                        let angle_args = g
                            .segments
                            .last()
                            .map(|s| s.arguments.as_slice())
                            .unwrap_or(&[]);
                        let value_args = self
                            .extract_static_proof_angle_args(def_file, tf_id, angle_args)
                            .unwrap_or_default();
                        checks.push(self.lower_named_guard_to_decidable_check(
                            env,
                            tf_id,
                            def_file,
                            &value_args,
                        )?);
                    }
                }
                Ok(match checks.len() {
                    0 => super::DecidableCheck::True,
                    1 => checks.pop().unwrap_or(super::DecidableCheck::True),
                    _ => super::DecidableCheck::And(checks),
                })
            }
            _ => Ok(super::DecidableCheck::True),
        }
    }

    fn lower_named_guard_to_decidable_check(
        &mut self,
        env: &Env,
        tf_id: DefinitionId,
        file: FileId,
        value_args: &[Option<ProofAstArg>],
    ) -> Result<super::DecidableCheck, Code> {
        let sentinel = Place {
            root: tf_id,
            path: vec!["$subject".into()],
        };
        let mut arg_vals = Vec::with_capacity(1 + value_args.len());
        arg_vals.push(ProofArgVal::Place(sentinel.clone()));
        for opt in value_args {
            let Some(v) = self.guard_arg_for_env(env, file, *opt) else {
                return Err(Code::E0364);
            };
            arg_vals.push(v);
        }
        let mut scratch = Dbm::new();
        let Ok(Some(pred)) = self.lower_and_instantiate_proof(env, &mut scratch, tf_id, &arg_vals)
        else {
            return Err(Code::E0364);
        };
        self.atom_pred_to_decidable_check(&scratch, &pred, &sentinel)
    }

    fn atom_to_check_operand(
        &self,
        scratch: &Dbm,
        atom: &Option<Atom>,
        offset: i128,
        sentinel: &Place,
    ) -> Result<super::CheckOperand, Code> {
        match atom {
            None | Some(Atom::Zero) => Ok(super::CheckOperand::Const(offset)),
            Some(Atom::KeyConst(KeyConst::Int(c))) => Ok(super::CheckOperand::Const(
                c.checked_add(offset).ok_or(Code::E0364)?,
            )),
            Some(a @ Atom::Temp(_)) => {
                if let Some(c) = scratch.exact(a) {
                    Ok(super::CheckOperand::Const(
                        c.checked_add(offset).ok_or(Code::E0364)?,
                    ))
                } else {
                    Err(Code::E0364)
                }
            }
            Some(Atom::Val(p)) if p != sentinel => {
                if self.hir.is_erased_index(p.root) {
                    return Err(Code::E0817);
                }
                if p.path.is_empty() {
                    Ok(super::CheckOperand::Local(p.root, offset))
                } else {
                    Ok(super::CheckOperand::Place(p.clone(), offset))
                }
            }
            Some(Atom::Len(p)) if p != sentinel => {
                if self.hir.is_erased_index(p.root) {
                    return Err(Code::E0817);
                }
                if p.path.is_empty() {
                    Ok(super::CheckOperand::LenLocal(p.root, offset))
                } else {
                    Ok(super::CheckOperand::LenPlace(p.clone(), offset))
                }
            }
            _ => Err(Code::E0364),
        }
    }

    fn atom_pred_to_decidable_check(
        &self,
        scratch: &Dbm,
        pred: &ProofPred<Atom>,
        sentinel: &Place,
    ) -> Result<super::DecidableCheck, Code> {
        let is_subj_val = |a: &Option<Atom>| matches!(a, Some(Atom::Val(p)) if p == sentinel);
        let is_subj_len = |a: &Option<Atom>| matches!(a, Some(Atom::Len(p)) if p == sentinel);
        match pred {
            ProofPred::True => Ok(super::DecidableCheck::True),
            ProofPred::False => Ok(super::DecidableCheck::False),
            ProofPred::And(ps) => {
                let mut out = Vec::with_capacity(ps.len());
                for p in ps {
                    out.push(self.atom_pred_to_decidable_check(scratch, p, sentinel)?);
                }
                Ok(super::DecidableCheck::And(out))
            }
            ProofPred::Or(ps) => {
                let mut out = Vec::with_capacity(ps.len());
                for p in ps {
                    out.push(self.atom_pred_to_decidable_check(scratch, p, sentinel)?);
                }
                Ok(super::DecidableCheck::Or(out))
            }
            ProofPred::DiffLe { lhs, rhs, bound } => {
                if is_subj_val(lhs) && !is_subj_val(rhs) {
                    let op = self.atom_to_check_operand(scratch, rhs, *bound, sentinel)?;
                    Ok(super::DecidableCheck::IntLe(op))
                } else if is_subj_val(rhs) && !is_subj_val(lhs) {
                    let neg_bound = bound.checked_neg().ok_or(Code::E0364)?;
                    let op = self.atom_to_check_operand(scratch, lhs, neg_bound, sentinel)?;
                    Ok(super::DecidableCheck::IntGe(op))
                } else if is_subj_len(lhs) && !is_subj_len(rhs) {
                    let op = self.atom_to_check_operand(scratch, rhs, *bound, sentinel)?;
                    Ok(super::DecidableCheck::LenLe(op))
                } else if is_subj_len(rhs) && !is_subj_len(lhs) {
                    let neg_bound = bound.checked_neg().ok_or(Code::E0364)?;
                    let op = self.atom_to_check_operand(scratch, lhs, neg_bound, sentinel)?;
                    Ok(super::DecidableCheck::LenGe(op))
                } else {
                    Err(Code::E0364)
                }
            }
            ProofPred::DiffNe { lhs, rhs, offset } => {
                if is_subj_val(lhs) && !is_subj_val(rhs) {
                    let op = self.atom_to_check_operand(scratch, rhs, *offset, sentinel)?;
                    Ok(super::DecidableCheck::Not(Box::new(
                        super::DecidableCheck::IntEq(op),
                    )))
                } else if is_subj_val(rhs) && !is_subj_val(lhs) {
                    let neg_off = offset.checked_neg().ok_or(Code::E0364)?;
                    let op = self.atom_to_check_operand(scratch, lhs, neg_off, sentinel)?;
                    Ok(super::DecidableCheck::Not(Box::new(
                        super::DecidableCheck::IntEq(op),
                    )))
                } else if is_subj_len(lhs) && !is_subj_len(rhs) {
                    let op = self.atom_to_check_operand(scratch, rhs, *offset, sentinel)?;
                    Ok(super::DecidableCheck::Not(Box::new(
                        super::DecidableCheck::LenEq(op),
                    )))
                } else if is_subj_len(rhs) && !is_subj_len(lhs) {
                    let neg_off = offset.checked_neg().ok_or(Code::E0364)?;
                    let op = self.atom_to_check_operand(scratch, lhs, neg_off, sentinel)?;
                    Ok(super::DecidableCheck::Not(Box::new(
                        super::DecidableCheck::LenEq(op),
                    )))
                } else {
                    Err(Code::E0364)
                }
            }
            ProofPred::FloatBound {
                atom: Atom::Val(p),
                constraint,
                rhs,
                negated,
            } if p == sentinel => {
                let base = match constraint {
                    super::dbm::FloatConstraint::Finite => super::DecidableCheck::FloatFinite,
                    super::dbm::FloatConstraint::NonNaN => super::DecidableCheck::FloatNotNan,
                    super::dbm::FloatConstraint::NonZero => super::DecidableCheck::Not(Box::new(
                        super::DecidableCheck::EqLit(Value::F64(0.0_f64.to_bits())),
                    )),
                    super::dbm::FloatConstraint::Ge => {
                        let Some(Atom::KeyConst(KeyConst::F64(bits))) = rhs else {
                            return Err(Code::E0364);
                        };
                        super::DecidableCheck::FloatGe(*bits)
                    }
                    super::dbm::FloatConstraint::Gt => {
                        let Some(Atom::KeyConst(KeyConst::F64(bits))) = rhs else {
                            return Err(Code::E0364);
                        };
                        super::DecidableCheck::FloatGt(*bits)
                    }
                    super::dbm::FloatConstraint::Le => {
                        let Some(Atom::KeyConst(KeyConst::F64(bits))) = rhs else {
                            return Err(Code::E0364);
                        };
                        super::DecidableCheck::FloatLe(*bits)
                    }
                    super::dbm::FloatConstraint::Lt => {
                        let Some(Atom::KeyConst(KeyConst::F64(bits))) = rhs else {
                            return Err(Code::E0364);
                        };
                        super::DecidableCheck::FloatLt(*bits)
                    }
                };
                Ok(if *negated {
                    super::DecidableCheck::Not(Box::new(base))
                } else {
                    base
                })
            }
            _ => Err(Code::E0364),
        }
    }

    pub(super) fn violates_mutable_refinement_invariance(
        &mut self,
        env: &Env,
        actual: &Ty,
        expected: &Ty,
    ) -> bool {
        let a = self.normalize(actual);
        let b = self.normalize(expected);
        let a_has = matches!(a, Ty::Refined(..) | Ty::Literal(_));
        let b_has = matches!(b, Ty::Refined(..) | Ty::Literal(_));
        if !a_has && !b_has {
            return false;
        }
        // Passing an unrefined `[]T` to `mut xs: [n]T` where `n` is an implicit 0-quantity index
        // instantiates `n = Len(xs)` without widening any invariant on the caller's array.
        if let (Ty::Array(a_elem), Ty::Refined(b_base, b_refs)) = (&a, &b)
            && let Ty::Array(b_elem) = b_base.as_ref()
            && let [
                super::TypeRefinement::ArrayLen {
                    lo: Some(super::BoundExpr::Place(p1, 0)),
                    hi: Some(super::BoundExpr::Place(p2, 0)),
                    inclusive: true,
                },
            ] = b_refs.as_slice()
            && p1 == p2
            && p1.path.is_empty()
            && self.hir.is_erased_index(p1.root)
        {
            return !self.equiv(env, &a_elem.ty, &b_elem.ty);
        }
        // Similarly passing `[5]T` to `mut xs: [n]T` where `n` is an implicit 0-quantity index.
        if let (Ty::Refined(a_base, a_refs), Ty::Refined(b_base, b_refs)) = (&a, &b)
            && let (Ty::Array(a_elem), Ty::Array(b_elem)) = (a_base.as_ref(), b_base.as_ref())
            && a_refs
                .iter()
                .any(|r| matches!(r, super::TypeRefinement::ArrayLen { .. }))
            && let [
                super::TypeRefinement::ArrayLen {
                    lo: Some(super::BoundExpr::Place(p1, 0)),
                    hi: Some(super::BoundExpr::Place(p2, 0)),
                    inclusive: true,
                },
            ] = b_refs.as_slice()
            && p1 == p2
            && p1.path.is_empty()
            && self.hir.is_erased_index(p1.root)
        {
            return !self.equiv(env, &a_elem.ty, &b_elem.ty);
        }
        !self.equiv(env, &a, &b)
    }

    pub(super) fn caller_expr_to_bound(&self, env: &Env, expr: ExprId) -> Option<super::BoundExpr> {
        if let Some(c) = self.const_int_in_dbm(env, &env.refinements.dbm, expr) {
            return Some(super::BoundExpr::Const(c));
        }
        if let Some(p) = self.resolve_place(env, expr) {
            return Some(super::BoundExpr::Place(p, 0));
        }
        Some(super::BoundExpr::Expr(env.file, expr))
    }

    pub(super) fn extract_implicit_index_bindings(
        &self,
        env: &Env,
        param_ty: &Ty,
        caller_expr: ExprId,
        out: &mut HashMap<DefinitionId, super::BoundExpr>,
    ) {
        let norm = self.normalize(param_ty);
        let Ty::Refined(base, refs) = norm else {
            return;
        };
        for r in &refs {
            match r {
                super::TypeRefinement::ArrayLen {
                    lo: Some(super::BoundExpr::Place(p1, 0)),
                    hi: Some(super::BoundExpr::Place(p2, 0)),
                    inclusive: true,
                } if p1 == p2 && p1.path.is_empty() && self.hir.is_erased_index(p1.root) => {
                    if !out.contains_key(&p1.root) {
                        if let Some(n) = self.literal_collection_len(env, caller_expr) {
                            out.insert(p1.root, super::BoundExpr::Const(n as i128));
                        } else if let Some(place) = self.resolve_place(env, caller_expr) {
                            out.insert(p1.root, super::BoundExpr::Len(place, 0));
                        } else if let Some(actual_ty) = self
                            .types
                            .get(&self.ast(env.file).expr(caller_expr).span)
                            .map(|t| self.normalize(t))
                            && let Ty::Refined(_, a_refs) = actual_ty
                        {
                            for ar in a_refs {
                                if let super::TypeRefinement::ArrayLen {
                                    lo: Some(lo_b),
                                    hi: Some(hi_b),
                                    inclusive: true,
                                } = ar
                                    && lo_b == hi_b
                                {
                                    out.insert(p1.root, lo_b);
                                    break;
                                }
                            }
                        }
                    }
                }
                super::TypeRefinement::SingletonExpr(super::BoundExpr::Place(p, 0))
                    if p.path.is_empty() && self.hir.is_erased_index(p.root) =>
                {
                    if !out.contains_key(&p.root)
                        && let Some(b) = self.caller_expr_to_bound(env, caller_expr)
                    {
                        out.insert(p.root, b);
                    }
                }
                _ => {}
            }
        }
        // Also extract inner dimension index from `[m][n]T` when caller is `[m_c][n_c]T`!
        if let Ty::Array(elem_param) = base.as_ref()
            && let Some(actual_ty) = self
                .types
                .get(&self.ast(env.file).expr(caller_expr).span)
                .map(|t| self.normalize(t))
            && let Ty::Array(actual_elem) = actual_ty.erased_base()
            && let Ty::Refined(_, inner_param_refs) = self.normalize(&elem_param.ty)
            && let Ty::Refined(_, inner_actual_refs) = self.normalize(&actual_elem.ty)
        {
            for r in &inner_param_refs {
                if let super::TypeRefinement::ArrayLen {
                    lo: Some(super::BoundExpr::Place(p1, 0)),
                    hi: Some(super::BoundExpr::Place(p2, 0)),
                    inclusive: true,
                } = r
                    && p1 == p2
                    && p1.path.is_empty()
                    && self.hir.is_erased_index(p1.root)
                    && !out.contains_key(&p1.root)
                {
                    for ar in &inner_actual_refs {
                        if let super::TypeRefinement::ArrayLen {
                            lo: Some(lo_b),
                            hi: Some(hi_b),
                            inclusive: true,
                        } = ar
                            && lo_b == hi_b
                        {
                            out.insert(p1.root, lo_b.clone());
                            break;
                        }
                    }
                }
            }
        }
    }

    fn substitute_bound(
        bound: &super::BoundExpr,
        subst: &HashMap<DefinitionId, super::BoundExpr>,
    ) -> super::BoundExpr {
        match bound {
            super::BoundExpr::Place(p, off) if p.path.is_empty() => {
                if let Some(repl) = subst.get(&p.root) {
                    match repl {
                        super::BoundExpr::Const(c) => {
                            super::BoundExpr::Const(c.saturating_add(*off))
                        }
                        super::BoundExpr::Place(rp, roff) => {
                            super::BoundExpr::Place(rp.clone(), roff.saturating_add(*off))
                        }
                        super::BoundExpr::Len(rp, roff) => {
                            super::BoundExpr::Len(rp.clone(), roff.saturating_add(*off))
                        }
                        other => other.clone(),
                    }
                } else {
                    bound.clone()
                }
            }
            super::BoundExpr::Len(p, off) if p.path.is_empty() => {
                if let Some(super::BoundExpr::Place(rp, 0)) = subst.get(&p.root) {
                    super::BoundExpr::Len(rp.clone(), *off)
                } else {
                    bound.clone()
                }
            }
            other => other.clone(),
        }
    }

    fn substitute_ty_bounds(&self, ty: &Ty, subst: &HashMap<DefinitionId, super::BoundExpr>) -> Ty {
        if subst.is_empty() {
            return ty.clone();
        }
        match self.normalize(ty) {
            Ty::Refined(base, refs) => {
                let new_base = self.substitute_ty_bounds(&base, subst);
                let new_refs = refs
                    .into_iter()
                    .map(|r| match r {
                        super::TypeRefinement::IntRange { lo, hi, inclusive } => {
                            super::TypeRefinement::IntRange {
                                lo: lo.as_ref().map(|b| Self::substitute_bound(b, subst)),
                                hi: hi.as_ref().map(|b| Self::substitute_bound(b, subst)),
                                inclusive,
                            }
                        }
                        super::TypeRefinement::FloatRange { lo, hi, inclusive } => {
                            let subst_fb = |b: &super::FloatBound| -> super::FloatBound {
                                match b {
                                    super::FloatBound::Place(p) => {
                                        if let Some(super::BoundExpr::Place(caller_p, 0)) =
                                            subst.get(&p.root)
                                        {
                                            let mut merged = caller_p.clone();
                                            merged.path.extend(p.path.iter().cloned());
                                            super::FloatBound::Place(merged)
                                        } else {
                                            b.clone()
                                        }
                                    }
                                    _ => b.clone(),
                                }
                            };
                            super::TypeRefinement::FloatRange {
                                lo: lo.as_ref().map(subst_fb),
                                hi: hi.as_ref().map(subst_fb),
                                inclusive,
                            }
                        }
                        super::TypeRefinement::ArrayLen { lo, hi, inclusive } => {
                            super::TypeRefinement::ArrayLen {
                                lo: lo.as_ref().map(|b| Self::substitute_bound(b, subst)),
                                hi: hi.as_ref().map(|b| Self::substitute_bound(b, subst)),
                                inclusive,
                            }
                        }
                        super::TypeRefinement::SingletonExpr(b) => {
                            super::TypeRefinement::SingletonExpr(Self::substitute_bound(&b, subst))
                        }
                        super::TypeRefinement::ValueUnion(members) => {
                            super::TypeRefinement::ValueUnion(
                                members
                                    .into_iter()
                                    .map(|m| match m {
                                        super::ValueUnionMember::IntRange { lo, hi, inclusive } => {
                                            super::ValueUnionMember::IntRange {
                                                lo: lo
                                                    .as_ref()
                                                    .map(|b| Self::substitute_bound(b, subst)),
                                                hi: hi
                                                    .as_ref()
                                                    .map(|b| Self::substitute_bound(b, subst)),
                                                inclusive,
                                            }
                                        }
                                        other => other,
                                    })
                                    .collect(),
                            )
                        }
                        other => other,
                    })
                    .collect();
                Ty::Refined(Box::new(new_base), new_refs)
            }
            other => other,
        }
    }

    fn bound_expr_to_return_lin(
        &self,
        env: &Env,
        dbm: &mut Dbm,
        bound: &super::BoundExpr,
    ) -> Option<LinExpr<ReturnAtom>> {
        let lin = self.bound_expr_to_lin(env, dbm, bound)?;
        Some(match lin {
            LinExpr::Const(c) => LinExpr::Const(c),
            LinExpr::Pos { atom, offset } => LinExpr::Pos {
                atom: ReturnAtom::Caller(atom),
                offset,
            },
            LinExpr::Neg { atom, offset } => LinExpr::Neg {
                atom: ReturnAtom::Caller(atom),
                offset,
            },
            LinExpr::Diff { pos, neg, offset } => LinExpr::Diff {
                pos: ReturnAtom::Caller(pos),
                neg: ReturnAtom::Caller(neg),
                offset,
            },
            LinExpr::General { terms, offset } => LinExpr::General {
                terms: terms
                    .into_iter()
                    .map(|(a, k)| (ReturnAtom::Caller(a), k))
                    .collect(),
                offset,
            },
        })
    }

    fn lower_callee_expr_pred(
        &self,
        env: &Env,
        dbm: &mut Dbm,
        def_file: FileId,
        expr: ExprId,
        formal_to_caller: &HashMap<DefinitionId, ExprId>,
        bound_subst: &HashMap<DefinitionId, super::BoundExpr>,
    ) -> Option<ProofPred<Atom>> {
        let ast = self.ast(def_file);
        match &ast.expr(expr).value {
            Expr::Binary { op, left, right } => match op.value.as_str() {
                "&&" => {
                    let l = self.lower_callee_expr_pred(
                        env,
                        dbm,
                        def_file,
                        *left,
                        formal_to_caller,
                        bound_subst,
                    )?;
                    let r = self.lower_callee_expr_pred(
                        env,
                        dbm,
                        def_file,
                        *right,
                        formal_to_caller,
                        bound_subst,
                    )?;
                    Some(ProofPred::and(vec![l, r]))
                }
                "||" => {
                    let l = self.lower_callee_expr_pred(
                        env,
                        dbm,
                        def_file,
                        *left,
                        formal_to_caller,
                        bound_subst,
                    )?;
                    let r = self.lower_callee_expr_pred(
                        env,
                        dbm,
                        def_file,
                        *right,
                        formal_to_caller,
                        bound_subst,
                    )?;
                    Some(ProofPred::or(vec![l, r]))
                }
                "<" | "<=" | ">" | ">=" | "==" | "!=" => {
                    let l = self.lower_callee_lin(
                        env,
                        dbm,
                        def_file,
                        *left,
                        formal_to_caller,
                        bound_subst,
                    )?;
                    let r = self.lower_callee_lin(
                        env,
                        dbm,
                        def_file,
                        *right,
                        formal_to_caller,
                        bound_subst,
                    )?;
                    LinExpr::compare(&op.value, l, r)
                }
                _ => None,
            },
            Expr::Unary { op, value } if op.value == "!" => {
                let inner = self.lower_callee_expr_pred(
                    env,
                    dbm,
                    def_file,
                    *value,
                    formal_to_caller,
                    bound_subst,
                )?;
                Some(inner.negate())
            }
            _ => None,
        }
    }

    fn lower_callee_lin(
        &self,
        env: &Env,
        dbm: &mut Dbm,
        def_file: FileId,
        expr: ExprId,
        formal_to_caller: &HashMap<DefinitionId, ExprId>,
        bound_subst: &HashMap<DefinitionId, super::BoundExpr>,
    ) -> Option<LinExpr<Atom>> {
        let ast = self.ast(def_file);
        match &ast.expr(expr).value {
            Expr::Literal(lit) => {
                if let Ok(Value::Int(n)) = super::literal(lit) {
                    return n.to_i128().map(LinExpr::Const);
                }
                None
            }
            Expr::Path(path) => {
                if let Some((_, Intrinsic::ProofLen, val_args)) =
                    self.erased_type_fn_call(def_file, expr)
                    && let [arg] = val_args.as_slice()
                    && let Expr::Path(arg_path) = &ast.expr(*arg).value
                    && let Some(arg_id) = self.resolve(arg_path.span)
                    && let Some(&caller_e) = formal_to_caller.get(&arg_id)
                {
                    let len_atom = dbm.fresh_temp();
                    self.constrain_len_expr(env, dbm, &len_atom, caller_e);
                    return Some(LinExpr::Pos {
                        atom: len_atom,
                        offset: 0,
                    });
                }
                let id = self.resolve(path.span)?;
                if let Some(b) = bound_subst.get(&id) {
                    return self.bound_expr_to_lin(env, dbm, b);
                }
                if let Some(&caller_e) = formal_to_caller.get(&id) {
                    let a = self.expr_to_atom(env, dbm, caller_e);
                    return Some(LinExpr::Pos { atom: a, offset: 0 });
                }
                None
            }
            Expr::Binary { op, left, right } if matches!(op.value.as_str(), "+" | "-") => {
                let l = self.lower_callee_lin(
                    env,
                    dbm,
                    def_file,
                    *left,
                    formal_to_caller,
                    bound_subst,
                )?;
                let r = self.lower_callee_lin(
                    env,
                    dbm,
                    def_file,
                    *right,
                    formal_to_caller,
                    bound_subst,
                )?;
                if op.value == "+" {
                    LinExpr::add(l, r)
                } else {
                    LinExpr::sub(l, r)
                }
            }
            Expr::Unary { op, value } if op.value == "-" => {
                let v = self.lower_callee_lin(
                    env,
                    dbm,
                    def_file,
                    *value,
                    formal_to_caller,
                    bound_subst,
                )?;
                v.neg()
            }
            _ => None,
        }
    }

    fn collect_return_ty_call_proofs(
        &mut self,
        env: &mut Env,
        _def_file: FileId,
        ret_ty: &Ty,
        formal_to_caller: &HashMap<DefinitionId, ExprId>,
        bound_subst: &HashMap<DefinitionId, super::BoundExpr>,
        out: &mut Vec<CallReturnProof>,
    ) {
        let subst_ret = self.substitute_ty_bounds(ret_ty, bound_subst);
        match &subst_ret {
            Ty::Literal(Value::Int(n)) => {
                if let Some(c) = n.to_i128() {
                    out.push(CallReturnProof {
                        pred: ProofPred::diff_eq(Some(ReturnAtom::SubjectVal(Vec::new())), None, c),
                        is_payload: false,
                    });
                }
            }
            Ty::Refined(base, refs) => {
                if matches!(base.as_ref(), Ty::Refined(..) | Ty::Literal(_)) {
                    self.collect_return_ty_call_proofs(
                        env,
                        _def_file,
                        base,
                        formal_to_caller,
                        bound_subst,
                        out,
                    );
                }
                let subj_val = LinExpr::Pos {
                    atom: ReturnAtom::SubjectVal(Vec::new()),
                    offset: 0,
                };
                let subj_len = LinExpr::Pos {
                    atom: ReturnAtom::SubjectLen(Vec::new()),
                    offset: 0,
                };
                let mut scratch = env.refinements.dbm.clone();
                for r in refs {
                    match r {
                        super::TypeRefinement::IntRange { lo, hi, inclusive } => {
                            let mut parts = Vec::new();
                            if let Some(lo_b) = lo
                                && let Some(lo_lin) =
                                    self.bound_expr_to_return_lin(env, &mut scratch, lo_b)
                                && let Some(p) = LinExpr::compare("<=", lo_lin, subj_val.clone())
                            {
                                parts.push(p);
                            }
                            if let Some(hi_b) = hi
                                && let Some(hi_lin) =
                                    self.bound_expr_to_return_lin(env, &mut scratch, hi_b)
                                && let Some(p) = LinExpr::compare(
                                    if *inclusive { "<=" } else { "<" },
                                    subj_val.clone(),
                                    hi_lin,
                                )
                            {
                                parts.push(p);
                            }
                            if !parts.is_empty() {
                                out.push(CallReturnProof {
                                    pred: ProofPred::and(parts),
                                    is_payload: false,
                                });
                            }
                        }
                        super::TypeRefinement::FloatRange { lo, hi, inclusive } => {
                            let mut parts = Vec::new();
                            let fb_to_ret = |fb: &super::FloatBound| -> Option<ReturnAtom> {
                                match fb {
                                    super::FloatBound::Const(bits) => Some(ReturnAtom::Caller(
                                        Atom::KeyConst(KeyConst::F64(*bits)),
                                    )),
                                    super::FloatBound::Place(p) => {
                                        Some(ReturnAtom::Caller(Atom::Val(p.clone())))
                                    }
                                    super::FloatBound::Expr(file, expr) => {
                                        self.eval_const_f64_bound(*file, *expr).map(|v| {
                                            ReturnAtom::Caller(Atom::KeyConst(KeyConst::F64(
                                                v.to_bits(),
                                            )))
                                        })
                                    }
                                }
                            };
                            if let Some(lo_b) = lo
                                && let Some(rhs) = fb_to_ret(lo_b)
                            {
                                parts.push(ProofPred::FloatBound {
                                    atom: ReturnAtom::SubjectVal(Vec::new()),
                                    constraint: super::dbm::FloatConstraint::Ge,
                                    rhs: Some(rhs),
                                    negated: false,
                                });
                            }
                            if let Some(hi_b) = hi
                                && let Some(rhs) = fb_to_ret(hi_b)
                            {
                                parts.push(ProofPred::FloatBound {
                                    atom: ReturnAtom::SubjectVal(Vec::new()),
                                    constraint: if *inclusive {
                                        super::dbm::FloatConstraint::Le
                                    } else {
                                        super::dbm::FloatConstraint::Lt
                                    },
                                    rhs: Some(rhs),
                                    negated: false,
                                });
                            }
                            if !parts.is_empty() {
                                out.push(CallReturnProof {
                                    pred: ProofPred::and(parts),
                                    is_payload: false,
                                });
                            }
                        }
                        super::TypeRefinement::ArrayLen { lo, hi, inclusive } => {
                            let mut parts = Vec::new();
                            if let Some(lo_b) = lo
                                && let Some(lo_lin) =
                                    self.bound_expr_to_return_lin(env, &mut scratch, lo_b)
                                && let Some(p) = LinExpr::compare("<=", lo_lin, subj_len.clone())
                            {
                                parts.push(p);
                            }
                            if let Some(hi_b) = hi
                                && let Some(hi_lin) =
                                    self.bound_expr_to_return_lin(env, &mut scratch, hi_b)
                                && let Some(p) = LinExpr::compare(
                                    if *inclusive { "<=" } else { "<" },
                                    subj_len.clone(),
                                    hi_lin,
                                )
                            {
                                parts.push(p);
                            }
                            if !parts.is_empty() {
                                out.push(CallReturnProof {
                                    pred: ProofPred::and(parts),
                                    is_payload: false,
                                });
                            }
                        }
                        super::TypeRefinement::SingletonExpr(bound) => {
                            if let Some(rhs) =
                                self.bound_expr_to_return_lin(env, &mut scratch, bound)
                                && let Some(p) = LinExpr::compare("==", subj_val.clone(), rhs)
                            {
                                out.push(CallReturnProof {
                                    pred: p,
                                    is_payload: false,
                                });
                            }
                        }
                        super::TypeRefinement::BoolSingleton { file, pred } => {
                            let caller_pred: Option<ProofPred<Atom>> = match pred {
                                super::BoolSingletonPred::Has { container, key } => {
                                    formal_to_caller.get(&container.root).and_then(|&ce| {
                                        let cplace = self.resolve_place(env, ce)?;
                                        let key_ref = self.resolve_callee_guard_arg_for_return(
                                            env,
                                            *file,
                                            *key,
                                            formal_to_caller,
                                        )?;
                                        let key_atom = match key_ref {
                                            CallerArgRef::Place(kp) => Atom::Val(kp),
                                            CallerArgRef::KeyConst(kc) => Atom::KeyConst(kc),
                                            CallerArgRef::Const(c) => {
                                                Atom::KeyConst(KeyConst::Int(c))
                                            }
                                            _ => return None,
                                        };
                                        Some(ProofPred::Contains {
                                            container: Atom::Val(cplace),
                                            key: key_atom,
                                            negated: false,
                                        })
                                    })
                                }
                                super::BoolSingletonPred::Expr(expr_id) => {
                                    let mut scratch = env.refinements.dbm.clone();
                                    self.lower_callee_expr_pred(
                                        env,
                                        &mut scratch,
                                        *file,
                                        *expr_id,
                                        formal_to_caller,
                                        bound_subst,
                                    )
                                }
                                super::BoolSingletonPred::Named { tf_id, value_args } => {
                                    let mut arg_vals = Vec::with_capacity(value_args.len());
                                    let mut ok = true;
                                    for opt in value_args {
                                        if let Some(e) = opt {
                                            if let Some(v) = self.eval_callee_guard_arg(
                                                env,
                                                *file,
                                                *e,
                                                formal_to_caller,
                                            ) {
                                                arg_vals.push(v);
                                            } else {
                                                ok = false;
                                                break;
                                            }
                                        } else {
                                            arg_vals.push(ProofArgVal::Const(0));
                                        }
                                    }
                                    if ok {
                                        let mut scratch = env.refinements.dbm.clone();
                                        self.lower_and_instantiate_proof(
                                            env,
                                            &mut scratch,
                                            *tf_id,
                                            &arg_vals,
                                        )
                                        .ok()
                                        .flatten()
                                    } else {
                                        None
                                    }
                                }
                            };
                            if let Some(p) = caller_pred
                                && let Some(rp) =
                                    p.map_atoms(&mut |a| Some(ReturnAtom::Caller(a.clone())))
                            {
                                let subj_true = ProofPred::Bool {
                                    atom: ReturnAtom::SubjectVal(Vec::new()),
                                    negated: false,
                                };
                                let subj_false = ProofPred::Bool {
                                    atom: ReturnAtom::SubjectVal(Vec::new()),
                                    negated: true,
                                };
                                let iff = ProofPred::or(vec![
                                    ProofPred::and(vec![subj_true, rp.clone()]),
                                    ProofPred::and(vec![subj_false, rp.negate()]),
                                ]);
                                out.push(CallReturnProof {
                                    pred: iff,
                                    is_payload: false,
                                });
                            }
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }

    fn export_bound_to_lin(
        bound: &super::BoundExpr,
        locals: &HashMap<DefinitionId, TfLocal>,
    ) -> Option<LinExpr<ProofAtom>> {
        match bound {
            super::BoundExpr::Const(c) => Some(LinExpr::Const(*c)),
            super::BoundExpr::Place(p, off) => {
                let TfLocal::Place(pp) = locals.get(&p.root)? else {
                    return None;
                };
                let mut full = pp.clone();
                full.path.extend(p.path.iter().cloned());
                Some(LinExpr::Pos {
                    atom: ProofAtom::Val(full),
                    offset: *off,
                })
            }
            super::BoundExpr::Len(p, off) => {
                let TfLocal::Place(pp) = locals.get(&p.root)? else {
                    return None;
                };
                let mut full = pp.clone();
                full.path.extend(p.path.iter().cloned());
                Some(LinExpr::Pos {
                    atom: ProofAtom::Len(full),
                    offset: *off,
                })
            }
            _ => None,
        }
    }

    pub(super) fn export_ty_refinements(
        &self,
        ty: &Ty,
        subject: &ProofPlace,
        locals: &HashMap<DefinitionId, TfLocal>,
        is_payload: bool,
        out: &mut Vec<ExportProof>,
    ) {
        match self.normalize(ty) {
            Ty::Literal(Value::Int(n)) => {
                if let Some(c) = n.to_i128() {
                    out.push(ExportProof {
                        pred: Some(ProofPred::diff_eq(
                            Some(ProofAtom::Val(subject.clone())),
                            None,
                            c,
                        )),
                        fallback: String::new(),
                        is_payload,
                    });
                }
            }
            Ty::Literal(v) => {
                out.push(ExportProof {
                    pred: None,
                    fallback: format!("lit:{}", super::render(&v)),
                    is_payload,
                });
            }
            Ty::Refined(base, refs) => {
                self.export_ty_refinements(&base, subject, locals, is_payload, out);
                let subj_val = LinExpr::Pos {
                    atom: ProofAtom::Val(subject.clone()),
                    offset: 0,
                };
                let subj_len = LinExpr::Pos {
                    atom: ProofAtom::Len(subject.clone()),
                    offset: 0,
                };
                for r in &refs {
                    match r {
                        super::TypeRefinement::IntRange { lo, hi, inclusive } => {
                            let mut parts = Vec::new();
                            if let Some(lo_b) = lo
                                && let Some(lo_lin) = Self::export_bound_to_lin(lo_b, locals)
                                && let Some(p) = LinExpr::compare("<=", lo_lin, subj_val.clone())
                            {
                                parts.push(p);
                            }
                            if let Some(hi_b) = hi
                                && let Some(hi_lin) = Self::export_bound_to_lin(hi_b, locals)
                                && let Some(p) = LinExpr::compare(
                                    if *inclusive { "<=" } else { "<" },
                                    subj_val.clone(),
                                    hi_lin,
                                )
                            {
                                parts.push(p);
                            }
                            if !parts.is_empty() {
                                out.push(ExportProof {
                                    pred: Some(ProofPred::and(parts)),
                                    fallback: String::new(),
                                    is_payload,
                                });
                            }
                        }
                        super::TypeRefinement::FloatRange { lo, hi, inclusive } => {
                            let mut parts = Vec::new();
                            let fb_to_proof = |fb: &super::FloatBound| -> Option<ProofAtom> {
                                match fb {
                                    super::FloatBound::Const(bits) => {
                                        Some(ProofAtom::Const(KeyConst::F64(*bits)))
                                    }
                                    super::FloatBound::Place(p) => {
                                        let (TfLocal::Place(pp) | TfLocal::FloatPlace(pp)) =
                                            locals.get(&p.root)?
                                        else {
                                            return None;
                                        };
                                        let mut merged = pp.clone();
                                        merged.path.extend(p.path.iter().cloned());
                                        Some(ProofAtom::Val(merged))
                                    }
                                    super::FloatBound::Expr(file, expr) => self
                                        .eval_const_f64_bound(*file, *expr)
                                        .map(|v| ProofAtom::Const(KeyConst::F64(v.to_bits()))),
                                }
                            };
                            if let Some(lo_b) = lo
                                && let Some(rhs) = fb_to_proof(lo_b)
                            {
                                parts.push(ProofPred::FloatBound {
                                    atom: ProofAtom::Val(subject.clone()),
                                    constraint: super::dbm::FloatConstraint::Ge,
                                    rhs: Some(rhs),
                                    negated: false,
                                });
                            }
                            if let Some(hi_b) = hi
                                && let Some(rhs) = fb_to_proof(hi_b)
                            {
                                parts.push(ProofPred::FloatBound {
                                    atom: ProofAtom::Val(subject.clone()),
                                    constraint: if *inclusive {
                                        super::dbm::FloatConstraint::Le
                                    } else {
                                        super::dbm::FloatConstraint::Lt
                                    },
                                    rhs: Some(rhs),
                                    negated: false,
                                });
                            }
                            if !parts.is_empty() {
                                out.push(ExportProof {
                                    pred: Some(ProofPred::and(parts)),
                                    fallback: String::new(),
                                    is_payload,
                                });
                            }
                        }
                        super::TypeRefinement::ArrayLen { lo, hi, inclusive } => {
                            let mut parts = Vec::new();
                            if let Some(lo_b) = lo
                                && let Some(lo_lin) = Self::export_bound_to_lin(lo_b, locals)
                                && let Some(p) = LinExpr::compare("<=", lo_lin, subj_len.clone())
                            {
                                parts.push(p);
                            }
                            if let Some(hi_b) = hi
                                && let Some(hi_lin) = Self::export_bound_to_lin(hi_b, locals)
                                && let Some(p) = LinExpr::compare(
                                    if *inclusive { "<=" } else { "<" },
                                    subj_len.clone(),
                                    hi_lin,
                                )
                            {
                                parts.push(p);
                            }
                            if !parts.is_empty() {
                                out.push(ExportProof {
                                    pred: Some(ProofPred::and(parts)),
                                    fallback: String::new(),
                                    is_payload,
                                });
                            }
                        }
                        super::TypeRefinement::SingletonExpr(b) => {
                            if let Some(rhs) = Self::export_bound_to_lin(b, locals)
                                && let Some(p) = LinExpr::compare("==", subj_val.clone(), rhs)
                            {
                                out.push(ExportProof {
                                    pred: Some(p),
                                    fallback: String::new(),
                                    is_payload,
                                });
                            }
                        }
                        super::TypeRefinement::ValueUnion(members) => {
                            let mut disj = Vec::new();
                            for m in members {
                                match m {
                                    super::ValueUnionMember::Literal(Value::Int(n)) => {
                                        if let Some(c) = n.to_i128()
                                            && let Some(p) = LinExpr::compare(
                                                "==",
                                                subj_val.clone(),
                                                LinExpr::Const(c),
                                            )
                                        {
                                            disj.push(p);
                                        }
                                    }
                                    super::ValueUnionMember::IntRange { lo, hi, inclusive } => {
                                        let mut parts = Vec::new();
                                        if let Some(lo_b) = lo
                                            && let Some(lo_lin) =
                                                Self::export_bound_to_lin(lo_b, locals)
                                            && let Some(p) =
                                                LinExpr::compare("<=", lo_lin, subj_val.clone())
                                        {
                                            parts.push(p);
                                        }
                                        if let Some(hi_b) = hi
                                            && let Some(hi_lin) =
                                                Self::export_bound_to_lin(hi_b, locals)
                                            && let Some(p) = LinExpr::compare(
                                                if *inclusive { "<=" } else { "<" },
                                                subj_val.clone(),
                                                hi_lin,
                                            )
                                        {
                                            parts.push(p);
                                        }
                                        if !parts.is_empty() {
                                            disj.push(ProofPred::and(parts));
                                        }
                                    }
                                    _ => {}
                                }
                            }
                            if !disj.is_empty() && disj.len() == members.len() {
                                out.push(ExportProof {
                                    pred: Some(ProofPred::or(disj)),
                                    fallback: String::new(),
                                    is_payload,
                                });
                            } else {
                                out.push(ExportProof {
                                    pred: None,
                                    fallback: format!("union:{}", ty.display(self.hir)),
                                    is_payload,
                                });
                            }
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }

    fn is_unstable_live_binding(&self, id: DefinitionId) -> bool {
        if !self.live.contains(&id) {
            return false;
        }
        if self.shared_live.contains(&id) {
            return true;
        }
        let def = self.hir.definition(id);
        let Some(stmt) = def.stmt else {
            return true;
        };
        match &self.ast(def.name.span.file).stmt(stmt).value.kind {
            StmtKind::Binding { storage, .. } => {
                storage.variable || matches!(storage.mode, syntax::Mode::Mut | syntax::Mode::Shared)
            }
            StmtKind::Function(fun) => fun.signature.params.iter().any(|p| {
                p.name.as_ref().is_some_and(|n| n.span == def.name.span)
                    && matches!(p.mode, syntax::Mode::Mut | syntax::Mode::Shared)
            }),
            _ => false,
        }
    }

    pub(super) fn check_stable_refinements(&mut self, ty: &Ty, span: Span) {
        let mut unstable = None;
        let check_bound = |b: &super::BoundExpr| -> Option<DefinitionId> {
            match b {
                super::BoundExpr::Place(p, _) | super::BoundExpr::Len(p, _)
                    if self.is_unstable_live_binding(p.root) =>
                {
                    Some(p.root)
                }
                _ => None,
            }
        };
        super::check::transform(&self.normalize(ty), &mut |part| {
            if unstable.is_some() {
                return None;
            }
            if let Ty::Refined(_, refs) = part {
                for r in refs {
                    match r {
                        super::TypeRefinement::IntRange { lo, hi, .. }
                        | super::TypeRefinement::ArrayLen { lo, hi, .. } => {
                            if let Some(b) = lo {
                                unstable = unstable.or_else(|| check_bound(b));
                            }
                            if let Some(b) = hi {
                                unstable = unstable.or_else(|| check_bound(b));
                            }
                        }
                        super::TypeRefinement::FloatRange { lo, hi, .. } => {
                            for b in [lo, hi].into_iter().flatten() {
                                if let super::FloatBound::Place(p) = b
                                    && self.is_unstable_live_binding(p.root)
                                {
                                    unstable = unstable.or(Some(p.root));
                                }
                            }
                        }
                        super::TypeRefinement::SingletonExpr(b) => {
                            unstable = unstable.or_else(|| check_bound(b));
                        }
                        super::TypeRefinement::ValueUnion(members) => {
                            for m in members {
                                if let super::ValueUnionMember::IntRange { lo, hi, .. } = m {
                                    if let Some(b) = lo {
                                        unstable = unstable.or_else(|| check_bound(b));
                                    }
                                    if let Some(b) = hi {
                                        unstable = unstable.or_else(|| check_bound(b));
                                    }
                                }
                            }
                        }
                        super::TypeRefinement::BoolSingleton { file, pred } => match pred {
                            super::BoolSingletonPred::Has { container, key } => {
                                if self.is_unstable_live_binding(container.root) {
                                    unstable = unstable.or(Some(container.root));
                                }
                                let key_span = self.ast(*file).expr(*key).span;
                                for (_, def_id) in self.hir.references_within(key_span) {
                                    if self.is_unstable_live_binding(def_id) {
                                        unstable = unstable.or(Some(def_id));
                                    }
                                }
                            }
                            super::BoolSingletonPred::Expr(expr_id) => {
                                let expr_span = self.ast(*file).expr(*expr_id).span;
                                for (_, def_id) in self.hir.references_within(expr_span) {
                                    if self.is_unstable_live_binding(def_id) {
                                        unstable = unstable.or(Some(def_id));
                                    }
                                }
                            }
                            super::BoolSingletonPred::Named { value_args, .. } => {
                                for opt in value_args {
                                    if let Some(ProofAstArg::Expr(e)) = opt {
                                        let expr_span = self.ast(*file).expr(*e).span;
                                        for (_, def_id) in self.hir.references_within(expr_span) {
                                            if self.is_unstable_live_binding(def_id) {
                                                unstable = unstable.or(Some(def_id));
                                            }
                                        }
                                    }
                                }
                            }
                        },
                        super::TypeRefinement::NamedGuard {
                            file, value_args, ..
                        } => {
                            for opt in value_args {
                                if let Some(ProofAstArg::Expr(e)) = opt {
                                    let expr_span = self.ast(*file).expr(*e).span;
                                    for (_, def_id) in self.hir.references_within(expr_span) {
                                        if self.is_unstable_live_binding(def_id) {
                                            unstable = unstable.or(Some(def_id));
                                        }
                                    }
                                }
                            }
                        }
                        super::TypeRefinement::ExprGuard { file, expr, .. } => {
                            let expr_span = self.ast(*file).expr(*expr).span;
                            for (_, def_id) in self.hir.references_within(expr_span) {
                                if self.is_unstable_live_binding(def_id) {
                                    unstable = unstable.or(Some(def_id));
                                }
                            }
                        }
                    }
                }
            }
            None
        });
        if let Some(id) = unstable {
            let name = &self.hir.definition(id).name.value;
            self.error(
                Code::E0363,
                span,
                format!(
                    "dependent type cannot reference non-stable live/mutable binding '{name}'; snapshot into an immutable 'let' binding first"
                ),
            );
        }
    }
}
