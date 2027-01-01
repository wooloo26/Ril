mod calls;
mod export;
mod export_refinements;
mod expr_pred;
mod guards;
mod handlers;
mod instantiate;
mod lower;
mod lower_body;
mod lower_expr;
mod obligations;
mod refinements;
mod refinements_subst;
mod refinements_verify;

pub(crate) use export::{PostKeyEffect, PostLenEffect};
pub(crate) use obligations::ProofReport;

use lang_hir::DefinitionId;
use lang_source::span::{FileId, Span};
use lang_syntax::syntax::ExprId;
use serde::{Deserialize, Serialize};

use super::{
    ProofAstArg, Ty,
    solver::{
        Atom, Dbm, FloatConstraint, KeyConst, PathStep, Place, ProofAtom, ProofPlace, ProofPred,
        preds_entail,
    },
};

pub(crate) const VARIANT_PAYLOAD_PROOF: &str = "variant payload does not satisfy refined type";

/// Recognize the same two-to-four-factor products in guard narrowing,
/// callable signatures, and call-site verification.
pub(crate) fn product_factors(ast: &lang_syntax::syntax::Ast, root: ExprId) -> Option<Vec<ExprId>> {
    fn collect(ast: &lang_syntax::syntax::Ast, expression: ExprId, factors: &mut Vec<ExprId>) {
        if factors.len() < 4
            && let lang_syntax::syntax::Expr::Binary { op, left, right } =
                &ast.expr(expression).value
            && op.value == "*"
        {
            collect(ast, *left, factors);
            collect(ast, *right, factors);
        } else {
            factors.push(expression);
        }
    }
    let mut factors = Vec::new();
    collect(ast, root, &mut factors);
    (2..=4).contains(&factors.len()).then_some(factors)
}

fn product_equality<A>(
    ast: &lang_syntax::syntax::Ast,
    left: ExprId,
    right: ExprId,
    mut resolve: impl FnMut(ExprId) -> Option<A>,
) -> Option<ProofPred<A>> {
    for (product, other) in [(left, right), (right, left)] {
        if let Some(factors) = product_factors(ast, product) {
            return Some(ProofPred::MulEq {
                factors: factors
                    .into_iter()
                    .map(&mut resolve)
                    .collect::<Option<Vec<_>>>()?,
                rhs: resolve(other)?,
                negated: false,
            });
        }
    }
    None
}

/// Canonical static proof recorded in `.rili` function exports for ABI hashing and variance checking.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ExportProof {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub pred: Option<ProofPred<ProofAtom>>,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub fallback: String,
    /// True when the proof constrains only the `Some`/`Ok` payload of a fallible return (`?T`/`!<T, E>`).
    #[serde(default)]
    pub is_payload: bool,
}

/// Checks whether a set of exported static proofs semantically entails every target exported proof.
pub fn export_proofs_entail(assumptions: &[ExportProof], targets: &[ExportProof]) -> bool {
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

pub(super) fn remap_pre_to_post_entry(pred: &ProofPred<ProofAtom>) -> Option<ProofPred<ProofAtom>> {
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
            ProofAtom::QuantElem => ProofAtom::QuantElem,
            ProofAtom::QuantIdx => ProofAtom::QuantIdx,
        })
    })
}

/// Checks covariant postcondition entailment conditioned on `preconditions[Param -> Entry]`
/// and immutable-parameter frame equalities (`Param(i) == Entry(i)` for `Mode::Plain`).
pub fn export_proofs_entail_post(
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

pub(crate) trait ReturnPredExt {
    fn mentions_subject(&self) -> bool;
    fn mentions_subject_as_bool(&self) -> bool;
    fn subst_subject_bool(&self, truth: bool) -> ProofPred<ReturnAtom>;
}

impl ReturnPredExt for ProofPred<ReturnAtom> {
    fn mentions_subject(&self) -> bool {
        self.any_atom(&mut |a| matches!(a, ReturnAtom::SubjectVal(_) | ReturnAtom::SubjectLen(_)))
    }

    fn mentions_subject_as_bool(&self) -> bool {
        self.any_bool_atom(&mut |a| matches!(a, ReturnAtom::SubjectVal(p) if p.is_empty()))
    }

    fn subst_subject_bool(&self, truth: bool) -> Self {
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

pub(super) use lang_solver::LinExpr;

pub(crate) struct PredicateClosure {
    file: FileId,
    expr: ExprId,
    locals: std::collections::HashMap<DefinitionId, TfLocal>,
    type_bindings: std::collections::HashMap<DefinitionId, Ty>,
}

#[derive(Clone)]
pub(crate) enum TfLocal {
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
    Closure(std::sync::Arc<PredicateClosure>),
    Type(Ty),
}

/// An argument supplied to a static proof during instantiation.
#[derive(Clone)]
pub(super) enum ProofArgVal {
    /// An omitted or unused slot carries no evidence about its value.
    Unbound,
    Len(ExprId),
    Place(Place),
    Atom(Atom),
    /// Only the length is known. Even an exact length does not identify the value.
    LenAtom(Atom),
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
    /// A static expression in a callee, with references mapped back to
    /// expressions or places in the caller. Never serialized as an AST id.
    Scoped(FileId, ExprId, Vec<(DefinitionId, ProofArgVal)>),
    AstType(FileId, lang_syntax::syntax::TypeId),
    ResolvedType(Ty),
}

pub(super) fn ast_arg_to_proof_val(opt: Option<ProofAstArg>) -> ProofArgVal {
    match opt {
        Some(ProofAstArg::Expr(e)) => ProofArgVal::Expr(e),
        Some(ProofAstArg::Int(value)) => ProofArgVal::Const(value),
        Some(ProofAstArg::Len(e)) => ProofArgVal::Len(e),
        Some(ProofAstArg::ConstDef(id)) => ProofArgVal::Place(crate::solver::Place::local(id)),
        Some(ProofAstArg::TypeFnRef(id)) => ProofArgVal::TypeFnRef(id),
        Some(ProofAstArg::Type(file, ty_id)) => ProofArgVal::AstType(file, ty_id),
        Some(ProofAstArg::Range { lo, hi, inclusive }) => ProofArgVal::Range {
            lo: lo.map(|e| Box::new(ProofArgVal::Expr(e))),
            hi: hi.map(|e| Box::new(ProofArgVal::Expr(e))),
            inclusive,
            is_float: false,
        },
        None => ProofArgVal::Unbound,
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
            Some(TfLocal::FloatPlace(_) | TfLocal::Const(KeyConst::F32(_) | KeyConst::F64(_)))
        )
        || matches!(
            hi,
            Some(TfLocal::FloatPlace(_) | TfLocal::Const(KeyConst::F32(_) | KeyConst::F64(_)))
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
    LenAtom(Atom),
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
            // This path resolves only post-call places. Entry references
            // are instantiated by apply_callable_postconditions using the
            // snapshots taken before mutation. Replacing an entry length
            // by the current length can make a real branch inconsistent.
            ProofAtom::Val(pp) | ProofAtom::Len(pp) if pp.is_entry => None,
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
                        p.path.extend(pp.path.iter().copied());
                        Some(ReturnAtom::Caller(Atom::Val(p)))
                    }
                    CallerArgRef::Const(c) if pp.path.is_empty() => {
                        let snap = dbm.fresh_call_snap();
                        dbm.add_eq(snap.clone(), Atom::Zero, *c);
                        Some(ReturnAtom::Caller(snap))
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
                        p.path.extend(pp.path.iter().copied());
                        Some(ReturnAtom::Caller(Atom::Len(p)))
                    }
                    CallerArgRef::KeyConst(KeyConst::Str(s))
                    | CallerArgRef::Atom(Atom::KeyConst(KeyConst::Str(s)))
                        if pp.path.is_empty() =>
                    {
                        let snap = dbm.fresh_call_snap();
                        dbm.add_eq(snap.clone(), Atom::Zero, s.as_str().chars().count() as i128);
                        Some(ReturnAtom::Caller(snap))
                    }
                    CallerArgRef::KeyConst(KeyConst::Bytes(b))
                    | CallerArgRef::Atom(Atom::KeyConst(KeyConst::Bytes(b)))
                        if pp.path.is_empty() =>
                    {
                        let snap = dbm.fresh_call_snap();
                        dbm.add_eq(snap.clone(), Atom::Zero, b.len() as i128);
                        Some(ReturnAtom::Caller(snap))
                    }
                    CallerArgRef::LenAtom(a) if pp.path.is_empty() => {
                        Some(ReturnAtom::Caller(a.clone()))
                    }
                    _ => None,
                }
            }
            ProofAtom::Const(kc) => Some(ReturnAtom::Caller(Atom::KeyConst(kc.clone()))),
            ProofAtom::QuantElem => Some(ReturnAtom::Caller(Atom::QuantElem)),
            ProofAtom::QuantIdx => Some(ReturnAtom::Caller(Atom::QuantIdx)),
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
        ProofPred::IsTag {
            target,
            tag,
            negated,
        } => ProofPred::IsTag {
            target: map_atom(dbm, target, extra_resolved)?,
            tag: *tag,
            negated: *negated,
        },
        ProofPred::Aligned {
            atom,
            mask,
            negated,
        } => ProofPred::Aligned {
            atom: map_atom(dbm, atom, extra_resolved)?,
            mask: *mask,
            negated: *negated,
        },
        ProofPred::Forall {
            container,
            lo,
            hi,
            pred,
        } => ProofPred::Forall {
            container: map_atom(dbm, container, extra_resolved)?,
            lo: match lo {
                ProofAtom::Const(KeyConst::Int(0)) => ReturnAtom::Caller(Atom::Zero),
                other => map_atom(dbm, other, extra_resolved)?,
            },
            hi: match hi {
                ProofAtom::Const(KeyConst::Int(0)) => ReturnAtom::Caller(Atom::Zero),
                other => map_atom(dbm, other, extra_resolved)?,
            },
            pred: Box::new(instantiate_return_proof_pred(dbm, pred, extra_resolved)?),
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
        ProofPred::MulEq {
            factors,
            rhs,
            negated,
        } => {
            let mut mapped = Vec::with_capacity(factors.len());
            for f in factors {
                mapped.push(map_atom(dbm, f, extra_resolved)?);
            }
            ProofPred::MulEq {
                factors: mapped,
                rhs: map_atom(dbm, rhs, extra_resolved)?,
                negated: *negated,
            }
        }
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
            p.path.extend(path.iter().copied());
            Some(Atom::Val(p))
        }
        ReturnAtom::SubjectLen(path) => {
            let mut p = target.clone();
            p.path.extend(path.iter().copied());
            Some(Atom::Len(p))
        }
        ReturnAtom::Caller(a) => Some(a.clone()),
    })
}

pub(crate) fn call_proof_int_bounds(
    dbm: &Dbm,
    proofs: &[CallReturnProof],
) -> Option<(Option<i128>, Option<i128>)> {
    let mut scratch = dbm.clone();
    let temp_atom = scratch.fresh_temp();
    let mut assumed = false;
    for cp in proofs {
        if !cp.is_payload
            && !cp.pred.mentions_subject_as_bool()
            && let Some(pred) = cp.pred.map_atoms(&mut |ra| match ra {
                ReturnAtom::SubjectVal(path) if path.is_empty() => Some(temp_atom.clone()),
                ReturnAtom::Caller(a) => Some(a.clone()),
                _ => None,
            })
        {
            scratch.assume(&pred);
            assumed = true;
        }
    }
    assumed.then(|| (scratch.lb(&temp_atom), scratch.ub(&temp_atom)))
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
                    p.is_entry |= pp.is_entry;
                    p.path.extend(pp.path.iter().copied());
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
                    p.is_entry |= pp.is_entry;
                    p.path.extend(pp.path.iter().copied());
                    Some(LinExpr::Pos {
                        atom: ProofAtom::Len(p),
                        offset: 0,
                    })
                }
                _ => None,
            },
            ProofAtom::Const(KeyConst::Int(c)) => Some(LinExpr::Const(*c)),
            ProofAtom::QuantElem => Some(LinExpr::Pos {
                atom: ProofAtom::QuantElem,
                offset: 0,
            }),
            ProofAtom::QuantIdx => Some(LinExpr::Pos {
                atom: ProofAtom::QuantIdx,
                offset: 0,
            }),
            ProofAtom::Const(_) => None,
        }
    }
    fn subst_raw_atom(atom: &ProofAtom, args: &[TfLocal]) -> Option<ProofAtom> {
        match atom {
            ProofAtom::Const(kc) => Some(ProofAtom::Const(kc.clone())),
            ProofAtom::QuantElem => Some(ProofAtom::QuantElem),
            ProofAtom::QuantIdx => Some(ProofAtom::QuantIdx),
            ProofAtom::Val(pp) => match args.get(pp.param_idx)? {
                TfLocal::Place(base) | TfLocal::FloatPlace(base) => {
                    let mut p = base.clone();
                    p.is_entry |= pp.is_entry;
                    p.path.extend(pp.path.iter().copied());
                    Some(ProofAtom::Val(p))
                }
                TfLocal::Const(kc) if pp.path.is_empty() => Some(ProofAtom::Const(kc.clone())),
                TfLocal::Lin(LinExpr::Const(c)) if pp.path.is_empty() => {
                    Some(ProofAtom::Const(KeyConst::Int(*c)))
                }
                TfLocal::Lin(LinExpr::Pos {
                    atom: ProofAtom::Val(p),
                    offset: 0,
                }) if pp.path.is_empty() => {
                    let mut p = p.clone();
                    p.is_entry |= pp.is_entry;
                    Some(ProofAtom::Val(p))
                }
                _ => None,
            },
            ProofAtom::Len(pp) => match args.get(pp.param_idx)? {
                TfLocal::Place(base) => {
                    let mut p = base.clone();
                    p.is_entry |= pp.is_entry;
                    p.path.extend(pp.path.iter().copied());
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
        ProofPred::IsTag {
            target,
            tag,
            negated,
        } => ProofPred::IsTag {
            target: subst_raw_atom(target, args)?,
            tag: *tag,
            negated: *negated,
        },
        ProofPred::Aligned {
            atom,
            mask,
            negated,
        } => ProofPred::Aligned {
            atom: subst_raw_atom(atom, args)?,
            mask: *mask,
            negated: *negated,
        },
        ProofPred::Forall {
            container,
            lo,
            hi,
            pred,
        } => ProofPred::Forall {
            container: subst_raw_atom(container, args)?,
            lo: subst_raw_atom(lo, args)?,
            hi: subst_raw_atom(hi, args)?,
            pred: Box::new(substitute_tf_pred(pred, args)?),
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
                    p.path.extend(pp.path.iter().copied());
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
        ProofPred::MulEq {
            factors,
            rhs,
            negated,
        } => {
            let mut mapped = Vec::with_capacity(factors.len());
            for f in factors {
                mapped.push(subst_raw_atom(f, args)?);
            }
            ProofPred::MulEq {
                factors: mapped,
                rhs: subst_raw_atom(rhs, args)?,
                negated: *negated,
            }
        }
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
