use std::collections::{HashMap, HashSet};

use lang_hir::{DefinitionId, Intrinsic};
use lang_source::{
    diag::{Code, Diagnostic},
    span::{FileId, Span},
};
use lang_syntax::syntax::{
    self, Condition, Expr, ExprId, Member, Pattern, StmtKind, Type, TypeDefinition,
};
use num_traits::ToPrimitive;
use serde::{Deserialize, Serialize};

use super::{
    GenericValue, Ty, Value,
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
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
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
}

impl Checker<'_> {
    // -------------------------------------------------------------------------
    // 1. Type-Function AST -> NNF ProofPred Lowering (cached per DefinitionId)
    // -------------------------------------------------------------------------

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
                    let is_bool = vp.bound.first().is_some_and(|&ty_id| {
                        matches!(
                            &self.ast(file).ty(ty_id).value,
                            Type::Named(path)
                                if matches!(path.segments.as_slice(), [seg] if seg.name.value == "bool")
                        )
                    });
                    let is_f64 = vp.bound.first().is_some_and(|&ty_id| {
                        matches!(
                            &self.ast(file).ty(ty_id).value,
                            Type::Named(path)
                                if matches!(path.segments.as_slice(), [seg] if seg.name.value == "f64")
                        )
                    });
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
            let mut conjuncts = Vec::new();
            for (idx, vp) in value_params.iter().enumerate() {
                for guard_path in &vp.guards {
                    if let Some(sub_id) = self.resolve(guard_path.span) {
                        let sub_lowered = self.lower_type_fn_inner(sub_id, stack)?;
                        let mut extra_places: Vec<TfLocal> = Vec::new();
                        extra_places.push(TfLocal::Place(ProofPlace {
                            param_idx: idx,
                            path: Vec::new(),
                            is_entry: false,
                        }));
                        if let Some(seg) = guard_path.segments.last() {
                            for arg in &seg.arguments {
                                if let syntax::GenericArg::Value(expr) = arg {
                                    extra_places
                                        .push(self.lower_tf_arg(file, *expr, &locals, stack)?);
                                }
                            }
                        }
                        let substituted = substitute_tf_pred(&sub_lowered.pred, &extra_places)
                            .ok_or(LowerError {
                                span: guard_path.span,
                                reason: "could not substitute nested proof constraint",
                            })?;
                        conjuncts.push(substituted);
                    }
                }
            }

            let body_pred = self.lower_tf_body(file, body, &locals, stack)?;
            conjuncts.push(body_pred);
            Ok(LoweredTypeFn {
                pred: ProofPred::and(conjuncts),
                value_param_count: value_params.len(),
            })
        })();
        stack.remove(&tf_id);
        result
    }

    fn lower_tf_body(
        &mut self,
        file: FileId,
        expr: ExprId,
        locals: &HashMap<DefinitionId, TfLocal>,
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
                            let Pattern::Binding(_, name) = &self.ast(file).pattern(*pattern).value
                            else {
                                return Err(LowerError {
                                    span: stmt.span,
                                    reason: "destructuring binding is outside the decidable proof fragment",
                                });
                            };
                            if let Some(id) = self.resolve(name.span) {
                                let val = self.lower_tf_arg(file, *rhs, &local_env, stack)?;
                                local_env.insert(id, val);
                            }
                        }
                        StmtKind::Expr(e) if is_last => {
                            tail_pred = Some(self.lower_tf_body(file, *e, &local_env, stack)?);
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
                condition: Condition::Expr(cond),
                yes,
                no: Some(no),
                ..
            } => {
                let c = self.lower_tf_bool(file, *cond, locals, stack)?;
                let y = self.lower_tf_body(file, *yes, locals, stack)?;
                let n = self.lower_tf_body(file, *no, locals, stack)?;
                Ok(combine_if_pred(c, y, n))
            }
            Expr::Match { value, arms, .. } => {
                let scrut = *value;
                let arms = arms.clone();
                if let Ok(scrut_pred) = self.lower_tf_bool(file, scrut, locals, stack) {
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
                        let body_p = self.lower_tf_body(file, arm.body, locals, stack)?;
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
                        let pat_pred = self.lower_tf_int_pattern(file, arm.pattern, &lin)?;
                        let body_p = self.lower_tf_body(file, arm.body, locals, stack)?;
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
                                    matches!(
                                        &self.ast(def_file).ty(res).value,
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
                self.lower_tf_bool(file, expr, locals, stack)
            }
            _ => self.lower_tf_bool(file, expr, locals, stack),
        }
    }

    fn lower_tf_arg(
        &mut self,
        file: FileId,
        expr: ExprId,
        locals: &HashMap<DefinitionId, TfLocal>,
        stack: &mut HashSet<DefinitionId>,
    ) -> Result<TfLocal, LowerError> {
        if let Some(place) = self.lower_tf_place(file, expr, locals) {
            return Ok(TfLocal::Place(place));
        }
        if let Ok(lin) = self.lower_tf_lin(file, expr, locals) {
            return Ok(TfLocal::Lin(lin));
        }
        if let Ok(pred) = self.lower_tf_bool(file, expr, locals, stack) {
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
                low,
                high,
                inclusive,
            } => {
                let mut parts = Vec::new();
                if let Value::Int(n) = super::literal(low).map_err(|_| LowerError {
                    span: node.span,
                    reason: "non-integer range pattern",
                })? && let Some(c) = n.to_i128()
                {
                    parts.push(
                        LinExpr::compare(">=", scrut.clone(), LinExpr::Const(c)).ok_or(
                            LowerError {
                                span: node.span,
                                reason: "non-linear range comparison",
                            },
                        )?,
                    );
                }
                if let Value::Int(n) = super::literal(high).map_err(|_| LowerError {
                    span: node.span,
                    reason: "non-integer range pattern",
                })? && let Some(c) = n.to_i128()
                {
                    let op = if *inclusive { "<=" } else { "<" };
                    parts.push(
                        LinExpr::compare(op, scrut.clone(), LinExpr::Const(c)).ok_or(
                            LowerError {
                                span: node.span,
                                reason: "non-linear range comparison",
                            },
                        )?,
                    );
                }
                Ok(ProofPred::and(parts))
            }
            Pattern::Or(items) => {
                let mut alts = Vec::new();
                for &item in items {
                    alts.push(self.lower_tf_int_pattern(file, item, scrut)?);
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
                    if self.hir.definition(id).kind == lang_hir::DefinitionKind::Type
                        && let Some(stmt) = self.hir.definition(id).stmt
                        && matches!(
                            &self
                                .ast(self.hir.definition(id).name.span.file)
                                .stmt(stmt)
                                .value
                                .kind,
                            StmtKind::Type(decl)
                                if matches!(decl.definition, TypeDefinition::Function(_, _))
                        )
                    {
                        let sub = self.lower_type_fn_inner(id, stack)?;
                        let mut val_args = Vec::new();
                        if let Some(seg) = path.segments.last() {
                            for arg in &seg.arguments {
                                if let syntax::GenericArg::Value(arg_expr) = arg {
                                    val_args
                                        .push(self.lower_tf_arg(file, *arg_expr, locals, stack)?);
                                }
                            }
                        }
                        return substitute_tf_pred(&sub.pred, &val_args).ok_or(LowerError {
                            span,
                            reason: "could not substitute arguments into nested proof type function",
                        });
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
            Expr::Unary { op, value } if op.value == "!" => {
                Ok(self.lower_tf_bool(file, *value, locals, stack)?.negate())
            }
            Expr::Binary { op, left, right } => match op.value.as_str() {
                "&&" => Ok(ProofPred::and(vec![
                    self.lower_tf_bool(file, *left, locals, stack)?,
                    self.lower_tf_bool(file, *right, locals, stack)?,
                ])),
                "||" => Ok(ProofPred::or(vec![
                    self.lower_tf_bool(file, *left, locals, stack)?,
                    self.lower_tf_bool(file, *right, locals, stack)?,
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
                            self.lower_tf_bool(file, *left, locals, stack),
                            self.lower_tf_bool(file, *right, locals, stack),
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
            Expr::Call { callee, args } => {
                if let Expr::Path(path) = &self.ast(file).expr(*callee).value
                    && let Some(id) = self.resolve(path.span)
                {
                    if self.hir.intrinsic(id) == Some(Intrinsic::HasKey)
                        && let [c_arg, k_arg] = args.as_slice()
                        && let Some(c_place) = self.lower_tf_place(file, c_arg.value, locals)
                        && let Some(k_atom) = self.lower_tf_key_atom(file, k_arg.value, locals)
                    {
                        return Ok(ProofPred::Contains {
                            container: ProofAtom::Val(c_place),
                            key: k_atom,
                            negated: false,
                        });
                    }
                    if matches!(
                        self.hir.intrinsic(id),
                        Some(Intrinsic::FloatIsNonNaN | Intrinsic::FloatIsFinite)
                    ) && let [x_arg] = args.as_slice()
                        && let Some(x_place) = self.lower_tf_place(file, x_arg.value, locals)
                    {
                        let constraint = if self.hir.intrinsic(id) == Some(Intrinsic::FloatIsFinite)
                        {
                            FloatConstraint::Finite
                        } else {
                            FloatConstraint::NonNaN
                        };
                        return Ok(ProofPred::FloatBound {
                            atom: ProofAtom::Val(x_place),
                            constraint,
                            rhs: None,
                            negated: false,
                        });
                    }
                    if self.hir.intrinsic(id) == Some(Intrinsic::AllInBounds)
                        && let [e_arg, t_arg] = args.as_slice()
                        && let Some(e_place) = self.lower_tf_place(file, e_arg.value, locals)
                        && let Some(t_place) = self.lower_tf_place(file, t_arg.value, locals)
                    {
                        return Ok(ProofPred::AllInBounds {
                            elems: ProofAtom::Val(e_place),
                            target: ProofAtom::Val(t_place),
                            negated: false,
                        });
                    }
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
                        TfLocal::Pred(_) | TfLocal::Const(_) | TfLocal::FloatPlace(_) => {
                            Err(LowerError {
                                span,
                                reason: "non-integer value used in integer expression",
                            })
                        }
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
        tf_id: DefinitionId,
        angle_args: &[syntax::GenericArg],
    ) -> Option<Vec<Option<ExprId>>> {
        let def = self.hir.definition(tf_id);
        let stmt = def.stmt?;
        let StmtKind::Type(decl) = &self.ast(def.name.span.file).stmt(stmt).value.kind else {
            return None;
        };
        let TypeDefinition::Function(tf_params, _) = &decl.definition else {
            return None;
        };
        let (_, Some(_), trailing) = partition_type_fn_params(tf_params) else {
            return None;
        };
        let mut bound: Vec<Option<ExprId>> = vec![None; trailing.len()];
        for (idx, slot) in bound.iter_mut().enumerate() {
            if let Some(syntax::GenericArg::Value(expr)) = angle_args.get(idx) {
                *slot = Some(*expr);
            }
        }
        Some(bound)
    }

    /// Extract `(tf_id, extra_args_by_trailing_param_idx)` from a static proof guard AST node.
    pub(super) fn extract_static_proof_guard(
        &self,
        guard: &syntax::Path,
    ) -> Option<(DefinitionId, Vec<Option<ExprId>>)> {
        let tf_id = self.hir.resolve_static_proof_guard(guard)?;
        let angle_args = guard
            .segments
            .last()
            .map(|s| s.arguments.as_slice())
            .unwrap_or(&[]);
        let bound = self.extract_static_proof_angle_args(tf_id, angle_args)?;
        Some((tf_id, bound))
    }

    /// Extract `(tf_id, all_value_args)` from a standalone `where` static proof `Proof<arg0, arg1, ...>`.
    pub(super) fn extract_where_proof(
        &self,
        path: &syntax::Path,
    ) -> Option<(DefinitionId, Vec<Option<ExprId>>)> {
        let tf_id = self.hir.resolve_static_proof_guard(path)?;
        let def = self.hir.definition(tf_id);
        let stmt = def.stmt?;
        let StmtKind::Type(decl) = &self.ast(def.name.span.file).stmt(stmt).value.kind else {
            return None;
        };
        let TypeDefinition::Function(tf_params, _) = &decl.definition else {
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
        let mut bound: Vec<Option<ExprId>> = vec![None; 1 + trailing.len()];
        for (idx, slot) in bound.iter_mut().enumerate() {
            if let Some(syntax::GenericArg::Value(expr)) = angle_args.get(idx) {
                *slot = Some(*expr);
            }
        }
        Some((tf_id, bound))
    }

    fn where_proofs_of(
        &self,
        sig: &syntax::Signature,
        is_exit: bool,
    ) -> Vec<(DefinitionId, Vec<Option<ExprId>>, Span)> {
        let mut out = Vec::new();
        for wp in &sig.where_proofs {
            if wp.is_exit == is_exit
                && let Some((tf_id, args)) = self.extract_where_proof(&wp.path)
            {
                out.push((tf_id, args, wp.span));
            }
        }
        out
    }

    // -------------------------------------------------------------------------
    // 3. Callee Entry Seeding & Default Verification
    // -------------------------------------------------------------------------

    pub(super) fn param_static_proofs(
        &self,
        _file: FileId,
        param: &syntax::Parameter,
    ) -> Vec<(DefinitionId, Vec<Option<ExprId>>, Span)> {
        let mut out = Vec::new();
        for guard in &param.guards {
            if let Some((tf_id, extra)) = self.extract_static_proof_guard(guard) {
                out.push((tf_id, extra, guard.span));
            }
        }
        out
    }

    fn return_static_proofs(
        &self,
        _file: FileId,
        sig: &syntax::Signature,
    ) -> Vec<(DefinitionId, Vec<Option<ExprId>>, Span)> {
        let mut out = Vec::new();
        for guard in &sig.guards {
            if let Some((tf_id, extra)) = self.extract_static_proof_guard(guard) {
                out.push((tf_id, extra, guard.span));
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
            for (tf_id, extra, _) in self.param_static_proofs(env.file, p) {
                let Ok(lowered) = self.lower_type_fn(tf_id) else {
                    continue;
                };
                let mut arg_vals = Vec::with_capacity(1 + extra.len());
                arg_vals.push(ProofArgVal::Place(Place::local(param_id)));
                for opt in extra {
                    if let Some(e) = opt {
                        arg_vals.push(ProofArgVal::Expr(e));
                    } else {
                        arg_vals.push(ProofArgVal::Const(0));
                    }
                }
                let mut scratch = env.refinements.dbm.clone();
                if let Some(pred) =
                    self.instantiate_proof_pred(env, &mut scratch, &lowered.pred, &arg_vals)
                {
                    scratch.assume(&pred);
                    scratch.forget_temps();
                    env.refinements.dbm = scratch;
                }
            }
        }
        for (tf_id, args, _) in self.where_proofs_of(&fun.signature, false) {
            let Ok(lowered) = self.lower_type_fn(tf_id) else {
                continue;
            };
            let arg_vals: Vec<ProofArgVal> = args
                .into_iter()
                .map(|opt| opt.map_or(ProofArgVal::Const(0), ProofArgVal::Expr))
                .collect();
            let mut scratch = env.refinements.dbm.clone();
            if let Some(pred) =
                self.instantiate_proof_pred(env, &mut scratch, &lowered.pred, &arg_vals)
            {
                scratch.assume(&pred);
                scratch.forget_temps();
                env.refinements.dbm = scratch;
            }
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
                if let Some(e) = opt {
                    arg_vals.push(ProofArgVal::Expr(e));
                } else {
                    arg_vals.push(ProofArgVal::Const(0));
                }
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
            let Ok(lowered) = self.lower_type_fn(tf_id) else {
                continue;
            };
            let mut arg_vals = Vec::with_capacity(1 + extra.len());
            arg_vals.push(ProofArgVal::Place(Place::local(local_id)));
            for opt in extra {
                if let Some(e) = opt {
                    arg_vals.push(ProofArgVal::Expr(e));
                } else {
                    arg_vals.push(ProofArgVal::Const(0));
                }
            }
            let mut scratch = env.refinements.dbm.clone();
            if let Some(pred) =
                self.instantiate_proof_pred(env, &mut scratch, &lowered.pred, &arg_vals)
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
                if let Some(e) = opt {
                    arg_vals.push(ProofArgVal::Expr(e));
                } else {
                    arg_vals.push(ProofArgVal::Const(0));
                }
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
        if env.return_proofs.is_empty() && env.exit_where_proofs.is_empty() {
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
            let lowered_opt = self.lower_type_fn(tf_id).ok();
            // Case 1: Subject-independent unconditional postcondition (e.g. `Always<cond>`).
            // Checked unconditionally on every return path (including `None` / `Err` / implicit `()`).
            if let Some(ref lowered) = lowered_opt
                && !lowered.pred.mentions_param0()
            {
                let mut arg_vals = Vec::with_capacity(1 + extra.len());
                arg_vals.push(ProofArgVal::Const(0));
                for opt in extra {
                    if let Some(e) = opt {
                        arg_vals.push(ProofArgVal::Expr(e));
                    } else {
                        arg_vals.push(ProofArgVal::Const(0));
                    }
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
                    if let Some(e) = opt {
                        arg_vals.push(ProofArgVal::Expr(e));
                    } else {
                        arg_vals.push(ProofArgVal::Const(0));
                    }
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
                if let Some(e) = opt {
                    arg_vals.push(ProofArgVal::Expr(e));
                } else {
                    arg_vals.push(ProofArgVal::Const(0));
                }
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

        let exit_where_proofs = exit_env.exit_where_proofs.clone();
        for guard in exit_where_proofs {
            let Some((tf_id, args)) = self.extract_where_proof(&guard) else {
                continue;
            };
            let arg_vals: Vec<ProofArgVal> = args
                .into_iter()
                .map(|opt| opt.map_or(ProofArgVal::Const(0), ProofArgVal::Expr))
                .collect();
            self.verify_proof_obligation(
                &mut exit_env,
                tf_id,
                &arg_vals,
                report_span,
                guard.span,
                "function exit does not satisfy static proof",
            );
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
        extra: &[Option<ExprId>],
    ) -> bool {
        let Some(call_proofs) = env.refinements.call_proofs.get(&expr).cloned() else {
            return false;
        };
        let Ok(lowered) = self.lower_type_fn(tf_id) else {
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
            if let Some(e) = opt {
                arg_vals.push(ProofArgVal::Expr(*e));
            } else {
                arg_vals.push(ProofArgVal::Const(0));
            }
        }
        self.instantiate_proof_pred(env, &mut scratch, &lowered.pred, &arg_vals)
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
            Some(
                Intrinsic::ArrayInsert
                    | Intrinsic::ArraySwap
                    | Intrinsic::ArrayRemove
                    | Intrinsic::StringAt
            )
        );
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
        if ret_proofs.is_empty() && exit_where_proofs.is_empty() {
            return;
        }
        let params = fun.signature.params.clone();

        let is_fallible = self
            .callables
            .get(&callee_id)
            .map(|c| self.normalize(&c.result))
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
        for (tf_id, extra, _) in ret_proofs {
            let Ok(lowered) = self.lower_type_fn(tf_id) else {
                continue;
            };
            // Resolve each extra arg to a caller-side `CallerArgRef` (Place / Const / Len / Atom / Pred).
            let mut extra_resolved: Vec<Option<CallerArgRef>> = Vec::with_capacity(extra.len());
            for opt in extra {
                extra_resolved.push(opt.and_then(|e| {
                    self.resolve_callee_guard_arg_for_return(env, def_file, e, &formal_to_caller)
                }));
            }
            if let Some(pred) = instantiate_return_proof_pred(
                &mut env.refinements.dbm,
                &lowered.pred,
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
            let Ok(lowered) = self.lower_type_fn(tf_id) else {
                continue;
            };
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
                if let Some(pred) =
                    self.instantiate_proof_pred(env, &mut scratch, &lowered.pred, &arg_vals)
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
        let lowered = match self.lower_type_fn(tf_id) {
            Ok(l) => l,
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
        let goal = self.instantiate_proof_pred(env, scratch, &lowered.pred, arg_vals);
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
                ProofArgVal::Expr(e) => {
                    if let Some(c) = self.const_int_in_dbm(env, dbm, *e) {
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
    fn eval_type_fn_const(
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
        for tp in type_params {
            if let Some(pid) = self.resolve(tp.name.span) {
                local.generics.insert(pid, GenericValue::Type(self.fresh()));
            }
        }
        let mut bound_params: Vec<(&syntax::GenericParam, GenericValue)> = Vec::new();
        if let Some(id) = self.resolve(subject.name.span)
            && let Some(val) = const_values.first()
        {
            let gv = GenericValue::Data(val.clone());
            local.generics.insert(id, gv.clone());
            bound_params.push((subject, gv));
        }
        for (idx, param) in trailing.iter().enumerate() {
            if let Some(id) = self.resolve(param.name.span)
                && let Some(val) = const_values.get(idx + 1)
            {
                let gv = GenericValue::Data(val.clone());
                local.generics.insert(id, gv.clone());
                bound_params.push((param, gv));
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
                let Ok(lowered) = self.lower_type_fn(tf_id) else {
                    return true;
                };
                let mut scratch = env.refinements.dbm.clone();
                let arg_vals: Vec<ProofArgVal> = const_values
                    .iter()
                    .filter_map(|v| match v {
                        Value::Int(n) => n.to_i128().map(ProofArgVal::Const),
                        Value::Str(s) => Some(ProofArgVal::KeyConst(KeyConst::Str(s.clone()))),
                        Value::Bool(b) => Some(ProofArgVal::KeyConst(KeyConst::Bool(*b))),
                        Value::Bytes(b) => Some(ProofArgVal::KeyConst(KeyConst::Bytes(b.clone()))),
                        Value::Unit => Some(ProofArgVal::KeyConst(KeyConst::Unit)),
                        _ => None,
                    })
                    .collect();
                if arg_vals.len() != const_values.len() {
                    return true;
                }
                self.instantiate_proof_pred(env, &mut scratch, &lowered.pred, &arg_vals)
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
            ProofPred::AllInBounds {
                elems,
                target,
                negated,
            } => ProofPred::AllInBounds {
                elems: self.resolve_proof_membership_atom(env, dbm, elems, arg_vals)?,
                target: self.resolve_proof_membership_atom(env, dbm, target, arg_vals)?,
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
            Expr::Call { callee, args } => {
                if let Expr::Path(path) = &ast.expr(*callee).value
                    && let Some(id) = self.resolve(path.span)
                    && (matches!(
                        self.hir.intrinsic(id),
                        Some(Intrinsic::HasKey | Intrinsic::MapContains)
                    ) || self.is_set_stdlib_callee(id, "contains"))
                    && let [c_arg, k_arg] = args.as_slice()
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
        guard_arg: ExprId,
        formal_to_caller: &HashMap<DefinitionId, ExprId>,
    ) -> Option<ProofArgVal> {
        let ast = self.ast(def_file);
        match &ast.expr(guard_arg).value {
            Expr::Literal(lit) => match super::literal(lit).ok()? {
                Value::Int(n) => Some(ProofArgVal::Const(n.to_i128()?)),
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
                let base_val =
                    self.eval_callee_guard_arg(env, def_file, *base, formal_to_caller)?;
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
                let inner = self.eval_callee_guard_arg(env, def_file, *value, formal_to_caller)?;
                match inner {
                    ProofArgVal::Const(c) => Some(ProofArgVal::Const(c.checked_neg()?)),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    pub(super) fn eval_mapped_guard_arg(
        &self,
        def_file: FileId,
        guard_arg: ExprId,
        formal_to_local: &HashMap<DefinitionId, DefinitionId>,
    ) -> Option<ProofArgVal> {
        let ast = self.ast(def_file);
        match &ast.expr(guard_arg).value {
            Expr::Literal(lit) => match super::literal(lit).ok()? {
                Value::Int(n) => Some(ProofArgVal::Const(n.to_i128()?)),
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
                let base_val = self.eval_mapped_guard_arg(def_file, *base, formal_to_local)?;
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
                let inner = self.eval_mapped_guard_arg(def_file, *value, formal_to_local)?;
                match inner {
                    ProofArgVal::Const(c) => Some(ProofArgVal::Const(c.checked_neg()?)),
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
                let Ok(lowered) = self.lower_type_fn(tf_id) else {
                    continue;
                };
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
                    && let Some(pred) =
                        self.instantiate_proof_pred(local, &mut scratch, &lowered.pred, &arg_vals)
                {
                    scratch.assume(&pred);
                    scratch.forget_temps();
                    local.refinements.dbm = scratch;
                }
            }
        }
        for (tf_id, args, _) in self.where_proofs_of(&op_fun.signature, false) {
            let Ok(lowered) = self.lower_type_fn(tf_id) else {
                continue;
            };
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
                && let Some(pred) =
                    self.instantiate_proof_pred(local, &mut scratch, &lowered.pred, &arg_vals)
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
            let mentions_p0 = self
                .lower_type_fn(tf_id)
                .ok()
                .is_none_or(|l| l.pred.mentions_param0());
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
        ProofPred::AllInBounds {
            elems,
            target,
            negated,
        } => ProofPred::AllInBounds {
            elems: map_atom(dbm, elems, extra_resolved)?,
            target: map_atom(dbm, target, extra_resolved)?,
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
        ProofPred::AllInBounds {
            elems,
            target,
            negated,
        } => ProofPred::AllInBounds {
            elems: subst_raw_atom(elems, args)?,
            target: subst_raw_atom(target, args)?,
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
        for (idx, param) in signature.params.iter().enumerate() {
            let subject = TfLocal::Place(ProofPlace {
                param_idx: idx,
                path: Vec::new(),
                is_entry: false,
            });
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
        }

        for wp in &signature.where_proofs {
            if !wp.is_exit && self.hir.resolve_static_proof_guard(&wp.path).is_some() {
                param_proofs.push(self.export_where_proof(file, &wp.path, &param_locals));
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
        let ret_subject = TfLocal::Place(ProofPlace {
            param_idx: 0,
            path: Vec::new(),
            is_entry: false,
        });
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
        for wp in &signature.where_proofs {
            if wp.is_exit && self.hir.resolve_static_proof_guard(&wp.path).is_some() {
                return_proofs.push(self.export_where_proof(file, &wp.path, &return_locals));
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
        for guard in &decl.guards {
            if self.hir.resolve_static_proof_guard(guard).is_none() {
                continue;
            }
            let subject = TfLocal::Place(ProofPlace {
                param_idx: 0,
                path: Vec::new(),
                is_entry: false,
            });
            proofs.push(self.export_single_guard(file, guard, subject, &empty, false));
        }
        if !proofs.is_empty() {
            self.exported_type_invariants.insert(type_id, proofs);
        }
    }

    /// Verifies every static invariant `|> Guard` declared on `adt` against the constructor payload.
    pub(super) fn verify_type_invariants(
        &mut self,
        env: &mut Env,
        adt: &super::Adt,
        subject: ProofArgVal,
        report_span: Span,
    ) {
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
                            let Ok(lowered) = self.lower_type_fn(tf_id) else {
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
                                    && let Some(pred) = self.instantiate_proof_pred(
                                        env,
                                        &mut scratch,
                                        &lowered.pred,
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
                        _ => {}
                    }
                    seen.remove(&adt.definition);
                }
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
        if let Some((tf_id, extra)) = self.extract_static_proof_guard(guard)
            && let Ok(lowered) = self.lower_type_fn(tf_id)
        {
            let mut tf_args = Vec::with_capacity(1 + extra.len());
            tf_args.push(subject);
            let mut all_lowered = true;
            for opt in extra {
                if let Some(expr) = opt
                    && let Some(val) = self.lower_export_arg(file, expr, locals)
                {
                    tf_args.push(val);
                } else {
                    all_lowered = false;
                    break;
                }
            }
            if all_lowered && let Some(pred) = substitute_tf_pred(&lowered.pred, &tf_args) {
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
        if let Some((tf_id, args)) = self.extract_where_proof(path)
            && let Ok(lowered) = self.lower_type_fn(tf_id)
        {
            let mut tf_args = Vec::with_capacity(args.len());
            let mut all_lowered = true;
            for opt in args {
                if let Some(expr) = opt
                    && let Some(val) = self.lower_export_arg(file, expr, locals)
                {
                    tf_args.push(val);
                } else {
                    all_lowered = false;
                    break;
                }
            }
            if all_lowered && let Some(pred) = substitute_tf_pred(&lowered.pred, &tf_args) {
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
            condition: Condition::Expr(cond),
            yes,
            no: Some(no),
            ..
        } = self.ast(env.file).expr(body_expr).value.clone()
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
            let Some((tf_id, args)) = self.extract_where_proof(&wp.path) else {
                continue;
            };
            let arg_vals: Vec<ProofArgVal> = args
                .into_iter()
                .map(|opt| opt.map_or(ProofArgVal::Const(0), ProofArgVal::Expr))
                .collect();
            self.verify_proof_obligation(env, tf_id, &arg_vals, report_span, wp.span, msg_prefix);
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
            let Some((tf_id, args)) = self.extract_where_proof(&wp.path) else {
                continue;
            };
            let Ok(lowered) = self.lower_type_fn(tf_id) else {
                continue;
            };
            let arg_vals: Vec<ProofArgVal> = args
                .into_iter()
                .map(|opt| opt.map_or(ProofArgVal::Const(0), ProofArgVal::Expr))
                .collect();
            let mut scratch = dbm.clone();
            if let Some(pred) =
                self.instantiate_proof_pred(env, &mut scratch, &lowered.pred, &arg_vals)
            {
                scratch.assume(&pred);
                scratch.forget_temps();
                *dbm = scratch;
            }
        }
    }

    /// Splits a `proof rank` expression into lexicographic component expressions (`(a, b)` -> `[a, b]`, `x` -> `[x]`).
    pub(super) fn rank_components(&self, file: FileId, rank_expr: ExprId) -> Vec<ExprId> {
        match &self.ast(file).expr(rank_expr).value {
            Expr::Tuple(items) if !items.is_empty() => items.clone(),
            _ => vec![rank_expr],
        }
    }

    /// Verifies each integer component of a `proof rank` expression is `>= 0` (well-founded below by 0)
    /// and returns fresh snapshot atoms recording the entry/loop-head rank values.
    pub(super) fn snapshot_and_verify_rank(
        &mut self,
        env: &mut Env,
        rank_expr: ExprId,
        report_span: Span,
    ) -> Option<Vec<Atom>> {
        if env.shadow {
            return None;
        }
        let comps = self.rank_components(env.file, rank_expr);
        let mut snaps = Vec::with_capacity(comps.len());
        let mut ok = true;
        for comp in comps {
            let comp_span = self.ast(env.file).expr(comp).span;
            let mut rank_env = env.clone();
            rank_env.phase = Phase::Proof;
            let ty = self.expr(&mut rank_env, comp, None);
            let norm = self.normalize(&ty);
            if matches!(norm, Ty::Int) {
                let snap = env.refinements.dbm.fresh_temp();
                let mut scratch = env.refinements.dbm.clone();
                self.constrain_expr(env, &mut scratch, &snap, comp);
                if !scratch.is_nonneg(&snap) {
                    self.error(
                        Code::E0323,
                        comp_span.join(report_span),
                        "termination measure component is not proved >= 0",
                    );
                    ok = false;
                }
                let mut next_dbm = env.refinements.dbm.clone();
                // For `hi - lo`, snapshot `hi` and `lo` into immutable temps so body mutations
                // to `hi` / `lo` do not erase `old_snap == hi_old - lo_old`!
                if let Expr::Binary { op, left, right } = &self.ast(env.file).expr(comp).value
                    && op.value == "-"
                {
                    let hi_snap = next_dbm.fresh_temp();
                    let lo_snap = next_dbm.fresh_temp();
                    self.constrain_expr(env, &mut next_dbm, &hi_snap, *left);
                    self.constrain_expr(env, &mut next_dbm, &lo_snap, *right);
                    next_dbm.add_diff_eq(snap.clone(), hi_snap, lo_snap, 0);
                } else {
                    self.constrain_expr(env, &mut next_dbm, &snap, comp);
                }
                env.refinements.dbm = next_dbm;
                snaps.push(snap);
            } else if matches!(norm, Ty::Bool) {
                let snap = env.refinements.dbm.fresh_temp();
                snaps.push(snap);
            } else if norm.contains_writable_member_schema() {
                self.error(
                    Code::E0323,
                    comp_span,
                    "structural 'proof rank' requires a deeply immutable type (mutable graphs may contain cycles)",
                );
                ok = false;
            } else {
                let snap = env.refinements.dbm.fresh_temp();
                snaps.push(snap);
            }
        }
        ok.then_some(snaps)
    }

    /// Verifies lexicographic strict decrease `(new_0, ..., new_{k-1}) < (old_0, ..., old_{k-1})`
    /// against `env.refinements.dbm`.
    pub(super) fn verify_rank_decrease(
        &mut self,
        env: &Env,
        rank_expr: ExprId,
        old_snaps: &[Atom],
        report_span: Span,
    ) -> bool {
        if env.shadow || env.refinements.dbm.unsat {
            return true;
        }
        let comps = self.rank_components(env.file, rank_expr);
        if comps.len() != old_snaps.len() {
            return false;
        }
        let mut scratch = env.refinements.dbm.clone();
        // Fast exact check for single difference rank `hi - lo` (two-pointer / binary search):
        // `(hi_new - lo_new) - (hi_old - lo_old) <= diff_ub(hi_new, hi_old) + diff_ub(lo_old, lo_new) <= -1`.
        if let [only_comp] = comps.as_slice()
            && let Expr::Binary { op, left, right } = &self.ast(env.file).expr(*only_comp).value
            && op.value == "-"
            && old_snaps.len() == 1
            && let Some(old_snap) = old_snaps.first()
        {
            let new_t = scratch.fresh_temp();
            self.constrain_expr(env, &mut scratch, &new_t, *only_comp);
            if scratch.entails_le(&new_t, old_snap, -1) && scratch.is_nonneg(&new_t) {
                return true;
            }
            // Also check via `diff_eq` recorded at snapshot time: `old_snap == hi_old - lo_old`.
            let hi_new = scratch.fresh_temp();
            let lo_new = scratch.fresh_temp();
            self.constrain_expr(env, &mut scratch, &hi_new, *left);
            self.constrain_expr(env, &mut scratch, &lo_new, *right);
            if let Some((hi_old, lo_old)) = scratch.find_diff_eq_operands(old_snap)
                && let (Some(d_hi), Some(d_lo)) = (
                    scratch.diff_ub(&hi_new, &hi_old),
                    scratch.diff_ub(&lo_old, &lo_new),
                )
                && d_hi.checked_add(d_lo).is_some_and(|sum| sum <= -1)
                && scratch.entails_le(&lo_new, &hi_new, 0)
            {
                return true;
            }
        }
        let mut new_atoms = Vec::with_capacity(comps.len());
        for &comp in &comps {
            let t = scratch.fresh_temp();
            self.constrain_expr(env, &mut scratch, &t, comp);
            new_atoms.push(t);
        }
        // Build lexicographic strict decrease predicate:
        // `(new_0 < old_0) || (new_0 == old_0 && new_1 < old_1) || ...`
        let mut disjuncts = Vec::with_capacity(comps.len());
        let mut prefix_eqs = Vec::new();
        for (new_a, old_a) in new_atoms.iter().zip(old_snaps.iter()) {
            let mut branch = prefix_eqs.clone();
            // `new_a - old_a <= -1` (strict decrease) AND `0 - new_a <= 0` (remains >= 0).
            branch.push(ProofPred::diff_le(
                Some(new_a.clone()),
                Some(old_a.clone()),
                -1,
            ));
            branch.push(ProofPred::diff_le(None, Some(new_a.clone()), 0));
            disjuncts.push(ProofPred::and(branch));
            prefix_eqs.push(ProofPred::diff_eq(
                Some(new_a.clone()),
                Some(old_a.clone()),
                0,
            ));
        }
        let goal = ProofPred::or(disjuncts);
        if !scratch.entails(&goal) {
            self.error(
                Code::E0323,
                report_span,
                "termination measure 'proof rank' did not strictly decrease",
            );
            return false;
        }
        true
    }

    /// Checks a self-recursive call against the enclosing function's `proof rank`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn verify_recursive_rank_call(
        &mut self,
        env: &Env,
        fn_id: DefinitionId,
        rank_file: FileId,
        formal_ids: &[Option<DefinitionId>],
        rank_expr: ExprId,
        arg_by_formal: &[Option<ExprId>],
        call_span: Span,
    ) -> bool {
        if env.shadow || env.refinements.dbm.unsat || env.file != rank_file {
            return true;
        }
        let _ = fn_id;
        let comps = self.rank_components(rank_file, rank_expr);
        let mut scratch = env.refinements.dbm.clone();
        let mut old_atoms = Vec::with_capacity(comps.len());
        let mut new_atoms = Vec::with_capacity(comps.len());
        for &comp in &comps {
            // Simple direct formal parameter rank `proof rank b` or `proof rank (m, n)`.
            let Expr::Path(path) = &self.ast(rank_file).expr(comp).value else {
                // Non-trivial expression rank: evaluate old directly, conservatively require simple param match.
                return true;
            };
            let Some(param_def) = self.resolve(path.span) else {
                return true;
            };
            let Some(formal_idx) = formal_ids.iter().position(|id| *id == Some(param_def)) else {
                return true;
            };
            let Some(Some(arg_expr)) = arg_by_formal.get(formal_idx) else {
                return true;
            };
            let old_a = Atom::Val(Place::local(param_def));
            scratch.ensure_atom(old_a.clone());
            let new_t = scratch.fresh_temp();
            self.constrain_expr(env, &mut scratch, &new_t, *arg_expr);
            old_atoms.push(old_a);
            new_atoms.push(new_t);
        }
        let mut disjuncts = Vec::with_capacity(comps.len());
        let mut prefix_eqs = Vec::new();
        for (new_a, old_a) in new_atoms.iter().zip(old_atoms.iter()) {
            let mut branch = prefix_eqs.clone();
            branch.push(ProofPred::diff_le(
                Some(new_a.clone()),
                Some(old_a.clone()),
                -1,
            ));
            branch.push(ProofPred::diff_le(None, Some(new_a.clone()), 0));
            disjuncts.push(ProofPred::and(branch));
            prefix_eqs.push(ProofPred::diff_eq(
                Some(new_a.clone()),
                Some(old_a.clone()),
                0,
            ));
        }
        let goal = ProofPred::or(disjuncts);
        if !scratch.entails(&goal) {
            self.error(
                Code::E0323,
                call_span,
                "recursive call does not strictly decrease 'proof rank' termination measure",
            );
            return false;
        }
        true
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
}
