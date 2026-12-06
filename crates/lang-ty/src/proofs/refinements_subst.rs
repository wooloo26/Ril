use std::collections::HashMap;

use lang_hir::DefinitionId;
use lang_source::span::FileId;
use lang_syntax::syntax::ExprId;
use num_traits::ToPrimitive;

use crate::{
    Ty, Value,
    check::{Checker, Env},
    dbm::{Atom, Dbm, KeyConst, ProofPred},
};

use super::{CallReturnProof, CallerArgRef, LinExpr, ProofArgVal, ReturnAtom};

impl Checker<'_> {
    pub(crate) fn caller_expr_to_bound(&self, env: &Env, expr: ExprId) -> Option<crate::BoundExpr> {
        if let Some(c) = self.const_int_in_dbm(env.dbm_ctx(), &env.flow.refinements.dbm, expr) {
            return Some(crate::BoundExpr::Const(c));
        }
        if let Some(p) = self.resolve_place(env, expr) {
            return Some(crate::BoundExpr::Place(p, 0));
        }
        Some(crate::BoundExpr::Expr(env.ctx.file, expr))
    }

    pub(crate) fn extract_implicit_index_bindings(
        &self,
        env: &Env,
        param_ty: &Ty,
        caller_expr: ExprId,
        out: &mut HashMap<DefinitionId, crate::BoundExpr>,
    ) {
        let norm = self.normalize(param_ty);
        let Ty::Refined(base, refs) = norm else {
            return;
        };
        for r in &refs {
            match r {
                crate::TypeRefinement::ArrayLen {
                    lo: Some(crate::BoundExpr::Place(p1, 0)),
                    hi: Some(crate::BoundExpr::Place(p2, 0)),
                    inclusive: true,
                } if p1 == p2 && p1.path.is_empty() && self.hir.is_erased_index(p1.root) => {
                    if !out.contains_key(&p1.root) {
                        if let Some(n) = self.literal_collection_len(env, caller_expr) {
                            out.insert(p1.root, crate::BoundExpr::Const(n as i128));
                        } else if let Some(place) = self.resolve_place(env, caller_expr) {
                            out.insert(p1.root, crate::BoundExpr::Len(place, 0));
                        } else if let Some(actual_ty) = self
                            .types
                            .get(&self.ast(env.ctx.file).expr(caller_expr).span)
                            .map(|t| self.normalize(t))
                            && let Ty::Refined(_, a_refs) = actual_ty
                        {
                            for ar in a_refs {
                                if let crate::TypeRefinement::ArrayLen {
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
                crate::TypeRefinement::SingletonExpr(crate::BoundExpr::Place(p, 0))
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
                .get(&self.ast(env.ctx.file).expr(caller_expr).span)
                .map(|t| self.normalize(t))
            && let Ty::Array(actual_elem) = actual_ty.erased_base()
            && let Ty::Refined(_, inner_param_refs) = self.normalize(&elem_param.ty)
            && let Ty::Refined(_, inner_actual_refs) = self.normalize(&actual_elem.ty)
        {
            for r in &inner_param_refs {
                if let crate::TypeRefinement::ArrayLen {
                    lo: Some(crate::BoundExpr::Place(p1, 0)),
                    hi: Some(crate::BoundExpr::Place(p2, 0)),
                    inclusive: true,
                } = r
                    && p1 == p2
                    && p1.path.is_empty()
                    && self.hir.is_erased_index(p1.root)
                    && !out.contains_key(&p1.root)
                {
                    for ar in &inner_actual_refs {
                        if let crate::TypeRefinement::ArrayLen {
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

    pub(super) fn substitute_bound(
        bound: &crate::BoundExpr,
        subst: &HashMap<DefinitionId, crate::BoundExpr>,
    ) -> crate::BoundExpr {
        match bound {
            crate::BoundExpr::Place(p, off) if p.path.is_empty() => {
                if let Some(repl) = subst.get(&p.root) {
                    match repl {
                        crate::BoundExpr::Const(c) => {
                            crate::BoundExpr::Const(c.saturating_add(*off))
                        }
                        crate::BoundExpr::Place(rp, roff) => {
                            crate::BoundExpr::Place(rp.clone(), roff.saturating_add(*off))
                        }
                        crate::BoundExpr::Len(rp, roff) => {
                            crate::BoundExpr::Len(rp.clone(), roff.saturating_add(*off))
                        }
                        other => other.clone(),
                    }
                } else {
                    bound.clone()
                }
            }
            crate::BoundExpr::Len(p, off) if p.path.is_empty() => {
                if let Some(crate::BoundExpr::Place(rp, 0)) = subst.get(&p.root) {
                    crate::BoundExpr::Len(rp.clone(), *off)
                } else {
                    bound.clone()
                }
            }
            other => other.clone(),
        }
    }

    pub(super) fn substitute_ty_bounds(
        &self,
        ty: &Ty,
        subst: &HashMap<DefinitionId, crate::BoundExpr>,
    ) -> Ty {
        if subst.is_empty() {
            return ty.clone();
        }
        match self.normalize(ty) {
            Ty::Refined(base, refs) => {
                let new_base = self.substitute_ty_bounds(&base, subst);
                let new_refs = refs
                    .into_iter()
                    .map(|r| match r {
                        crate::TypeRefinement::IntRange { lo, hi, inclusive } => {
                            crate::TypeRefinement::IntRange {
                                lo: lo.as_ref().map(|b| Self::substitute_bound(b, subst)),
                                hi: hi.as_ref().map(|b| Self::substitute_bound(b, subst)),
                                inclusive,
                            }
                        }
                        crate::TypeRefinement::FloatRange { lo, hi, inclusive } => {
                            let subst_fb = |b: &crate::FloatBound| -> crate::FloatBound {
                                match b {
                                    crate::FloatBound::Place(p) => {
                                        if let Some(crate::BoundExpr::Place(caller_p, 0)) =
                                            subst.get(&p.root)
                                        {
                                            let mut merged = caller_p.clone();
                                            merged.path.extend(p.path.iter().cloned());
                                            crate::FloatBound::Place(merged)
                                        } else {
                                            b.clone()
                                        }
                                    }
                                    _ => b.clone(),
                                }
                            };
                            crate::TypeRefinement::FloatRange {
                                lo: lo.as_ref().map(subst_fb),
                                hi: hi.as_ref().map(subst_fb),
                                inclusive,
                            }
                        }
                        crate::TypeRefinement::ArrayLen { lo, hi, inclusive } => {
                            crate::TypeRefinement::ArrayLen {
                                lo: lo.as_ref().map(|b| Self::substitute_bound(b, subst)),
                                hi: hi.as_ref().map(|b| Self::substitute_bound(b, subst)),
                                inclusive,
                            }
                        }
                        crate::TypeRefinement::SingletonExpr(b) => {
                            crate::TypeRefinement::SingletonExpr(Self::substitute_bound(&b, subst))
                        }
                        crate::TypeRefinement::ValueUnion(members) => {
                            crate::TypeRefinement::ValueUnion(
                                members
                                    .into_iter()
                                    .map(|m| match m {
                                        crate::ValueUnionMember::IntRange { lo, hi, inclusive } => {
                                            crate::ValueUnionMember::IntRange {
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

    pub(super) fn bound_expr_to_return_lin(
        &self,
        env: &Env,
        dbm: &mut Dbm,
        bound: &crate::BoundExpr,
    ) -> Option<LinExpr<ReturnAtom>> {
        let lin = self.bound_expr_to_lin(env.dbm_ctx(), dbm, bound)?;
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

    pub(super) fn collect_return_ty_call_proofs(
        &mut self,
        env: &mut Env,
        _def_file: FileId,
        ret_ty: &Ty,
        formal_to_caller: &HashMap<DefinitionId, ExprId>,
        bound_subst: &HashMap<DefinitionId, crate::BoundExpr>,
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
                let mut scratch = env.flow.refinements.dbm.clone();
                for r in refs {
                    match r {
                        crate::TypeRefinement::IntRange { lo, hi, inclusive } => {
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
                        crate::TypeRefinement::FloatRange { lo, hi, inclusive } => {
                            let mut parts = Vec::new();
                            let fb_to_ret = |fb: &crate::FloatBound| -> Option<ReturnAtom> {
                                match fb {
                                    crate::FloatBound::Const(bits) => Some(ReturnAtom::Caller(
                                        Atom::KeyConst(KeyConst::F64(*bits)),
                                    )),
                                    crate::FloatBound::Place(p) => {
                                        Some(ReturnAtom::Caller(Atom::Val(p.clone())))
                                    }
                                    crate::FloatBound::Expr(file, expr) => {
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
                                    constraint: crate::dbm::FloatConstraint::Ge,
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
                                        crate::dbm::FloatConstraint::Le
                                    } else {
                                        crate::dbm::FloatConstraint::Lt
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
                        crate::TypeRefinement::ArrayLen { lo, hi, inclusive } => {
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
                        crate::TypeRefinement::SingletonExpr(bound) => {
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
                        crate::TypeRefinement::BoolSingleton { file, pred } => {
                            let caller_pred: Option<ProofPred<Atom>> = match pred {
                                crate::BoolSingletonPred::Has { container, key } => {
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
                                crate::BoolSingletonPred::Expr(expr_id) => {
                                    let mut scratch = env.flow.refinements.dbm.clone();
                                    self.lower_callee_expr_pred(
                                        env,
                                        &mut scratch,
                                        *file,
                                        *expr_id,
                                        formal_to_caller,
                                        bound_subst,
                                    )
                                }
                                crate::BoolSingletonPred::Named { tf_id, value_args } => {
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
                                        let mut scratch = env.flow.refinements.dbm.clone();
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
}
