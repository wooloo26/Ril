use std::collections::HashMap;

use lang_hir::DefinitionId;
use lang_syntax::syntax::ExprId;
use num_traits::ToPrimitive;

use crate::{
    Ty, Value,
    check::{Checker, Env},
    solver::{Atom, Dbm, KeyConst, ProofPred},
};

use super::{CallReturnProof, CallerArgRef, LinExpr, ProofArgVal, ReturnAtom};

impl Checker<'_> {
    pub(super) fn static_bound_substitutions(
        &self,
        bindings: &HashMap<DefinitionId, crate::GenericValue>,
    ) -> HashMap<DefinitionId, crate::BoundExpr> {
        bindings
            .iter()
            .filter_map(|(&id, value)| {
                if let crate::GenericValue::Data(Value::Int(n)) = value {
                    Some((id, crate::BoundExpr::Const(n.to_i128()?)))
                } else {
                    None
                }
            })
            .collect()
    }

    /// A nonlinear expression can be evaluated once all its lexical meta
    /// inputs are supplied. Never look it up in the caller's syntax tree.
    pub(crate) fn resolve_meta_bounds(
        &mut self,
        ty: Ty,
        bindings: &HashMap<DefinitionId, crate::GenericValue>,
    ) -> Ty {
        if bindings.is_empty()
            || !bindings
                .values()
                .any(|v| matches!(v, crate::GenericValue::Data(_)))
        {
            return ty;
        }
        crate::check::transform(&ty, &mut |candidate| {
            let Ty::Refined(base, refs) = candidate else {
                return None;
            };
            let mut refs = refs.clone();
            for r in &mut refs {
                let (crate::TypeRefinement::ArrayLen { lo, hi, .. }
                | crate::TypeRefinement::IntRange { lo, hi, .. }) = r
                else {
                    continue;
                };
                for b in lo.iter_mut().chain(hi) {
                    let crate::BoundExpr::Expr(file, expr) = *b else {
                        continue;
                    };
                    if !self
                        .hir
                        .references_within(self.ast(file).expr(expr).span)
                        .any(|(_, id)| bindings.contains_key(&id))
                    {
                        continue;
                    }
                    let mut local = Env::new(file, self.hir.module_scope(file));
                    local.ctx.phase = crate::check::Phase::TypeEval;
                    local.generics_mut().values = bindings.clone();
                    match self.evaluate_static(&local, expr) {
                        Ok(Value::Int(n)) if let Some(c) = n.to_i128() => {
                            *b = crate::BoundExpr::Const(c);
                        }
                        Err(
                            error @ (crate::eval::Signal::CompileError { .. }
                            | crate::eval::Signal::Error(lang_source::diag::Code::E0811, ..)),
                        ) => {
                            self.error_diag(error.diagnostic(self.ast(file).expr(expr).span));
                        }
                        _ => {}
                    }
                }
            }
            let base = self.resolve_meta_bounds((**base).clone(), bindings);
            Some(Ty::Refined(Box::new(base), refs))
        })
    }

    pub(crate) fn caller_expr_to_bound(&self, env: &Env, expr: ExprId) -> Option<crate::BoundExpr> {
        if let Some(c) = self.const_int_in_dbm(env.dbm_ctx(), &env.flow.refinements.dbm, expr) {
            return Some(crate::BoundExpr::Const(c));
        }
        if let Some(p) = self.resolve_place(env, expr) {
            return Some(crate::BoundExpr::Place(p, 0));
        }
        if let lang_syntax::syntax::Expr::Call { callee, args } =
            &self.ast(env.ctx.file).expr(expr).value
            && let lang_syntax::syntax::Expr::Path(path) =
                &self.ast(env.ctx.file).expr(*callee).value
            && let Some(id) = self.resolve(path.span)
            && self.hir.intrinsic(id) == Some(lang_hir::Intrinsic::Clone)
            && let [arg] = args.as_slice()
            && let Some(p) = self.resolve_place(env, arg.value)
        {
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
                crate::TypeRefinement::Pred(pred) => {
                    self.extract_pred_equality_witnesses(env, pred, caller_expr, out);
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

    pub(crate) fn substitute_ty_bounds(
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
                                            merged.path.extend(p.path.iter().copied());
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
                        crate::TypeRefinement::Pred(pred) => {
                            let mapped = pred
                                .map_atoms(&mut |a| {
                                    Some(match a {
                                        crate::RefinementAtom::Bound(b) => {
                                            crate::RefinementAtom::Bound(Self::substitute_bound(
                                                b, subst,
                                            ))
                                        }
                                        other => other.clone(),
                                    })
                                })
                                .unwrap_or(pred);
                            crate::TypeRefinement::Pred(mapped)
                        }
                        other => other,
                    })
                    .collect();
                Ty::Refined(Box::new(new_base), new_refs)
            }
            Ty::Adt(adt) => {
                let new_args = adt
                    .arguments
                    .iter()
                    .map(|arg| match arg {
                        crate::GenericValue::Type(t) => {
                            crate::GenericValue::Type(self.substitute_ty_bounds(t, subst))
                        }
                        other => other.clone(),
                    })
                    .collect();
                Ty::Adt(std::sync::Arc::new(crate::Adt {
                    arguments: new_args,
                    ..(*adt).clone()
                }))
            }
            Ty::Tuple(items) => Ty::Tuple(
                items
                    .into_iter()
                    .map(|m| crate::Member {
                        ty: self.substitute_ty_bounds(&m.ty, subst),
                        mode: m.mode,
                    })
                    .collect(),
            ),
            Ty::Record(fields, open) => Ty::Record(
                fields
                    .into_iter()
                    .map(|(k, m)| {
                        (
                            k,
                            crate::Member {
                                ty: self.substitute_ty_bounds(&m.ty, subst),
                                mode: m.mode,
                            },
                        )
                    })
                    .collect(),
                open,
            ),
            Ty::Array(m) => Ty::Array(Box::new(crate::Member {
                ty: self.substitute_ty_bounds(&m.ty, subst),
                mode: m.mode,
            })),
            Ty::Map(k, v) => Ty::Map(
                Box::new(self.substitute_ty_bounds(&k, subst)),
                Box::new(crate::Member {
                    ty: self.substitute_ty_bounds(&v.ty, subst),
                    mode: v.mode,
                }),
            ),
            Ty::Set(e) => Ty::Set(Box::new(self.substitute_ty_bounds(&e, subst))),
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

    #[allow(clippy::too_many_arguments)]
    pub(super) fn collect_return_ty_call_proofs(
        &mut self,
        env: &mut Env,
        generics: &HashMap<DefinitionId, crate::GenericValue>,
        ret_ty: &Ty,
        formal_to_caller: &HashMap<DefinitionId, ExprId>,
        bound_subst: &HashMap<DefinitionId, crate::BoundExpr>,
        is_payload: bool,
        out: &mut Vec<CallReturnProof>,
    ) {
        let subst_ret = self.substitute_ty_bounds(ret_ty, bound_subst);
        match &subst_ret {
            Ty::Adt(adt)
                if !is_payload
                    && (subst_ret.is_option(self.hir) || subst_ret.is_result(self.hir)) =>
            {
                if let Some(crate::GenericValue::Type(inner)) = adt.arguments.first() {
                    self.collect_return_ty_call_proofs(
                        env,
                        generics,
                        inner,
                        formal_to_caller,
                        bound_subst,
                        true,
                        out,
                    );
                }
            }
            Ty::Literal(Value::Int(n)) => {
                if let Some(c) = n.to_i128() {
                    out.push(CallReturnProof {
                        pred: ProofPred::diff_eq(Some(ReturnAtom::SubjectVal(Vec::new())), None, c),
                        is_payload,
                    });
                }
            }
            Ty::Refined(base, refs) => {
                if Self::ty_contains_refinement(base) {
                    self.collect_return_ty_call_proofs(
                        env,
                        generics,
                        base,
                        formal_to_caller,
                        bound_subst,
                        is_payload,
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
                let base_is_float = matches!(base.erased_base(), Ty::F32 | Ty::F64);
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
                                    is_payload,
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
                                    constraint: crate::solver::FloatConstraint::Ge,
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
                                        crate::solver::FloatConstraint::Le
                                    } else {
                                        crate::solver::FloatConstraint::Lt
                                    },
                                    rhs: Some(rhs),
                                    negated: false,
                                });
                            }
                            if !parts.is_empty() {
                                out.push(CallReturnProof {
                                    pred: ProofPred::and(parts),
                                    is_payload,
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
                                    is_payload,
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
                                    is_payload,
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
                                                generics,
                                            ) {
                                                arg_vals.push(v);
                                            } else {
                                                ok = false;
                                                break;
                                            }
                                        } else {
                                            arg_vals.push(ProofArgVal::Unbound);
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
                                    is_payload,
                                });
                            }
                        }
                        crate::TypeRefinement::NamedGuard {
                            tf_id,
                            file,
                            value_args,
                            ..
                        } => {
                            let mut extra_resolved: Vec<Option<CallerArgRef>> = Vec::new();
                            let mut tf_args: Vec<super::TfLocal> =
                                Vec::with_capacity(1 + value_args.len());
                            let subj_place = crate::solver::ProofPlace {
                                param_idx: 0,
                                path: Vec::new(),
                                is_entry: false,
                            };
                            tf_args.push(if base_is_float {
                                super::TfLocal::FloatPlace(subj_place)
                            } else {
                                super::TfLocal::Place(subj_place)
                            });
                            for opt in value_args {
                                match opt {
                                    Some(crate::ProofAstArg::Int(value)) => {
                                        tf_args.push(super::TfLocal::Lin(super::LinExpr::Const(
                                            *value,
                                        )));
                                    }
                                    Some(crate::ProofAstArg::ConstDef(cid)) => {
                                        let resolved = self.static_constant_value(*cid).and_then(
                                            |v| match v {
                                                crate::Value::Int(n) => {
                                                    num_traits::ToPrimitive::to_i128(n)
                                                        .map(CallerArgRef::Const)
                                                }
                                                crate::Value::Bool(b) => {
                                                    Some(CallerArgRef::KeyConst(KeyConst::Bool(*b)))
                                                }
                                                crate::Value::Str(s) => {
                                                    Some(CallerArgRef::KeyConst(KeyConst::Str(
                                                        s.as_str().into(),
                                                    )))
                                                }
                                                crate::Value::F64(f) => {
                                                    Some(CallerArgRef::KeyConst(KeyConst::F64(*f)))
                                                }
                                                _ => None,
                                            },
                                        );
                                        let slot = 1 + extra_resolved.len();
                                        extra_resolved.push(resolved);
                                        tf_args.push(super::TfLocal::Place(
                                            crate::solver::ProofPlace {
                                                param_idx: slot,
                                                path: Vec::new(),
                                                is_entry: false,
                                            },
                                        ));
                                    }
                                    Some(crate::ProofAstArg::TypeFnRef(pred_id)) => {
                                        tf_args.push(super::TfLocal::TypeFnRef(*pred_id));
                                    }
                                    Some(crate::ProofAstArg::Type(tfile, ty_id)) => {
                                        tf_args.push(super::TfLocal::Type(
                                            self.resolve_callee_proof_ty(*tfile, *ty_id, generics),
                                        ));
                                    }
                                    Some(crate::ProofAstArg::Expr(e))
                                        if matches!(
                                            self.ast(*file).expr(*e).value,
                                            lang_syntax::syntax::Expr::Closure { .. }
                                                | lang_syntax::syntax::Expr::Block { .. }
                                        ) =>
                                    {
                                        let mut locals = HashMap::new();
                                        for id in self.static_free_values(*file, *e) {
                                            let resolved =
                                                match super::guards::static_binding(generics, id) {
                                                    Some(super::ProofArgVal::Const(n)) => {
                                                        Some(CallerArgRef::Const(n))
                                                    }
                                                    Some(super::ProofArgVal::KeyConst(k)) => {
                                                        Some(CallerArgRef::KeyConst(k))
                                                    }
                                                    _ => formal_to_caller.get(&id).and_then(
                                                        |&actual| {
                                                            self.resolve_place(env, actual)
                                                                .map(CallerArgRef::Place)
                                                                .or_else(|| {
                                                                    self.const_int(env, actual)
                                                                        .map(CallerArgRef::Const)
                                                                })
                                                        },
                                                    ),
                                                };
                                            let slot = 1 + extra_resolved.len();
                                            extra_resolved.push(resolved);
                                            locals.insert(
                                                id,
                                                super::TfLocal::Place(crate::solver::ProofPlace {
                                                    param_idx: slot,
                                                    path: Vec::new(),
                                                    is_entry: false,
                                                }),
                                            );
                                        }
                                        if let Ok(value) = self.lower_tf_arg_with_types(
                                            *file,
                                            *e,
                                            &locals,
                                            &HashMap::new(),
                                            &mut std::collections::HashSet::new(),
                                        ) {
                                            tf_args.push(value);
                                        } else {
                                            tf_args.clear();
                                            break;
                                        }
                                    }
                                    Some(crate::ProofAstArg::Range {
                                        lo: start,
                                        hi: end,
                                        inclusive,
                                    }) => {
                                        let is_float = base_is_float
                                            || (*start).into_iter().chain(*end).any(|b| {
                                                self.types
                                                    .get(&self.ast(*file).expr(b).span)
                                                    .is_some_and(|t| {
                                                        matches!(t.erased_base(), Ty::F32 | Ty::F64)
                                                    })
                                            });
                                        let lo_tf = start.map(|lo_e| {
                                            let resolved = self
                                                .resolve_callee_guard_arg_for_return(
                                                    env,
                                                    *file,
                                                    lo_e,
                                                    formal_to_caller,
                                                );
                                            let slot = 1 + extra_resolved.len();
                                            extra_resolved.push(resolved);
                                            let place = crate::solver::ProofPlace {
                                                param_idx: slot,
                                                path: Vec::new(),
                                                is_entry: false,
                                            };
                                            Box::new(if is_float {
                                                super::TfLocal::FloatPlace(place)
                                            } else {
                                                super::TfLocal::Place(place)
                                            })
                                        });
                                        let hi_tf = end.map(|hi_e| {
                                            let resolved = self
                                                .resolve_callee_guard_arg_for_return(
                                                    env,
                                                    *file,
                                                    hi_e,
                                                    formal_to_caller,
                                                );
                                            let slot = 1 + extra_resolved.len();
                                            extra_resolved.push(resolved);
                                            let place = crate::solver::ProofPlace {
                                                param_idx: slot,
                                                path: Vec::new(),
                                                is_entry: false,
                                            };
                                            Box::new(if is_float {
                                                super::TfLocal::FloatPlace(place)
                                            } else {
                                                super::TfLocal::Place(place)
                                            })
                                        });
                                        tf_args.push(super::TfLocal::Range {
                                            lo: lo_tf,
                                            hi: hi_tf,
                                            inclusive: *inclusive,
                                            is_float,
                                        });
                                    }
                                    Some(crate::ProofAstArg::Expr(e))
                                        if let lang_syntax::syntax::Expr::Range {
                                            start,
                                            end,
                                            inclusive,
                                        } = self.ast(*file).expr(*e).value =>
                                    {
                                        let is_float = base_is_float
                                            || start.into_iter().chain(end).any(|b| {
                                                self.types
                                                    .get(&self.ast(*file).expr(b).span)
                                                    .is_some_and(|t| {
                                                        matches!(t.erased_base(), Ty::F32 | Ty::F64)
                                                    })
                                            });
                                        let lo_tf = start.map(|lo_e| {
                                            let resolved = self
                                                .resolve_callee_guard_arg_for_return(
                                                    env,
                                                    *file,
                                                    lo_e,
                                                    formal_to_caller,
                                                );
                                            let slot = 1 + extra_resolved.len();
                                            extra_resolved.push(resolved);
                                            let place = crate::solver::ProofPlace {
                                                param_idx: slot,
                                                path: Vec::new(),
                                                is_entry: false,
                                            };
                                            Box::new(if is_float {
                                                super::TfLocal::FloatPlace(place)
                                            } else {
                                                super::TfLocal::Place(place)
                                            })
                                        });
                                        let hi_tf = end.map(|hi_e| {
                                            let resolved = self
                                                .resolve_callee_guard_arg_for_return(
                                                    env,
                                                    *file,
                                                    hi_e,
                                                    formal_to_caller,
                                                );
                                            let slot = 1 + extra_resolved.len();
                                            extra_resolved.push(resolved);
                                            let place = crate::solver::ProofPlace {
                                                param_idx: slot,
                                                path: Vec::new(),
                                                is_entry: false,
                                            };
                                            Box::new(if is_float {
                                                super::TfLocal::FloatPlace(place)
                                            } else {
                                                super::TfLocal::Place(place)
                                            })
                                        });
                                        tf_args.push(super::TfLocal::Range {
                                            lo: lo_tf,
                                            hi: hi_tf,
                                            inclusive,
                                            is_float,
                                        });
                                    }
                                    Some(
                                        crate::ProofAstArg::Expr(e) | crate::ProofAstArg::Len(e),
                                    ) => {
                                        let resolved = self.resolve_callee_guard_arg_for_return(
                                            env,
                                            *file,
                                            *e,
                                            formal_to_caller,
                                        );
                                        let place = crate::solver::ProofPlace {
                                            param_idx: 1 + extra_resolved.len(),
                                            path: Vec::new(),
                                            is_entry: false,
                                        };
                                        extra_resolved.push(resolved);
                                        tf_args.push(
                                            if matches!(opt, Some(crate::ProofAstArg::Len(_))) {
                                                super::TfLocal::Lin(super::LinExpr::Pos {
                                                    atom: crate::solver::ProofAtom::Len(place),
                                                    offset: 0,
                                                })
                                            } else {
                                                super::TfLocal::Place(place)
                                            },
                                        );
                                    }
                                    None => {
                                        let slot = 1 + extra_resolved.len();
                                        extra_resolved.push(None);
                                        tf_args.push(super::TfLocal::Place(
                                            crate::solver::ProofPlace {
                                                param_idx: slot,
                                                path: Vec::new(),
                                                is_entry: false,
                                            },
                                        ));
                                    }
                                }
                            }
                            if !tf_args.is_empty()
                                && let Ok(lowered_pred) = self.lower_type_fn_with_tf_args(
                                    *tf_id,
                                    &tf_args,
                                    &mut std::collections::HashSet::new(),
                                )
                                && let Some(pred) = super::instantiate_return_proof_pred(
                                    &mut env.flow.refinements.dbm,
                                    &lowered_pred,
                                    &extra_resolved,
                                )
                            {
                                use super::ReturnPredExt;
                                if !pred.mentions_subject() {
                                    if !is_payload
                                        && let Some(caller_pred) =
                                            pred.map_atoms(&mut |ra| match ra {
                                                ReturnAtom::Caller(a) => Some(a.clone()),
                                                _ => None,
                                            })
                                    {
                                        env.flow.refinements.dbm.assume(&caller_pred);
                                        env.flow.refinements.dbm.forget_temps();
                                    }
                                } else {
                                    out.push(CallReturnProof { pred, is_payload });
                                }
                            }
                        }
                        crate::TypeRefinement::Pred(pred) => {
                            let (dctx, dbm) = env.split_dbm();
                            let mapped = pred.map_atoms(&mut |a| match a {
                                crate::RefinementAtom::SelfVal(steps) => {
                                    Some(ReturnAtom::SubjectVal(steps.clone()))
                                }
                                crate::RefinementAtom::SelfLen(steps) => {
                                    Some(ReturnAtom::SubjectLen(steps.clone()))
                                }
                                crate::RefinementAtom::Bound(b) => {
                                    let lin = self.bound_expr_to_lin(dctx, dbm, b)?;
                                    match lin {
                                        LinExpr::Const(0) => Some(ReturnAtom::Caller(Atom::Zero)),
                                        LinExpr::Const(c) => {
                                            let snap = dbm.fresh_call_snap();
                                            dbm.add_eq(snap.clone(), Atom::Zero, c);
                                            Some(ReturnAtom::Caller(snap))
                                        }
                                        LinExpr::Pos { atom, offset: 0 } => {
                                            Some(ReturnAtom::Caller(atom))
                                        }
                                        LinExpr::Pos { atom, offset } => {
                                            let snap = dbm.fresh_call_snap();
                                            dbm.add_eq(snap.clone(), atom, offset);
                                            Some(ReturnAtom::Caller(snap))
                                        }
                                        _ => None,
                                    }
                                }
                                crate::RefinementAtom::Const(kc) => {
                                    Some(ReturnAtom::Caller(Atom::KeyConst(kc.clone())))
                                }
                            });
                            if let Some(p) = mapped {
                                out.push(CallReturnProof {
                                    pred: p,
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

    /// Extracts equality witnesses from a `TypeRefinement::Pred` (`SelfVal(path) == Bound(idx + off)`
    /// or `SelfLen(path) == Bound(idx + off)`) to bind implicit erased indices at call sites.
    fn extract_pred_equality_witnesses(
        &self,
        env: &Env,
        pred: &ProofPred<crate::RefinementAtom>,
        caller_expr: ExprId,
        out: &mut HashMap<DefinitionId, crate::BoundExpr>,
    ) {
        let witnesses = Self::collect_pred_self_eq_witnesses(pred);
        if witnesses.is_empty() {
            return;
        }
        let actual_ty = self
            .types
            .get(&self.ast(env.ctx.file).expr(caller_expr).span)
            .map(|t| self.normalize(t));
        let caller_place = self.resolve_place(env, caller_expr);
        for (is_len, path, idx_id, total_off) in witnesses {
            if !self.hir.is_erased_index(idx_id) || out.contains_key(&idx_id) {
                continue;
            }
            // Prefer exact witness from caller's refined `Ty` (handles rvalues like `zeros(2, 3)`).
            if let Some(Ty::Refined(_, a_refs)) = &actual_ty {
                let mut found = None;
                for ar in a_refs {
                    if let crate::TypeRefinement::Pred(ap) = ar
                        && let Some(actual_b) = Self::find_pred_self_eq_bound(ap, is_len, &path)
                    {
                        found = Some(Self::shift_bound(&actual_b, -total_off));
                        break;
                    }
                }
                if let Some(b) = found {
                    out.insert(idx_id, b);
                    continue;
                }
            }
            // Fallback: project from caller `Place` (`a.rows`, `Len<a.data>`).
            if let Some(p) = &caller_place {
                let mut full = p.clone();
                full.path.extend(path.iter().copied());
                let bound = if is_len {
                    crate::BoundExpr::Len(full, -total_off)
                } else {
                    crate::BoundExpr::Place(full, -total_off)
                };
                out.insert(idx_id, bound);
            }
        }
    }

    fn shift_bound(b: &crate::BoundExpr, delta: i128) -> crate::BoundExpr {
        if delta == 0 {
            return b.clone();
        }
        match b {
            crate::BoundExpr::Const(c) => crate::BoundExpr::Const(c.saturating_add(delta)),
            crate::BoundExpr::Place(p, o) => {
                crate::BoundExpr::Place(p.clone(), o.saturating_add(delta))
            }
            crate::BoundExpr::Len(p, o) => {
                crate::BoundExpr::Len(p.clone(), o.saturating_add(delta))
            }
            other => other.clone(),
        }
    }

    /// Finds top-level conjuncts proving `SelfVal(path) == Bound(Place(idx, off)) + k` (both `<=` directions).
    /// Returns `(is_len, path, idx_id, off + k)`.
    pub(crate) fn collect_pred_self_eq_witnesses(
        pred: &ProofPred<crate::RefinementAtom>,
    ) -> Vec<(bool, Vec<crate::solver::PathStep>, DefinitionId, i128)> {
        let mut flat = Vec::new();
        fn flatten<'a>(
            p: &'a ProofPred<crate::RefinementAtom>,
            out: &mut Vec<&'a ProofPred<crate::RefinementAtom>>,
        ) {
            match p {
                ProofPred::And(ps) => {
                    for sub in ps {
                        flatten(sub, out);
                    }
                }
                other => out.push(other),
            }
        }
        flatten(pred, &mut flat);
        let mut out = Vec::new();
        for &c in &flat {
            if let ProofPred::DiffLe {
                lhs: Some(la),
                rhs: Some(ra),
                bound: k,
            } = c
            {
                // Check for matching reverse `ra - la <= -k`.
                let Some(neg_k) = k.checked_neg() else {
                    continue;
                };
                let has_rev = flat.iter().any(|&other| {
                    matches!(
                        other,
                        ProofPred::DiffLe {
                            lhs: Some(ol),
                            rhs: Some(or_),
                            bound: ok,
                        } if ol == ra && or_ == la && *ok == neg_k
                    )
                });
                if !has_rev {
                    continue;
                }
                match (la, ra) {
                    (
                        crate::RefinementAtom::SelfVal(path),
                        crate::RefinementAtom::Bound(crate::BoundExpr::Place(p, off)),
                    ) if p.path.is_empty() => {
                        out.push((false, path.clone(), p.root, off.saturating_add(*k)));
                    }
                    (
                        crate::RefinementAtom::SelfLen(path),
                        crate::RefinementAtom::Bound(crate::BoundExpr::Place(p, off)),
                    ) if p.path.is_empty() => {
                        out.push((true, path.clone(), p.root, off.saturating_add(*k)));
                    }
                    _ => {}
                }
            }
        }
        out
    }

    fn find_pred_self_eq_bound(
        pred: &ProofPred<crate::RefinementAtom>,
        want_len: bool,
        want_path: &[crate::solver::PathStep],
    ) -> Option<crate::BoundExpr> {
        let mut flat = Vec::new();
        fn flatten<'a>(
            p: &'a ProofPred<crate::RefinementAtom>,
            out: &mut Vec<&'a ProofPred<crate::RefinementAtom>>,
        ) {
            match p {
                ProofPred::And(ps) => {
                    for sub in ps {
                        flatten(sub, out);
                    }
                }
                other => out.push(other),
            }
        }
        flatten(pred, &mut flat);
        for &c in &flat {
            if let ProofPred::DiffLe { lhs, rhs, bound: k } = c {
                let Some(neg_k) = k.checked_neg() else {
                    continue;
                };
                let has_rev = flat.iter().any(|&other| {
                    matches!(
                        other,
                        ProofPred::DiffLe {
                            lhs: ol,
                            rhs: or_,
                            bound: ok,
                        } if ol == rhs && or_ == lhs && *ok == neg_k
                    )
                });
                if !has_rev {
                    continue;
                }
                let matches_self = |a: &Option<crate::RefinementAtom>| -> bool {
                    match a {
                        Some(crate::RefinementAtom::SelfVal(p)) if !want_len => p == want_path,
                        Some(crate::RefinementAtom::SelfLen(p)) if want_len => p == want_path,
                        _ => false,
                    }
                };
                if matches_self(lhs) {
                    return match rhs {
                        None => Some(crate::BoundExpr::Const(*k)),
                        Some(crate::RefinementAtom::Bound(b)) => Some(Self::shift_bound(b, *k)),
                        _ => None,
                    };
                }
                if matches_self(rhs) {
                    return match lhs {
                        None => Some(crate::BoundExpr::Const(neg_k)),
                        Some(crate::RefinementAtom::Bound(b)) => Some(Self::shift_bound(b, neg_k)),
                        _ => None,
                    };
                }
            }
        }
        None
    }
}
