use std::collections::{HashMap, HashSet};

use lang_hir::{DefinitionId, Intrinsic};
use lang_source::span::FileId;
use lang_syntax::syntax::{self, Expr, ExprId, StmtKind, Type, TypeDefinition};
use num_traits::ToPrimitive;

use crate::{
    Ty,
    check::{Checker, Env, Phase},
    forms::partition_type_fn_params,
    solver::{Atom, Dbm, KeyConst, ProofAtom, ProofPlace, ProofPred},
};

use super::{LowerError, LoweredTypeFn, ProofArgVal, TfLocal, substitute_tf_pred};

impl Checker<'_> {
    pub(crate) fn tf_needs_call_specialization(&self, tf_id: DefinitionId) -> bool {
        if matches!(
            self.hir.intrinsic(tf_id),
            Some(Intrinsic::IsTag | Intrinsic::All)
        ) {
            return true;
        }
        let def = self.hir.definition(tf_id);
        let Some(stmt) = def.stmt else {
            return false;
        };
        let file = def.name.span.file;
        let StmtKind::Type(decl) = &self.ast(file).stmt(stmt).value.kind else {
            return false;
        };
        let TypeDefinition::Function(params, _, body) = &decl.definition else {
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

    pub(super) fn expr_needs_tf_specialization(&self, file: FileId, expr: ExprId) -> bool {
        let ast = self.ast(file);
        match &ast.expr(expr).value {
            Expr::Match { value, arms, .. } => {
                matches!(ast.expr(*value).value, Expr::Quote(_))
                    || self.expr_needs_tf_specialization(file, *value)
                    || arms
                        .iter()
                        .any(|a| a.any_expr(&mut |e| self.expr_needs_tf_specialization(file, e)))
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
                    StmtKind::Binding(binding) if let Some(e) = binding.value => {
                        self.expr_needs_tf_specialization(file, e)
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
            Expr::Call { callee, args } => {
                self.expr_needs_tf_specialization(file, *callee)
                    || args.iter().any(|a| {
                        matches!(ast.expr(a.value).value, Expr::Quote(_))
                            || self.expr_needs_tf_specialization(file, a.value)
                    })
            }
            Expr::Unary { value, .. } => self.expr_needs_tf_specialization(file, *value),
            Expr::Binary { left, right, .. } => {
                self.expr_needs_tf_specialization(file, *left)
                    || self.expr_needs_tf_specialization(file, *right)
            }
            _ => false,
        }
    }

    pub(super) fn proof_arg_is_f64(&self, env: &Env, arg: &ProofArgVal) -> bool {
        match arg {
            ProofArgVal::Expr(e) => self
                .types
                .get(&self.ast(env.ctx.file).expr(*e).span)
                .is_some_and(|t| matches!(t.erased_base(), Ty::F32 | Ty::F64)),
            ProofArgVal::Place(p) => {
                p.path.is_empty()
                    && self
                        .bindings
                        .get(&p.root)
                        .is_some_and(|t| matches!(t.erased_base(), Ty::F32 | Ty::F64))
            }
            ProofArgVal::KeyConst(KeyConst::F32(_) | KeyConst::F64(_)) => true,
            _ => false,
        }
    }

    pub(crate) fn lower_and_instantiate_proof(
        &mut self,
        env: &Env,
        dbm: &mut Dbm,
        tf_id: DefinitionId,
        arg_vals: &[ProofArgVal],
    ) -> Result<Option<ProofPred<Atom>>, LowerError> {
        let scoped = arg_vals.iter().skip(1).any(|arg| match arg {
            ProofArgVal::Scoped(..) => true,
            ProofArgVal::Expr(expr) => matches!(
                self.ast(env.ctx.file).expr(*expr).value,
                Expr::Block { .. } | Expr::Closure { .. }
            ),
            _ => false,
        });
        if !scoped && !self.tf_needs_call_specialization(tf_id) {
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
                ProofArgVal::ResolvedType(ty) => {
                    tf_args.push(TfLocal::Type(self.normalize(ty)));
                }
                ProofArgVal::AstType(tfile, ty_id) => {
                    let mut tenv = Env::new(*tfile, self.hir.module_scope(*tfile));
                    tenv.ctx.phase = Phase::TypeEval;
                    tenv.flags.shadow = true;
                    tenv.generics_mut()
                        .values
                        .extend(env.generics.values.iter().map(|(&k, v)| (k, v.clone())));
                    let resolved = self.type_expr(&mut tenv, *ty_id);
                    tf_args.push(TfLocal::Type(self.normalize(&resolved)));
                }
                ProofArgVal::Scoped(file, expr, captures) => {
                    tf_args.push(self.lower_scoped_proof_arg(
                        env,
                        *file,
                        *expr,
                        captures,
                        &mut extended,
                    )?);
                }
                ProofArgVal::Expr(e)
                    if idx != 0
                        && matches!(
                            self.ast(env.ctx.file).expr(*e).value,
                            Expr::Closure { .. } | Expr::Block { .. }
                        ) =>
                {
                    let captures: Vec<_> = self
                        .static_free_values(env.ctx.file, *e)
                        .into_iter()
                        .map(|id| (id, ProofArgVal::Place(crate::solver::Place::local(id))))
                        .collect();
                    tf_args.push(self.lower_scoped_proof_arg(
                        env,
                        env.ctx.file,
                        *e,
                        &captures,
                        &mut extended,
                    )?);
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
                    } = self.ast(env.ctx.file).expr(*e).value =>
                {
                    let treat_float = subject_is_f64
                        || start.into_iter().chain(end).any(|b| {
                            self.types
                                .get(&self.ast(env.ctx.file).expr(b).span)
                                .is_some_and(|t| matches!(t.erased_base(), Ty::F32 | Ty::F64))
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
                ProofArgVal::KeyConst(KeyConst::Str(s))
                    if self.hir.intrinsic(tf_id) == Some(Intrinsic::IsTag) =>
                {
                    tf_args.push(TfLocal::Const(KeyConst::Str(*s)));
                }
                ProofArgVal::Expr(e)
                    if self.hir.intrinsic(tf_id) == Some(Intrinsic::IsTag)
                        && let Expr::Literal(lit) = &self.ast(env.ctx.file).expr(*e).value
                        && let Ok(crate::Value::Str(s)) = crate::literal(lit) =>
                {
                    tf_args.push(TfLocal::Const(KeyConst::str(&s)));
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

    fn lower_scoped_proof_arg(
        &mut self,
        env: &Env,
        file: FileId,
        expr: ExprId,
        captures: &[(DefinitionId, ProofArgVal)],
        slots: &mut Vec<ProofArgVal>,
    ) -> Result<TfLocal, LowerError> {
        let mut locals = HashMap::new();
        for (id, arg) in captures {
            let place = ProofPlace {
                param_idx: slots.len(),
                path: Vec::new(),
                is_entry: false,
            };
            let value = match self
                .bindings
                .get(id)
                .map(|t| self.normalize(t).erased_base())
            {
                Some(Ty::Bool) => TfLocal::Pred(ProofPred::Bool {
                    atom: ProofAtom::Val(place),
                    negated: false,
                }),
                Some(Ty::F32 | Ty::F64) => TfLocal::FloatPlace(place),
                _ => TfLocal::Place(place),
            };
            slots.push(arg.clone());
            locals.insert(*id, value);
        }
        let types = env
            .generics
            .values
            .iter()
            .filter_map(|(&id, value)| {
                if let crate::GenericValue::Type(ty) = value {
                    Some((id, ty.clone()))
                } else {
                    None
                }
            })
            .collect();
        self.lower_tf_arg_with_types(file, expr, &locals, &types, &mut HashSet::new())
    }

    pub(crate) fn lower_type_fn_with_tf_args(
        &mut self,
        tf_id: DefinitionId,
        tf_args: &[TfLocal],
        stack: &mut HashSet<DefinitionId>,
    ) -> Result<ProofPred<ProofAtom>, LowerError> {
        let span = self.hir.definition(tf_id).name.span;
        if self.hir.intrinsic(tf_id) == Some(Intrinsic::IsTag) {
            let Some(TfLocal::Place(target_place)) = tf_args.first() else {
                return Err(LowerError {
                    span,
                    reason: "IsTag requires a sum value subject",
                });
            };
            let Some(TfLocal::Const(KeyConst::Str(tag))) = tf_args.get(1) else {
                return Err(LowerError {
                    span,
                    reason: "IsTag requires a constant string tag name",
                });
            };
            return Ok(ProofPred::IsTag {
                target: ProofAtom::Val(target_place.clone()),
                tag: *tag,
                negated: false,
            });
        }
        if self.hir.intrinsic(tf_id) == Some(Intrinsic::All) {
            let Some(TfLocal::Place(xs_place)) = tf_args.first() else {
                return Err(LowerError {
                    span,
                    reason: "All requires an array subject",
                });
            };
            let quant_place = ProofPlace {
                param_idx: usize::MAX,
                path: Vec::new(),
                is_entry: false,
            };
            let quant_val = ProofAtom::Val(quant_place.clone());
            let raw_pred = match tf_args.get(1) {
                Some(TfLocal::Closure(closure)) => self.lower_tf_closure_call(
                    closure,
                    &[TfLocal::Place(quant_place.clone())],
                    stack,
                    span,
                )?,
                Some(TfLocal::TypeFnRef(pred_tf_id)) => self.lower_type_fn_with_tf_args(
                    *pred_tf_id,
                    &[TfLocal::Place(quant_place.clone())],
                    stack,
                )?,
                Some(TfLocal::Range {
                    lo,
                    hi,
                    inclusive,
                    is_float,
                }) => {
                    let mut parts = Vec::new();
                    if *is_float {
                        let to_float = |loc: &TfLocal| -> Option<ProofAtom> {
                            match loc {
                                TfLocal::FloatPlace(p) | TfLocal::Place(p) => {
                                    Some(ProofAtom::Val(p.clone()))
                                }
                                TfLocal::Const(kc) => Some(ProofAtom::Const(kc.clone())),
                                _ => None,
                            }
                        };
                        if let Some(lo_tf) = lo
                            && let Some(rhs) = to_float(lo_tf)
                        {
                            parts.push(ProofPred::FloatBound {
                                atom: quant_val.clone(),
                                constraint: crate::solver::FloatConstraint::Ge,
                                rhs: Some(rhs),
                                negated: false,
                            });
                        }
                        if let Some(hi_tf) = hi
                            && let Some(rhs) = to_float(hi_tf)
                        {
                            parts.push(ProofPred::FloatBound {
                                atom: quant_val.clone(),
                                constraint: if *inclusive {
                                    crate::solver::FloatConstraint::Le
                                } else {
                                    crate::solver::FloatConstraint::Lt
                                },
                                rhs: Some(rhs),
                                negated: false,
                            });
                        }
                    } else {
                        let to_lin = |loc: &TfLocal| -> Option<super::LinExpr<ProofAtom>> {
                            match loc {
                                TfLocal::Place(p) => Some(super::LinExpr::Pos {
                                    atom: ProofAtom::Val(p.clone()),
                                    offset: 0,
                                }),
                                TfLocal::Lin(lin) => Some(lin.clone()),
                                TfLocal::Const(KeyConst::Int(c)) => Some(super::LinExpr::Const(*c)),
                                _ => None,
                            }
                        };
                        let subj = super::LinExpr::Pos {
                            atom: quant_val.clone(),
                            offset: 0,
                        };
                        if let Some(lo_tf) = lo
                            && let Some(lo_lin) = to_lin(lo_tf)
                            && let Some(p) = super::LinExpr::compare("<=", lo_lin, subj.clone())
                        {
                            parts.push(p);
                        }
                        if let Some(hi_tf) = hi
                            && let Some(hi_lin) = to_lin(hi_tf)
                            && let Some(p) = super::LinExpr::compare(
                                if *inclusive { "<=" } else { "<" },
                                subj,
                                hi_lin,
                            )
                        {
                            parts.push(p);
                        }
                    }
                    ProofPred::and(parts)
                }
                _ => {
                    return Err(LowerError {
                        span,
                        reason: "All requires a unary predicate type function or range",
                    });
                }
            };
            let elem_pred = raw_pred
                .map_atoms(&mut |a| {
                    if a == &quant_val {
                        Some(ProofAtom::QuantElem)
                    } else if matches!(a, ProofAtom::Val(p) | ProofAtom::Len(p) if p.param_idx == quant_place.param_idx) {
                        // The solver's quantified atom represents the element
                        // itself. A projection must not escape as a fake slot.
                        None
                    } else {
                        Some(a.clone())
                    }
                })
                .ok_or(LowerError {
                    span,
                    reason: "predicate cannot be applied to a symbolic element",
                })?;
            return Ok(ProofPred::Forall {
                container: ProofAtom::Val(xs_place.clone()),
                lo: ProofAtom::Const(KeyConst::Int(0)),
                hi: ProofAtom::Len(xs_place.clone()),
                pred: Box::new(elem_pred),
            });
        }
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
            let TypeDefinition::Function(params, _, body) = &decl.definition else {
                return Err(LowerError {
                    span,
                    reason: "expected a type function",
                });
            };
            let params = params.clone();
            let body = *body;
            let (type_params, Some(subject), trailing) = partition_type_fn_params(&params) else {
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
            for (tp_idx, tp) in type_params.iter().enumerate() {
                if let Some(TfLocal::Type(ty)) = tf_args.get(value_params.len() + tp_idx)
                    && let Some(tp_id) = self.resolve(tp.name.span)
                {
                    type_bindings.insert(tp_id, ty.clone());
                }
            }
            let mut def_env = Env::new(file, scope);
            def_env.ctx.phase = Phase::TypeEval;
            def_env.flags.shadow = true;
            self.generic_env(&mut def_env, &params);
            for (idx, vp) in value_params.iter().enumerate() {
                let Some(arg) = tf_args.get(idx) else {
                    return Err(LowerError {
                        span,
                        reason: "missing argument for higher-order proof type function",
                    });
                };
                if let Some(id) = self.resolve(vp.name.span) {
                    let param_base = if !vp.bound.is_empty() {
                        let mut tenv = def_env.clone();
                        self.resolve_value_param_bound_ty(&mut tenv, &vp.bound, true)
                            .map(|ty| self.normalize(&ty).erased_base())
                    } else {
                        None
                    };
                    let is_bool = param_base == Some(Ty::Bool);
                    let is_f64 = param_base
                        .as_ref()
                        .is_some_and(|t| self.is_float_scalar_in(&def_env.generics, t));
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
                        TfLocal::Closure(closure) => {
                            let cspan = self.ast(closure.file).expr(closure.expr).span;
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
                let vp_guards: Vec<syntax::Path> = self
                    .ast(file)
                    .generic_param_named_guards(vp)
                    .into_iter()
                    .cloned()
                    .collect();
                let has_explicit_base = vp.bound.iter().any(|&b| {
                    !matches!(self.ast(file).ty(b).value, syntax::Type::Refined(None, _))
                });
                let skip = if has_explicit_base {
                    self.count_leading_type_pipe_guards(&vp_guards)
                } else {
                    0
                };
                for guard_path in vp_guards.get(skip..).unwrap_or(&[]) {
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
        if let Some(cached) = self.proof_scratch.lowered_proof_preds.get(&tf_id) {
            return cached.clone();
        }
        let mut stack = HashSet::new();
        let res = self.lower_type_fn_inner(tf_id, &mut stack);
        self.proof_scratch
            .lowered_proof_preds
            .insert(tf_id, res.clone());
        res
    }

    pub(super) fn lower_type_fn_inner(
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
                            constraint: crate::solver::FloatConstraint::Ge,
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
                                crate::solver::FloatConstraint::Le
                            } else {
                                crate::solver::FloatConstraint::Lt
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
                            {
                                let angle_args = path
                                    .segments
                                    .last()
                                    .map(|s| s.arguments.as_slice())
                                    .unwrap_or(&[]);
                                if angle_args.is_empty() {
                                    if let Ok(lowered) = self.lower_type_fn(inner_tf) {
                                        parts.push(lowered.pred);
                                    }
                                } else {
                                    let empty_locals = HashMap::new();
                                    let empty_types = HashMap::new();
                                    let mut tf_args = vec![TfLocal::Place(ProofPlace {
                                        param_idx: 0,
                                        path: Vec::new(),
                                        is_entry: false,
                                    })];
                                    let mut ok = true;
                                    for arg in angle_args {
                                        if let Ok(Some(v)) = self.lower_tf_generic_arg(
                                            file,
                                            arg,
                                            &empty_locals,
                                            &empty_types,
                                            stack,
                                        ) {
                                            tf_args.push(v);
                                        } else {
                                            ok = false;
                                            break;
                                        }
                                    }
                                    if ok
                                        && let Ok(p) = self
                                            .lower_type_fn_with_tf_args(inner_tf, &tf_args, stack)
                                    {
                                        parts.push(p);
                                    }
                                }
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
                                        constraint: crate::solver::FloatConstraint::Ge,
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
                                            crate::solver::FloatConstraint::Le
                                        } else {
                                            crate::solver::FloatConstraint::Lt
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
                        syntax::RefinementPred::Lambda { param, body, .. } => {
                            let mut lam_locals = HashMap::new();
                            if let Some(pid) = self.resolve(param.span) {
                                lam_locals.insert(
                                    pid,
                                    TfLocal::Place(ProofPlace {
                                        param_idx: 0,
                                        path: Vec::new(),
                                        is_entry: false,
                                    }),
                                );
                            }
                            if let Ok(p) = self.lower_tf_bool(file, *body, &lam_locals, stack) {
                                parts.push(p);
                            }
                        }
                        syntax::RefinementPred::In { target, .. } => match target {
                            syntax::InTarget::Range {
                                start,
                                end,
                                inclusive,
                                ..
                            } => {
                                let subj = ProofAtom::Val(ProofPlace {
                                    param_idx: 0,
                                    path: Vec::new(),
                                    is_entry: false,
                                });
                                if let Some(lo_e) = start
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
                                if let Some(hi_e) = end
                                    && let Some(hi_c) = self
                                        .eval_const_int_bound(file, *hi_e)
                                        .and_then(|n| n.to_i128())
                                {
                                    parts.push(ProofPred::DiffLe {
                                        lhs: Some(subj),
                                        rhs: None,
                                        bound: if *inclusive { hi_c } else { hi_c - 1 },
                                    });
                                }
                            }
                            syntax::InTarget::Expr(target_expr) => {
                                if let Expr::Path(tpath) = &self.ast(file).expr(*target_expr).value
                                    && let Some(sub_id) = self.hir.resolve_static_proof_guard(tpath)
                                    && let Ok(sub_pred) = self.lower_type_fn_with_tf_args(
                                        sub_id,
                                        &[TfLocal::Place(ProofPlace {
                                            param_idx: 0,
                                            path: Vec::new(),
                                            is_entry: false,
                                        })],
                                        stack,
                                    )
                                {
                                    parts.push(sub_pred);
                                }
                            }
                        },
                    }
                }
                return Ok(LoweredTypeFn {
                    pred: ProofPred::and(parts),
                    value_param_count: 1,
                });
            }
            if let TypeDefinition::BuiltinFunction(..) = &decl.definition {
                return Err(LowerError {
                    span,
                    reason: "builtin type function is not a boolean proof predicate",
                });
            }
            let TypeDefinition::Function(params, _, body) = &decl.definition else {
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
            let mut def_env = Env::new(file, def.scope);
            def_env.ctx.phase = Phase::TypeEval;
            def_env.flags.shadow = true;
            self.generic_env(&mut def_env, &params);
            for (idx, vp) in value_params.iter().enumerate() {
                if let Some(id) = self.resolve(vp.name.span) {
                    let place = ProofPlace {
                        param_idx: idx,
                        path: Vec::new(),
                        is_entry: false,
                    };
                    let param_base = if !vp.bound.is_empty() {
                        let mut tenv = def_env.clone();
                        self.resolve_value_param_bound_ty(&mut tenv, &vp.bound, true)
                            .map(|ty| self.normalize(&ty).erased_base())
                    } else {
                        None
                    };
                    let is_bool = param_base == Some(Ty::Bool);
                    let is_f64 = param_base
                        .as_ref()
                        .is_some_and(|t| self.is_float_scalar_in(&def_env.generics, t));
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
                let vp_guards: Vec<syntax::Path> = self
                    .ast(file)
                    .generic_param_named_guards(vp)
                    .into_iter()
                    .cloned()
                    .collect();
                let has_explicit_base = vp.bound.iter().any(|&b| {
                    !matches!(self.ast(file).ty(b).value, syntax::Type::Refined(None, _))
                });
                let skip = if has_explicit_base {
                    self.count_leading_type_pipe_guards(&vp_guards)
                } else {
                    0
                };
                for guard_path in vp_guards.get(skip..).unwrap_or(&[]) {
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
}
