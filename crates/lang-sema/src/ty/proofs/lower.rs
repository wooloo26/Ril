use std::collections::{HashMap, HashSet};

use lang_hir::{DefinitionId, Intrinsic};
use lang_source::span::FileId;
use lang_syntax::syntax::{self, Expr, ExprId, Member, Pattern, StmtKind, Type, TypeDefinition};
use num_traits::ToPrimitive;

use crate::ty::{
    Ty, Value,
    check::{Checker, Env, Phase},
    dbm::{Atom, Dbm, FloatConstraint, KeyConst, PathStep, ProofAtom, ProofPlace, ProofPred},
    forms::partition_type_fn_params,
};

use super::{
    LinExpr, LowerError, LoweredTypeFn, ProofArgVal, TfLocal, combine_if_pred, lower_range_pred,
    substitute_tf_pred,
};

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

    pub(super) fn expr_needs_tf_specialization(&self, file: FileId, expr: ExprId) -> bool {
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

    pub(in crate::ty) fn lower_and_instantiate_proof(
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
                    if matches!(self.ast(env.ctx.file).expr(*e).value, Expr::Closure { .. }) =>
                {
                    tf_args.push(TfLocal::Closure(env.ctx.file, *e));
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
                        tenv.ctx.phase = Phase::TypeEval;
                        tenv.flags.shadow = true;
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
                let skip = if !vp.bound.is_empty() {
                    self.count_leading_type_pipe_guards(&vp.guards)
                } else {
                    0
                };
                for guard_path in vp.guards.get(skip..).unwrap_or(&[]) {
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
                            constraint: crate::ty::dbm::FloatConstraint::Ge,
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
                                crate::ty::dbm::FloatConstraint::Le
                            } else {
                                crate::ty::dbm::FloatConstraint::Lt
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
                                        constraint: crate::ty::dbm::FloatConstraint::Ge,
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
                                            crate::ty::dbm::FloatConstraint::Le
                                        } else {
                                            crate::ty::dbm::FloatConstraint::Lt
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
                        tenv.ctx.phase = Phase::TypeEval;
                        tenv.flags.shadow = true;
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
                let skip = if !vp.bound.is_empty() {
                    self.count_leading_type_pipe_guards(&vp.guards)
                } else {
                    0
                };
                for guard_path in vp.guards.get(skip..).unwrap_or(&[]) {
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

    pub(super) fn lower_tf_body_with_types(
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
                        StmtKind::Binding(binding)
                            if !binding.storage.variable
                                && binding.fallback.is_none()
                                && let Some(rhs) = binding.value =>
                        {
                            let pat = self.ast(file).pattern(binding.pattern).value.clone();
                            self.bind_tf_pattern(
                                file,
                                &pat,
                                rhs,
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
                            Pattern::Literal(lit) => match crate::ty::literal(lit) {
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

    pub(super) fn lower_tf_generic_arg(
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

    pub(super) fn lower_tf_arg_with_types(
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

    pub(super) fn lower_tf_key_const(&self, file: FileId, expr: ExprId) -> Option<KeyConst> {
        let ast = self.ast(file);
        match &ast.expr(expr).value {
            Expr::Unit => Some(KeyConst::Unit),
            Expr::Literal(lit) => match crate::ty::literal(lit).ok()? {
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

    pub(super) fn lower_tf_key_atom(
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

    pub(super) fn lower_tf_int_pattern(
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
                let Value::Int(n) = crate::ty::literal(lit).map_err(|_| LowerError {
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

    pub(super) fn lower_tf_bool(
        &mut self,
        file: FileId,
        expr: ExprId,
        locals: &HashMap<DefinitionId, TfLocal>,
        stack: &mut HashSet<DefinitionId>,
    ) -> Result<ProofPred<ProofAtom>, LowerError> {
        let empty = HashMap::new();
        self.lower_tf_bool_with_types(file, expr, locals, &empty, stack)
    }

    pub(super) fn lower_tf_bool_with_types(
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
            Expr::Literal(lit) => match crate::ty::literal(lit) {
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
                if let Some(Value::Bool(b)) = self.staging.static_values.get(&span) {
                    return Ok(if *b {
                        ProofPred::True
                    } else {
                        ProofPred::False
                    });
                }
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

    pub(in crate::ty) fn erased_pre_in_len_call(
        &self,
        file: FileId,
        expr: ExprId,
    ) -> Option<ExprId> {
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

    pub(in crate::ty) fn erased_type_fn_call(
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

    pub(super) fn lower_tf_place(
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
                    Member::Name(n) => p.path.push(PathStep::Field(n.value.clone())),
                    Member::Index(n) => p.path.push(PathStep::Tuple(n.value.parse().ok()?)),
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
                p.path.push(PathStep::Inner);
                Some(p)
            }
            _ => None,
        }
    }

    pub(super) fn lower_tf_lin(
        &self,
        file: FileId,
        expr: ExprId,
        locals: &HashMap<DefinitionId, TfLocal>,
    ) -> Result<LinExpr<ProofAtom>, LowerError> {
        let ast = self.ast(file);
        let node = ast.expr(expr);
        let span = node.span;
        if let Some(Value::Int(n)) = self.staging.static_values.get(&span)
            && let Some(c) = n.to_i128()
        {
            return Ok(LinExpr::Const(c));
        }
        match &node.value {
            Expr::Literal(lit) => match crate::ty::literal(lit) {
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
                if let Some(Value::Int(n)) = self.staging.static_values.get(&span)
                    && let Some(c) = n.to_i128()
                {
                    return Ok(LinExpr::Const(c));
                }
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
