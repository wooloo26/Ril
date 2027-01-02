use lang_hir::DefinitionId;
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{self, StmtKind};

use crate::eval::{Budget, Eval, Frame, Signal, nonstatic};
use crate::{
    GenericValue, Ty, Value,
    check::{Checker, Env},
};

impl Checker<'_> {
    pub(crate) fn value_static_ty(&mut self, env: &Env, val: &Value) -> Ty {
        match val {
            Value::Unit => Ty::Unit,
            Value::Bool(_) => Ty::Bool,
            Value::Int(_) => Ty::Int,
            Value::F32(_) => Ty::F32,
            Value::F64(_) => Ty::F64,
            Value::Str(_) => Ty::Str,
            Value::Bytes(_) => Ty::Bytes,
            Value::Array(_) => Ty::Array(Box::new(crate::Member::plain(Ty::Unknown))),
            Value::Map(_) => Ty::Map(
                Box::new(Ty::Unknown),
                Box::new(crate::Member::plain(Ty::Unknown)),
            ),
            Value::Range { lo, hi, .. } => {
                let param_ty = if matches!(lo.as_deref(), Some(Value::F32(_)))
                    || matches!(hi.as_deref(), Some(Value::F32(_)))
                {
                    Ty::F32
                } else if matches!(lo.as_deref(), Some(Value::F64(_)))
                    || matches!(hi.as_deref(), Some(Value::F64(_)))
                {
                    Ty::F64
                } else {
                    Ty::Int
                };
                Ty::TypeFn {
                    params: vec![param_ty],
                    result: Box::new(Ty::Bool),
                }
            }
            Value::TypeFnRef(tf_id) => {
                self.type_fn_as_value_ty(env, *tf_id).unwrap_or(Ty::TypeFn {
                    params: vec![Ty::Unknown],
                    result: Box::new(Ty::Bool),
                })
            }
            Value::Type(inner) => Ty::TypeValue(Some(inner.clone())),
            Value::Entity(entity) => Ty::Entity(Some(entity.clone())),
            Value::Observation(_, contract) => {
                use lang_syntax::macro_syntax::FragmentKind;
                match contract {
                    Some(ty) => Ty::Fragment(FragmentKind::Expression, vec![ty.as_ref().clone()]),
                    None => Ty::Fragment(FragmentKind::View, vec![]),
                }
            }
            _ => Ty::Unknown,
        }
    }

    pub(super) fn apply_static_type_fn_value(
        &mut self,
        env: &mut Env,
        callee: &Value,
        args: &[Value],
        span: Span,
        fuel: &mut Budget,
    ) -> Eval {
        match callee {
            Value::Range { lo, hi, inclusive } => {
                let Some(arg0) = args.first() else {
                    return Err(nonstatic(span));
                };
                match arg0 {
                    Value::Int(val) => {
                        let lo_ok = match lo.as_deref() {
                            Some(Value::Int(a)) => val >= a,
                            None => true,
                            _ => return Err(nonstatic(span)),
                        };
                        let hi_ok = match hi.as_deref() {
                            Some(Value::Int(b)) => {
                                if *inclusive {
                                    val <= b
                                } else {
                                    val < b
                                }
                            }
                            None => true,
                            _ => return Err(nonstatic(span)),
                        };
                        Ok(Value::Bool(lo_ok && hi_ok))
                    }
                    Value::F32(bits) => {
                        let val = f32::from_bits(*bits);
                        if val.is_nan() {
                            return Ok(Value::Bool(false));
                        }
                        let lo_ok = match lo.as_deref() {
                            Some(Value::F32(a)) => val >= f32::from_bits(*a),
                            None => true,
                            _ => return Err(nonstatic(span)),
                        };
                        let hi_ok = match hi.as_deref() {
                            Some(Value::F32(b)) => {
                                let b = f32::from_bits(*b);
                                if *inclusive { val <= b } else { val < b }
                            }
                            None => true,
                            _ => return Err(nonstatic(span)),
                        };
                        Ok(Value::Bool(lo_ok && hi_ok))
                    }
                    Value::F64(bits) => {
                        let val = f64::from_bits(*bits);
                        if val.is_nan() {
                            return Ok(Value::Bool(false));
                        }
                        let lo_ok = match lo.as_deref() {
                            Some(Value::F64(a)) => val >= f64::from_bits(*a),
                            None => true,
                            _ => return Err(nonstatic(span)),
                        };
                        let hi_ok = match hi.as_deref() {
                            Some(Value::F64(b)) => {
                                let b = f64::from_bits(*b);
                                if *inclusive { val <= b } else { val < b }
                            }
                            None => true,
                            _ => return Err(nonstatic(span)),
                        };
                        Ok(Value::Bool(lo_ok && hi_ok))
                    }
                    _ => Err(nonstatic(span)),
                }
            }
            Value::TypeFnRef(target_id) => {
                self.eval_value_type_fn_with_values(env, *target_id, args, span, fuel)
            }
            Value::Closure(callable) => {
                self.eval_static_callable(env, (**callable).clone(), args.to_vec(), span, fuel)
            }
            _ => Err(nonstatic(span)),
        }
    }

    /// Builtins that accept static callbacks share the surrounding budget.
    fn eval_builtin_type_fn(
        &mut self,
        env: &mut Env,
        intrinsic: lang_hir::Intrinsic,
        values: Vec<Value>,
        span: Span,
        fuel: &mut Budget,
    ) -> Eval {
        if intrinsic == lang_hir::Intrinsic::All {
            let [Value::Array(items), predicate] = values.as_slice() else {
                return Err(nonstatic(span));
            };
            for item in items.iter() {
                fuel.step(span)?;
                match self.apply_static_type_fn_value(
                    env,
                    predicate,
                    std::slice::from_ref(item.as_ref()),
                    span,
                    fuel,
                )? {
                    Value::Bool(true) => {}
                    Value::Bool(false) => return Ok(Value::Bool(false)),
                    _ => return Err(nonstatic(span)),
                }
            }
            return Ok(Value::Bool(true));
        }
        self.eval_primitive(env, intrinsic, values, span)
    }

    pub(super) fn eval_value_type_fn_with_values(
        &mut self,
        env: &mut Env,
        id: DefinitionId,
        values: &[Value],
        span: Span,
        fuel: &mut Budget,
    ) -> Eval {
        if self.type_stack_exceeded() {
            return Err(Signal::Error(
                Code::E0811,
                span,
                "static type function exceeded the evaluation budget",
            ));
        }
        let def = self.hir.definition(id);
        let stmt = def.stmt.ok_or_else(|| nonstatic(span))?;
        let def_file = def.name.span.file;
        let def_scope = def.scope;
        let StmtKind::Type(decl) = &self.ast(def_file).stmt(stmt).value.kind else {
            return Err(nonstatic(span));
        };
        if let syntax::TypeDefinition::Data(ty_id) = &decl.definition
            && decl.kind == syntax::TypeKind::Alias
            && let syntax::Type::Range {
                start,
                end,
                inclusive,
            } = &self.ast(def_file).ty(*ty_id).value
        {
            let start = *start;
            let end = *end;
            let inclusive = *inclusive;
            match values.first() {
                Some(Value::Int(val)) => {
                    let lo_ok = start
                        .and_then(|e| self.eval_const_int_bound(def_file, e))
                        .is_none_or(|lo| val >= &lo);
                    let hi_ok = end
                        .and_then(|e| self.eval_const_int_bound(def_file, e))
                        .is_none_or(|hi| if inclusive { val <= &hi } else { val < &hi });
                    return Ok(Value::Bool(lo_ok && hi_ok));
                }
                Some(Value::F64(bits)) => {
                    let val = f64::from_bits(*bits);
                    if val.is_nan() {
                        return Ok(Value::Bool(false));
                    }
                    let lo_ok = start
                        .and_then(|e| self.eval_const_f64_bound(def_file, e))
                        .is_none_or(|lo| val >= lo);
                    let hi_ok = end
                        .and_then(|e| self.eval_const_f64_bound(def_file, e))
                        .is_none_or(|hi| if inclusive { val <= hi } else { val < hi });
                    return Ok(Value::Bool(lo_ok && hi_ok));
                }
                _ => return Err(nonstatic(span)),
            }
        }
        if matches!(
            decl.definition,
            syntax::TypeDefinition::BuiltinFunction(_, _)
        ) {
            let intrinsic = self.hir.intrinsic(id).ok_or_else(|| nonstatic(span))?;
            return self.eval_builtin_type_fn(env, intrinsic, values.to_vec(), span, fuel);
        }
        let syntax::TypeDefinition::Function(tf_params, _, tf_body) = &decl.definition else {
            return Err(nonstatic(span));
        };
        let tf_params = tf_params.clone();
        let tf_body = *tf_body;
        let mut local = Env::new(def_file, def_scope);
        local.ctx.phase = crate::check::Phase::TypeEval;
        local.ctx.caller_scope = Some(env.effective_scope());
        local.ctx.error_span = Some(env.ctx.error_span.unwrap_or(span));
        local.generics_mut().domains = env.generics.domains.clone();
        local.generics_mut().assumed_guards = env.generics.assumed_guards.clone();
        local.generics_mut().pattern_narrowed = env.generics.pattern_narrowed.clone();

        let (type_params, subject_opt, trailing_params) =
            crate::forms::partition_type_fn_params(&tf_params);
        let mut value_params: Vec<&syntax::GenericParam> = Vec::new();
        if let Some(subject) = subject_opt {
            value_params.push(subject);
            value_params.extend(trailing_params.iter());
        }
        let mut subst = std::collections::HashMap::new();
        let mut type_param_ids = Vec::new();
        for tp in type_params {
            if let Some(pid) = self.resolve(tp.name.span) {
                let gv = GenericValue::Type(self.fresh());
                subst.insert(pid, gv.clone());
                local.generics_mut().values.insert(pid, gv);
                type_param_ids.push(pid);
            }
        }
        let mut bound_values: Vec<(&syntax::GenericParam, GenericValue)> = Vec::new();
        for (idx, param) in value_params.iter().enumerate() {
            let val = if let Some(v) = values.get(idx) {
                v.clone()
            } else if let Some(syntax::GenericArg::Value(def_expr)) = &param.default {
                self.eval_static_argument(&mut local, &mut Frame::default(), *def_expr, fuel)?
            } else {
                return Err(nonstatic(span));
            };
            let actual_ty = self.value_static_ty(env, &val);
            if !type_param_ids.is_empty() && actual_ty != Ty::Unknown {
                let param_ty = self
                    .value_generic_param_type(&mut local, param)
                    .unwrap_or(Ty::Unknown);
                let expected_ty = crate::check::substitute(&param_ty, &subst);
                let _ = self.fits(&local, &actual_ty, &expected_ty);
            }
            let gv = GenericValue::Data(val);
            if let Some(pid) = self.resolve(param.name.span) {
                local.generics_mut().values.insert(pid, gv.clone());
                if actual_ty != Ty::Unknown {
                    local.generics_mut().value_param_tys.insert(pid, actual_ty);
                }
            }
            bound_values.push((param, gv));
        }
        for pid in type_param_ids {
            if let Some(GenericValue::Type(actual)) = subst.get(&pid) {
                let norm = self.normalize(actual);
                if !matches!(norm, Ty::Infer(_)) {
                    local
                        .generics_mut()
                        .values
                        .insert(pid, GenericValue::Type(norm));
                }
            }
        }
        let diags_before = self.diagnostics.len();
        for (param, val) in bound_values {
            self.validate_static_checks(&mut local, param, &val, span);
        }
        if self.diagnostics.len() > diags_before {
            self.diagnostics.truncate(diags_before);
            return Ok(Value::Bool(false));
        }
        self.guards.stack.push(id);
        let result = self.evaluate(&mut local, &mut Frame::default(), tf_body, fuel);
        self.guards.stack.pop();
        match result {
            Ok(v) | Err(Signal::Return(v)) => Ok(v),
            Err(sig) => Err(sig),
        }
    }

    pub(super) fn eval_value_type_fn(
        &mut self,
        env: &mut Env,
        slots: &mut Frame,
        id: DefinitionId,
        path: &syntax::Path,
        fuel: &mut Budget,
    ) -> Eval {
        if self.type_stack_exceeded() {
            return Err(Signal::Error(
                Code::E0811,
                path.span,
                "static type function exceeded the evaluation budget",
            ));
        }
        let def = self.hir.definition(id);
        let stmt = def.stmt.ok_or_else(|| nonstatic(path.span))?;
        let def_file = def.name.span.file;
        let def_scope = def.scope;
        let StmtKind::Type(decl) = &self.ast(def_file).stmt(stmt).value.kind else {
            return Err(nonstatic(path.span));
        };
        let angle_args: Vec<syntax::GenericArg> = path
            .segments
            .last()
            .map(|s| s.arguments.clone())
            .unwrap_or_default();
        if let syntax::TypeDefinition::Data(ty_id) = &decl.definition
            && decl.kind == syntax::TypeKind::Alias
            && let syntax::Type::Range {
                start,
                end,
                inclusive,
            } = &self.ast(def_file).ty(*ty_id).value
        {
            let start = *start;
            let end = *end;
            let inclusive = *inclusive;
            let val = match angle_args.first() {
                Some(syntax::GenericArg::Value(arg_expr)) => {
                    self.eval_static_argument(env, slots, *arg_expr, fuel)?
                }
                Some(syntax::GenericArg::Type(ty_id))
                    if let Some((cid, cspan)) = self.constant_in_type_arg(env.ctx.file, *ty_id) =>
                {
                    self.eval_constant_def(env, cid, cspan)
                        .ok_or_else(|| nonstatic(cspan))?
                }
                Some(syntax::GenericArg::Type(ty_id))
                    if let Some((sub_id, sub_path)) =
                        self.value_type_fn_in_type_arg(env.ctx.file, *ty_id) =>
                {
                    self.eval_value_type_fn(env, slots, sub_id, &sub_path, fuel)?
                }
                _ => return Err(nonstatic(path.span)),
            };
            match val {
                Value::Int(val) => {
                    let lo_ok = start
                        .and_then(|e| self.eval_const_int_bound(def_file, e))
                        .is_none_or(|lo| val >= lo);
                    let hi_ok = end
                        .and_then(|e| self.eval_const_int_bound(def_file, e))
                        .is_none_or(|hi| if inclusive { val <= hi } else { val < hi });
                    return Ok(Value::Bool(lo_ok && hi_ok));
                }
                Value::F64(bits) => {
                    let val = f64::from_bits(bits);
                    if val.is_nan() {
                        return Ok(Value::Bool(false));
                    }
                    let lo_ok = start
                        .and_then(|e| self.eval_const_f64_bound(def_file, e))
                        .is_none_or(|lo| val >= lo);
                    let hi_ok = end
                        .and_then(|e| self.eval_const_f64_bound(def_file, e))
                        .is_none_or(|hi| if inclusive { val <= hi } else { val < hi });
                    return Ok(Value::Bool(lo_ok && hi_ok));
                }
                _ => return Err(nonstatic(path.span)),
            }
        }
        if matches!(
            decl.definition,
            syntax::TypeDefinition::BuiltinFunction(_, _)
        ) {
            let mut vals = Vec::new();
            for arg in &angle_args {
                match arg {
                    syntax::GenericArg::Value(arg_expr) => {
                        vals.push(self.eval_static_argument(env, slots, *arg_expr, fuel)?);
                    }
                    syntax::GenericArg::Type(ty_id)
                        if let Some((cid, cspan)) =
                            self.constant_in_type_arg(env.ctx.file, *ty_id) =>
                    {
                        let v = self
                            .eval_constant_def(env, cid, cspan)
                            .ok_or_else(|| nonstatic(cspan))?;
                        vals.push(v);
                    }
                    syntax::GenericArg::Type(ty_id)
                        if let Some((sub_id, sub_path)) =
                            self.value_type_fn_in_type_arg(env.ctx.file, *ty_id) =>
                    {
                        vals.push(self.eval_value_type_fn(env, slots, sub_id, &sub_path, fuel)?);
                    }
                    syntax::GenericArg::Type(ty_id)
                        if let Some((sub_id, _)) =
                            self.unapplied_type_fn_in_type_arg(env.ctx.file, *ty_id) =>
                    {
                        vals.push(Value::TypeFnRef(sub_id));
                    }
                    _ => {}
                }
            }
            let intrinsic = self.hir.intrinsic(id).ok_or_else(|| nonstatic(path.span))?;
            return self.eval_builtin_type_fn(env, intrinsic, vals, path.span, fuel);
        }
        let syntax::TypeDefinition::Function(tf_params, _, tf_body) = &decl.definition else {
            return Err(nonstatic(path.span));
        };
        let tf_params = tf_params.clone();
        let tf_body = *tf_body;
        let mut local = Env::new(def_file, def_scope);
        local.ctx.phase = crate::check::Phase::TypeEval;
        local.ctx.caller_scope = Some(env.effective_scope());
        local.ctx.error_span = Some(env.ctx.error_span.unwrap_or(path.span));
        local.generics_mut().domains = env.generics.domains.clone();
        local.generics_mut().assumed_guards = env.generics.assumed_guards.clone();
        local.generics_mut().pattern_narrowed = env.generics.pattern_narrowed.clone();

        let (type_params, subject_opt, trailing_params) =
            crate::forms::partition_type_fn_params(&tf_params);
        let mut value_params: Vec<&syntax::GenericParam> = Vec::new();
        if let Some(subject) = subject_opt {
            value_params.push(subject);
            value_params.extend(trailing_params.iter());
        }
        let mut bound_values: Vec<(&syntax::GenericParam, GenericValue)> = Vec::new();
        if !value_params.is_empty() {
            let explicit_type_args = angle_args.get(value_params.len()..).unwrap_or(&[]);
            let mut subst = std::collections::HashMap::new();
            let mut inferred_type_param_ids = Vec::new();
            for (idx, tp) in type_params.iter().enumerate() {
                if let Some(pid) = self.resolve(tp.name.span) {
                    let gv = if let Some(arg) = explicit_type_args.get(idx) {
                        self.generic_argument(env, tp, arg, path.span)
                    } else {
                        inferred_type_param_ids.push(pid);
                        GenericValue::Type(self.fresh())
                    };
                    subst.insert(pid, gv.clone());
                    local.generics_mut().values.insert(pid, gv);
                }
            }
            for (idx, param) in value_params.iter().enumerate() {
                let val = if let Some(syntax::GenericArg::Value(arg_expr)) = angle_args.get(idx) {
                    self.eval_static_argument(env, slots, *arg_expr, fuel)?
                } else if let Some(syntax::GenericArg::Type(ty_id)) = angle_args.get(idx)
                    && let Some((cid, cspan)) = self.constant_in_type_arg(env.ctx.file, *ty_id)
                {
                    self.eval_constant_def(env, cid, cspan)
                        .ok_or_else(|| nonstatic(cspan))?
                } else if let Some(syntax::GenericArg::Type(ty_id)) = angle_args.get(idx)
                    && let Some((sub_id, sub_path)) =
                        self.value_type_fn_in_type_arg(env.ctx.file, *ty_id)
                {
                    self.eval_value_type_fn(env, slots, sub_id, &sub_path, fuel)?
                } else if let Some(syntax::GenericArg::Type(ty_id)) = angle_args.get(idx)
                    && let Some((sub_id, _)) =
                        self.unapplied_type_fn_in_type_arg(env.ctx.file, *ty_id)
                {
                    Value::TypeFnRef(sub_id)
                } else if let Some(syntax::GenericArg::Type(ty_id)) = angle_args.get(idx)
                    && param.bound.first().is_some_and(|&bound| {
                        matches!(
                            &self.ast(param.name.span.file).ty(bound).value,
                            syntax::Type::TypeValue(_)
                        )
                    })
                {
                    Value::Type(Box::new(self.type_expr(env, *ty_id)))
                } else if let Some(syntax::GenericArg::Value(def_expr)) = &param.default {
                    self.eval_static_argument(&mut local, &mut Frame::default(), *def_expr, fuel)?
                } else {
                    return Err(nonstatic(path.span));
                };
                let actual_ty = self.value_static_ty(env, &val);
                if !inferred_type_param_ids.is_empty() && actual_ty != Ty::Unknown {
                    let param_ty = self
                        .value_generic_param_type(&mut local, param)
                        .unwrap_or(Ty::Unknown);
                    let expected_ty = crate::check::substitute(&param_ty, &subst);
                    let _ = self.fits(&local, &actual_ty, &expected_ty);
                }
                let gv = GenericValue::Data(val);
                if let Some(pid) = self.resolve(param.name.span) {
                    local.generics_mut().values.insert(pid, gv.clone());
                    if actual_ty != Ty::Unknown {
                        local.generics_mut().value_param_tys.insert(pid, actual_ty);
                    }
                }
                bound_values.push((param, gv));
            }
            for pid in inferred_type_param_ids {
                if let Some(GenericValue::Type(actual)) = subst.get(&pid) {
                    let norm = self.normalize(actual);
                    if !matches!(norm, Ty::Infer(_)) {
                        local
                            .generics_mut()
                            .values
                            .insert(pid, GenericValue::Type(norm));
                    } else {
                        local
                            .generics_mut()
                            .values
                            .insert(pid, GenericValue::Type(Ty::Unknown));
                    }
                }
            }
        } else {
            for (idx, tp) in tf_params.iter().enumerate() {
                if let Some(pid) = self.resolve(tp.name.span) {
                    let gv = if let Some(arg) = angle_args.get(idx) {
                        self.generic_argument(env, tp, arg, path.span)
                    } else if let Some(default) = &tp.default {
                        self.generic_argument(&mut local, tp, default, path.span)
                    } else {
                        return Err(nonstatic(path.span));
                    };
                    local.generics_mut().values.insert(pid, gv);
                }
            }
        }
        let diags_before = self.diagnostics.len();
        for (param, val) in bound_values {
            self.validate_static_checks(&mut local, param, &val, path.span);
        }
        if self.diagnostics.len() > diags_before {
            self.diagnostics.truncate(diags_before);
            return Ok(Value::Bool(false));
        }
        self.guards.stack.push(id);
        let result = self.evaluate(&mut local, &mut Frame::default(), tf_body, fuel);
        self.guards.stack.pop();
        match result {
            Ok(v) | Err(Signal::Return(v)) => Ok(v),
            Err(sig) => Err(sig),
        }
    }
}
