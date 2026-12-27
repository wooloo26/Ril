use std::collections::BTreeMap;

use lang_hir::{DefinitionId, DefinitionKind};
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{self, Argument, ExprId, StmtKind};

use crate::eval::{Budget, Eval, Frame, Signal, defect, nonstatic};
use crate::{
    GenericValue, Ty, Value,
    check::{Checker, Env},
    value::ieee_equal,
};

impl Checker<'_> {
    pub(super) fn eval_def(
        &mut self,
        env: &mut Env,
        slots: &mut Frame,
        id: DefinitionId,
        span: Span,
        fuel: &mut Budget,
    ) -> Eval {
        if let Some(place) = slots.draft_places.get(&id).cloned() {
            return place.slot(slots, false).cloned();
        }
        if let Some(value) = slots.locals.get(&id) {
            return Ok(value.clone());
        }
        if let Some(GenericValue::Data(value)) = env.generics.values.get(&id) {
            return Ok(value.clone());
        }
        if self.staging.meta_parameters.contains(&id) {
            return Err(Signal::Dependent(span));
        }
        let def = self.hir.definition(id);
        match def.kind {
            DefinitionKind::Constant => {
                let stmt = def.stmt.ok_or_else(|| nonstatic(span))?;
                let mut local = Env::new(def.name.span.file, def.scope);
                local.ctx.phase = env.ctx.phase;
                if let StmtKind::Resource(decl) = &self.ast(local.ctx.file).stmt(stmt).value.kind {
                    if let Some(val) = self.staging.static_values.get(&decl.path_span) {
                        return Ok(val.clone());
                    }
                    if let Some(bytes) = self.hir.resource_bytes(decl.path_span) {
                        return Ok(match decl.kind {
                            syntax::ResourceKind::Str => {
                                Value::Str(String::from_utf8_lossy(bytes).into_owned())
                            }
                            syntax::ResourceKind::Bytes => Value::Bytes(bytes.to_vec()),
                        });
                    }
                    return Err(nonstatic(span));
                }
                let StmtKind::Binding(binding) = &self.ast(local.ctx.file).stmt(stmt).value.kind
                else {
                    return Err(nonstatic(span));
                };
                let Some(value) = binding.value else {
                    return Err(nonstatic(span));
                };
                let is_meta = binding.is_meta;
                if !is_meta && env.ctx.phase == crate::check::Phase::Runtime {
                    return Err(nonstatic(span));
                }
                let expr = self.ast(local.ctx.file).expr(value);
                if let Some(value) = self.staging.static_values.get(&expr.span) {
                    return Ok(value.clone());
                }
                fuel.step(span)?;
                fuel.with_call_frame(span, |fuel| {
                    self.evaluate(&mut local, &mut Frame::default(), value, fuel)
                })
            }
            DefinitionKind::Variant(_) => Ok(Value::Tag(def.name.value.clone(), Vec::new())),
            DefinitionKind::Type if self.hir.unit_constructor(id) => Ok(Value::Unit),
            DefinitionKind::Function
                if self.is_meta_fn(id) || self.hir.is_stdlib_file(def.name.span.file) =>
            {
                Ok(Value::Closure(Box::new(crate::value::StaticCallable::Fn(
                    id,
                ))))
            }
            DefinitionKind::Primitive(
                lang_hir::PrimitivePhase::Both | lang_hir::PrimitivePhase::Static,
            ) => Ok(Value::Closure(Box::new(crate::value::StaticCallable::Fn(
                id,
            )))),
            DefinitionKind::Local
                if env.ctx.phase != crate::check::Phase::Runtime
                    && env.flags.static_boundary.is_none() =>
            {
                Err(Signal::Dependent(span))
            }
            _ => Err(nonstatic(span)),
        }
    }

    #[inline(never)]
    pub(super) fn eval_in_expr(
        &mut self,
        env: &mut Env,
        slots: &mut Frame,
        value: ExprId,
        target: &syntax::InTarget,
        span: Span,
        fuel: &mut Budget,
    ) -> Eval {
        let lhs = self.evaluate(env, slots, value, fuel)?;
        match target {
            syntax::InTarget::Range {
                start,
                end,
                inclusive,
                ..
            } => match lhs {
                Value::Int(v) => {
                    if let Some(lo) = start {
                        match self.evaluate(env, slots, *lo, fuel)? {
                            Value::Int(a) => {
                                if v < a {
                                    return Ok(Value::Bool(false));
                                }
                            }
                            _ => return Err(defect(span, "expected int range bound")),
                        }
                    }
                    if let Some(hi) = end {
                        match self.evaluate(env, slots, *hi, fuel)? {
                            Value::Int(b) => {
                                let ok = if *inclusive { v <= b } else { v < b };
                                return Ok(Value::Bool(ok));
                            }
                            _ => return Err(defect(span, "expected int range bound")),
                        }
                    }
                    Ok(Value::Bool(true))
                }
                Value::F32(v_bits) => {
                    let v = f32::from_bits(v_bits);
                    if v.is_nan() {
                        return Ok(Value::Bool(false));
                    }
                    if let Some(lo) = start {
                        match self.evaluate(env, slots, *lo, fuel)? {
                            Value::F32(a_bits) => {
                                if !matches!(
                                    v.partial_cmp(&f32::from_bits(a_bits)),
                                    Some(std::cmp::Ordering::Greater | std::cmp::Ordering::Equal)
                                ) {
                                    return Ok(Value::Bool(false));
                                }
                            }
                            _ => return Err(defect(span, "expected f32 range bound")),
                        }
                    }
                    if let Some(hi) = end {
                        match self.evaluate(env, slots, *hi, fuel)? {
                            Value::F32(b_bits) => {
                                let b = f32::from_bits(b_bits);
                                let ok = if *inclusive { v <= b } else { v < b };
                                return Ok(Value::Bool(ok));
                            }
                            _ => return Err(defect(span, "expected f32 range bound")),
                        }
                    }
                    Ok(Value::Bool(true))
                }
                Value::F64(v_bits) => {
                    let v = f64::from_bits(v_bits);
                    if v.is_nan() {
                        return Ok(Value::Bool(false));
                    }
                    if let Some(lo) = start {
                        match self.evaluate(env, slots, *lo, fuel)? {
                            Value::F64(a_bits) => {
                                if !matches!(
                                    v.partial_cmp(&f64::from_bits(a_bits)),
                                    Some(std::cmp::Ordering::Greater | std::cmp::Ordering::Equal)
                                ) {
                                    return Ok(Value::Bool(false));
                                }
                            }
                            _ => return Err(defect(span, "expected f64 range bound")),
                        }
                    }
                    if let Some(hi) = end {
                        match self.evaluate(env, slots, *hi, fuel)? {
                            Value::F64(b_bits) => {
                                let b = f64::from_bits(b_bits);
                                let ok = if *inclusive { v <= b } else { v < b };
                                return Ok(Value::Bool(ok));
                            }
                            _ => return Err(defect(span, "expected f64 range bound")),
                        }
                    }
                    Ok(Value::Bool(true))
                }
                _ => Err(defect(span, "expected int or f64 in range 'in(...)'")),
            },
            syntax::InTarget::Expr(target_expr) => {
                let rhs = self.evaluate(env, slots, *target_expr, fuel)?;
                match (lhs, rhs) {
                    (Value::Type(lhs_ty), Value::Type(rhs_ty)) => {
                        let lhs_norm = self.normalize(&lhs_ty);
                        if env.flags.require_concrete_types && lhs_norm.has_unresolved_static_type()
                        {
                            return Err(Signal::Dependent(span));
                        }
                        let rhs_norm = self.normalize(&rhs_ty);
                        let matched = match rhs_norm {
                            Ty::Domain(members) => {
                                members.iter().any(|m| self.normalize(m) == lhs_norm)
                            }
                            other => lhs_norm == other,
                        };
                        Ok(Value::Bool(matched))
                    }
                    (key, Value::Map(entries)) => Ok(Value::Bool(
                        entries.iter().any(|(k, _)| ieee_equal(k, &key)),
                    )),
                    (val, rhs @ (Value::Range { .. } | Value::TypeFnRef(_))) => {
                        self.apply_static_type_fn_value(env, &rhs, &[val], span, fuel)
                    }
                    (val, Value::Closure(callable)) => {
                        self.eval_static_callable(env, *callable, vec![val], span, fuel)
                    }
                    _ => Err(defect(span, "invalid target in static 'in(...)'")),
                }
            }
        }
    }

    #[inline(never)]
    pub(super) fn eval_dynamic_member(
        &mut self,
        env: &mut Env,
        slots: &mut Frame,
        tag: ExprId,
        args: Option<&[Argument]>,
        span: Span,
        fuel: &mut Budget,
    ) -> Eval {
        let tag_val = self.evaluate(env, slots, tag, fuel)?;
        let Value::Str(tag_name) = tag_val else {
            return Err(Signal::Error(
                Code::E0301,
                span,
                "dynamic variant selector must evaluate to str",
            ));
        };
        let mut values = Vec::new();
        if let Some(args) = args {
            for arg in args {
                values.push(self.evaluate(env, slots, arg.value, fuel)?);
            }
        }
        if let Some(&arity) = self.tuple_payloads.get(&span)
            && let [Value::Tuple(items)] = values.as_slice()
            && items.len() == arity
        {
            values = items.clone();
        }
        Ok(Value::Tag(tag_name, values))
    }

    #[inline(never)]
    pub(super) fn eval_mapped_record(
        &mut self,
        env: &Env,
        slots: &mut Frame,
        spec: crate::expr::MappedRecordSpec,
        span: Span,
        fuel: &mut Budget,
    ) -> Eval {
        let crate::expr::MappedRecordSpec {
            pattern,
            iterable,
            key: key_expr,
            value,
        } = spec;
        let items = self.eval_static_iterable_raw(env, iterable, span)?;
        let key_span = self.ast(env.ctx.file).expr(key_expr).span;
        let mut record = BTreeMap::new();
        for item in items {
            let mut local = env.clone();
            self.map_static_bindings(&mut local, pattern, &item);
            let key_val = self.evaluate(&mut local, slots, key_expr, fuel)?;
            let Value::Str(key) = key_val else {
                return Err(Signal::Error(
                    Code::E0341,
                    key_span,
                    "mapped record key must evaluate to 'str'",
                ));
            };
            if lang_syntax::lexer::word_kind(&key) != Some(lang_syntax::lexer::Word::Value) {
                return Err(Signal::Error(
                    Code::E0815,
                    key_span,
                    "mapped record key is not a valid field label",
                ));
            }
            if record.contains_key(&key) {
                return Err(Signal::Error(
                    Code::E0210,
                    key_span,
                    "duplicate mapped record field",
                ));
            }
            let val = self.evaluate(&mut local, slots, value, fuel)?;
            record.insert(key, val);
        }
        Ok(Value::Record(record))
    }

    #[inline(never)]
    pub(super) fn eval_mapped_tuple(
        &mut self,
        env: &Env,
        slots: &mut Frame,
        spec: crate::expr::MappedSpec,
        span: Span,
        fuel: &mut Budget,
    ) -> Eval {
        let crate::expr::MappedSpec {
            pattern,
            iterable,
            value,
        } = spec;
        let items = self.eval_static_iterable_raw(env, iterable, span)?;
        if items.len() == 1 {
            return Err(Signal::Error(
                Code::E0312,
                span,
                "single-element tuple is not allowed; mapped tuple produced 1 element",
            ));
        }
        if items.is_empty() {
            return Ok(Value::Unit);
        }
        let mut tuple = Vec::with_capacity(items.len());
        for item in items {
            let mut local = env.clone();
            self.map_static_bindings(&mut local, pattern, &item);
            tuple.push(self.evaluate(&mut local, slots, value, fuel)?);
        }
        Ok(Value::Tuple(tuple))
    }
}
