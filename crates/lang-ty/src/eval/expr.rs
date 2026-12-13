use std::collections::BTreeMap;

use lang_hir::{DefinitionId, DefinitionKind};
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{
    self, Argument, Condition, Expr, ExprId, StmtKind, StringPart, Transfer,
};

use super::{Budget, Eval, Frame, Signal, defect, none, nonstatic, optional_payload};
use crate::{
    GenericValue, Ty, Value, arithmetic,
    check::{Checker, Env},
    literal, render,
    value::{decode_text, ieee_equal},
};

impl Checker<'_> {
    pub(super) fn eval_expr(
        &mut self,
        env: &mut Env,
        slots: &mut Frame,
        expr: ExprId,
        fuel: &mut Budget,
    ) -> Eval {
        let ast = self.ast(env.ctx.file);
        let node = ast.expr(expr);
        let span = node.span;
        if let Some((base, steps)) = ast.navigation_chain(expr) {
            let mut value = self.evaluate(env, slots, base, fuel)?;
            for step in steps {
                let step = ast.expr(step);
                match &step.value {
                    Expr::Member { member, safe, .. } => {
                        if *safe {
                            let Some(payload) = optional_payload(value, step.span)? else {
                                return Ok(none());
                            };
                            value = payload;
                        }
                        value = self.eval_member(env, slots, member, value, step.span, fuel)?;
                    }
                    Expr::Index { index, safe, .. } => {
                        if *safe && matches!(value, Value::Tag(..)) {
                            let Some(payload) = optional_payload(value, step.span)? else {
                                return Ok(none());
                            };
                            value = payload;
                        }
                        value = match self.eval_index(env, slots, value, *index, fuel)? {
                            Some(found) => found,
                            None if *safe => return Ok(none()),
                            None => return Err(defect(step.span, "static index is out of bounds")),
                        };
                    }
                    _ => lang_source::ice!("unexpected static navigation step"),
                }
            }
            return if self
                .navigation_values
                .get(&span)
                .is_some_and(|ty| self.normalize(ty).is_option(self.hir))
            {
                Ok(value)
            } else {
                Ok(Value::Tag("Some".into(), vec![value]))
            };
        }
        match &node.value {
            Expr::Literal(value) => {
                literal(value).map_err(|_| defect(span, "invalid static literal"))
            }
            Expr::Unit => Ok(Value::Unit),
            Expr::Path(path) => self.eval_path(env, slots, path, fuel),
            Expr::Raw(base) => self.evaluate(env, slots, *base, fuel),
            Expr::Meta(inner) | Expr::MetaBlock { body: inner, .. } => {
                self.evaluate(env, slots, *inner, fuel)
            }
            Expr::Quote(ty) => {
                let mut quoted = env.clone();
                quoted.flags.allow_domain = true;
                quoted.generics_mut().values.extend(
                    slots
                        .locals
                        .iter()
                        .map(|(&id, value)| (id, GenericValue::Data(value.clone()))),
                );
                let represented = self.type_expr(&mut quoted, *ty);
                if env.flags.require_concrete_types && represented.has_unresolved_static_type() {
                    return Err(Signal::Dependent(span));
                }
                Ok(Value::Type(Box::new(represented)))
            }
            Expr::Unary { op, value } => {
                let value = self.evaluate(env, slots, *value, fuel)?;
                match (op.value.as_str(), value) {
                    ("-", Value::Int(v)) => Ok(Value::Int(-v)),
                    ("-", Value::F64(v)) => Ok(Value::F64((-f64::from_bits(v)).to_bits())),
                    ("!", Value::Bool(v)) => Ok(Value::Bool(!v)),
                    ("~", Value::Int(v)) => Ok(Value::Int(!v)),
                    ("ref" | "new" | "^mut", v) => Ok(v),
                    ("?", Value::Tag(tag, mut values)) if matches!(tag.as_str(), "Some" | "Ok") => {
                        Ok(values.pop().unwrap_or(Value::Unit))
                    }
                    ("?", Value::Tag(tag, values)) if matches!(tag.as_str(), "Err" | "None") => {
                        Err(Signal::Return(Value::Tag(tag, values)))
                    }
                    _ => Err(defect(span, "invalid static unary operand")),
                }
            }
            Expr::Binary { op, left, right } => {
                let op = op.value.as_str();
                if matches!(
                    op,
                    "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "&=" | "|=" | "^=" | ">>=" | "<<="
                ) {
                    let place = self.eval_place(env, slots, *left, fuel)?;
                    let current = if op == "=" {
                        None
                    } else {
                        Some(place.slot(slots, false)?.clone())
                    };
                    let mut value = self.evaluate(env, slots, *right, fuel)?;
                    if let Some(current) = current {
                        let operator = op.strip_suffix('=').unwrap_or_default();
                        value = arithmetic(operator, current, value)
                            .map_err(|message| defect(span, message))?;
                    }
                    *place.slot(slots, op == "=")? = value;
                    return Ok(Value::Unit);
                }
                let a = self.evaluate(env, slots, *left, fuel)?;
                match (op, a) {
                    ("&&", Value::Bool(false)) => Ok(Value::Bool(false)),
                    ("||", Value::Bool(true)) => Ok(Value::Bool(true)),
                    ("??", Value::Tag(tag, mut values)) if tag == "Some" => {
                        Ok(values.pop().unwrap_or(Value::Unit))
                    }
                    ("??", Value::Tag(tag, _)) if tag == "None" => {
                        self.evaluate(env, slots, *right, fuel)
                    }
                    (operator, a) => {
                        let b = self.evaluate(env, slots, *right, fuel)?;
                        arithmetic(operator, a, b).map_err(|message| defect(span, message))
                    }
                }
            }
            Expr::Block { statements, .. } => {
                let mut result = Value::Unit;
                for &stmt in statements {
                    let node = ast.stmt(stmt);
                    result = match &node.value.kind {
                        StmtKind::Binding(binding) if let Some(value) = binding.value => {
                            let subject = self.pattern_subject(env, slots, value, fuel)?;
                            if !self.bind_pattern_value(
                                env,
                                slots,
                                binding.pattern,
                                &subject,
                                binding.storage.mode,
                            )? {
                                if let Some(fallback) = binding.fallback {
                                    self.evaluate(env, slots, fallback, fuel)?;
                                } else {
                                    return Err(defect(
                                        node.span,
                                        "static binding pattern did not match",
                                    ));
                                }
                            }
                            Value::Unit
                        }
                        StmtKind::Expr(expr) => self.evaluate(env, slots, *expr, fuel)?,
                        StmtKind::WithExpr { desugared, .. } => {
                            result = self.evaluate(env, slots, *desugared, fuel)?;
                            break;
                        }
                        StmtKind::Type(_) | StmtKind::Import(_) | StmtKind::Function(_) => {
                            Value::Unit
                        }
                        _ => return Err(nonstatic(node.span)),
                    };
                }
                Ok(result)
            }
            Expr::If {
                condition, yes, no, ..
            } => {
                let mut local = env.clone();
                if self.eval_condition(&mut local, slots, condition, fuel)? {
                    self.evaluate(&mut local, slots, *yes, fuel)
                } else if let Some(no) = no {
                    self.evaluate(env, slots, *no, fuel)
                } else {
                    Ok(Value::Unit)
                }
            }
            Expr::RecurLoop {
                inits, body, exit, ..
            } => {
                #[derive(Clone)]
                enum SlotState {
                    Value {
                        name: Option<String>,
                        val: Value,
                    },
                    Range {
                        lo_name: Option<String>,
                        hi_name: Option<String>,
                        inclusive: bool,
                        single_cursor: bool,
                        lo: Value,
                        hi: Value,
                    },
                }
                let mut current: Vec<SlotState> = Vec::with_capacity(inits.len());
                for init in inits {
                    let pat = match &ast.pattern(init.pattern).value {
                        lang_syntax::syntax::Pattern::Typed { pattern, .. } => {
                            &ast.pattern(*pattern).value
                        }
                        other => other,
                    };
                    if let Expr::Range {
                        start: Some(start),
                        end: Some(end),
                        inclusive,
                    } = ast.expr(init.value).value
                    {
                        let lo = self.evaluate(env, slots, start, fuel)?;
                        let hi = self.evaluate(env, slots, end, fuel)?;
                        match pat {
                            lang_syntax::syntax::Pattern::RangeBind {
                                lo: lp,
                                hi: hp,
                                inclusive: pat_inc,
                            } => {
                                current.push(SlotState::Range {
                                    lo_name: Some(lp.value.clone()),
                                    hi_name: Some(hp.value.clone()),
                                    inclusive: *pat_inc,
                                    single_cursor: false,
                                    lo,
                                    hi,
                                });
                            }
                            lang_syntax::syntax::Pattern::Binding(_, name) => {
                                current.push(SlotState::Range {
                                    lo_name: Some(name.value.clone()),
                                    hi_name: None,
                                    inclusive,
                                    single_cursor: true,
                                    lo,
                                    hi,
                                });
                            }
                            _ => return Err(defect(span, "invalid recur range binding")),
                        }
                    } else {
                        let val = self.evaluate(env, slots, init.value, fuel)?;
                        let name = if let lang_syntax::syntax::Pattern::Binding(_, n) = pat {
                            Some(n.value.clone())
                        } else {
                            None
                        };
                        current.push(SlotState::Value { name, val });
                    }
                }
                loop {
                    fuel.step(span)?;
                    let mut iter_env = env.clone();
                    let saved_locals = slots.locals.clone();
                    let mut guard_failed = false;
                    for (init, state) in inits.iter().zip(current.iter()) {
                        let pat_id = match &ast.pattern(init.pattern).value {
                            lang_syntax::syntax::Pattern::Typed { pattern, .. } => *pattern,
                            _ => init.pattern,
                        };
                        match (&ast.pattern(pat_id).value, state) {
                            (
                                lang_syntax::syntax::Pattern::RangeBind { lo, hi, .. },
                                SlotState::Range {
                                    lo: lo_val,
                                    hi: hi_val,
                                    ..
                                },
                            ) => {
                                if let Some(id) = self.resolve(lo.span) {
                                    slots.locals.insert(id, lo_val.clone());
                                }
                                if let Some(id) = self.resolve(hi.span) {
                                    slots.locals.insert(id, hi_val.clone());
                                }
                            }
                            (
                                lang_syntax::syntax::Pattern::Binding(_, name),
                                SlotState::Range {
                                    single_cursor: true,
                                    inclusive,
                                    lo: lo_val,
                                    hi: hi_val,
                                    ..
                                },
                            ) => {
                                if let Some(id) = self.resolve(name.span) {
                                    slots.locals.insert(id, lo_val.clone());
                                }
                                match (lo_val, hi_val) {
                                    (Value::Int(a), Value::Int(b)) => {
                                        let ok = if *inclusive { a <= b } else { a < b };
                                        if !ok {
                                            guard_failed = true;
                                        }
                                    }
                                    _ => return Err(defect(span, "non-integer recur range")),
                                }
                            }
                            (_, SlotState::Value { val, .. }) => {
                                let subject = (val.clone(), None);
                                let _ = self.bind_pattern_value(
                                    &mut iter_env,
                                    slots,
                                    init.pattern,
                                    &subject,
                                    lang_syntax::syntax::Mode::Plain,
                                )?;
                            }
                            _ => return Err(defect(span, "invalid recur state binding")),
                        }
                    }
                    if guard_failed {
                        let res = if let Some(exit_expr) = exit {
                            self.evaluate(&mut iter_env, slots, *exit_expr, fuel)
                        } else {
                            Ok(Value::Unit)
                        };
                        for (k, v) in saved_locals {
                            slots.locals.entry(k).or_insert(v);
                        }
                        return res;
                    }
                    let outcome = self.evaluate(&mut iter_env, slots, *body, fuel);
                    for (k, v) in saved_locals {
                        slots.locals.entry(k).or_insert(v);
                    }
                    match outcome {
                        Ok(result) => return Ok(result),
                        Err(Signal::Recur(updates)) => {
                            let is_named = updates.iter().any(|(n, _)| n.is_some());
                            if is_named {
                                for (opt_name, arg_val) in updates {
                                    let Some(name) = opt_name else { continue };
                                    for state in &mut current {
                                        match state {
                                            SlotState::Value {
                                                name: Some(sn),
                                                val,
                                            } if *sn == name => {
                                                if let super::RecurEvalArg::Value(v) = arg_val {
                                                    *val = v;
                                                }
                                                break;
                                            }
                                            SlotState::Range {
                                                lo_name,
                                                hi_name,
                                                lo,
                                                hi,
                                                ..
                                            } => {
                                                if lo_name.as_deref() == Some(name.as_str()) {
                                                    if let super::RecurEvalArg::Value(v) = arg_val {
                                                        *lo = v;
                                                    }
                                                    break;
                                                }
                                                if hi_name.as_deref() == Some(name.as_str()) {
                                                    if let super::RecurEvalArg::Value(v) = arg_val {
                                                        *hi = v;
                                                    }
                                                    break;
                                                }
                                            }
                                            _ => {}
                                        }
                                    }
                                }
                            } else {
                                for (state, (_, arg_val)) in current.iter_mut().zip(updates) {
                                    match (state, arg_val) {
                                        (
                                            SlotState::Value { val, .. },
                                            super::RecurEvalArg::Value(v),
                                        ) => *val = v,
                                        (
                                            SlotState::Range {
                                                single_cursor: true,
                                                lo,
                                                ..
                                            },
                                            super::RecurEvalArg::Value(v),
                                        ) => *lo = v,
                                        (
                                            SlotState::Range { lo, hi, .. },
                                            super::RecurEvalArg::Range(new_lo, new_hi),
                                        ) => {
                                            if let Some(v) = new_lo {
                                                *lo = v;
                                            }
                                            if let Some(v) = new_hi {
                                                *hi = v;
                                            }
                                        }
                                        _ => return Err(defect(span, "invalid recur update")),
                                    }
                                }
                            }
                        }
                        Err(other) => return Err(other),
                    }
                }
            }
            Expr::RecurJump { args } => {
                let mut next = Vec::with_capacity(args.len());
                for arg in args {
                    let arg_name = arg.name.as_ref().map(|n| n.value.clone());
                    let eval_arg = if let Expr::Range {
                        start: Some(start),
                        end: Some(end),
                        ..
                    } = ast.expr(arg.value).value
                    {
                        let lo = Some(self.evaluate(env, slots, start, fuel)?);
                        let hi = Some(self.evaluate(env, slots, end, fuel)?);
                        super::RecurEvalArg::Range(lo, hi)
                    } else {
                        let val = self.evaluate(env, slots, arg.value, fuel)?;
                        super::RecurEvalArg::Value(val)
                    };
                    next.push((arg_name, eval_arg));
                }
                Err(Signal::Recur(next))
            }
            Expr::Match {
                value, arms, mode, ..
            } => {
                let mut subject = self.pattern_subject(env, slots, *value, fuel)?;
                for arm in arms {
                    let mut local = env.clone();
                    if self.bind_pattern_value(&mut local, slots, arm.pattern, &subject, *mode)? {
                        if let Some(guard) = &arm.guard
                            && !self.eval_condition(&mut local, slots, guard, fuel)?
                        {
                            if let Some(place) = &subject.1 {
                                subject.0 = place.slot(slots, false)?.clone();
                            }
                            continue;
                        }
                        return self.evaluate(&mut local, slots, arm.body, fuel);
                    }
                }
                Err(defect(span, "non-exhaustive static match"))
            }
            Expr::GuardMatch { arms, helpers, .. } => {
                for &stmt in helpers {
                    if let StmtKind::Binding(binding) = &ast.stmt(stmt).value.kind
                        && let Some(value) = binding.value
                    {
                        let subject = self.pattern_subject(env, slots, value, fuel)?;
                        let _ = self.bind_pattern_value(
                            env,
                            slots,
                            binding.pattern,
                            &subject,
                            binding.storage.mode,
                        )?;
                    }
                }
                for arm in arms {
                    match arm {
                        lang_syntax::syntax::GuardArm::Wildcard(body) => {
                            return self.evaluate(env, slots, *body, fuel);
                        }
                        lang_syntax::syntax::GuardArm::Cond { condition, body } => {
                            let mut local = env.clone();
                            if self.eval_condition(&mut local, slots, condition, fuel)? {
                                return self.evaluate(&mut local, slots, *body, fuel);
                            }
                        }
                    }
                }
                Err(defect(span, "non-exhaustive static guard match"))
            }
            Expr::Call { callee, args } => self.eval_call(env, slots, *callee, args, span, fuel),
            Expr::Wrap { path, args } => self.eval_wrap(env, slots, path, args, span, fuel),
            Expr::DynamicMember { member, args, .. } => {
                self.eval_dynamic_member(env, slots, *member, args.as_deref(), span, fuel)
            }
            Expr::MappedRecord {
                pattern,
                iterable,
                value,
                ..
            } => self.eval_mapped_record(
                env,
                slots,
                crate::expr::MappedSpec {
                    pattern: *pattern,
                    iterable: *iterable,
                    value: *value,
                },
                span,
                fuel,
            ),
            Expr::MappedTuple {
                pattern,
                iterable,
                value,
            } => self.eval_mapped_tuple(
                env,
                slots,
                crate::expr::MappedSpec {
                    pattern: *pattern,
                    iterable: *iterable,
                    value: *value,
                },
                span,
                fuel,
            ),
            Expr::Pipeline {
                value,
                pipe_span,
                mode,
                mode_span,
                target,
                propagate,
            } => {
                let input = Argument {
                    name: None,
                    mode: *mode,
                    mode_span: *mode_span,
                    pipe_span: Some(*pipe_span),
                    value: *value,
                };
                let value = match &ast.expr(*target).value {
                    Expr::Call { callee, args } => {
                        let args: Vec<_> =
                            std::iter::once(input).chain(args.iter().cloned()).collect();
                        self.eval_call(env, slots, *callee, &args, span, fuel)?
                    }
                    _ => self.eval_call(env, slots, *target, &[input], span, fuel)?,
                };
                if *propagate && let Value::Tag(tag, mut values) = value {
                    if matches!(tag.as_str(), "Ok" | "Some") {
                        Ok(values.pop().unwrap_or(Value::Unit))
                    } else {
                        Err(Signal::Return(Value::Tag(tag, values)))
                    }
                } else {
                    Ok(value)
                }
            }
            Expr::In { value, target, .. } => {
                self.eval_in_expr(env, slots, *value, target, span, fuel)
            }
            Expr::Cast { value, .. } => self.evaluate(env, slots, *value, fuel),
            Expr::Member { base, member, .. } => {
                let base = self.evaluate(env, slots, *base, fuel)?;
                self.eval_member(env, slots, member, base, span, fuel)
            }
            Expr::Index { base, index, .. } => {
                let base = self.evaluate(env, slots, *base, fuel)?;
                self.eval_index(env, slots, base, *index, fuel)?
                    .ok_or_else(|| defect(span, "static index is out of bounds"))
            }
            Expr::Range {
                start,
                end,
                inclusive,
            } if env.ctx.phase == crate::check::Phase::TypeEval => {
                let lo = match start {
                    Some(e) => Some(Box::new(self.evaluate(env, slots, *e, fuel)?)),
                    None => None,
                };
                let hi = match end {
                    Some(e) => Some(Box::new(self.evaluate(env, slots, *e, fuel)?)),
                    None => None,
                };
                Ok(Value::Range {
                    lo,
                    hi,
                    inclusive: *inclusive,
                })
            }
            Expr::Range { .. } | Expr::With { .. } => Err(nonstatic(span)),
            Expr::Tuple(items) => self.eval_list(env, slots, items, fuel).map(Value::Tuple),
            Expr::Array(items) => self.eval_list(env, slots, items, fuel).map(Value::Array),
            Expr::Map(entries) => {
                let mut map = Vec::new();
                for &(key, value) in entries {
                    let key = self.evaluate(env, slots, key, fuel)?;
                    let value = self.evaluate(env, slots, value, fuel)?;
                    if let Some((_, slot)) =
                        map.iter_mut().find(|(stored, _)| ieee_equal(stored, &key))
                    {
                        *slot = value;
                    } else {
                        map.push((key, value));
                    }
                }
                Ok(Value::Map(map))
            }
            Expr::Record {
                name,
                fields,
                spread,
            } => {
                let mut record = if let Some(spread_expr) = spread {
                    match self.evaluate(env, slots, *spread_expr, fuel)? {
                        Value::Record(map) => map,
                        _ => return Err(nonstatic(self.ast(env.ctx.file).expr(*spread_expr).span)),
                    }
                } else {
                    BTreeMap::new()
                };
                for field in fields {
                    let value = if let Some(expr) = field.value {
                        self.evaluate(env, slots, expr, fuel)?
                    } else if let Some(id) = self.resolve(field.name.span) {
                        self.eval_def(env, slots, id, field.name.span, fuel)?
                    } else {
                        return Err(nonstatic(field.name.span));
                    };
                    record.insert(field.name.value.clone(), value);
                }
                if let Some(path) = name
                    && let Some(id) = self.resolve(path.span)
                {
                    let def = self.hir.definition(id);
                    if let Some(stmt) = def.stmt {
                        let def_file = def.name.span.file;
                        let def_scope = def.scope;
                        let defaults: Vec<(String, ExprId)> =
                            match &self.ast(def_file).stmt(stmt).value.kind {
                                StmtKind::Type(decl) => match decl.definition {
                                    syntax::TypeDefinition::Data(ty_id) => {
                                        let ast = self.ast(def_file);
                                        let peeled = lang_hir::Program::peel_refined_ty(ast, ty_id);
                                        if let syntax::Type::Record { fields, .. } =
                                            &ast.ty(peeled).value
                                        {
                                            fields
                                                .iter()
                                                .filter_map(|f| {
                                                    f.default
                                                        .filter(|_| {
                                                            !record.contains_key(&f.name.value)
                                                        })
                                                        .map(|d| (f.name.value.clone(), d))
                                                })
                                                .collect()
                                        } else {
                                            Vec::new()
                                        }
                                    }
                                    _ => Vec::new(),
                                },
                                _ => Vec::new(),
                            };
                        if !defaults.is_empty() {
                            let mut def_env = Env::new(def_file, def_scope);
                            def_env.ctx.phase = env.ctx.phase;
                            let mut def_slots = Frame::default();
                            for (field_name, default_expr) in defaults {
                                let val = self.evaluate(
                                    &mut def_env,
                                    &mut def_slots,
                                    default_expr,
                                    fuel,
                                )?;
                                record.insert(field_name, val);
                            }
                        }
                    }
                }
                Ok(Value::Record(record))
            }
            Expr::Interpolated(parts) => {
                let mut text = String::new();
                for part in parts {
                    match part {
                        StringPart::Text(part) => {
                            let bytes = decode_text(part, false)
                                .map_err(|_| defect(span, "malformed text literal"))?;
                            text.push_str(
                                &String::from_utf8(bytes)
                                    .map_err(|_| defect(span, "malformed UTF-8 output"))?,
                            );
                        }
                        StringPart::Interpolation(id) => {
                            match self.evaluate(env, slots, *id, fuel)? {
                                Value::Str(part) => text.push_str(&part),
                                part => text.push_str(&render(&part)),
                            }
                        }
                    }
                }
                Ok(Value::Str(text))
            }
            Expr::Transfer {
                kind: Transfer::Return,
                value,
            } => Err(Signal::Return(if let Some(value) = value {
                self.evaluate(env, slots, *value, fuel)?
            } else {
                Value::Unit
            })),
            Expr::Closure { .. } | Expr::Accessor(_) => Ok(Value::Closure(Box::new(
                crate::value::StaticCallable::Closure {
                    file: env.ctx.file,
                    scope: env.ctx.scope,
                    expr,
                    captures: slots.locals.iter().map(|(&k, v)| (k, v.clone())).collect(),
                    generics: env
                        .generics
                        .values
                        .iter()
                        .map(|(&k, v)| (k, v.clone()))
                        .collect(),
                },
            ))),
            Expr::Derive {
                base, draft, body, ..
            } => self.eval_derive_expr(env, slots, (*base, draft, *body), span, fuel),
            Expr::Hole => Err(nonstatic(span)),
        }
    }

    fn eval_list(
        &mut self,
        env: &mut Env,
        slots: &mut Frame,
        items: &[ExprId],
        fuel: &mut Budget,
    ) -> Eval<Vec<Value>> {
        items
            .iter()
            .map(|&id| self.evaluate(env, slots, id, fuel))
            .collect()
    }

    pub(in crate::eval) fn eval_condition(
        &mut self,
        env: &mut Env,
        slots: &mut Frame,
        condition: &Condition,
        fuel: &mut Budget,
    ) -> Eval<bool> {
        let mut local = env.clone();
        let outer_keys: std::collections::HashSet<_> = slots.locals.keys().copied().collect();
        for item in &condition.items {
            match item {
                lang_syntax::syntax::ConditionItem::Expr(expr) => {
                    match self.evaluate(&mut local, slots, *expr, fuel)? {
                        Value::Bool(true) => {}
                        Value::Bool(false) => {
                            slots.locals.retain(|k, _| outer_keys.contains(k));
                            return Ok(false);
                        }
                        _ => {
                            return Err(defect(
                                self.ast(local.ctx.file).expr(*expr).span,
                                "expected bool in static condition",
                            ));
                        }
                    }
                }
                lang_syntax::syntax::ConditionItem::Let {
                    pattern,
                    value,
                    mode,
                    ..
                } => {
                    let subject = self.pattern_subject(&mut local, slots, *value, fuel)?;
                    if !self.bind_pattern_value(&mut local, slots, *pattern, &subject, *mode)? {
                        slots.locals.retain(|k, _| outer_keys.contains(k));
                        return Ok(false);
                    }
                }
            }
        }
        *env = local;
        Ok(true)
    }

    fn eval_path(
        &mut self,
        env: &mut Env,
        slots: &mut Frame,
        path: &syntax::Path,
        fuel: &mut Budget,
    ) -> Eval {
        let id = self
            .resolve(path.span)
            .ok_or_else(|| nonstatic(path.span))?;
        let has_args = path
            .segments
            .last()
            .is_some_and(|s| !s.arguments.is_empty());
        if env.ctx.phase != crate::check::Phase::Runtime
            && self.hir.definition(id).kind == DefinitionKind::Type
            && (self.is_value_type_fn_readonly(id) || self.is_type_guard_readonly(id))
        {
            if !has_args {
                return Ok(Value::TypeFnRef(id));
            }
            return self.eval_value_type_fn(env, slots, id, path, fuel);
        }
        let base = self.eval_def(env, slots, id, path.span, fuel)?;
        if env.ctx.phase != crate::check::Phase::Runtime
            && has_args
            && let Some(seg) = path.segments.last()
        {
            let mut arg_vals = Vec::with_capacity(seg.arguments.len());
            for arg in &seg.arguments {
                match arg {
                    syntax::GenericArg::Value(arg_expr) => {
                        arg_vals.push(self.evaluate(env, slots, *arg_expr, fuel)?);
                    }
                    syntax::GenericArg::Type(ty_id)
                        if let Some((sub_id, sub_path)) =
                            self.value_type_fn_in_type_arg(env.ctx.file, *ty_id) =>
                    {
                        arg_vals
                            .push(self.eval_value_type_fn(env, slots, sub_id, &sub_path, fuel)?);
                    }
                    syntax::GenericArg::Type(ty_id)
                        if let Some((sub_id, _)) =
                            self.unapplied_type_fn_in_type_arg(env.ctx.file, *ty_id) =>
                    {
                        arg_vals.push(Value::TypeFnRef(sub_id));
                    }
                    _ => return Err(nonstatic(path.span)),
                }
            }
            return self.apply_static_type_fn_value(env, &base, &arg_vals, path.span, fuel);
        }
        Ok(base)
    }

    pub(crate) fn value_static_ty(&mut self, env: &Env, val: &Value) -> Ty {
        match val {
            Value::Unit => Ty::Unit,
            Value::Bool(_) => Ty::Bool,
            Value::Int(_) => Ty::Int,
            Value::F64(_) => Ty::F64,
            Value::Str(_) => Ty::Str,
            Value::Bytes(_) => Ty::Bytes,
            Value::Array(_) => Ty::Array(Box::new(crate::Member::plain(Ty::Unknown))),
            Value::Map(_) => Ty::Map(
                Box::new(Ty::Unknown),
                Box::new(crate::Member::plain(Ty::Unknown)),
            ),
            Value::Range { lo, hi, .. } => {
                let is_float = matches!(lo.as_deref(), Some(Value::F64(_)))
                    || matches!(hi.as_deref(), Some(Value::F64(_)));
                Ty::TypeFn {
                    params: vec![if is_float { Ty::F64 } else { Ty::Int }],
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
            _ => Ty::Unknown,
        }
    }

    fn apply_static_type_fn_value(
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
            _ => Err(nonstatic(span)),
        }
    }

    fn eval_value_type_fn_with_values(
        &mut self,
        env: &mut Env,
        id: DefinitionId,
        values: &[Value],
        span: Span,
        fuel: &mut Budget,
    ) -> Eval {
        if u64::try_from(self.guards.stack.len()).unwrap_or(u64::MAX) >= self.budget.min(256) {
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
            return self.eval_primitive(env, intrinsic, values.to_vec(), span);
        }
        let syntax::TypeDefinition::Function(tf_params, tf_body) = &decl.definition else {
            return Err(nonstatic(span));
        };
        let tf_params = tf_params.clone();
        let tf_body = *tf_body;
        let mut local = Env::new(def_file, def_scope);
        local.ctx.phase = crate::check::Phase::TypeEval;
        local.ctx.caller_scope = Some(env.effective_scope());
        local.ctx.error_span = Some(env.ctx.error_span.unwrap_or(span));
        local.generics_mut().domains = env.generics.domains.clone();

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
                self.evaluate(&mut local, &mut Frame::default(), *def_expr, fuel)?
            } else {
                return Err(nonstatic(span));
            };
            if !type_param_ids.is_empty() {
                let actual_ty = self.value_static_ty(env, &val);
                if actual_ty != Ty::Unknown {
                    let param_ty = self
                        .value_generic_param_type(&mut local, param)
                        .unwrap_or(Ty::Unknown);
                    let expected_ty = crate::check::substitute(&param_ty, &subst);
                    let _ = self.fits(&local, &actual_ty, &expected_ty);
                }
            }
            let gv = GenericValue::Data(val);
            if let Some(pid) = self.resolve(param.name.span) {
                local.generics_mut().values.insert(pid, gv.clone());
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

    fn eval_value_type_fn(
        &mut self,
        env: &mut Env,
        slots: &mut Frame,
        id: DefinitionId,
        path: &syntax::Path,
        fuel: &mut Budget,
    ) -> Eval {
        if u64::try_from(self.guards.stack.len()).unwrap_or(u64::MAX) >= self.budget.min(256) {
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
            let Some(syntax::GenericArg::Value(arg_expr)) = angle_args.first() else {
                return Err(nonstatic(path.span));
            };
            match self.evaluate(env, slots, *arg_expr, fuel)? {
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
                        vals.push(self.evaluate(env, slots, *arg_expr, fuel)?);
                    }
                    syntax::GenericArg::Type(ty_id)
                        if let Some((sub_id, sub_path)) =
                            self.value_type_fn_in_type_arg(env.ctx.file, *ty_id) =>
                    {
                        vals.push(self.eval_value_type_fn(env, slots, sub_id, &sub_path, fuel)?);
                    }
                    _ => {}
                }
            }
            let intrinsic = self.hir.intrinsic(id).ok_or_else(|| nonstatic(path.span))?;
            return self.eval_primitive(env, intrinsic, vals, path.span);
        }
        let syntax::TypeDefinition::Function(tf_params, tf_body) = &decl.definition else {
            return Err(nonstatic(path.span));
        };
        let tf_params = tf_params.clone();
        let tf_body = *tf_body;
        let mut local = Env::new(def_file, def_scope);
        local.ctx.phase = crate::check::Phase::TypeEval;
        local.ctx.caller_scope = Some(env.effective_scope());
        local.ctx.error_span = Some(env.ctx.error_span.unwrap_or(path.span));
        local.generics_mut().domains = env.generics.domains.clone();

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
                    self.evaluate(env, slots, *arg_expr, fuel)?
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
                } else if let Some(syntax::GenericArg::Value(def_expr)) = &param.default {
                    self.evaluate(&mut local, &mut Frame::default(), *def_expr, fuel)?
                } else {
                    return Err(nonstatic(path.span));
                };
                if !inferred_type_param_ids.is_empty() {
                    let actual_ty = self.value_static_ty(env, &val);
                    if actual_ty != Ty::Unknown {
                        let param_ty = self
                            .value_generic_param_type(&mut local, param)
                            .unwrap_or(Ty::Unknown);
                        let expected_ty = crate::check::substitute(&param_ty, &subst);
                        let _ = self.fits(&local, &actual_ty, &expected_ty);
                    }
                }
                let gv = GenericValue::Data(val);
                if let Some(pid) = self.resolve(param.name.span) {
                    local.generics_mut().values.insert(pid, gv.clone());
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

    fn eval_def(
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
                if fuel.depth >= 96 {
                    return Err(Signal::Error(
                        Code::E0811,
                        span,
                        "compile-time evaluation exceeded recursion capacity",
                    ));
                }
                fuel.depth += 1;
                let result = self.evaluate(&mut local, &mut Frame::default(), value, fuel);
                fuel.depth -= 1;
                result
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
    fn eval_in_expr(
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
                    _ => Err(defect(span, "invalid target in static 'in(...)'")),
                }
            }
        }
    }

    #[inline(never)]
    fn eval_dynamic_member(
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
    fn eval_mapped_record(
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
        let mut record = BTreeMap::new();
        for item in items {
            let key = match &item {
                Value::Str(k) => k.clone(),
                Value::Record(rec) => match rec.get("key") {
                    Some(Value::Str(k)) => k.clone(),
                    _ => {
                        return Err(Signal::Error(
                            Code::E0341,
                            span,
                            "mapped record coordinate has the wrong shape",
                        ));
                    }
                },
                _ => {
                    return Err(Signal::Error(
                        Code::E0341,
                        span,
                        "mapped record coordinate has the wrong shape",
                    ));
                }
            };
            let mut local = env.clone();
            self.map_static_bindings(&mut local, pattern, &item);
            let val = self.evaluate(&mut local, slots, value, fuel)?;
            record.insert(key, val);
        }
        Ok(Value::Record(record))
    }

    #[inline(never)]
    fn eval_mapped_tuple(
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
