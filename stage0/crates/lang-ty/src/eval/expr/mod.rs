mod members;
mod type_fn;

use std::collections::BTreeMap;

use lang_hir::DefinitionKind;
use lang_syntax::syntax::{
    self, Argument, Condition, Expr, ExprId, StmtKind, StringPart, Transfer,
};

use super::{Budget, Eval, Frame, Place, Signal, defect, none, nonstatic, optional_payload};
use crate::{
    GenericValue, Ty, Value, arithmetic,
    check::{Checker, Env},
    literal, render,
    value::{decode_text, ieee_equal},
};

impl Checker<'_> {
    pub(in crate::eval) fn eval_expr(
        &mut self,
        env: &mut Env,
        slots: &mut Frame,
        expr: ExprId,
        fuel: &mut Budget,
    ) -> Eval {
        let ast = self.ast(env.ctx.file);
        let node = ast.expr(expr);
        let span = node.span;
        // Keep the recursive dispatch for calls, branches and operators
        // separate from large local states such as quotation and loop frames.
        // The evaluator charges fuel and applies narrowing once, in evaluate.
        match &node.value {
            Expr::Path(path) => self.eval_path(env, slots, path, fuel),
            Expr::Unary { op, value } => {
                let value = self.evaluate(env, slots, *value, fuel)?;
                match (op.value.as_str(), value) {
                    ("-", Value::Int(v)) => Ok(Value::Int(-v)),
                    ("-", Value::F32(v)) => Ok(Value::F32((-f32::from_bits(v)).to_bits())),
                    ("-", Value::F64(v)) => Ok(Value::F64((-f64::from_bits(v)).to_bits())),
                    ("!", Value::Bool(v)) => Ok(Value::Bool(!v)),
                    ("~", Value::Int(v)) => Ok(Value::Int(!v)),
                    ("ref" | "new" | "^mut", v) => Ok(v),
                    ("^", Value::Tag(tag, mut values)) if matches!(tag.as_str(), "Some" | "Ok") => {
                        Ok(values.pop().unwrap_or(Value::Unit))
                    }
                    ("^", Value::Tag(tag, values)) if matches!(tag.as_str(), "Err" | "None") => {
                        Err(Signal::Return(Value::Tag(tag, values)))
                    }
                    _ => Err(defect(span, "invalid static unary operand")),
                }
            }
            Expr::Binary { op, left, right } => {
                let op = op.value.as_str();
                if matches!(op, "=" | "+=" | "-=" | "*=" | "/=" | "%=") {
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
            Expr::Match {
                value, arms, mode, ..
            } => {
                let mut subject = self.pattern_subject(env, slots, *value, fuel)?;
                if let Some(found) =
                    self.eval_match_arms(env, slots, arms, &mut subject, *mode, fuel)?
                {
                    return Ok(found);
                }
                Err(defect(span, "non-exhaustive static match"))
            }
            Expr::GuardMatch { arms, .. } => {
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
            _ => self.eval_complex_expr(env, slots, expr, fuel),
        }
    }

    fn eval_complex_expr(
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
                    Expr::Raw { safe, .. } => {
                        if *safe {
                            let Some(payload) = optional_payload(value, step.span)? else {
                                return Ok(none());
                            };
                            value = payload;
                        }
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
                let is_f32 = value.kind == lang_syntax::syntax::LiteralKind::F64
                    && self.types.get(&span).is_some_and(|t| {
                        let norm_t = self.normalize(t);
                        let concrete = crate::subst::substitute_eval(
                            &norm_t,
                            &env.generics.values,
                            &env.generics.value_param_tys,
                        );
                        self.normalize(&concrete).erased_base() == Ty::F32
                    });
                if is_f32 {
                    crate::value::literal_f32(value)
                } else {
                    literal(value)
                }
                .map_err(|_| defect(span, "invalid static literal"))
            }
            Expr::Unit => Ok(Value::Unit),
            Expr::Raw { base, .. } => self.evaluate(env, slots, *base, fuel),
            Expr::Meta(inner) => self.evaluate(env, slots, *inner, fuel),
            Expr::Quote(target) => {
                use crate::value::QuotedEntity;
                use lang_syntax::syntax::{QuoteTarget, Type};
                match target {
                    QuoteTarget::Type(ty) => {
                        if let Type::Named(path) = &self.ast(env.ctx.file).ty(*ty).value
                            && path.segments.last().is_some_and(|s| s.arguments.is_empty())
                        {
                            match self.hir.resolve(path.span) {
                                Some(lang_hir::Resolution::Module(scope)) => {
                                    return Ok(Value::Entity(QuotedEntity::Module(scope)));
                                }
                                Some(lang_hir::Resolution::Definition(id))
                                    if matches!(
                                        self.hir.definition(id).kind,
                                        DefinitionKind::Function | DefinitionKind::Namespace(_)
                                    ) =>
                                {
                                    return Ok(Value::Entity(QuotedEntity::Def(id)));
                                }
                                Some(lang_hir::Resolution::Definition(id))
                                    if matches!(
                                        self.hir.definition(id).kind,
                                        DefinitionKind::Variant(_)
                                    ) =>
                                {
                                    let DefinitionKind::Variant(sum_id) =
                                        self.hir.definition(id).kind
                                    else {
                                        unreachable!()
                                    };
                                    let tag = self.hir.definition(id).name.value.clone();
                                    let path = path.clone();
                                    let parent_args = path
                                        .segments
                                        .len()
                                        .checked_sub(2)
                                        .and_then(|i| path.segments.get(i))
                                        .map_or(&[][..], |seg| seg.arguments.as_slice());
                                    let mut quoted = env.clone();
                                    quoted.flags.allow_domain = true;
                                    quoted.generics_mut().values.extend(
                                        slots.locals.iter().map(|(&k, value)| {
                                            (k, GenericValue::Data(value.clone()))
                                        }),
                                    );
                                    let Some(adt) = self.resolve_variant_adt(
                                        &mut quoted,
                                        sum_id,
                                        parent_args,
                                        span,
                                    ) else {
                                        return Err(nonstatic(span));
                                    };
                                    if !self.is_fully_accessible_in(&adt, env.effective_scope()) {
                                        return Err(Signal::Error(
                                            lang_source::diag::Code::E0308,
                                            span,
                                            "type representation is sealed",
                                        ));
                                    }
                                    return Ok(Value::Entity(QuotedEntity::Variant(adt, tag)));
                                }
                                None => {
                                    if path.segments.len() >= 2
                                        && let Some((last, prefix_segs)) =
                                            path.segments.split_last()
                                        && let Some(prefix_last) = prefix_segs.last()
                                        && lang_syntax::lexer::word_kind(&last.name.value)
                                            == Some(lang_syntax::lexer::Word::Pascal)
                                    {
                                        let prefix_span = prefix_last.name.span;
                                        let prefix_path = lang_syntax::syntax::Path {
                                            segments: prefix_segs.to_vec(),
                                            span: prefix_span,
                                        };
                                        let tag = last.name.value.clone();
                                        let mut quoted = env.clone();
                                        quoted.flags.allow_domain = true;
                                        quoted.generics_mut().values.extend(
                                            slots.locals.iter().map(|(&k, value)| {
                                                (k, GenericValue::Data(value.clone()))
                                            }),
                                        );
                                        let prefix_ty = self.named_type(&mut quoted, &prefix_path);
                                        if let Ty::Adt(adt) =
                                            self.normalize(&prefix_ty).erased_base()
                                            && adt.kind == crate::AdtKind::Sum
                                            && self.sum_variants(&adt).contains_key(&tag)
                                        {
                                            if !self
                                                .is_fully_accessible_in(&adt, env.effective_scope())
                                            {
                                                return Err(Signal::Error(
                                                    lang_source::diag::Code::E0308,
                                                    span,
                                                    "type representation is sealed",
                                                ));
                                            }
                                            return Ok(Value::Entity(QuotedEntity::Variant(
                                                adt, tag,
                                            )));
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                        let mut quoted = env.clone();
                        quoted.flags.allow_domain = true;
                        quoted.generics_mut().values.extend(
                            slots
                                .locals
                                .iter()
                                .map(|(&id, value)| (id, GenericValue::Data(value.clone()))),
                        );
                        let represented = self.type_expr(&mut quoted, *ty);
                        if env.flags.require_concrete_types
                            && (represented.has_unresolved_static_type()
                                || (env.flags.checking_mapped_dependent
                                    && crate::check::any_ty(&represented, &mut |t| {
                                        matches!(t, Ty::Unknown)
                                    })))
                        {
                            return Err(Signal::Dependent(span));
                        }
                        Ok(Value::Type(Box::new(represented)))
                    }
                    QuoteTarget::Effect(path) => {
                        let Some(id) = self.resolve(path.span) else {
                            return Err(nonstatic(span));
                        };
                        Ok(Value::Entity(QuotedEntity::Def(id)))
                    }
                    QuoteTarget::DynamicMember { path, member, .. } => {
                        let Value::Str(name) = self.evaluate(env, slots, *member, fuel)? else {
                            return Err(nonstatic(span));
                        };
                        match self.hir.resolve(path.span) {
                            Some(lang_hir::Resolution::Definition(id))
                                if matches!(
                                    self.hir.definition(id).kind,
                                    DefinitionKind::Effect(_) | DefinitionKind::EffectAlias
                                ) =>
                            {
                                let leaves =
                                    self.eval_effect_leaves_by_id(env.effective_scope(), id, span)?;
                                let op_id = leaves.into_iter().find_map(|eff_id| {
                                    self.hir
                                        .effect_operations(eff_id)
                                        .find(|&oid| self.hir.definition(oid).name.value == name)
                                });
                                match op_id {
                                    Some(oid) => Ok(Value::Entity(QuotedEntity::Def(oid))),
                                    None => Err(Signal::Error(
                                        lang_source::diag::Code::E0336,
                                        span,
                                        "unknown effect operation",
                                    )),
                                }
                            }
                            Some(lang_hir::Resolution::Definition(id))
                                if matches!(
                                    self.hir.definition(id).kind,
                                    DefinitionKind::Sum(_)
                                        | DefinitionKind::Type
                                        | DefinitionKind::Generic
                                ) =>
                            {
                                let path = path.clone();
                                let mut quoted = env.clone();
                                quoted.flags.allow_domain = true;
                                quoted.generics_mut().values.extend(
                                    slots
                                        .locals
                                        .iter()
                                        .map(|(&k, value)| (k, GenericValue::Data(value.clone()))),
                                );
                                let ty = self.named_type(&mut quoted, &path);
                                let norm = self.normalize(&ty);
                                if matches!(
                                    norm,
                                    Ty::Param(_)
                                        | Ty::Infer(_)
                                        | Ty::Projection(..)
                                        | Ty::Computed(_)
                                        | Ty::Unknown
                                ) {
                                    return Err(Signal::Dependent(span));
                                }
                                let Ty::Adt(adt) = norm else {
                                    return Err(Signal::Error(
                                        lang_source::diag::Code::E0818,
                                        span,
                                        "dynamic sum case quotation requires a sum type",
                                    ));
                                };
                                if adt.kind != crate::AdtKind::Sum {
                                    return Err(Signal::Error(
                                        lang_source::diag::Code::E0818,
                                        span,
                                        "dynamic sum case quotation requires a sum type",
                                    ));
                                }
                                if !self.is_fully_accessible_in(&adt, env.effective_scope()) {
                                    return Err(Signal::Error(
                                        lang_source::diag::Code::E0308,
                                        span,
                                        "type representation is sealed",
                                    ));
                                }
                                if self
                                    .variant_metadata(&adt, &name, &mut Default::default())
                                    .is_none()
                                {
                                    return Err(Signal::Error(
                                        lang_source::diag::Code::E0818,
                                        span,
                                        "invalid metadata coordinate",
                                    ));
                                }
                                Ok(Value::Entity(QuotedEntity::Variant(adt, name)))
                            }
                            res => {
                                let scope = match res {
                                    Some(
                                        lang_hir::Resolution::Module(s)
                                        | lang_hir::Resolution::TypeAndModule(_, s),
                                    ) => Some(s),
                                    Some(lang_hir::Resolution::Definition(id)) => {
                                        match self.hir.definition(id).kind {
                                            DefinitionKind::Namespace(s) => Some(s),
                                            _ => None,
                                        }
                                    }
                                    _ => None,
                                };
                                let Some(scope) = scope else {
                                    return Err(nonstatic(span));
                                };
                                let found_fn = self.hir.scope_entries(scope).into_iter().find_map(
                                    |(entry_name, entry_res, vis)| {
                                        let def_id = entry_res.definition()?;
                                        if entry_name == name
                                            && self.hir.definition(def_id).kind
                                                == DefinitionKind::Function
                                        {
                                            Some((def_id, vis))
                                        } else {
                                            None
                                        }
                                    },
                                );
                                if let Some((def_id, vis)) = found_fn {
                                    if !self.hir.is_visible(scope, env.effective_scope(), vis) {
                                        return Err(Signal::Error(
                                            lang_source::diag::Code::E0201,
                                            span,
                                            "cannot access private declaration",
                                        ));
                                    }
                                    return Ok(Value::Entity(QuotedEntity::Def(def_id)));
                                }
                                if let Some(lang_hir::Resolution::TypeAndModule(id, _)) = res
                                    && matches!(
                                        self.hir.definition(id).kind,
                                        DefinitionKind::Sum(_) | DefinitionKind::Type
                                    )
                                {
                                    let path = path.clone();
                                    let mut quoted = env.clone();
                                    quoted.flags.allow_domain = true;
                                    quoted.generics_mut().values.extend(
                                        slots.locals.iter().map(|(&k, value)| {
                                            (k, GenericValue::Data(value.clone()))
                                        }),
                                    );
                                    let ty = self.named_type(&mut quoted, &path);
                                    let norm = self.normalize(&ty);
                                    if let Ty::Adt(adt) = norm
                                        && adt.kind == crate::AdtKind::Sum
                                    {
                                        if !self.is_fully_accessible_in(&adt, env.effective_scope())
                                        {
                                            return Err(Signal::Error(
                                                lang_source::diag::Code::E0308,
                                                span,
                                                "type representation is sealed",
                                            ));
                                        }
                                        if self
                                            .variant_metadata(&adt, &name, &mut Default::default())
                                            .is_some()
                                        {
                                            return Ok(Value::Entity(QuotedEntity::Variant(
                                                adt, name,
                                            )));
                                        }
                                    }
                                }
                                Err(Signal::Error(
                                    lang_source::diag::Code::E0209,
                                    span,
                                    "unknown or invisible sub function",
                                ))
                            }
                        }
                    }
                }
            }
            Expr::Per {
                is_meta,
                source,
                mode,
                pattern,
                state,
                body,
                exit,
                ..
            } => {
                let items = self.eval_in_source_items(env, slots, *source, fuel)?;
                let mut acc_val = match state {
                    Some(st) => Some(self.evaluate(env, slots, st.value, fuel)?),
                    None => None,
                };
                for item in items {
                    fuel.step(span)?;
                    let mut iter_env = env.clone();
                    let saved_locals = slots.locals.clone();
                    if let (Some(st), Some(acc)) = (state.as_deref(), acc_val.as_ref()) {
                        let _ = self.bind_pattern_value(
                            &mut iter_env,
                            slots,
                            st.pattern,
                            &(acc.clone(), None),
                            lang_syntax::syntax::Mode::Plain,
                        )?;
                    }
                    if *is_meta || env.ctx.phase != crate::check::Phase::Runtime {
                        self.map_static_bindings(&mut iter_env, *pattern, &item);
                    }
                    if !self.bind_pattern_value(
                        &mut iter_env,
                        slots,
                        *pattern,
                        &(item, None),
                        *mode,
                    )? {
                        slots.locals = saved_locals;
                        return Err(defect(span, "irrefutable 'per ... as ...' pattern failed"));
                    }
                    let outcome = self.evaluate(&mut iter_env, slots, *body, fuel);
                    for (k, v) in saved_locals {
                        slots.locals.entry(k).or_insert(v);
                    }
                    match outcome {
                        Ok(result) => {
                            if acc_val.is_some() {
                                acc_val = Some(result);
                            }
                        }
                        Err(Signal::Onward(next)) => {
                            if acc_val.is_some() {
                                acc_val = Some(next);
                            }
                        }
                        Err(Signal::Leave(val)) => {
                            return Ok(val);
                        }
                        Err(other) => return Err(other),
                    }
                }
                if let Some(acc) = acc_val {
                    Ok(acc)
                } else if let Some(exit_expr) = exit {
                    self.evaluate(env, slots, *exit_expr, fuel)
                } else {
                    Ok(Value::Unit)
                }
            }
            Expr::Loop {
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
                            _ => return Err(defect(span, "invalid loop range binding")),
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
                                    inclusive,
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
                                match (lo_val, hi_val) {
                                    (Value::Int(a), Value::Int(b)) => {
                                        let ok = if *inclusive { a <= b } else { a < b };
                                        if !ok {
                                            guard_failed = true;
                                        }
                                    }
                                    _ => return Err(defect(span, "non-integer loop range")),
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
                                    _ => return Err(defect(span, "non-integer loop range")),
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
                            _ => return Err(defect(span, "invalid loop state binding")),
                        }
                    }
                    if guard_failed {
                        let res = if let Some(exit_expr) = exit {
                            self.evaluate(&mut iter_env, slots, *exit_expr, fuel)
                        } else {
                            Ok(Value::Unit)
                        };
                        slots.locals = saved_locals;
                        return res;
                    }
                    let outcome = self.evaluate(&mut iter_env, slots, *body, fuel);
                    for (k, v) in saved_locals {
                        slots.locals.entry(k).or_insert(v);
                    }
                    match outcome {
                        Ok(result) => return Ok(result),
                        Err(Signal::Leave(val)) => return Ok(val),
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
            Expr::Wrap { path, args } => self.eval_wrap(env, slots, path, args, span, fuel),
            Expr::DynamicMember { path, member, args } => self.eval_dynamic_member(
                env,
                slots,
                (path.span, *member),
                args.as_deref(),
                span,
                fuel,
            ),
            Expr::MappedRecord {
                pattern,
                iterable,
                key,
                value,
                ..
            } => self.eval_mapped_record(
                env,
                slots,
                crate::expr::MappedRecordSpec {
                    pattern: *pattern,
                    iterable: *iterable,
                    key: *key,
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
                if propagate.is_some()
                    && let Value::Tag(tag, mut values) = value
                {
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
            Expr::Range { .. } => Err(nonstatic(span)),
            Expr::Tuple(items) => self.eval_list(env, slots, items, fuel).map(Value::Tuple),
            Expr::Array(items) => self
                .eval_list(env, slots, items, fuel)
                .map(|items| Value::Array(items.into())),
            Expr::ArrayComp {
                mode,
                pattern,
                source,
                body,
                ..
            } => {
                let items = self.eval_in_source_items(env, slots, *source, fuel)?;
                let outer_keys: std::collections::HashSet<_> =
                    slots.locals.keys().copied().collect();
                let mut out = Vec::with_capacity(items.len());
                for item in items {
                    fuel.step(span)?;
                    let mut local = env.clone();
                    if !self.bind_pattern_value(
                        &mut local,
                        slots,
                        *pattern,
                        &(item, None),
                        *mode,
                    )? {
                        slots.locals.retain(|k, _| outer_keys.contains(k));
                        return Err(defect(span, "irrefutable 'in(...) as ...' pattern failed"));
                    }
                    let res = self.evaluate(&mut local, slots, *body, fuel);
                    slots.locals.retain(|k, _| outer_keys.contains(k));
                    out.push(res?);
                }
                Ok(Value::Array(out.into()))
            }
            Expr::MapComp {
                mode,
                pattern,
                source,
                key,
                value,
                ..
            } => {
                let items = self.eval_in_source_items(env, slots, *source, fuel)?;
                let outer_keys: std::collections::HashSet<_> =
                    slots.locals.keys().copied().collect();
                let mut map: Vec<(Value, Value)> = Vec::new();
                for item in items {
                    fuel.step(span)?;
                    let mut local = env.clone();
                    if !self.bind_pattern_value(
                        &mut local,
                        slots,
                        *pattern,
                        &(item, None),
                        *mode,
                    )? {
                        slots.locals.retain(|k, _| outer_keys.contains(k));
                        return Err(defect(span, "irrefutable 'in(...) as ...' pattern failed"));
                    }
                    let k_res = self.evaluate(&mut local, slots, *key, fuel);
                    let k_val = match k_res {
                        Ok(v) => v,
                        Err(e) => {
                            slots.locals.retain(|k, _| outer_keys.contains(k));
                            return Err(e);
                        }
                    };
                    let v_res = self.evaluate(&mut local, slots, *value, fuel);
                    slots.locals.retain(|k, _| outer_keys.contains(k));
                    let v_val = v_res?;
                    if let Some((_, slot)) = map
                        .iter_mut()
                        .find(|(stored, _)| ieee_equal(stored, &k_val))
                    {
                        *slot = v_val;
                    } else {
                        map.push((k_val, v_val));
                    }
                }
                Ok(Value::Map(map))
            }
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
                    let value = if let Some(expr) = field.explicit_value() {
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
            Expr::Transfer { kind, value } => {
                let val = if let Some(value) = value {
                    self.evaluate(env, slots, *value, fuel)?
                } else {
                    Value::Unit
                };
                Err(match kind {
                    Transfer::Return => Signal::Return(val),
                    Transfer::Leave => Signal::Leave(val),
                    Transfer::Onward => Signal::Onward(val),
                })
            }
            Expr::TailJump { .. } => Err(nonstatic(span)),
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
            Expr::Macro(_) | Expr::Hole => Err(nonstatic(span)),
            Expr::Path(_)
            | Expr::Unary { .. }
            | Expr::Binary { .. }
            | Expr::Block { .. }
            | Expr::If { .. }
            | Expr::Match { .. }
            | Expr::GuardMatch { .. }
            | Expr::Call { .. } => lang_source::ice!("static expression dispatched twice"),
        }
    }

    pub(super) fn eval_list(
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

    fn eval_in_source_items(
        &mut self,
        env: &mut Env,
        slots: &mut Frame,
        source: ExprId,
        fuel: &mut Budget,
    ) -> Eval<crate::StaticArray> {
        let ast = self.ast(env.ctx.file);
        let source_span = ast.expr(source).span;
        if let Expr::Range {
            start: Some(s),
            end: Some(e),
            inclusive,
        } = ast.expr(source).value
        {
            let Value::Int(lo) = self.evaluate(env, slots, s, fuel)? else {
                return Err(nonstatic(source_span));
            };
            let Value::Int(hi) = self.evaluate(env, slots, e, fuel)? else {
                return Err(nonstatic(source_span));
            };
            let bonus = num_bigint::BigInt::from(i32::from(inclusive));
            let diff = &hi - &lo + bonus;
            if diff <= num_bigint::BigInt::from(0) {
                return Ok(Vec::new().into());
            }
            let Some(count) = num_traits::ToPrimitive::to_usize(&diff) else {
                return Err(Signal::Error(
                    lang_source::diag::Code::E0811,
                    source_span,
                    "static iteration range exceeded evaluation budget",
                ));
            };
            let mut out = Vec::with_capacity(count.min(1024));
            for offset in 0..count {
                fuel.step(source_span)?;
                out.push(Value::Int(&lo + num_bigint::BigInt::from(offset)));
            }
            return Ok(out.into());
        }
        let is_set = self
            .types
            .get(&source_span)
            .is_some_and(|t| self.normalize(t).as_set(self.hir).is_some());
        let val = self.evaluate(env, slots, source, fuel)?;
        match val {
            Value::Array(items) => Ok(items),
            Value::Bytes(bytes) => Ok(bytes
                .into_iter()
                .map(|b| Value::Int(num_bigint::BigInt::from(b)))
                .collect()),
            Value::Map(entries) if is_set => Ok(entries.into_iter().map(|(k, _)| k).collect()),
            Value::Map(entries) => Ok(entries
                .into_iter()
                .map(|(k, v)| Value::Tuple(vec![k, v]))
                .collect()),
            _ => Err(nonstatic(source_span)),
        }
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

    pub(super) fn eval_path(
        &mut self,
        env: &mut Env,
        slots: &mut Frame,
        path: &syntax::Path,
        fuel: &mut Budget,
    ) -> Eval {
        if let Some((tag, is_unit)) = self.adts.resolved_sum_variants.get(&path.span).cloned()
            && is_unit
        {
            return Ok(Value::Tag(tag, Vec::new()));
        }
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
        // A specialized function path denotes the function value. Its angle
        // arguments are captured by eval_def, not passed as ordinary operands.
        if matches!(
            self.hir.definition(id).kind,
            DefinitionKind::Function | DefinitionKind::Primitive(_)
        ) || self.hir.definition(id).kind == DefinitionKind::Type
            && self.hir.unit_constructor(id)
        {
            return Ok(base);
        }
        if env.ctx.phase != crate::check::Phase::Runtime
            && has_args
            && let Some(seg) = path.segments.last()
        {
            let mut arg_vals = Vec::with_capacity(seg.arguments.len());
            for arg in &seg.arguments {
                match arg {
                    syntax::GenericArg::Value(arg_expr) => {
                        arg_vals.push(self.eval_static_argument(env, slots, *arg_expr, fuel)?);
                    }
                    syntax::GenericArg::Type(ty_id)
                        if let Some((cid, cspan)) =
                            self.constant_in_type_arg(env.ctx.file, *ty_id) =>
                    {
                        let v = self
                            .eval_constant_def(env, cid, cspan)
                            .ok_or_else(|| nonstatic(cspan))?;
                        arg_vals.push(v);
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

    fn eval_match_arms(
        &mut self,
        env: &mut Env,
        slots: &mut Frame,
        arms: &[lang_syntax::syntax::MatchArm],
        subject: &mut (Value, Option<Place>),
        mode: lang_syntax::syntax::Mode,
        fuel: &mut Budget,
    ) -> Result<Option<Value>, Signal> {
        use lang_syntax::syntax::MatchArm;
        for arm in arms {
            match arm {
                MatchArm::Case {
                    pattern,
                    guard,
                    body,
                } => {
                    let mut local = env.clone();
                    if self.bind_pattern_value(&mut local, slots, *pattern, subject, mode)? {
                        if let Some(guard) = guard
                            && !self.eval_condition(&mut local, slots, guard, fuel)?
                        {
                            if let Some(place) = &subject.1 {
                                subject.0 = place.slot(slots, false)?.clone();
                            }
                            continue;
                        }
                        return self.evaluate(&mut local, slots, *body, fuel).map(Some);
                    }
                }
                MatchArm::Expansion(lang_syntax::syntax::TemplateExpansion::Each {
                    pattern,
                    source,
                    items: inner,
                    span,
                    ..
                }) => {
                    let items = self.eval_in_source_items(env, slots, *source, fuel)?;
                    let outer_keys: std::collections::HashSet<_> =
                        slots.locals.keys().copied().collect();
                    for item in items {
                        fuel.step(*span)?;
                        let mut iter_env = env.clone();
                        self.map_static_bindings(&mut iter_env, *pattern, &item);
                        if !self.bind_pattern_value(
                            &mut iter_env,
                            slots,
                            *pattern,
                            &(item, None),
                            lang_syntax::syntax::Mode::Plain,
                        )? {
                            slots.locals.retain(|k, _| outer_keys.contains(k));
                            return Err(defect(*span, "irrefutable 'meta recur' pattern failed"));
                        }
                        let outcome =
                            self.eval_match_arms(&mut iter_env, slots, inner, subject, mode, fuel);
                        slots.locals.retain(|k, _| outer_keys.contains(k));
                        if let Some(found) = outcome? {
                            return Ok(Some(found));
                        }
                    }
                }
                MatchArm::Expansion(lang_syntax::syntax::TemplateExpansion::Select {
                    condition,
                    yes,
                    no,
                    ..
                }) => {
                    let mut cond_env = env.clone();
                    let taken = self.eval_condition(&mut cond_env, slots, condition, fuel)?;
                    let branch = if taken { yes } else { no };
                    let branch_env = if taken { &mut cond_env } else { &mut *env };
                    if let Some(found) =
                        self.eval_match_arms(branch_env, slots, branch, subject, mode, fuel)?
                    {
                        return Ok(Some(found));
                    }
                }
            }
        }
        Ok(None)
    }
}
