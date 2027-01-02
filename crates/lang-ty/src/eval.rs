mod bridge;
mod builtins;
mod call;
mod expr;

use std::collections::HashMap;

use lang_hir::DefinitionId;
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{self, Expr, ExprId, Member as Coordinate, Mode};
use num_traits::ToPrimitive;

use super::{
    Ty, Value,
    check::{Checker, Env, Phase},
    pattern::MatchedValues,
    value::ieee_equal,
};

type Values = HashMap<DefinitionId, Value>;
pub(crate) type Eval<T = Value> = Result<T, Signal>;

pub(crate) enum RecurEvalArg {
    Value(Value),
    Range(Option<Value>, Option<Value>),
}

pub(crate) enum Signal {
    Dependent(Span),
    Error(Code, Span, &'static str),
    CompileError {
        code: Code,
        span: Span,
        message: String,
    },
    Return(Value),
    Leave(Value),
    Onward(Value),
    Recur(Vec<(Option<String>, RecurEvalArg)>),
}

#[derive(Default)]
struct Frame {
    locals: Values,
    draft_places: HashMap<DefinitionId, Place>,
}

#[derive(Clone)]
struct Place {
    root: DefinitionId,
    path: Vec<Value>,
    span: Span,
}

impl Place {
    fn slot<'a>(&self, slots: &'a mut Frame, insert: bool) -> Eval<&'a mut Value> {
        let mut value = slots.locals.get_mut(&self.root).ok_or(Signal::Error(
            Code::E0813,
            self.span,
            "static assignment cannot update outer runtime storage",
        ))?;
        for (index, key) in self.path.iter().enumerate() {
            value = match (value, key) {
                (Value::Record(fields), Value::Str(name)) => fields.get_mut(name),
                (Value::Array(items), Value::Int(key)) => key
                    .to_usize()
                    .and_then(|index| items.make_mut().get_mut(index)),
                (Value::Tuple(items) | Value::Tag(_, items), Value::Int(key)) => {
                    key.to_usize().and_then(|index| items.get_mut(index))
                }
                (Value::Map(entries), key) => {
                    let existing = entries
                        .iter()
                        .position(|(stored, _)| ieee_equal(stored, key));
                    if let Some(key) = existing {
                        entries.get_mut(key).map(|(_, value)| value)
                    } else if insert && index + 1 == self.path.len() {
                        entries.push((key.clone(), Value::Unit));
                        entries.last_mut().map(|(_, value)| value)
                    } else {
                        None
                    }
                }
                _ => None,
            }
            .ok_or_else(|| defect(self.span, "invalid static assignment target"))?;
        }
        Ok(value)
    }
}

/// Unified compile-time evaluation step and call-recursion budget.
pub(super) struct Budget {
    remaining: u64,
    depth: usize,
}

impl Budget {
    pub(super) const MAX_CALL_DEPTH: usize = 96;

    pub(super) fn new(remaining: u64) -> Self {
        Self {
            remaining,
            depth: 0,
        }
    }

    pub(super) fn step(&mut self, span: Span) -> Eval<()> {
        self.spend(span, 1)
    }

    fn spend(&mut self, span: Span, amount: usize) -> Eval<()> {
        self.remaining = self
            .remaining
            .checked_sub(amount as u64)
            .ok_or(Signal::Error(
                Code::E0811,
                span,
                "compile-time step budget exhausted",
            ))?;
        Ok(())
    }

    pub(super) fn check_call_depth(&self, span: Span) -> Eval<()> {
        if self.depth >= Self::MAX_CALL_DEPTH {
            return Err(Signal::Error(
                Code::E0811,
                span,
                "compile-time evaluation exceeded recursion capacity",
            ));
        }
        Ok(())
    }

    pub(super) fn with_call_frame<T>(
        &mut self,
        span: Span,
        f: impl FnOnce(&mut Self) -> Eval<T>,
    ) -> Eval<T> {
        self.check_call_depth(span)?;
        self.depth += 1;
        let out = f(self);
        self.depth -= 1;
        out
    }
}

fn none() -> Value {
    Value::Tag("None".into(), Vec::new())
}

fn optional_payload(value: Value, span: Span) -> Eval<Option<Value>> {
    match value {
        Value::Tag(tag, _) if tag == "None" => Ok(None),
        Value::Tag(tag, mut items) if tag == "Some" => items
            .pop()
            .map(Some)
            .ok_or_else(|| defect(span, "missing static optional payload")),
        _ => Err(defect(span, "expected a static option")),
    }
}

fn defect(span: Span, message: &'static str) -> Signal {
    Signal::Error(Code::E0831, span, message)
}

fn nonstatic(span: Span) -> Signal {
    Signal::Error(Code::E0814, span, "expression is not statically evaluable")
}

fn integer(value: usize) -> Value {
    Value::Int(value.into())
}

impl Checker<'_> {
    /// A static argument can return locally but cannot update its caller's
    /// frame. Nested evaluation shares the caller's remaining step budget.
    fn eval_static_argument(
        &mut self,
        env: &mut Env,
        slots: &mut Frame,
        expr: ExprId,
        fuel: &mut Budget,
    ) -> Eval {
        let node = self.ast(env.ctx.file).expr(expr);
        if !matches!(node.value, lang_syntax::syntax::Expr::Block { .. }) {
            return self.evaluate(env, slots, expr, fuel);
        }
        let mut local = Frame::default();
        for (_, id) in self.hir.references_within(node.span) {
            if let Some(value) = slots.locals.get(&id) {
                local.locals.entry(id).or_insert_with(|| value.clone());
            }
        }
        match self.evaluate(&mut env.clone(), &mut local, expr, fuel) {
            Err(Signal::Return(v)) => Ok(v),
            result => result,
        }
    }

    pub(super) fn eval_root(&mut self, env: &Env, expr: ExprId, required: bool) -> Option<Value> {
        let span = self.ast(env.ctx.file).expr(expr).span;
        self.eval_root_at(env, expr, required, span)
    }

    pub(super) fn eval_root_at(
        &mut self,
        env: &Env,
        expr: ExprId,
        required: bool,
        span: Span,
    ) -> Option<Value> {
        if env.flags.shadow {
            return None;
        }
        let result = self.evaluate_static(env, expr);
        self.finish_eval(span, result, required)
    }

    pub(crate) fn evaluate_static(&mut self, env: &Env, expr: ExprId) -> Eval {
        self.evaluate_with_bindings(env, expr, &mut Values::new())
    }

    pub(super) fn evaluate_with_bindings(
        &mut self,
        env: &Env,
        expr: ExprId,
        bindings: &mut Values,
    ) -> Eval {
        let mut env = env.clone();
        let mut fuel = Budget::new(self.budget);
        let mut slots = Frame {
            locals: std::mem::take(bindings),
            ..Frame::default()
        };
        let result = self.evaluate(&mut env, &mut slots, expr, &mut fuel);
        *bindings = slots.locals;
        match result {
            Err(Signal::Return(value)) => Ok(value),
            result => result,
        }
    }

    pub(super) fn evaluate_condition_with_bindings(
        &mut self,
        env: &mut Env,
        condition: &lang_syntax::syntax::Condition,
        bindings: &mut Values,
    ) -> Eval<bool> {
        let mut fuel = Budget::new(self.budget);
        let mut slots = Frame {
            locals: std::mem::take(bindings),
            ..Frame::default()
        };
        let result = self.eval_condition(env, &mut slots, condition, &mut fuel);
        *bindings = slots.locals;
        result
    }

    pub(super) fn stage_static_expr(&mut self, env: &Env, expr: ExprId, span: Span) {
        let mut concrete = env.clone();
        concrete.ctx.phase = Phase::MetaValue;
        concrete.flags.require_concrete_types = true;
        if !env.frame.staging_gates.is_empty() && env.frame.staging_owner.is_some() {
            self.staging.static_folds.insert(
                span,
                super::staging::StaticFold {
                    caller: super::env::StagingEnv::from_env(&concrete),
                    expr,
                },
            );
            return;
        }
        match self.evaluate_static(&concrete, expr) {
            Err(Signal::Dependent(_)) => {
                self.staging.static_folds.insert(
                    span,
                    super::staging::StaticFold {
                        caller: super::env::StagingEnv::from_env(&concrete),
                        expr,
                    },
                );
            }
            result => {
                self.finish_eval(span, result, true);
            }
        }
    }

    pub(super) fn stage_static_argument(
        &mut self,
        env: &Env,
        expression: ExprId,
        supplied: bool,
    ) -> Option<super::staging::StaticInput> {
        self.stage_static_argument_with(env, expression, supplied, true)
    }

    pub(super) fn stage_static_argument_optional(
        &mut self,
        env: &Env,
        expression: ExprId,
        supplied: bool,
    ) -> Option<super::staging::StaticInput> {
        self.stage_static_argument_with(env, expression, supplied, false)
    }

    fn stage_static_argument_with(
        &mut self,
        env: &Env,
        expression: ExprId,
        supplied: bool,
        required: bool,
    ) -> Option<super::staging::StaticInput> {
        use super::staging::StaticInput;
        let mut concrete = env.clone();
        concrete.ctx.phase = Phase::MetaValue;
        concrete.flags.require_concrete_types = true;
        match self.evaluate_static(&concrete, expression) {
            Err(Signal::Dependent(_)) if supplied => Some(StaticInput::Supplied(expression)),
            Err(Signal::Dependent(_)) => Some(StaticInput::Default(expression)),
            result => self
                .finish_eval(
                    self.ast(env.ctx.file).expr(expression).span,
                    result,
                    required,
                )
                .map(StaticInput::Ready),
        }
    }

    pub(crate) fn finish_eval(
        &mut self,
        span: Span,
        result: Eval,
        required: bool,
    ) -> Option<Value> {
        let value = self.finish_eval_unrecorded(span, result, required)?;
        self.staging.static_values.insert(span, value.clone());
        Some(value)
    }

    pub(crate) fn finish_eval_unrecorded(
        &mut self,
        span: Span,
        result: Eval,
        required: bool,
    ) -> Option<Value> {
        match result {
            Ok(value) | Err(Signal::Return(value)) => {
                if value.contains_closure() {
                    if required {
                        self.error(
                            Code::E0814,
                            span,
                            "closure cannot escape compile-time evaluation",
                        );
                    }
                    return None;
                }
                Some(value)
            }
            Err(Signal::Dependent(span)) => {
                if required {
                    self.error(Code::E0814, span, "static argument is not known here");
                }
                None
            }
            Err(Signal::Error(code, span, message)) => {
                if required {
                    self.error(code, span, message);
                }
                None
            }
            Err(Signal::CompileError {
                code,
                span: origin,
                message,
            }) => {
                if required {
                    let mut diagnostic = lang_source::diag::Diagnostic::error(code, span, message);
                    if origin != span && !self.hir.is_stdlib_file(origin.file) {
                        diagnostic = diagnostic.with_label(origin, "compile_error triggered here");
                    }
                    self.error_diag(diagnostic);
                }
                None
            }
            Err(_) => {
                if required {
                    self.error(
                        Code::E0814,
                        span,
                        "control transfer has no static evaluation target",
                    );
                }
                None
            }
        }
    }

    fn evaluate(
        &mut self,
        env: &mut Env,
        slots: &mut Frame,
        expr: ExprId,
        fuel: &mut Budget,
    ) -> Eval {
        let mut value = self.eval_expr(env, slots, expr, fuel)?;
        let span = self.ast(env.ctx.file).expr(expr).span;
        for _ in 0..self
            .proofs
            .narrowings
            .get(&span)
            .copied()
            .unwrap_or_default()
        {
            if let Value::Tag(tag, mut children) = value
                && tag == "Some"
                && let Some(child) = children.pop()
            {
                value = child;
            } else {
                return Err(defect(span, "invalid narrowed static value"));
            }
        }
        Ok(value)
    }

    fn pattern_subject(
        &mut self,
        env: &mut Env,
        slots: &mut Frame,
        expression: ExprId,
        fuel: &mut Budget,
    ) -> Eval<(Value, Option<Place>)> {
        if !self.is_draft_path(env, slots, expression) {
            return self
                .evaluate(env, slots, expression, fuel)
                .map(|value| (value, None));
        }
        let place = self.eval_place(env, slots, expression, fuel)?;
        let value = place.slot(slots, false)?.clone();
        Ok((value, Some(place)))
    }

    fn is_draft_path(&self, env: &Env, slots: &Frame, expression: ExprId) -> bool {
        let mut node = self.ast(env.ctx.file).expr(expression);
        loop {
            node = match &node.value {
                Expr::Path(path) => {
                    return self
                        .resolve(path.span)
                        .is_some_and(|id| slots.draft_places.contains_key(&id));
                }
                Expr::Member {
                    base, safe: false, ..
                } => self.ast(env.ctx.file).expr(*base),
                Expr::Index {
                    base,
                    index,
                    safe: false,
                } => {
                    let ast = self.ast(env.ctx.file);
                    if matches!(ast.expr(*index).value, Expr::Range { .. })
                        || matches!(
                            self.types.get(&ast.expr(*base).span),
                            Some(Ty::Str | Ty::Bytes)
                        )
                    {
                        return false;
                    }
                    ast.expr(*base)
                }
                Expr::Unary { op, value } if op.value == "ref" => {
                    self.ast(env.ctx.file).expr(*value)
                }
                Expr::Raw { base, safe: false } => self.ast(env.ctx.file).expr(*base),
                _ => return false,
            };
        }
    }

    fn bind_pattern_value(
        &mut self,
        env: &mut Env,
        slots: &mut Frame,
        pattern: syntax::PatternId,
        (value, place): &(Value, Option<Place>),
        mode: Mode,
    ) -> Eval<bool> {
        let mut matched = MatchedValues::default();
        if !self.value_pattern_at(
            env,
            pattern,
            value,
            &mut matched,
            place.as_ref().map(|_| &[][..]),
        )? {
            return Ok(false);
        }
        for (id, value) in matched.locals {
            let alias = matched.paths.remove(&id).and_then(|(path, explicit)| {
                let mode = if explicit == Mode::Plain {
                    mode
                } else {
                    explicit
                };
                if matches!(mode, Mode::Mut | Mode::Ref | Mode::Via) {
                    place.as_ref().map(|base| {
                        let mut alias = base.clone();
                        alias.path.extend(path);
                        alias
                    })
                } else {
                    None
                }
            });
            if let Some(alias) = alias {
                slots.draft_places.insert(id, alias);
            } else {
                slots.draft_places.remove(&id);
            }
            slots.locals.insert(id, value);
        }
        Ok(true)
    }

    fn eval_member(
        &mut self,
        env: &mut Env,
        slots: &mut Frame,
        member: &Coordinate,
        base: Value,
        span: Span,
        fuel: &mut Budget,
    ) -> Eval {
        let coordinate = match member {
            Coordinate::Name(name) => Value::Str(name.value.clone()),
            Coordinate::Index(name) => Value::Int(
                name.value
                    .parse()
                    .map_err(|_| defect(span, "invalid tuple index"))?,
            ),
            Coordinate::Computed(expr) => self.evaluate(env, slots, *expr, fuel)?,
        };
        match (base, coordinate) {
            (Value::Observation(view, Some(_)), Value::Str(key)) if key == "view" => {
                Ok(Value::Observation(view, None))
            }
            (Value::Observation(view, None), Value::Str(key)) => {
                let file = self
                    .staging
                    .observation_file
                    .ok_or_else(|| nonstatic(span))?;
                match key.as_str() {
                    "source" => {
                        let source = view.source(file).ok_or_else(|| {
                            defect(span, "the source of this input is unavailable")
                        })?;
                        fuel.spend(span, source.len())?;
                        Ok(Value::Str(source.to_owned()))
                    }
                    "span" => {
                        let (original, location) = view.location(file).ok_or_else(|| {
                            defect(span, "the position of this input is unavailable")
                        })?;
                        Ok(Value::Record(
                            [
                                ("start".into(), Value::Int(original.start.into())),
                                ("end".into(), Value::Int(original.end.into())),
                                ("line".into(), Value::Int(location.line.into())),
                                ("column".into(), Value::Int(location.column.into())),
                            ]
                            .into(),
                        ))
                    }
                    "shape" => {
                        let (kind, operator, children) = view.shape(file);
                        fuel.spend(span, children.len())?;
                        let children = children
                            .into_iter()
                            .map(|child| Value::Observation(child, None))
                            .collect();
                        Ok(Value::Record(
                            [
                                ("kind".into(), Value::Str(kind.to_owned())),
                                ("operator".into(), Value::Str(operator.to_owned())),
                                ("children".into(), Value::Array(children)),
                            ]
                            .into(),
                        ))
                    }
                    _ => Err(defect(span, "unknown expression observation")),
                }
            }
            (Value::Record(mut fields), Value::Str(key)) => fields
                .remove(&key)
                .ok_or_else(|| defect(span, "unknown static field")),
            (Value::Tuple(items), Value::Int(index)) => index
                .to_usize()
                .and_then(|i| items.into_iter().nth(i))
                .ok_or_else(|| defect(span, "tuple index out of bounds")),
            _ => Err(defect(span, "invalid static member access")),
        }
    }

    fn eval_index(
        &mut self,
        env: &mut Env,
        slots: &mut Frame,
        base: Value,
        index: ExprId,
        fuel: &mut Budget,
    ) -> Eval<Option<Value>> {
        let ast = self.ast(env.ctx.file);
        let node = ast.expr(index);
        if let Expr::Range {
            start,
            end,
            inclusive,
        } = node.value
        {
            let length = match &base {
                Value::Array(items) => items.len(),
                Value::Bytes(bytes) => bytes.len(),
                Value::Str(s) => s.chars().count(),
                _ => return Err(defect(node.span, "cannot slice value")),
            };
            let mut bound = |maybe: Option<ExprId>, default| -> Eval<Option<usize>> {
                if let Some(id) = maybe {
                    match self.evaluate(env, slots, id, fuel)? {
                        Value::Int(value) => Ok(value.to_usize()),
                        _ => Err(defect(node.span, "expected integer slice bound")),
                    }
                } else {
                    Ok(Some(default))
                }
            };
            let (Some(start), Some(mut end)) = (bound(start, 0)?, bound(end, length)?) else {
                return Ok(None);
            };
            if inclusive {
                let Some(exclusive) = end.checked_add(1) else {
                    return Ok(None);
                };
                end = exclusive;
            }
            return Ok(match base {
                Value::Array(items) => items.slice(start..end).map(Value::Array),
                Value::Bytes(bytes) => bytes
                    .get(start..end)
                    .map(|slice| Value::Bytes(slice.to_vec())),
                Value::Str(text) if start <= end && end <= length => Some(Value::Str(
                    text.chars().skip(start).take(end - start).collect(),
                )),
                _ => None,
            });
        }
        let index = self.evaluate(env, slots, index, fuel)?;
        Ok(match (base, index) {
            (Value::Array(items), Value::Int(index)) => index
                .to_usize()
                .and_then(|i| items.get(i).map(std::borrow::Cow::into_owned)),
            (Value::Str(text), Value::Int(index)) => index
                .to_usize()
                .and_then(|i| text.chars().nth(i))
                .map(|c| Value::Str(c.to_string())),
            (Value::Bytes(bytes), Value::Int(index)) => index
                .to_usize()
                .and_then(|i| bytes.get(i).copied())
                .map(|v| Value::Int(v.into())),
            (Value::Map(items), key) => items
                .into_iter()
                .find(|(k, _)| ieee_equal(k, &key))
                .map(|(_, v)| v),
            _ => return Err(defect(node.span, "invalid static index")),
        })
    }

    fn eval_place(
        &mut self,
        env: &mut Env,
        slots: &mut Frame,
        lhs: ExprId,
        fuel: &mut Budget,
    ) -> Eval<Place> {
        let node = self.ast(env.ctx.file).expr(lhs);
        let mut place = match &node.value {
            Expr::Path(path) => {
                let root = self
                    .resolve(path.span)
                    .ok_or_else(|| nonstatic(node.span))?;
                let mut place = slots.draft_places.get(&root).cloned().unwrap_or(Place {
                    root,
                    path: Vec::new(),
                    span: node.span,
                });
                place.span = node.span;
                Ok(place)
            }
            Expr::Unary { op, value } if op.value == "ref" => {
                self.eval_place(env, slots, *value, fuel)
            }
            Expr::Member {
                base,
                member,
                safe: false,
            } => {
                let mut place = self.eval_place(env, slots, *base, fuel)?;
                let key = match member {
                    Coordinate::Name(name) => Value::Str(name.value.clone()),
                    Coordinate::Index(index) => Value::Int(
                        index
                            .value
                            .parse()
                            .map_err(|_| defect(index.span, "invalid tuple index"))?,
                    ),
                    Coordinate::Computed(key) => self.evaluate(env, slots, *key, fuel)?,
                };
                place.path.push(key);
                place.span = node.span;
                Ok(place)
            }
            Expr::Index {
                base,
                index,
                safe: false,
            } => {
                let mut place = self.eval_place(env, slots, *base, fuel)?;
                place.path.push(self.evaluate(env, slots, *index, fuel)?);
                place.span = node.span;
                Ok(place)
            }
            Expr::Raw {
                base: argument,
                safe: false,
            } => {
                let mut place = self.eval_place(env, slots, *argument, fuel)?;
                place.span = node.span;
                Ok(place)
            }
            _ => Err(defect(node.span, "invalid static assignment target")),
        }?;
        let narrowed = self
            .proofs
            .narrowings
            .get(&node.span)
            .copied()
            .unwrap_or_default();
        place
            .path
            .extend(std::iter::repeat_with(|| Value::Int(0.into())).take(narrowed));
        Ok(place)
    }
}
