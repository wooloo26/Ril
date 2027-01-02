use super::{Environment, Evaluator, Generator, NamedGenerator, Result, Value, error};
use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};
use lang_syntax::{
    lexer::{IdentKind, Kind, Word, is_canonical_word, word_kind},
    macro_syntax::{MacroDefinition, MacroExpression},
    syntax::{
        Argument, Ast, Expr, ExprId, LiteralKind, Member, Mode, Path, Pattern, PatternId,
        QuoteTarget, StmtKind, StringPart, TypeDefinition, Variant,
    },
};
use std::{collections::BTreeMap, rc::Rc, sync::Arc};

impl Value {
    pub(super) fn member(&self, field: &str, span: Span) -> Result<Self> {
        match (self, field) {
            (Self::Record(fields), _) => fields
                .get(field)
                .cloned()
                .ok_or_else(|| error(span, "unknown field in a static view")),
            (Self::Variant { tag, .. }, "tag") => Ok(Self::String(tag.clone(), None)),
            (Self::Variant { arity, .. }, "arity") => Ok(Self::Integer((*arity).into())),
            _ => Err(error(span, "unknown static field")),
        }
    }
}

pub(super) fn bind(
    tree: &Ast,
    pattern: PatternId,
    value: Value,
    environment: &mut Environment,
) -> Result<()> {
    let node = tree.pattern(pattern);
    match &node.value {
        Pattern::Binding(storage, name) if storage.is_plain() => {
            environment.insert(name.value.clone(), value);
            Ok(())
        }
        Pattern::Tuple(patterns) => {
            let Value::Tuple(elements) = value else {
                return Err(error(node.span, "expected a tuple"));
            };
            if elements.len() != patterns.len() {
                return Err(Diagnostic::error(
                    Code::E0301,
                    node.span,
                    "tuple binding has the wrong length",
                ));
            }
            for (pattern, element) in patterns.iter().zip(elements.iter()) {
                bind(tree, *pattern, element.clone(), environment)?;
            }
            Ok(())
        }
        Pattern::Wildcard => Ok(()),
        _ => Err(error(node.span, "expected a plain template binding")),
    }
}

fn decode(text: &str, span: Span) -> Result<String> {
    let decoded = crate::literal::decode_text(text, false)
        .map_err(|_| error(span, "invalid string escape"))?;
    String::from_utf8(decoded).map_err(|_| error(span, "invalid string"))
}

impl<'a> Evaluator<'a> {
    pub(super) fn fresh_name(&mut self, span: Span) -> Result<(usize, String)> {
        // The context carries binding identity. Choose a spelling
        // that cannot fall back to a user module symbol if a
        // fragment is inserted outside its declaring block.
        loop {
            let context = self.fresh_context(span)?;
            let name = format!("macro_binding{context}");
            let names = self.reserved_names.get_or_insert_with(|| {
                self.file
                    .tokens()
                    .iter()
                    .filter(|token| matches!(token.kind, Kind::Ident(_)))
                    .map(|token| token.text(self.file.source()))
                    .collect()
            });
            if !names.contains(name.as_str()) {
                return Ok((context, name));
            }
        }
    }

    /// Only the ordinary checker can nominate an expression for static
    /// evaluation. Structure, including any quoted initializer, stays here.
    fn operand(
        &mut self,
        tree: &Arc<Ast>,
        id: ExprId,
        environment: &Environment,
        context: usize,
    ) -> Result<Value> {
        let span = tree.expr(id).span;
        if let Some(checker) = &self.file.static_evaluator
            && !self.file.tokens_in(span).iter().any(|t| {
                matches!(
                    t.kind,
                    Kind::Keyword(lang_syntax::lexer::Kw::Quote | lang_syntax::lexer::Kw::Macro)
                )
            })
            && let Some(data) = checker.1.evaluate_data(
                self.file.token_source(span),
                &|name| environment.get(name)?.data(span).ok(),
                &mut self.static_helpers,
                self.remaining,
            )?
        {
            let mut result = Value::from_data(data);
            if let Value::String(_, origin) = &mut result {
                *origin = Some(span);
            }
            return Ok(result);
        }
        self.evaluate(tree, id, environment, context)
    }

    fn annotated(
        &mut self,
        tree: &Ast,
        annotation: lang_syntax::syntax::TypeId,
        value: Value,
    ) -> Result<Value> {
        let checker = self
            .file
            .static_evaluator
            .as_ref()
            .map(|checker| &checker.1);
        let valid = if let Some(inner) = tree.quoted_type(annotation) {
            match value {
                Value::Fragment(index) => return self.typed_fragment(tree, index, inner),
                Value::Quoted { ty, .. } => checker
                    .and_then(|checker| {
                        checker.same_input(self.file, (&self.file.ast, ty), (tree, inner))
                    })
                    .unwrap_or(false),
                _ => false,
            }
        } else if matches!(value, Value::Fragment(_)) {
            super::result_position(tree, annotation).is_some()
        } else {
            checker
                .and_then(|checker| {
                    checker.accepts_data(
                        self.file,
                        tree,
                        annotation,
                        &self.argument_contract(&value)?,
                    )
                })
                .unwrap_or(false)
        };
        if !valid {
            return Err(Diagnostic::error(
                Code::E0301,
                tree.ty(annotation).span,
                "template binding does not match its declared type",
            ));
        }
        Ok(value)
    }

    pub(super) fn bind_locals(
        &mut self,
        tree: &Arc<Ast>,
        statements: &[lang_syntax::syntax::StmtId],
        local: &mut Environment,
        context: usize,
    ) -> Result<()> {
        let mut bound = std::collections::BTreeSet::new();
        for &statement in statements {
            let statement = tree.stmt(statement);
            let StmtKind::Binding(binding) = &statement.value.kind else {
                return Err(error(statement.span, "expected a template binding"));
            };
            if !binding.storage.is_plain() || binding.fallback.is_some() {
                return Err(error(
                    statement.span,
                    "expected an immutable template binding",
                ));
            }
            let initializer = binding
                .value
                .ok_or_else(|| error(statement.span, "expected a static initializer"))?;
            let mut value = self.operand(tree, initializer, local, context)?;
            if let Some(annotation) = binding.ty {
                value = self.annotated(tree, annotation, value)?;
            }
            let mut introduced = Environment::new();
            bind(tree, binding.pattern, value, &mut introduced)?;
            for (name, value) in introduced {
                if !bound.insert(name.clone()) {
                    return Err(Diagnostic::error(
                        Code::E0203,
                        tree.pattern(binding.pattern).span,
                        format!("duplicate static binding '{name}'"),
                    ));
                }
                local.insert(name, value);
            }
        }
        Ok(())
    }

    pub(super) fn evaluate(
        &mut self,
        tree: &Arc<Ast>,
        id: ExprId,
        environment: &Environment,
        context: usize,
    ) -> Result<Value> {
        let node = tree.expr(id);
        let span = node.span;
        self.spend(span, 1)?;
        let unsupported = || error(span, "unsupported expression in a template computation");
        match &node.value {
            Expr::Block {
                statements,
                helpers,
            } if helpers.is_empty() => {
                let Some((&last, before)) = statements.split_last() else {
                    return Err(unsupported());
                };
                let mut local = environment.clone();
                self.bind_locals(tree, before, &mut local, context)?;
                let StmtKind::Expr(tail) = tree.stmt(last).value.kind else {
                    return Err(unsupported());
                };
                self.evaluate(tree, tail, &local, context)
            }
            Expr::Macro(expression) => match expression.as_ref() {
                MacroExpression::Template(body) => self.template(body, environment, context),
                _ => Err(unsupported()),
            },
            Expr::Path(path) => {
                if let [segment] = path.segments.as_slice()
                    && let Some(value) = environment.get(&segment.name.value)
                {
                    return Ok(value.clone());
                }
                let declaration = self.resolve(path)?;
                let types = self.bind_types(tree, path, declaration, &mut Environment::new())?;
                Ok(Value::NamedGenerator(Rc::new(NamedGenerator {
                    path: path.clone(),
                    types,
                })))
            }
            Expr::Literal(literal) => match literal.kind {
                LiteralKind::String => Ok(Value::String(
                    decode(&literal.text, span)?.into(),
                    Some(span),
                )),
                LiteralKind::Bool => Ok(Value::Boolean(literal.text == "true")),
                LiteralKind::Int | LiteralKind::Char => {
                    self.spend(span, literal.text.len())?;
                    let decoded = if literal.kind == LiteralKind::Char {
                        crate::literal::character(&literal.text)
                    } else {
                        crate::literal::integer(&literal.text)
                    };
                    decoded
                        .map(Value::Integer)
                        .map_err(|_| error(span, "invalid integer literal"))
                }
                LiteralKind::RawString => {
                    let body =
                        crate::literal::raw_body(&literal.text).map_err(|_| unsupported())?;
                    Ok(Value::String(body.into(), Some(span)))
                }
                _ => Err(unsupported()),
            },
            Expr::Interpolated(parts) => {
                let mut text = String::new();
                for part in parts {
                    let part = match part {
                        StringPart::Text(chunk) => decode(chunk, span)?,
                        StringPart::Interpolation(inner) => {
                            match self.evaluate(tree, *inner, environment, context)? {
                                Value::String(s, _) => s.to_string(),
                                Value::Integer(number) => number.to_string(),
                                Value::Deferred(_) => {
                                    return self
                                        .defer_expression(span, environment, context)
                                        .map(Value::Deferred);
                                }
                                Value::Boolean(b) => b.to_string(),
                                _ => {
                                    return Err(error(
                                        tree.expr(*inner).span,
                                        "interpolation requires static data",
                                    ));
                                }
                            }
                        }
                    };
                    self.spend(span, part.len())?;
                    text.push_str(&part);
                }
                Ok(Value::String(text.into(), Some(span)))
            }
            Expr::Record {
                fields,
                spread: None,
                ..
            } => {
                let mut values = BTreeMap::new();
                for field in fields {
                    let value = self.evaluate(tree, field.expression, environment, context)?;
                    if values.insert(field.name.value.clone(), value).is_some() {
                        return Err(Diagnostic::error(
                            Code::E0210,
                            field.name.span,
                            "duplicate record field",
                        ));
                    }
                }
                Ok(Value::Record(Rc::new(values)))
            }
            Expr::Tuple(elements) | Expr::Array(elements) => {
                let values = elements
                    .iter()
                    .map(|&element| self.evaluate(tree, element, environment, context))
                    .collect::<Result<Vec<_>>>()?;
                if matches!(node.value, Expr::Tuple(_)) {
                    Ok(Value::Tuple(values.into()))
                } else {
                    Ok(Value::Sequence(values.into()))
                }
            }
            Expr::Quote(QuoteTarget::Type(ty)) => {
                let span = tree.ty(*ty).span;
                let name = self
                    .file
                    .source_text()
                    .get(span.start..span.end)
                    .ok_or_else(unsupported)?;
                Ok(environment.get(name).cloned().unwrap_or(Value::Type(span)))
            }
            Expr::Index {
                base,
                index,
                safe: false,
            } => {
                let Value::Sequence(items) = self.evaluate(tree, *base, environment, context)?
                else {
                    return Err(error(span, "indexing requires a static sequence"));
                };
                let Value::Integer(position) = self.evaluate(tree, *index, environment, context)?
                else {
                    return Err(error(span, "expected a static integer index"));
                };
                usize::try_from(position)
                    .ok()
                    .and_then(|index| items.get(index))
                    .cloned()
                    .ok_or_else(|| {
                        Diagnostic::error(Code::E0362, span, "static view index is out of bounds")
                    })
            }
            Expr::Member {
                base,
                member: Member::Name(name),
                safe: false,
            } => match self.evaluate(tree, *base, environment, context)? {
                Value::Deferred(_) => self
                    .defer_expression(span, environment, context)
                    .map(Value::Deferred),
                value @ (Value::Slot { .. } | Value::Quoted { .. } | Value::Captured { .. })
                    if name.value == "view" =>
                {
                    Ok(Value::View(Rc::new(value)))
                }
                Value::Fragment(index) if name.value == "view" => {
                    let value = self.observed_fragments.get(&index).ok_or_else(|| {
                        error(span, "expected an expression with a source location")
                    })?;
                    Ok(Value::View(Rc::new(value.clone())))
                }
                Value::View(value) => self.observe(&name.value, &value, span),
                value @ Value::Observed(_) => self.observe(&name.value, &value, span),
                Value::Body(body) => self.body_member(&body, &name.value, span),
                Value::Call(call) => self.call_member(&call, &name.value, span),
                value => value.member(&name.value, span),
            },
            Expr::Member {
                base,
                member: Member::Index(index),
                safe: false,
            } => {
                let Value::Tuple(fields) = self.evaluate(tree, *base, environment, context)? else {
                    return Err(unsupported());
                };
                index
                    .value
                    .parse::<usize>()
                    .ok()
                    .and_then(|index| fields.get(index))
                    .cloned()
                    .ok_or_else(|| {
                        Diagnostic::error(Code::E0362, index.span, "tuple index is out of bounds")
                    })
            }
            Expr::Unary { op, value } => {
                match (
                    op.value.as_str(),
                    self.evaluate(tree, *value, environment, context)?,
                ) {
                    ("-", Value::Integer(number)) => Ok(Value::Integer(-number)),
                    ("!", Value::Boolean(value)) => Ok(Value::Boolean(!value)),
                    _ => Err(unsupported()),
                }
            }
            Expr::Binary { left, op, right } => {
                let left = self.evaluate(tree, *left, environment, context)?;
                if matches!(
                    (&left, op.value.as_str()),
                    (Value::Boolean(false), "&&") | (Value::Boolean(true), "||")
                ) {
                    return Ok(left);
                }
                let right = self.evaluate(tree, *right, environment, context)?;
                let ordering = match (left, right) {
                    (Value::Deferred(_), _) | (_, Value::Deferred(_)) => {
                        return self
                            .defer_expression(span, environment, context)
                            .map(Value::Deferred);
                    }
                    (Value::Integer(left), Value::Integer(right)) => {
                        self.spend(span, (left.bits() + right.bits()).div_ceil(64) as usize)?;
                        if matches!(op.value.as_str(), "+" | "-" | "*" | "/" | "%") {
                            return crate::integer_arithmetic(&op.value, left, right)
                                .map(Value::Integer)
                                .map_err(|reason| Diagnostic::error(Code::E0361, span, reason));
                        }
                        left.cmp(&right)
                    }
                    (Value::Boolean(_), Value::Boolean(value))
                        if matches!(op.value.as_str(), "&&" | "||") =>
                    {
                        return Ok(Value::Boolean(value));
                    }
                    (Value::String(..), Value::String(..)) if op.value == "+" => {
                        return Err(Diagnostic::error(
                            Code::E0327,
                            op.span,
                            "operator does not accept str",
                        ));
                    }
                    (Value::String(a, _), Value::String(b, _)) => a.cmp(&b),
                    (Value::Boolean(a), Value::Boolean(b))
                        if matches!(op.value.as_str(), "==" | "!=") =>
                    {
                        a.cmp(&b)
                    }
                    (Value::Boolean(_), Value::Boolean(_)) => {
                        return Err(Diagnostic::error(
                            Code::E0327,
                            op.span,
                            "operator does not accept bool",
                        ));
                    }
                    _ => {
                        return Err(error(
                            span,
                            "comparison requires two static values of the same type",
                        ));
                    }
                };
                Ok(Value::Boolean(match op.value.as_str() {
                    "==" => ordering.is_eq(),
                    "!=" => ordering.is_ne(),
                    "<" => ordering.is_lt(),
                    ">" => ordering.is_gt(),
                    "<=" => ordering.is_le(),
                    ">=" => ordering.is_ge(),
                    _ => return Err(unsupported()),
                }))
            }
            Expr::Match { value, arms, .. } => {
                let subject = self.operand(tree, *value, environment, context)?;
                self.select(tree, subject, arms, environment, context, span)
            }
            Expr::If {
                condition, yes, no, ..
            } => {
                let test = condition.as_single_expr().ok_or_else(unsupported)?;
                let condition_value = self.operand(tree, test, environment, context)?;
                if let Value::Deferred(condition) = condition_value {
                    let yes = self.evaluate(tree, *yes, environment, context)?;
                    let no =
                        self.evaluate(tree, no.ok_or_else(unsupported)?, environment, context)?;
                    return self.deferred_choice(condition, yes, no, span);
                }
                let Value::Boolean(take) = condition_value else {
                    return Err(error(
                        condition.span,
                        "macro control flow requires a static boolean",
                    ));
                };
                let selected = if take {
                    *yes
                } else {
                    no.ok_or_else(unsupported)?
                };
                self.evaluate(tree, selected, environment, context)
            }
            Expr::Per {
                source,
                pattern,
                mode: Mode::Plain,
                state: Some(state),
                spec,
                body,
                exit: None,
                ..
            } if state.mode == Mode::Plain
                && spec.helpers.is_empty()
                && spec.invariants.is_empty() =>
            {
                let iterable = self.evaluate(tree, *source, environment, context)?;
                if let Value::DeferredSequence(source) = iterable {
                    let seed = self.evaluate(tree, state.value, environment, context)?;
                    return self.deferred_fold(
                        tree,
                        source,
                        *pattern,
                        state.pattern,
                        seed,
                        *body,
                        environment,
                    );
                }
                let Value::Sequence(elements) = iterable else {
                    return Err(error(
                        tree.expr(*source).span,
                        "template fold requires a static sequence",
                    ));
                };
                let mut accumulator = self.evaluate(tree, state.value, environment, context)?;
                for element in elements.iter() {
                    let mut local = environment.clone();
                    bind(tree, *pattern, element.clone(), &mut local)?;
                    bind(tree, state.pattern, accumulator, &mut local)?;
                    let iteration = self.fresh_context(span)?;
                    accumulator = self.evaluate(tree, *body, &local, iteration)?;
                }
                Ok(accumulator)
            }
            Expr::Closure {
                params,
                body,
                obligations,
            } => {
                if !obligations.effects.is_empty()
                    || !obligations.state.is_empty()
                    || obligations.open_effects
                    || obligations.open_state
                    || !obligations.with_effects.is_empty()
                    || !obligations.forbids.is_empty()
                {
                    return Err(error(
                        span,
                        "a macro callback cannot declare runtime effects",
                    ));
                }
                let mut parameters = Vec::new();
                for parameter in params {
                    if parameter.mode != Mode::Plain
                        || parameter.default.is_some()
                        || parameter.ty.is_some()
                        || parameter.is_meta
                    {
                        return Err(error(
                            span,
                            "expected plain, inferred macro callback parameters",
                        ));
                    }
                    if parameter.pattern.is_some_and(|pattern| {
                        matches!(tree.pattern(pattern).value, Pattern::Wildcard)
                    }) {
                        parameters.push("_".into());
                        continue;
                    }
                    let name = parameter.name.as_ref().ok_or_else(unsupported)?;
                    if parameters.contains(&name.value) {
                        return Err(Diagnostic::error(
                            Code::E0203,
                            name.span,
                            "duplicate macro callback parameter",
                        ));
                    }
                    parameters.push(name.value.clone());
                }
                Ok(Value::Generator(Rc::new(Generator {
                    tree: Arc::clone(tree),
                    parameters,
                    body: *body,
                    captures: environment.clone(),
                    signature: None,
                    returns_data: false,
                })))
            }
            Expr::Call { callee, args } => {
                self.call(tree, *callee, args, None, environment, context)
            }
            Expr::Pipeline {
                value,
                target,
                mode: Mode::Plain,
                propagate: None,
                ..
            } => {
                let first = self.evaluate(tree, *value, environment, context)?;
                let (callee, arguments) = match &tree.expr(*target).value {
                    Expr::Call { callee, args } => (*callee, args.as_slice()),
                    _ => (*target, &[][..]),
                };
                self.call(tree, callee, arguments, Some(first), environment, context)
            }
            _ => Err(unsupported()),
        }
    }

    fn call(
        &mut self,
        tree: &Arc<Ast>,
        callee: ExprId,
        arguments: &[Argument],
        first: Option<Value>,
        environment: &Environment,
        context: usize,
    ) -> Result<Value> {
        let node = tree.expr(callee);
        let mut callback = None;
        let path = if let Expr::Path(path) = &node.value {
            path
        } else {
            callback = Some(self.evaluate(tree, callee, environment, context)?);
            &Path {
                segments: Vec::new(),
                span: node.span,
            }
        };
        if let Some(operation) =
            super::bit_operations::parse(tree, path, arguments, first.is_some())?
        {
            return self.bit_expression(tree, operation, environment, context, path.span);
        }
        let mut values: Vec<_> = first.into_iter().collect();
        for argument in arguments {
            if argument.mode != Mode::Plain || argument.name.is_some() {
                return Err(error(
                    tree.expr(argument.value).span,
                    "expected positional macro inputs",
                ));
            }
            values.push(self.evaluate(tree, argument.value, environment, context)?);
        }
        let span = path.span;
        let arity_error =
            || Diagnostic::error(Code::E0314, span, "wrong number of macro arguments");
        let binding = match path.segments.as_slice() {
            [segment] => environment.get(&segment.name.value),
            [] => callback.as_ref(),
            _ => None,
        };
        if binding.is_none()
            && let [name] = path.segments.as_slice()
            && name.name.value == "len"
            && let [Value::Sequence(items)] = values.as_slice()
        {
            return Ok(Value::Integer(items.len().into()));
        }
        if let Some(Value::Generator(callback)) = binding {
            if callback.parameters.len() != values.len() {
                return Err(arity_error());
            }
            if let Some((inputs, _)) = &callback.signature
                && !inputs
                    .iter()
                    .zip(&values)
                    .all(|(input, value)| self.matches_input(input, value, None))
            {
                return Err(Diagnostic::error(
                    Code::E0301,
                    span,
                    "generator input has the wrong stage or type",
                ));
            }
            let mut local = callback.captures.clone();
            local.extend(
                callback
                    .parameters
                    .iter()
                    .cloned()
                    .zip(values)
                    .filter(|(name, _)| name != "_"),
            );
            let scope = self.fresh_context(span)?;
            let result = self.evaluate(&callback.tree, callback.body, &local, scope)?;
            if callback.returns_data {
                return Ok(result);
            }
            if let Some((_, ty)) = &callback.signature {
                return self.finish_fragment(result, *ty, true);
            }
            return match result {
                Value::Fragment(_) => Ok(result),
                _ => Err(error(
                    callback.tree.expr(callback.body).span,
                    "a generator must return a template",
                )),
            };
        }
        let path = match binding {
            Some(Value::StaticFunction(function)) => {
                return self.static_call(&self.file.ast, &function.path, &values);
            }
            Some(Value::NamedGenerator(generator)) => &generator.path,
            Some(_) => return Err(error(span, "this template input is not a generator")),
            None => path,
        };
        if let [module, member] = path.segments.as_slice() {
            match (
                module.name.value.as_str(),
                member.name.value.as_str(),
                values.as_slice(),
            ) {
                ("Meta", query @ ("source" | "span" | "shape"), [value]) => {
                    return self.observe(query, value, span);
                }
                ("Meta", "compile_error", [Value::String(message, _)]) => {
                    return Err(Diagnostic::error(
                        Code::E0832,
                        self.generated.invocation.unwrap_or(span),
                        message.to_string(),
                    ));
                }
                ("Macro", "identifier", [Value::Deferred(expression)]) => {
                    return Ok(Value::DeferredIdentifier(*expression));
                }
                ("Macro", "identifier", [Value::String(spelling, source)]) => {
                    let kind = match word_kind(spelling) {
                        Some(word @ Word::Pascal) if is_canonical_word(spelling, word) => {
                            Kind::Ident(IdentKind::Pascal)
                        }
                        Some(word @ Word::Value)
                            if is_canonical_word(spelling, word)
                                && self.position
                                    != Some(lang_syntax::macro_syntax::MacroPosition::Variants) =>
                        {
                            Kind::Ident(IdentKind::Value)
                        }
                        _ => {
                            return Err(Diagnostic::error(
                                Code::E0815,
                                source.unwrap_or(span),
                                "expected one canonical Ril identifier",
                            ));
                        }
                    };
                    return Ok(Value::Identifier {
                        kind,
                        spelling: spelling.clone(),
                        context,
                        explicit: true,
                    });
                }
                ("Macro", "identifier", [_]) => {
                    return Err(Diagnostic::error(
                        Code::E0341,
                        span,
                        "an identifier requires a static string",
                    ));
                }
                ("Macro", "fresh", []) => {
                    let (context, spelling) = self.fresh_name(span)?;
                    return Ok(Value::Identifier {
                        kind: Kind::Ident(IdentKind::Value),
                        spelling: spelling.into(),
                        context,
                        explicit: false,
                    });
                }
                ("Meta", query @ ("sum_tags" | "sum_cases"), [Value::InferredType(ty, owner)]) => {
                    return Ok(self.reflected_sequence(*ty, query == "sum_tags", *owner));
                }
                ("Meta", query @ ("sum_tags" | "sum_cases"), [Value::Type(ty)]) => {
                    return self.sum_entries(*ty, query == "sum_tags", context);
                }
                _ => {}
            }
        }
        let definition = match self.resolve(path) {
            Ok(definition) => definition,
            Err(diagnostic)
                if self.file.static_evaluator.is_some() && diagnostic.code != Some(Code::E0201) =>
            {
                return self.static_call(tree, path, &values);
            }
            Err(diagnostic) => return Err(diagnostic),
        };
        if definition.parameters.len() != values.len() {
            return Err(arity_error());
        }
        let mut local = Environment::new();
        let types = if let Some(Value::NamedGenerator(generator)) = binding {
            local.extend(
                generator
                    .types
                    .iter()
                    .map(|(name, ty)| (name.clone(), Value::Type(ty.span))),
            );
            generator.types.clone()
        } else {
            self.bind_types(tree, path, definition, &mut local)?
        };
        for (parameter, mut value) in definition.parameters.iter().zip(values) {
            self.check_input(&parameter.ty, &mut value, &types, path.span)?;
            local.insert(parameter.name.value.clone(), value);
        }
        let scope = self.fresh_context(span)?;
        self.invoke(definition, local, types, scope)
    }

    pub(super) fn resolve(&self, path: &Path) -> Result<&'a MacroDefinition> {
        super::super::libraries::resolve(self.file, path, self.file.origin(path.span).authored)
    }

    fn sum_entries(&mut self, span: Span, tags_only: bool, context: usize) -> Result<Value> {
        let name = self
            .file
            .source_text()
            .get(span.start..span.end)
            .ok_or_else(|| error(span, "expected a sum type"))?;
        let site = self.file.origin(span).authored;
        let Some(items) = super::super::libraries::lexical_items(self.file, site) else {
            return Ok(self.reflected_sequence(span, tags_only, context));
        };
        let source = &self.file.original().ast;
        // A generic owner can bind a type whose spelling also names a sum
        // in this scope. Preserve it until the owner is specialized.
        if source.statements().any(|node| {
            if node.span.start > site.start || node.span.end < site.end {
                return false;
            }
            let generics = match &node.value.kind {
                StmtKind::Function(function) => function.generics.as_slice(),
                StmtKind::Type(declaration) => declaration.type_params(),
                _ => return false,
            };
            generics
                .iter()
                .any(|parameter| parameter.name.value == name)
        }) {
            return Ok(self.reflected_sequence(span, tags_only, context));
        }
        let mut entries = BTreeMap::new();
        for &id in items {
            let StmtKind::Type(declaration) = &source.stmt(id).value.kind else {
                continue;
            };
            if declaration.name.value != name {
                continue;
            }
            if declaration.rep_vis.is_sealed() {
                return Err(Diagnostic::error(
                    Code::E0308,
                    span,
                    "sum representation is sealed",
                ));
            }
            let TypeDefinition::Sum(variants) = &declaration.definition else {
                break;
            };
            if !declaration.generics.is_empty()
                || declaration.body_span.is_some_and(|body| {
                    source.macro_insertions().iter().any(|insertion| {
                        insertion.opening.start >= body.start && insertion.opening.end <= body.end
                    })
                })
            {
                return Ok(self.reflected_sequence(span, tags_only, context));
            }
            for variant in variants {
                let Variant::Constructor {
                    name,
                    payload,
                    result: None,
                    ..
                } = variant
                else {
                    return Ok(self.reflected_sequence(span, tags_only, context));
                };
                self.spend(name.span, 1)?;
                let tag: Rc<str> = name.value.as_str().into();
                let entry = if tags_only {
                    Value::String(tag.clone(), None)
                } else {
                    Value::Variant {
                        tag: tag.clone(),
                        arity: payload.as_ref().map_or(0, Vec::len),
                    }
                };
                if entries.insert(tag, entry).is_some() {
                    return Err(Diagnostic::error(
                        Code::E0210,
                        name.span,
                        "duplicate variant",
                    ));
                }
            }
            return Ok(Value::Sequence(entries.into_values().collect()));
        }
        Ok(self.reflected_sequence(span, tags_only, context))
    }
}
