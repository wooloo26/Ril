//! Template construction uses the normal Ril parser with original token
//! coordinates. Runtime inputs are references to the strict slots established
//! by the caller. They cannot participate in static decisions.
pub(super) mod bit_operations;
mod call;
mod data;
mod deferred;
mod evaluate;
mod fragments;
mod matching;
mod shapes;
mod signatures;
mod views;
pub(super) use shapes::returns_sequence;

use super::{File, MacroCall, MacroDefinition, Origin, Writer};
use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};
use lang_syntax::{
    lexer::{Kind, Token},
    macro_syntax::{InputKind, InputType, MacroParameterType, MacroPosition, TokenGroup},
    parser,
    syntax::{Ast, ExprId, Mode, Path, StmtKind, Type, TypeId},
};
use std::{
    collections::{BTreeMap, BTreeSet},
    rc::Rc,
    sync::Arc,
};

type Environment = BTreeMap<String, Value>;
type Result<T> = std::result::Result<T, Diagnostic>;
type TypeBindings = BTreeMap<String, TypeBinding>;

#[derive(Clone)]
struct TypeBinding {
    tree: Arc<Ast>,
    ty: TypeId,
    span: Span,
}

struct Invocation {
    span: Span,
    context: usize,
    types: TypeBindings,
}

#[derive(Clone)]
enum Value {
    String(Rc<str>, Option<Span>),
    Record(Rc<BTreeMap<String, Value>>),
    Observed(ExprId),
    View(Rc<Value>),
    Body(Rc<TokenGroup>),
    Call(Rc<call::Call>),
    Captured {
        expression: Span,
        binding: Span,
        context: usize,
        quoted: bool,
    },
    Quoted {
        expression: ExprId,
        ty: TypeId,
    },
    Integer(num_bigint::BigInt),
    Boolean(bool),
    Sequence(Rc<[Value]>),
    Tuple(Rc<[Value]>),
    DeferredSequence(usize),
    Deferred(usize),
    DeferredIdentifier(usize),
    Variant {
        tag: Rc<str>,
        arity: usize,
    },
    Type(Span),
    InferredType(Span, usize),
    Slot {
        expression: ExprId,
        name: Span,
        context: usize,
        ty: TypeId,
    },
    Identifier {
        kind: Kind,
        spelling: Rc<str>,
        context: usize,
        explicit: bool,
    },
    Generator(Rc<Generator>),
    NamedGenerator(Rc<NamedGenerator>),
    StaticFunction(Rc<StaticFunction>),
    Fragment(usize),
}

struct StaticFunction {
    path: Path,
    inputs: Vec<InputType>,
    result: TypeId,
}

#[derive(Clone)]
struct NamedGenerator {
    path: Path,
    types: TypeBindings,
}

#[derive(Clone)]
struct Generator {
    tree: Arc<Ast>,
    parameters: Vec<String>,
    body: ExprId,
    captures: Environment,
    signature: Option<(Vec<InputType>, TypeId)>,
    returns_data: bool,
}

struct Evaluator<'a> {
    file: &'a File,
    generated: Origin,
    site: Span,
    position: Option<MacroPosition>,
    remaining: &'a mut u64,
    next_context: &'a mut usize,
    parsed: BTreeMap<Span, (Arc<Ast>, ExprId)>,
    active: Vec<Invocation>,
    fragments: Vec<Vec<fragments::Piece>>,
    observed_fragments: BTreeMap<usize, Value>,
    reserved_names: Option<BTreeSet<&'a str>>,
    explicit_names: BTreeSet<Span>,
    domain_inputs: Vec<super::body::Input>,
    static_helpers: BTreeMap<Span, Path>,
}

#[allow(clippy::too_many_arguments)]
pub(super) fn expand(
    writer: &mut Writer,
    file: &File,
    call: &MacroCall,
    definition: &MacroDefinition,
    position: Option<MacroPosition>,
    generated: Origin,
    remaining: &mut u64,
    context: &mut usize,
) -> Result<()> {
    let mut evaluator = Evaluator {
        file,
        site: call.path.span,
        generated,
        position,
        remaining,
        next_context: context,
        parsed: BTreeMap::new(),
        active: Vec::new(),
        fragments: Vec::new(),
        observed_fragments: BTreeMap::new(),
        reserved_names: None,
        explicit_names: BTreeSet::new(),
        domain_inputs: Vec::new(),
        static_helpers: BTreeMap::new(),
    };
    let expected = result_position(&file.ast, definition.result);
    if expected != position && !evaluator.generic_parameter(definition.result) {
        return Err(Diagnostic::error(
            Code::E0301,
            call.path.span,
            "macro output does not match the insertion position",
        )
        .with_label(definition.name.span, "declared here"));
    }
    let mut environment = Environment::new();
    let types = evaluator.bind_types(&file.ast, &call.path, definition, &mut environment)?;
    let mut table = None;
    if super::body::open_call(file, definition) {
        if position.is_some_and(|position| position != MacroPosition::Statements) {
            return Err(error(
                call.path.span,
                "open arguments need a value or statement context",
            ));
        }
        let parameter = definition
            .parameters
            .first()
            .ok_or_else(|| error(call.path.span, "missing call parameter"))?;
        let open = call::Call::bind(&mut evaluator, call)?;
        environment.insert(parameter.name.value.clone(), Value::Call(Rc::clone(&open)));
        table = Some(open);
    } else if let Some(body) = &call.body {
        let parameter = definition
            .parameters
            .last()
            .ok_or_else(|| error(body.span(), "unexpected domain body"))?;
        environment.insert(
            parameter.name.value.clone(),
            evaluator.body_view(parameter, body)?,
        );
    }
    let arguments = if table.is_some() {
        Vec::new()
    } else {
        super::arguments(definition, call, call.body.is_some())?
    };
    for (parameter, input) in arguments {
        let span = file.ast.expr(input.argument.value).span;
        let quotation =
            matches!(&parameter.ty, MacroParameterType::Input(ty) if ty.kind == InputKind::Quote);
        if input.argument.mode != Mode::Plain || input.quote.is_some() != quotation {
            return Err(Diagnostic::error(
                Code::E0405,
                span,
                "macro argument mode does not match the parameter",
            ));
        }
        let data_callback =
            super::contracts::data_callback(file, definition, &parameter.ty).is_some();
        let mut value = match &parameter.ty {
            MacroParameterType::Generator { inputs, result, .. }
                if data_callback
                    && let lang_syntax::syntax::Expr::Path(path) =
                        &file.ast.expr(input.argument.value).value =>
            {
                Value::StaticFunction(Rc::new(StaticFunction {
                    path: path.clone(),
                    inputs: inputs.clone(),
                    result: *result,
                }))
            }
            MacroParameterType::Input(ty) if ty.kind == InputKind::Value => {
                if position.is_some_and(|position| position != MacroPosition::Statements) {
                    return Err(error(span, "a list generator requires static inputs"));
                }
                Value::Slot {
                    expression: input.argument.value,
                    name: parameter.name.span,
                    context: generated.context,
                    ty: ty.ty,
                }
            }
            MacroParameterType::Input(ty) if ty.kind == InputKind::Quote => {
                if position.is_some_and(|position| position != MacroPosition::Statements) {
                    return Err(error(
                        span,
                        "a quoted expression requires a lexical input scope",
                    ));
                }
                Value::Quoted {
                    expression: input.argument.value,
                    ty: ty.ty,
                }
            }
            MacroParameterType::Input(ty) if ty.kind == InputKind::Static => {
                if let Some(reference) = evaluator.static_parameter(span, ty.ty) {
                    reference
                } else {
                    evaluator
                        .evaluate(
                            &file.ast,
                            input.argument.value,
                            &Environment::new(),
                            generated.context,
                        )
                        .map_err(|issue| {
                            if issue.code == Some(Code::E0204)
                                && matches!(
                                    file.ast.expr(input.argument.value).value,
                                    lang_syntax::syntax::Expr::Path(_)
                                )
                            {
                                Diagnostic::error(
                                    Code::E0814,
                                    span,
                                    "expected a statically known argument",
                                )
                            } else {
                                issue
                            }
                        })?
                }
            }
            _ => evaluator.evaluate(
                &file.ast,
                input.argument.value,
                &Environment::new(),
                generated.context,
            )?,
        };
        if data_callback && let Value::Generator(closure) = &mut value {
            Rc::make_mut(closure).returns_data = true;
        }
        evaluator.check_input(&parameter.ty, &mut value, &types, span)?;
        environment.insert(parameter.name.value.clone(), value);
    }
    let value = evaluator.invoke(definition, environment, types, generated.context)?;
    writer.static_helpers.append(&mut evaluator.static_helpers);
    let Value::Fragment(fragment) = value else {
        return Err(error(
            definition.body.span(),
            "expected a macro template result",
        ));
    };
    if position.is_none() {
        writer.punctuation(Kind::LBrace, generated);
    }
    if let Some(table) = table {
        table.write(writer, file, generated);
    }
    if position.is_none() {
        evaluator
            .domain_inputs
            .sort_by_key(|slot| slot.expression.start);
        for slot in &evaluator.domain_inputs {
            writer.macro_inputs.push(crate::MacroInput {
                name: Some(slot.name(file).to_owned()),
                span: file.origin(slot.expression).authored,
                mode: if slot.quoted {
                    crate::MacroInputMode::Quote
                } else {
                    crate::MacroInputMode::Strict
                },
            });
            slot.bind(writer, file, generated);
        }
    } else if !evaluator.domain_inputs.is_empty() {
        return Err(error(
            call.path.span,
            "runtime inputs require a value insertion",
        ));
    }
    if matches!(
        position,
        Some(MacroPosition::Declarations | MacroPosition::Statements)
    ) {
        evaluator.write_items(writer, fragment, call.path.span)?;
    } else if position == Some(MacroPosition::Pattern) {
        let mut pending = Writer::default();
        evaluator.write(&mut pending, fragment)?;
        pending.write_pattern(
            writer,
            file,
            call.path.span,
            &evaluator.explicit_names,
            generated,
        )?;
    } else {
        evaluator.write(writer, fragment)?;
    }
    if position.is_none() {
        writer.punctuation(Kind::RBrace, generated);
    }
    Ok(())
}

pub(super) fn result_position(tree: &Ast, result: TypeId) -> Option<MacroPosition> {
    tree.fragment_position(result)
}

fn error(span: Span, message: &str) -> Diagnostic {
    Diagnostic::error(Code::E0810, span, message)
}

impl Evaluator<'_> {
    fn spend(&mut self, span: Span, amount: usize) -> Result<()> {
        *self.remaining = self.remaining.checked_sub(amount as u64).ok_or_else(|| {
            let span = if span.file != self.file.id
                || self.file.origin(span).authored.file != self.file.id
            {
                self.site
            } else {
                span
            };
            Diagnostic::error(
                Code::E0811,
                span,
                "template evaluation exceeded the expansion budget",
            )
        })?;
        Ok(())
    }

    fn fresh_context(&mut self, span: Span) -> Result<usize> {
        self.spend(span, 1)?;
        *self.next_context = self
            .next_context
            .checked_add(1)
            .ok_or_else(|| Diagnostic::error(Code::E0811, span, "macro scope budget exhausted"))?;
        Ok(*self.next_context)
    }

    fn parse(&mut self, span: Span) -> Result<(Arc<Ast>, ExprId)> {
        if let Some(result) = self.parsed.get(&span) {
            return Ok(result.clone());
        }
        let mut tokens = self.file.tokens_in(span).to_vec();
        tokens.push(Token {
            kind: Kind::Eof,
            span: Span::new(span.file, span.end, span.end),
            tight_left: false,
        });
        let tree = Arc::new(parser::parse_macro_computation(
            self.file.source(),
            &tokens,
        )?);
        let [item] = tree.items.as_slice() else {
            return Err(error(span, "expected one expression"));
        };
        let StmtKind::Expr(expression) = tree.stmt(*item).value.kind else {
            return Err(error(span, "expected an expression"));
        };
        self.parsed.insert(span, (Arc::clone(&tree), expression));
        Ok((tree, expression))
    }

    fn invoke(
        &mut self,
        definition: &MacroDefinition,
        environment: Environment,
        types: TypeBindings,
        context: usize,
    ) -> Result<Value> {
        let span = definition.body.span();
        if self.active.iter().any(|frame| frame.span == span) {
            return Err(Diagnostic::error(
                Code::E0811,
                span,
                "recursive template computation",
            ));
        }
        if self.active.len() >= 96 {
            return Err(Diagnostic::error(
                Code::E0811,
                span,
                "template computation nesting limit exceeded",
            ));
        }
        let computation = if definition.is_template {
            if matches!(result_position(&self.file.ast,definition.result),Some(MacroPosition::Type|MacroPosition::Pattern))
                && definition.body.content.iter().all(|item|matches!(item,lang_syntax::macro_syntax::TokenTree::Token(token) if token.kind==Kind::Newline)) {
                return Err(Diagnostic::error(Code::E0301,span,"expected one complete template element"));
            }
            None
        } else {
            let (tree, expression) = self.parse(span)?;
            self.check_shapes(definition, &tree, expression, &environment)?;
            Some((tree, expression))
        };
        self.active.push(Invocation {
            span,
            context,
            types,
        });
        let generated = if let Some((body, expression)) = computation {
            self.evaluate(&body, expression, &environment, context)
        } else {
            self.template(&definition.body, &environment, context)
        };
        let result = generated.and_then(|value| {
            self.finish_fragment(value, definition.result, self.active.len() > 1)
        });
        self.active.pop();
        result
    }

    fn bind_types(
        &self,
        tree: &Arc<Ast>,
        path: &Path,
        definition: &MacroDefinition,
        environment: &mut Environment,
    ) -> Result<TypeBindings> {
        let Some(segment) = path.segments.last() else {
            return Err(error(path.span, "missing macro path"));
        };
        if segment.arguments.is_empty() {
            if self.active.is_empty() {
                for parameter in &definition.generics {
                    environment.insert(
                        parameter.name.value.clone(),
                        Value::InferredType(parameter.name.span, self.generated.context),
                    );
                }
            }
            return Ok(TypeBindings::new());
        }
        if segment.arguments.len() != definition.generics.len() {
            return Err(Diagnostic::error(
                Code::E0314,
                path.span,
                "wrong number of macro type arguments",
            ));
        }
        let mut types = TypeBindings::new();
        for (parameter, argument) in definition.generics.iter().zip(&segment.arguments) {
            let id = argument
                .as_type_id()
                .ok_or_else(|| error(path.span, "expected a type argument"))?;
            let node = tree.ty(id);
            // A forwarded parameter still denotes its caller's type. Keep
            // the original arena and scope for reflection as well as output
            // signatures, including when both templates use the same name.
            let binding = if let Type::Named(argument) = &node.value
                && let [name] = argument.segments.as_slice()
                && name.arguments.is_empty()
                && let Some(frame) = self.active.iter().rev().find(|frame| {
                    frame.span.file == node.span.file
                        && frame.span.start <= node.span.start
                        && node.span.end <= frame.span.end
                })
                && let Some(bound) = frame.types.get(&name.name.value)
            {
                bound.clone()
            } else {
                TypeBinding {
                    tree: Arc::clone(tree),
                    ty: id,
                    span: node.span,
                }
            };
            environment.insert(parameter.name.value.clone(), Value::Type(binding.span));
            types.insert(parameter.name.value.clone(), binding);
        }
        Ok(types)
    }

    fn matches_input(
        &self,
        input: &InputType,
        value: &Value,
        bindings: Option<&TypeBindings>,
    ) -> bool {
        let compatible = |actual| {
            // Strict and quoted inputs come from the outer invocation. A
            // nested helper may independently bind the same parameter name.
            if actual == input.ty {
                return true;
            }
            let outer = self.active.first().map(|frame| &frame.types);
            let actual = self.bound_input(actual, outer);
            let expected = self.bound_input(input.ty, bindings);
            self.same_callback_type(&actual, &expected)
        };
        match input.kind {
            InputKind::Value => {
                matches!(value, Value::Slot { ty, .. } if compatible(*ty))
            }
            InputKind::Quote => match value {
                Value::Quoted { ty, .. } => compatible(*ty),
                Value::Fragment(index) => match self.observed_fragments.get(index) {
                    Some(Value::Slot { ty, .. } | Value::Quoted { ty, .. }) => compatible(*ty),
                    _ => true,
                },
                Value::Captured { quoted: true, .. } => true,
                _ => false,
            },
            InputKind::Static => self.matches_static(input.ty, value),
        }
    }

    fn bound_input(&self, ty: TypeId, bindings: Option<&TypeBindings>) -> TypeBinding {
        let tree = &self.file.ast;
        let node = tree.ty(ty);
        if let Some(bindings) = bindings
            && let Type::Named(path) = &node.value
            && let [name] = path.segments.as_slice()
            && let Some(binding) = bindings.get(&name.name.value)
            && self.generic_parameter(ty)
        {
            return binding.clone();
        }
        TypeBinding {
            tree: Arc::clone(tree),
            ty,
            span: node.span,
        }
    }

    fn compatible_type(&self, actual: TypeId, expected: TypeId) -> bool {
        if actual == expected || self.generic_parameter(expected) {
            return true;
        }
        if let Some(checker) = &self.file.static_evaluator
            && let Some(same) = checker.1.same_input(
                self.file,
                (&self.file.ast, actual),
                (&self.file.ast, expected),
            )
        {
            return same;
        }
        let tree = &self.file.ast;
        match (&tree.ty(actual).value,&tree.ty(expected).value) {
            (Type::Array(left,a),Type::Array(right,b)) if left.is_plain() && right.is_plain()=>self.compatible_type(*a,*b),
            (Type::Unit,Type::Unit)=>true,
            (Type::Named(a),Type::Named(b)) => a.segments.len()==b.segments.len() &&
                a.segments.iter().zip(&b.segments).all(|(x,y)|x.name.value==y.name.value
                && x.arguments.len()==y.arguments.len() && x.arguments.iter().zip(&y.arguments).all(|(left,right)|
                    matches!((left.as_type_id(),right.as_type_id()),(Some(a),Some(b)) if self.compatible_type(a,b)))),
            _ => false,
        }
    }

    fn generic_parameter(&self, ty: TypeId) -> bool {
        let node = self.file.ast.ty(ty);
        let Type::Named(path) = &node.value else {
            return false;
        };
        let [segment] = path.segments.as_slice() else {
            return false;
        };
        self.file.ast.statements().any(|statement| {
            matches!(&statement.value.kind, StmtKind::Macro(definition)
                if statement.span.start <= node.span.start && node.span.end <= statement.span.end
                && definition.generics.iter().any(|parameter| parameter.name.value == segment.name.value))
        })
    }

    fn matches_static(&self, ty: TypeId, value: &Value) -> bool {
        let node = self.file.ast.ty(ty);
        if matches!(&node.value,Type::Named(path) if path.segments.first().is_some_and(|segment|segment.name.value.starts_with(char::is_uppercase)))
            && !self.generic_parameter(ty)
            && let Some(checker) = &self.file.static_evaluator
            && let Some(data) = self.argument_contract(value)
            && let Some(valid) = checker.1.accepts_data(self.file, &self.file.ast, ty, &data)
        {
            return valid;
        }
        match (&node.value, value) {
            (Type::Record { fields, tail: None }, Value::Record(record)) => {
                fields.len() == record.len()
                    && fields.iter().all(|field| {
                        record
                            .get(&field.name.value)
                            .is_some_and(|value| self.matches_static(field.ty, value))
                    })
            }
            (Type::Tuple(types), Value::Tuple(values)) => {
                types.len() == values.len()
                    && types.iter().zip(values.iter()).all(|((mode, ty), value)| {
                        mode.is_plain() && self.matches_static(*ty, value)
                    })
            }
            (Type::Array(storage, _), Value::DeferredSequence(_)) => storage.is_plain(),
            (Type::Named(_), Value::Deferred(_)) => {
                self.generic_parameter(ty)
                    || matches!(
                        self.file.source_text().get(node.span.start..node.span.end),
                        Some("str" | "Meta::SumCase" | "bool" | "int")
                    )
            }
            (Type::Array(storage, element), Value::Sequence(items)) if storage.is_plain() => {
                items.iter().all(|item| self.matches_static(*element, item))
            }
            (Type::Named(path), _) => {
                let Some(name) = self.file.source_text().get(path.span.start..path.span.end) else {
                    return false;
                };
                match name {
                    "str" => matches!(value, Value::String(..)),
                    "bool" => matches!(value, Value::Boolean(_)),
                    "int" => matches!(value, Value::Integer(_)),
                    "Meta::SumCase" => matches!(value, Value::Variant { .. }),
                    "Macro::Body" => matches!(value, Value::Body(_)),
                    "Macro::Call" => matches!(value, Value::Call(_)),
                    "Macro::Text" => matches!(value, Value::String(..)),
                    _ => {
                        self.generic_parameter(ty)
                            && matches!(
                                value,
                                Value::String(..)
                                    | Value::Integer(_)
                                    | Value::Boolean(_)
                                    | Value::Variant { .. }
                                    | Value::Record(_)
                                    | Value::Tuple(_)
                                    | Value::Sequence(_)
                            )
                    }
                }
            }
            _ => false,
        }
    }

    fn check_input(
        &self,
        parameter: &MacroParameterType,
        value: &mut Value,
        types: &TypeBindings,
        span: Span,
    ) -> Result<()> {
        let valid = match (parameter, value) {
            (MacroParameterType::Input(input), value) => {
                self.matches_input(input, value, Some(types))
            }
            (MacroParameterType::Generator { inputs, result, .. }, Value::Generator(callback)) => {
                let valid = callback.parameters.len() == inputs.len()
                    && callback
                        .signature
                        .as_ref()
                        .is_none_or(|(previous, output)| {
                            self.forwarded_callback(
                                (previous, *output),
                                parameter,
                                types,
                                callback.returns_data,
                            )
                        });
                if valid {
                    Rc::make_mut(callback).signature = Some((inputs.clone(), *result));
                }
                valid
            }
            (MacroParameterType::Generator { .. }, Value::StaticFunction(function)) => {
                self.forwarded_callback((&function.inputs, function.result), parameter, types, true)
            }
            (
                MacroParameterType::Generator { inputs, result, .. },
                Value::NamedGenerator(generator),
            ) => {
                let definition = self.resolve(&generator.path)?;
                let actual = &mut Rc::make_mut(generator).types;
                self.match_callback(definition, actual, inputs, *result, types)
            }
            _ => false,
        };
        if valid {
            Ok(())
        } else {
            Err(Diagnostic::error(
                Code::E0301,
                span,
                "macro argument does not match the declared input mode",
            ))
        }
    }

    fn template(
        &mut self,
        group: &TokenGroup,
        environment: &Environment,
        context: usize,
    ) -> Result<Value> {
        let mut pieces = Vec::new();
        let expression = group.open.kind == Kind::LParen;
        if expression {
            pieces.push(fragments::Piece::Source(group.open, context));
        }
        self.render(&group.content, environment, context, &mut pieces)?;
        if expression {
            pieces.push(fragments::Piece::Source(group.close, context));
        }
        let id = self.fragments.len();
        self.fragments.push(pieces);
        if let [lang_syntax::macro_syntax::TokenTree::Token(name)] = group.content.as_slice()
            && let Some(value @ (Value::Slot { .. } | Value::Captured { .. })) =
                environment.get(name.text(self.file.source()))
        {
            self.observed_fragments.insert(id, value.clone());
        }
        Ok(Value::Fragment(id))
    }
}
