//! Bidirectional constraints for the finite set of template positions.
//! This pass does not run a generator. In particular, a zero-length fold
//! must meet exactly the same signature constraints as a nonempty fold.
use super::{Environment, Evaluator, Result, Value, result_position};
use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};
use lang_syntax::{
    lexer::{Kind, Kw},
    macro_syntax::{
        InputKind, InputType, MacroDefinition, MacroExpression, MacroParameterType, MacroPosition,
        TokenGroup, TokenTree,
    },
    syntax::{Argument, Ast, Expr, ExprId, Pattern, StmtKind, Type, TypeId},
};
use std::collections::BTreeMap;

const EXPRESSION: usize = 0;
const STATEMENTS: usize = 1;
const MATCH_ARMS: usize = 2;
const VARIANTS: usize = 3;
const FOREIGN_FUNCTIONS: usize = 4;
const DECLARATIONS: usize = 5;
const RECORD_FIELDS: usize = 6;
const RECORD_VALUES: usize = 7;
const TUPLE_TYPES: usize = 8;
const TUPLE_VALUES: usize = 9;
const SINGLE_TYPE: usize = 10;
const SINGLE_PATTERN: usize = 11;

fn category(position: MacroPosition) -> usize {
    match position {
        MacroPosition::MatchArms => MATCH_ARMS,
        MacroPosition::Variants => VARIANTS,
        MacroPosition::ForeignFunctions => FOREIGN_FUNCTIONS,
        MacroPosition::Statements => STATEMENTS,
        MacroPosition::Declarations => DECLARATIONS,
        MacroPosition::RecordFields => RECORD_FIELDS,
        MacroPosition::RecordValues => RECORD_VALUES,
        MacroPosition::TupleTypes => TUPLE_TYPES,
        MacroPosition::TupleValues => TUPLE_VALUES,
        MacroPosition::Type => SINGLE_TYPE,
        MacroPosition::Pattern => SINGLE_PATTERN,
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Variable(usize);

#[derive(Clone, Copy)]
enum Binding {
    Data,
    Input(InputKind, TypeId),
    Code(Variable),
    Generator(Variable, Span),
}

type Scope = BTreeMap<String, Binding>;

struct Shape {
    allowed: lang_syntax::macro_syntax::TemplateConstraint,
    // The definition-site guard must prove the operation independently
    // of which actual arguments happen to be supplied at this invocation.
    parameter: Option<(Span, bool)>,
    needs_sequence: bool,
}

impl Shape {
    fn any() -> Self {
        Self {
            allowed: [true; lang_syntax::macro_syntax::TEMPLATE_SHAPES.len()],
            parameter: None,
            needs_sequence: false,
        }
    }

    fn single(index: usize) -> Self {
        Self {
            allowed: std::array::from_fn(|i| i == index),
            ..Self::any()
        }
    }

    fn bounded(file: &super::File, parameter: &lang_syntax::syntax::GenericParam) -> Self {
        let mut shape = Shape::any();
        for &bound in &parameter.bound {
            let guard = file.origin(file.ast.ty(bound).span).authored;
            if let Some(facts) = file.template_constraints.get(&guard) {
                for (accepted, permitted) in shape.allowed.iter_mut().zip(facts) {
                    *accepted &= *permitted;
                }
            }
        }
        shape
    }

    fn is_sequence(&self) -> bool {
        self.allowed
            .iter()
            .zip(Self::sequence().allowed)
            .all(|(admitted, sequence)| !admitted || sequence)
    }

    fn sequence() -> Self {
        Self {
            allowed: lang_syntax::macro_syntax::TEMPLATE_SHAPES
                .map(|(_, minimum, append)| minimum == 0 && append),
            needs_sequence: true,
            ..Self::any()
        }
    }
}

/// A generic result may occupy a list slot only if its own declaration
/// proves it belongs to a sequence category, independently of use sites.
pub(in crate::expansion) fn returns_sequence(
    file: &super::File,
    definition: &MacroDefinition,
) -> bool {
    let Type::Named(path) = &file.ast.ty(definition.result).value else {
        return false;
    };
    let [segment] = path.segments.as_slice() else {
        return false;
    };
    definition
        .generics
        .iter()
        .find(|param| param.name.value == segment.name.value)
        .is_some_and(|parameter| Shape::bounded(file, parameter).is_sequence())
}

#[derive(Default)]
struct Constraints {
    entries: Vec<(Variable, Shape)>,
}

impl Constraints {
    fn variable(&mut self, shape: Shape) -> Variable {
        let variable = Variable(self.entries.len());
        self.entries.push((variable, shape));
        variable
    }

    fn root(&self, mut variable: Variable) -> Variable {
        while let Some(&(parent, _)) = self.entries.get(variable.0) {
            if parent == variable {
                break;
            }
            variable = parent;
        }
        variable
    }

    fn merge(&mut self, first: Variable, second: Variable, span: Span) -> Result<Variable> {
        let first = self.root(first);
        let second = self.root(second);
        if first == second {
            return Ok(first);
        }
        let (keep, discard) = if first.0 < second.0 {
            (first, second)
        } else {
            (second, first)
        };
        let (head, tail) = self.entries.split_at_mut(discard.0);
        let (_, target) = head
            .get_mut(keep.0)
            .unwrap_or_else(|| lang_source::ice!("missing shape"));
        let (parent, source) = tail
            .first_mut()
            .unwrap_or_else(|| lang_source::ice!("missing shape"));
        if let (Some((left, _)), Some((right, _))) = (target.parameter, source.parameter)
            && left != right
        {
            return Err(Diagnostic::error(
                Code::E0301,
                span,
                "distinct generic fragments do not have a shared member type",
            ));
        }
        target.parameter = target.parameter.or(source.parameter);
        target.needs_sequence |= source.needs_sequence;
        if target.needs_sequence
            && let Some((declaration, false)) = target.parameter
        {
            return Err(Diagnostic::error(
                Code::E0365,
                span,
                "empty and concatenated fragments require a sequence constraint",
            )
            .with_label(declaration, "this parameter also admits a single fragment"));
        }
        for (allowed, other) in target.allowed.iter_mut().zip(source.allowed) {
            *allowed &= other;
        }
        if !target.allowed.iter().any(|&valid| valid) {
            return Err(Diagnostic::error(
                Code::E0301,
                span,
                "incompatible macro fragment positions",
            ));
        }
        *parent = keep;
        Ok(keep)
    }
}

struct Check<'a, 'file> {
    evaluator: &'a Evaluator<'file>,
    constraints: Constraints,
    inputs: BTreeMap<Span, Vec<InputType>>,
}

impl Evaluator<'_> {
    pub(super) fn check_block(&mut self, block: ExprId) -> Result<()> {
        let tree = std::sync::Arc::clone(&self.file.ast);
        let shape = self
            .position
            .map_or_else(|| Shape::single(EXPRESSION), |p| Shape::single(category(p)));
        let mut check = Check {
            evaluator: self,
            constraints: Constraints::default(),
            inputs: BTreeMap::new(),
        };
        let expected = check.constraints.variable(shape);
        if let Binding::Code(actual) = check.expression(&tree, block, &mut Scope::new())? {
            check
                .constraints
                .merge(expected, actual, tree.expr(block).span)?;
        }
        Ok(())
    }

    pub(super) fn check_shapes(
        &self,
        definition: &MacroDefinition,
        tree: &Ast,
        body: ExprId,
        environment: &Environment,
    ) -> Result<()> {
        let mut check = Check {
            evaluator: self,
            constraints: Constraints::default(),
            inputs: BTreeMap::new(),
        };
        let (output, mut scope) = check.signature(definition, true)?;
        if self.active.is_empty() {
            let position = self.position.map_or_else(
                || Shape::single(EXPRESSION),
                |position| {
                    let mut result = Shape::single(category(position));
                    result.needs_sequence = result.is_sequence();
                    result
                },
            );
            let target = check.constraints.variable(position);
            check
                .constraints
                .merge(target, output, definition.name.span)?;
        }
        let expression = check.expression(tree, body, &mut scope)?;
        if let Binding::Code(actual) = expression {
            check
                .constraints
                .merge(output, actual, tree.expr(body).span)?;
        }
        // Validate callback shape even when a fold's iterable has no elements.
        for parameter in &definition.parameters {
            let Some(&Binding::Generator(result, declared)) = scope.get(&parameter.name.value)
            else {
                continue;
            };
            let Some(value) = environment.get(&parameter.name.value) else {
                continue;
            };
            let actual = match value {
                Value::Generator(generator) => {
                    let mut captures = Scope::new();
                    if let Some(inputs) = check.inputs.get(&declared) {
                        for (name, input) in generator.parameters.iter().zip(inputs) {
                            captures.insert(name.clone(), Binding::Input(input.kind, input.ty));
                        }
                    }
                    match check.expression(&generator.tree, generator.body, &mut captures)? {
                        Binding::Code(output) => output,
                        _ => {
                            let err_span = generator.tree.expr(generator.body).span;
                            return Err(Diagnostic::error(
                                Code::E0301,
                                err_span,
                                "a generator must return a template",
                            ));
                        }
                    }
                }
                Value::NamedGenerator(named) => {
                    check.signature(self.resolve(&named.path)?, false)?.0
                }
                _ => continue,
            };
            check
                .constraints
                .merge(result, actual, parameter.name.span)?;
        }
        Ok(())
    }
}

impl Check<'_, '_> {
    fn signature(
        &mut self,
        definition: &MacroDefinition,
        rigid: bool,
    ) -> Result<(Variable, Scope)> {
        let file = self.evaluator.file;
        let mut generics = BTreeMap::new();
        for parameter in &definition.generics {
            let mut shape = Shape::bounded(file, parameter);
            if !shape.allowed.iter().any(|&permitted| permitted) {
                return Err(Diagnostic::error(
                    Code::E0365,
                    parameter.name.span,
                    "the fragment bound admits no positions",
                ));
            }
            if rigid {
                let closed = shape.is_sequence();
                shape.parameter = Some((parameter.name.span, closed));
            }
            let variable = self.constraints.variable(shape);
            generics.insert(parameter.name.value.as_str(), variable);
        }
        let result = self.declared(&file.ast, definition.result, &generics);
        let mut scope = Scope::new();
        for parameter in &definition.parameters {
            let binding = match &parameter.ty {
                ty if super::super::contracts::data_callback(file, definition, ty).is_some() => {
                    Binding::Data
                }
                MacroParameterType::Generator { result, inputs, .. } => {
                    self.inputs.insert(parameter.name.span, inputs.clone());
                    Binding::Generator(
                        self.declared(&file.ast, *result, &generics),
                        parameter.name.span,
                    )
                }
                MacroParameterType::Input(input) => Binding::Input(input.kind, input.ty),
            };
            scope.insert(parameter.name.value.clone(), binding);
        }
        Ok((result, scope))
    }

    fn declared(
        &mut self,
        tree: &Ast,
        ty: TypeId,
        generics: &BTreeMap<&str, Variable>,
    ) -> Variable {
        let mut shape = Shape::single(EXPRESSION);
        if let Type::Named(path) = &tree.ty(ty).value {
            if let [segment] = path.segments.as_slice()
                && let Some(&variable) = generics.get(segment.name.value.as_str())
            {
                return variable;
            }
            if let Some(position) = result_position(tree, ty) {
                shape = Shape::single(category(position));
            }
        }
        self.constraints.variable(shape)
    }

    fn expression(&mut self, tree: &Ast, expression: ExprId, scope: &mut Scope) -> Result<Binding> {
        let node = tree.expr(expression);
        let span = node.span;
        match &node.value {
            Expr::Block { statements, .. } => {
                let mut local = scope.clone();
                let mut tail = Binding::Data;
                for &statement in statements {
                    match &tree.stmt(statement).value.kind {
                        StmtKind::Binding(binding) => {
                            if let Some(value) = binding.value {
                                let result = self.expression(tree, value, &mut local)?;
                                if let Binding::Code(actual) = result
                                    && let Some(ty) = binding.ty
                                {
                                    let declared = self.declared(tree, ty, &BTreeMap::new());
                                    self.constraints.merge(declared, actual, tree.ty(ty).span)?;
                                }
                                bind(tree, binding.pattern, result, &mut local);
                            }
                        }
                        StmtKind::Expr(value) => {
                            tail = self.expression(tree, *value, &mut local)?;
                        }
                        _ => {}
                    }
                }
                Ok(tail)
            }
            Expr::Macro(expression) => match expression.as_ref() {
                MacroExpression::Template(group) => self.template(group, scope).map(Binding::Code),
                _ => Ok(Binding::Data),
            },
            Expr::Path(path) => {
                if let [segment] = path.segments.as_slice() {
                    return Ok(scope
                        .get(&segment.name.value)
                        .copied()
                        .unwrap_or(Binding::Data));
                }
                Ok(Binding::Data)
            }
            Expr::If {
                yes, no: Some(no), ..
            } => {
                let yes = self.expression(tree, *yes, scope)?;
                let no = self.expression(tree, *no, scope)?;
                match (yes, no) {
                    (Binding::Code(left), Binding::Code(right)) => {
                        Ok(Binding::Code(self.constraints.merge(left, right, span)?))
                    }
                    _ => Ok(Binding::Data),
                }
            }
            Expr::Per {
                state: Some(state),
                source,
                body,
                pattern,
                ..
            } => {
                let initial = self.expression(tree, state.value, scope)?;
                let mut local = scope.clone();
                bind(tree, state.pattern, initial, &mut local);
                let element = match self.expression(tree, *source, scope)? {
                    Binding::Input(InputKind::Static, ty) => {
                        match self.evaluator.file.ast.ty(ty).value {
                            Type::Array(_, element) => Binding::Input(InputKind::Static, element),
                            _ => Binding::Data,
                        }
                    }
                    _ => Binding::Data,
                };
                bind(tree, *pattern, element, &mut local);
                let result = self.expression(tree, *body, &mut local)?;
                match (initial, result) {
                    (Binding::Code(left), Binding::Code(right)) => {
                        Ok(Binding::Code(self.constraints.merge(left, right, span)?))
                    }
                    (Binding::Code(_), _) | (_, Binding::Code(_)) => Err(Diagnostic::error(
                        Code::E0301,
                        span,
                        "fold state must preserve its fragment position",
                    )),
                    _ => Ok(Binding::Data),
                }
            }
            Expr::Pipeline { value, target, .. } => {
                let first = self.expression(tree, *value, scope)?;
                let (callee, args) = match &tree.expr(*target).value {
                    Expr::Call { callee, args } => (*callee, args.as_slice()),
                    _ => (*target, &[][..]),
                };
                self.call(tree, callee, args, Some(first), scope)
            }
            Expr::Call { callee, args } => self.call(tree, *callee, args, None, scope),
            _ => Ok(Binding::Data),
        }
    }

    fn call(
        &mut self,
        tree: &Ast,
        callee: ExprId,
        arguments: &[Argument],
        first: Option<Binding>,
        scope: &mut Scope,
    ) -> Result<Binding> {
        let Expr::Path(path) = &tree.expr(callee).value else {
            return Ok(Binding::Data);
        };
        if let Some(operation) =
            super::bit_operations::parse(tree, path, arguments, first.is_some())?
        {
            use super::bit_operations::Operation;
            let result = self.constraints.variable(Shape::single(EXPRESSION));
            match operation {
                Operation::Input(value) => {
                    if !matches!(
                        self.expression(tree, value, scope)?,
                        Binding::Input(InputKind::Value, _)
                    ) {
                        return Err(Diagnostic::error(
                            Code::E0301,
                            tree.expr(value).span,
                            "expected a strict macro input",
                        ));
                    }
                }
                Operation::Lookup(site, key) => {
                    self.expression(tree, site, scope)?;
                    self.expression(tree, key, scope)?;
                }
                Operation::Binary(_, left, right) => {
                    for operand in [left, right] {
                        if let Binding::Code(fragment) = self.expression(tree, operand, scope)? {
                            self.constraints
                                .merge(result, fragment, tree.expr(operand).span)?;
                        }
                    }
                }
            }
            return Ok(Binding::Code(result));
        }
        if let [segment] = path.segments.as_slice()
            && let Some(&Binding::Generator(result, declared)) = scope.get(&segment.name.value)
        {
            let mut values: Vec<_> = first.into_iter().collect();
            for argument in arguments {
                values.push(self.expression(tree, argument.value, scope)?);
            }
            let Some(inputs) = self.inputs.get(&declared) else {
                return Err(Diagnostic::error(
                    Code::E0301,
                    path.span,
                    "missing generator signature",
                ));
            };
            if inputs.len() != values.len() {
                return Err(Diagnostic::error(
                    Code::E0314,
                    path.span,
                    "wrong number of generator arguments",
                ));
            }
            for (input, value) in inputs.iter().zip(values) {
                let valid = match value {
                    Binding::Input(kind, ty) => {
                        input.kind == kind && self.evaluator.compatible_type(ty, input.ty)
                    }
                    Binding::Data => input.kind == InputKind::Static,
                    _ => false,
                };
                if !valid {
                    return Err(Diagnostic::error(
                        Code::E0301,
                        path.span,
                        "generator input has the wrong stage or type",
                    ));
                }
            }
            return Ok(Binding::Code(result));
        }
        let Ok(definition) = self.evaluator.resolve(path) else {
            return Ok(Binding::Data);
        };
        let (result, bindings) = self.signature(definition, false)?;
        // A typed sequence keeps its element contract through a call even
        // when iteration produces no values for the evaluator to inspect.
        let mut supplied_types = super::TypeBindings::new();
        let values = first.into_iter().chain(arguments.iter().map(|argument| {
            if let Expr::Path(path) = &tree.expr(argument.value).value
                && let [name] = path.segments.as_slice()
                && let Some(binding) = scope.get(&name.name.value)
            {
                return *binding;
            }
            Binding::Data
        }));
        for (parameter, supplied) in definition.parameters.iter().zip(values) {
            if let (MacroParameterType::Input(input), Binding::Input(kind, ty)) =
                (&parameter.ty, supplied)
                && input.kind == kind
                && !definition.generics.is_empty()
            {
                self.evaluator.match_callback_type(
                    input.ty,
                    ty,
                    &mut supplied_types,
                    &super::TypeBindings::new(),
                );
            }
        }
        // Join a callback with the result variable of this particular call.
        // The enclosing list may constrain that variable only after a let.
        for (parameter, argument) in definition
            .parameters
            .iter()
            .skip(usize::from(first.is_some()))
            .zip(arguments)
        {
            let Some(&Binding::Generator(expected, _)) = bindings.get(&parameter.name.value) else {
                continue;
            };
            let actual = match &tree.expr(argument.value).value {
                Expr::Closure { body, .. } => self.expression(tree, *body, &mut scope.clone())?,
                Expr::Path(name) => {
                    if let [segment] = name.segments.as_slice()
                        && let Some(&Binding::Generator(output, _)) = scope.get(&segment.name.value)
                    {
                        Binding::Code(output)
                    } else if let Ok(definition) = self.evaluator.resolve(name) {
                        if !supplied_types.is_empty()
                            && let MacroParameterType::Generator { inputs, result, .. } =
                                &parameter.ty
                            && !self.evaluator.match_callback(
                                definition,
                                &mut super::TypeBindings::new(),
                                inputs,
                                *result,
                                &supplied_types,
                            )
                        {
                            return Err(Diagnostic::error(
                                Code::E0301,
                                name.span,
                                "generator does not match the supplied input types",
                            ));
                        }
                        Binding::Code(self.signature(definition, false)?.0)
                    } else {
                        Binding::Data
                    }
                }
                _ => Binding::Data,
            };
            if let Binding::Code(actual) = actual {
                self.constraints
                    .merge(expected, actual, tree.expr(argument.value).span)?;
            }
        }
        Ok(Binding::Code(result))
    }

    fn template(&mut self, group: &TokenGroup, scope: &Scope) -> Result<Variable> {
        let mut content = group.content.as_slice();
        let mut links = Vec::new();
        let mut has_content = false;
        let mut matching = false;
        let mut declaration = false;
        let mut arrow = false;
        let mut first = None;
        while let Some((node, rest)) = content.split_first() {
            if let TokenTree::Token(token) = node {
                if matches!(token.kind, Kind::Newline | Kind::Semi) {
                    content = rest;
                    continue;
                }
                if token.kind == Kind::Keyword(Kw::Quote)
                    && let [TokenTree::Group(insertion), tail @ ..] = rest
                    && insertion.open.kind == Kind::LBracket
                    && let [TokenTree::Token(name)] = insertion.content.as_slice()
                    && let Some(&Binding::Code(variable)) =
                        scope.get(name.text(self.evaluator.file.source()))
                {
                    links.push(variable);
                    content = tail;
                    continue;
                }
                first.get_or_insert(token.kind);
                matching |= token.kind == Kind::Keyword(Kw::Match);
                declaration |= token.kind == Kind::Keyword(Kw::Fn);
                arrow |= token.kind == Kind::Arrow;
            } else if let TokenTree::Group(body) = node
                && matching
                && body.open.kind == Kind::LBrace
            {
                let arms = self.template(body, scope)?;
                let expected = self.constraints.variable(Shape::single(MATCH_ARMS));
                self.constraints.merge(expected, arms, body.span())?;
                matching = false;
            }
            has_content = true;
            content = rest;
        }
        let span = group.span();
        if !has_content {
            let Some((&first, rest)) = links.split_first() else {
                return Ok(self.constraints.variable(Shape::sequence()));
            };
            if rest.is_empty() {
                return Ok(first);
            }
            // A declaration followed by an expression is a normal block.
            let root = self.constraints.root(first);
            if self
                .constraints
                .entries
                .get(root.0)
                .is_some_and(|(_, shape)| shape.allowed == Shape::single(STATEMENTS).allowed)
            {
                return Ok(self.constraints.variable(Shape::single(EXPRESSION)));
            }
            let combined = self.constraints.variable(Shape::sequence());
            for link in links {
                self.constraints.merge(combined, link, span)?;
            }
            return Ok(combined);
        }
        let shape = if first == Some(Kind::Keyword(Kw::Let)) {
            // A template can start with statements and still produce the
            // block's tail expression. Let the ordinary parser determine
            // whether there is a tail, including a final code insertion.
            let mut shape = Shape::single(STATEMENTS);
            if let Ok(tree) =
                lang_syntax::parser::parse_macro_group(self.evaluator.file.source(), group)
                && let [statement] = tree.items.as_slice()
                && let StmtKind::Expr(block) = tree.stmt(*statement).value.kind
                && let Expr::Block { statements, .. } = &tree.expr(block).value
                && let Some(last) = statements.last()
                && matches!(tree.stmt(*last).value.kind, StmtKind::Expr(_))
            {
                shape.allowed[EXPRESSION] = true;
            }
            shape
        } else if declaration {
            let mut shape = Shape::single(FOREIGN_FUNCTIONS);
            shape.allowed[DECLARATIONS] = true;
            shape.allowed[SINGLE_TYPE] = true;
            shape.allowed[TUPLE_TYPES] = true;
            shape.allowed[RECORD_FIELDS] = true;
            shape
        } else if arrow && first != Some(Kind::Backslash) {
            Shape::single(MATCH_ARMS)
        } else if matches!(
            first,
            Some(Kind::Int | Kind::Bool | Kind::RawString | Kind::Float)
        ) || first == Some(Kind::Keyword(Kw::Match))
        {
            let mut shape = Shape::single(EXPRESSION);
            shape.allowed[TUPLE_VALUES] = true;
            shape.allowed[TUPLE_TYPES] = true;
            shape.allowed[SINGLE_TYPE] = true;
            shape.allowed[SINGLE_PATTERN] = true;
            shape
        } else {
            Shape::any()
        };
        Ok(self.constraints.variable(shape))
    }
}

fn bind(tree: &Ast, pattern: lang_syntax::syntax::PatternId, value: Binding, scope: &mut Scope) {
    if let Pattern::Binding(_, name) = &tree.pattern(pattern).value {
        scope.insert(name.value.clone(), value);
    }
}
