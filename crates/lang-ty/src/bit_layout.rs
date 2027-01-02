//! Data boundary between the host's bound integer expressions and `std/bit_layout`.
//! Ril owns both grammars, layout planning and the choice of output contract.
//! This module never evaluates host expressions or marks an operation as proved.

mod inputs;

pub use crate::domain_plan::{build as build_plan, checked as checked_plan};
pub use inputs::{InputWidth, Observation, observe, prepare_inputs};
pub use lang_hir::domain::Argument as Input;
use lang_hir::domain::strict_input;

use crate::{TypedProgram, Value, tir::TirBinaryOp};
use lang_source::{
    diag::{Code, Diagnostic},
    span::{SourceFile, Span},
    target::CompileTarget,
};
use lang_syntax::{
    lexer::{self, Kind},
    macro_syntax::TokenTree,
    syntax::{Literal, LiteralKind},
};
use num_bigint::{BigInt, Sign};

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Token {
    Word(String),
    Number(BigInt),
    Input(usize),
    Inputs(usize, usize),
    SeparatedInputs(String, usize, usize),
    Parentheses(Vec<Token>),
    Brackets(Vec<Token>),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct View {
    pub inputs: Vec<Input>,
    pub nodes: Vec<Token>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Plan {
    pub roots: Vec<Expression>,
    /// One exclusive upper bound per output, in layout order.
    pub limits: Vec<BigInt>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Computation {
    Fixed(Plan),
    Integer(Expression),
    Invalid(LayoutError),
}

/// Data returned by the planner. The host owns every source coordinate.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum LayoutError {
    Name(String),
    Slot(usize),
    Slice {
        low: BigInt,
        high: BigInt,
        width: BigInt,
    },
}

impl LayoutError {
    fn decode(value: Value, inputs: &[Input]) -> Option<Self> {
        let Value::Tag(kind, payload) = value else {
            return None;
        };
        match (kind.as_str(), payload.as_slice()) {
            ("InvalidSlice", [Value::Int(low), Value::Int(high), Value::Int(width)]) => {
                Some(Self::Slice {
                    low: low.clone(),
                    high: high.clone(),
                    width: width.clone(),
                })
            }
            ("UnboundedInput", [Value::Int(index)]) => {
                let index = usize::try_from(index).ok()?;
                let input = inputs.get(index)?;
                if let Some(name) = &input.name {
                    Some(Self::Name(name.clone()))
                } else {
                    Some(Self::Slot(
                        index.checked_sub(
                            inputs
                                .iter()
                                .take_while(|prior| prior.name.is_some())
                                .count(),
                        )?,
                    ))
                }
            }
            _ => None,
        }
    }

    pub(super) fn diagnostic(
        &self,
        source: &SourceFile,
        nodes: &[TokenTree],
        invocation: Span,
    ) -> Diagnostic {
        let message = match self {
            Self::Slice { low, high, width } => {
                format!("slice [{low}..{high}] outside {width}-bit field")
            }
            Self::Name(_) | Self::Slot(_) => "expected a bounded unsigned input".into(),
        };
        let mut pending: Vec<_> = nodes.iter().rev().collect();
        let mut slot = 0;
        let mut locations = Vec::new();
        while let Some(node) = pending.pop() {
            match node {
                TokenTree::Token(token) => {
                    if let Self::Name(name) = self
                        && token.text(source) == name
                    {
                        locations.push(token.span);
                    }
                }
                TokenTree::Group(group) if group.open.kind == Kind::LBrace => {
                    if *self == Self::Slot(slot) {
                        locations.push(group.span());
                    }
                    slot += 1;
                }
                TokenTree::Group(group) if group.open.kind == Kind::LBracket => {
                    let Self::Slice { low, high, width } = self else {
                        continue;
                    };
                    let mut numbers = group.content.iter().filter_map(|item| match item {
                        TokenTree::Token(token) if token.kind == Kind::Int => Some(*token),
                        _ => None,
                    });
                    if let (Some(first), Some(last)) = (numbers.next(), numbers.next())
                        && number(source, first).is_ok_and(|n| n == *low)
                        && number(source, last).is_ok_and(|n| n == *high)
                    {
                        locations.push(if high > width {
                            last.span
                        } else {
                            group.span()
                        });
                    }
                }
                TokenTree::Group(group) => pending.extend(group.content.iter().rev()),
            }
        }
        let primary = if let [single] = locations.as_slice() {
            *single
        } else {
            invocation
        };
        let mut diagnostic = Diagnostic::error(Code::E0832, primary, message);
        if locations.len() > 1 {
            for span in locations {
                diagnostic.add_label(span, "matching layout operand");
            }
        }
        diagnostic
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Expression {
    Constant(BigInt),
    IntegerInput(usize),
    Complement(Box<Expression>),
    /// Index and required unsigned width of the strict input.
    Input(usize, usize),
    Binary(TirBinaryOp, Box<Expression>, Box<Expression>),
}

impl View {
    /// The host binds named inputs first and then every strict brace input in source
    /// order. Each brace group is opaque here, including any nested host expressions.
    pub fn from_tokens(
        source: &SourceFile,
        inputs: Vec<Input>,
        nodes: &[TokenTree],
    ) -> Result<Self, Diagnostic> {
        let span = nodes
            .first()
            .map_or_else(|| source.span(0, 0), TokenTree::span);
        let mut next = inputs
            .iter()
            .take_while(|input| input.name.is_some())
            .count();
        if inputs.iter().skip(next).any(|input| input.name.is_some()) {
            return Err(Diagnostic::error(
                Code::E0120,
                span,
                "expected named inputs before brace inputs",
            ));
        }
        let nodes = convert_tokens(source, nodes, &inputs, &mut next)?;
        if next != inputs.len() {
            return Err(Diagnostic::error(
                Code::E0314,
                span,
                "brace input count differs from its bindings",
            ));
        }
        Ok(Self { inputs, nodes })
    }

    fn value(&self) -> Value {
        fn optional(value: Option<Value>) -> Value {
            match value {
                Some(value) => Value::Tag("Some".into(), vec![value]),
                None => Value::Tag("None".into(), vec![]),
            }
        }

        let inputs = self
            .inputs
            .iter()
            .map(|input| {
                Value::Record(
                    [
                        ("name".into(), optional(input.name.clone().map(Value::Str))),
                        (
                            "width".into(),
                            optional(input.width.map(|value| Value::Int(value.into()))),
                        ),
                        (
                            "required_width".into(),
                            optional(input.required_width.map(|value| Value::Int(value.into()))),
                        ),
                    ]
                    .into(),
                )
            })
            .collect();
        Value::Record(
            [
                ("inputs".into(), Value::Array(inputs)),
                ("nodes".into(), token_values(&self.nodes)),
            ]
            .into(),
        )
    }
}

pub(super) fn number(source: &SourceFile, token: lexer::Token) -> Result<BigInt, Diagnostic> {
    let literal = Literal {
        kind: LiteralKind::Int,
        text: token.text(source).to_owned(),
    };
    match crate::literal(&literal) {
        Ok(Value::Int(value)) if value.sign() != Sign::Minus => Ok(value),
        _ => Err(Diagnostic::error(
            Code::E0120,
            token.span,
            "expected an unsigned integer literal",
        )),
    }
}

fn convert_tokens(
    source: &SourceFile,
    nodes: &[TokenTree],
    inputs: &[Input],
    next: &mut usize,
) -> Result<Vec<Token>, Diagnostic> {
    let mut converted = Vec::with_capacity(nodes.len());
    for node in nodes {
        let span = node.span();
        let invalid = || Diagnostic::error(Code::E0120, span, "expected a bit layout token");
        if span.file != source.id() || source.text().get(span.start..span.end).is_none() {
            return Err(invalid());
        }
        let value = match node {
            TokenTree::Token(token) => match token.kind {
                Kind::Newline => continue,
                Kind::Int => Token::Number(number(source, *token)?),
                Kind::Ident(_)
                | Kind::Primitive(_)
                | Kind::Pipe
                | Kind::Arrow
                | Kind::DotDot
                | Kind::Colon => Token::Word(token.text(source).to_owned()),
                _ => return Err(invalid()),
            },
            TokenTree::Group(group) => match group.open.kind {
                Kind::LParen => {
                    Token::Parentheses(convert_tokens(source, &group.content, inputs, next)?)
                }
                Kind::LBracket => {
                    Token::Brackets(convert_tokens(source, &group.content, inputs, next)?)
                }
                Kind::LBrace => {
                    let (index, _) = strict_input(source, group, inputs, next)?;
                    Token::Input(index)
                }
                _ => return Err(invalid()),
            },
        };
        match value {
            Token::Input(index) => push_input(&mut converted, index),
            token => converted.push(token),
        }
    }
    Ok(converted)
}

// Compress only runs of consecutive strict slots. The separator is opaque
// data, so custom planners can recover the exact sequence of words and inputs.
fn push_input(tokens: &mut Vec<Token>, index: usize) {
    match tokens.as_mut_slice() {
        [.., Token::Inputs(_, end)] if *end == index => *end += 1,
        [.., Token::Input(first)] if *first + 1 == index => {
            tokens.pop();
            tokens.push(Token::Inputs(index - 1, index + 1));
        }
        [
            ..,
            Token::SeparatedInputs(word, _, end),
            Token::Word(separator),
        ] if word == separator && *end == index => {
            *end += 1;
            tokens.pop();
        }
        [
            ..,
            Token::Input(first),
            Token::Word(word),
            Token::Input(second),
            Token::Word(separator),
        ] if word == separator && *first + 1 == *second && *second + 1 == index => {
            let run = Token::SeparatedInputs(std::mem::take(word), *first, index + 1);
            tokens.truncate(tokens.len() - 4);
            tokens.push(run);
        }
        _ => tokens.push(Token::Input(index)),
    }
}

fn token_values(tokens: &[Token]) -> Value {
    Value::Array(
        tokens
            .iter()
            .map(|token| {
                let (tag, payload) = match token {
                    Token::Word(text) => ("Word", Value::Str(text.clone())),
                    Token::Number(number) => ("Number", Value::Int(number.clone())),
                    Token::Input(index) => ("Input", Value::Int((*index).into())),
                    Token::Inputs(first, end) => {
                        return Value::Tag(
                            "Inputs".into(),
                            vec![Value::Int((*first).into()), Value::Int((*end).into())],
                        );
                    }
                    Token::SeparatedInputs(word, first, end) => {
                        return Value::Tag(
                            "SeparatedInputs".into(),
                            vec![
                                Value::Str(word.clone()),
                                Value::Int((*first).into()),
                                Value::Int((*end).into()),
                            ],
                        );
                    }
                    Token::Parentheses(nodes) => ("Parentheses", token_values(nodes)),
                    Token::Brackets(nodes) => ("Brackets", token_values(nodes)),
                };
                Value::Tag(tag.into(), vec![payload])
            })
            .collect(),
    )
}

impl Expression {
    fn combine(operator: TirBinaryOp, start: usize, end: usize) -> Self {
        if start + 1 == end {
            return Self::IntegerInput(start);
        }
        let middle = start + (end - start).div_ceil(2);
        Self::Binary(
            operator,
            Box::new(Self::combine(operator, start, middle)),
            Box::new(Self::combine(operator, middle, end)),
        )
    }

    fn decode(
        value: Value,
        inputs: &[Input],
        unbounded: bool,
        remaining: &mut Option<u64>,
    ) -> Option<Self> {
        let Value::Tag(tag, fields) = value else {
            return None;
        };
        let mut fields = fields.into_iter();
        let result = match tag.as_str() {
            "Constant" => {
                let Value::Int(value) = fields.next()? else {
                    return None;
                };
                if value.sign() == Sign::Minus {
                    return None;
                }
                Self::Constant(value)
            }
            "Input" if unbounded => {
                let Value::Int(index) = fields.next()? else {
                    return None;
                };
                let index = usize::try_from(index).ok()?;
                inputs.get(index)?;
                Self::IntegerInput(index)
            }
            "Complement" if unbounded => Self::Complement(Box::new(Self::decode(
                fields.next()?,
                inputs,
                true,
                remaining,
            )?)),
            "Input" if !unbounded => {
                let Value::Int(index) = fields.next()? else {
                    return None;
                };
                let Value::Int(width) = fields.next()? else {
                    return None;
                };
                let index = usize::try_from(index).ok()?;
                let width = usize::try_from(width).ok()?;
                if width == 0 || inputs.get(index)?.required_width? > width {
                    return None;
                }
                Self::Input(index, width)
            }
            "Binary" | "ReduceInputs" => {
                let Value::Tag(operator, payload) = fields.next()? else {
                    return None;
                };
                if !payload.is_empty() {
                    return None;
                }
                let operator = match operator.as_str() {
                    "And" => TirBinaryOp::BitAnd,
                    "Or" => TirBinaryOp::BitOr,
                    "Xor" => TirBinaryOp::BitXor,
                    "ShiftLeft" => TirBinaryOp::Shl,
                    "ShiftRight" => TirBinaryOp::Shr,
                    _ => return None,
                };
                if tag == "ReduceInputs" {
                    if !unbounded
                        || !matches!(
                            operator,
                            TirBinaryOp::BitAnd | TirBinaryOp::BitOr | TirBinaryOp::BitXor
                        )
                    {
                        return None;
                    }
                    let (Value::Int(first), Value::Int(end)) = (fields.next()?, fields.next()?)
                    else {
                        return None;
                    };
                    let (first, end) = (usize::try_from(first).ok()?, usize::try_from(end).ok()?);
                    let count = end.checked_sub(first)?;
                    if count < 2 || end > inputs.len() {
                        return None;
                    }
                    // Charge every generated operand and operator before allocating any of them.
                    let nodes = u64::try_from(count).ok()?.checked_mul(2)? - 1;
                    *remaining = remaining.and_then(|left| left.checked_sub(nodes));
                    (*remaining)?;
                    Self::combine(operator, first, end)
                } else {
                    let left = Self::decode(fields.next()?, inputs, unbounded, remaining)?;
                    let right = Self::decode(fields.next()?, inputs, unbounded, remaining)?;
                    Self::Binary(operator, Box::new(left), Box::new(right))
                }
            }
            _ => return None,
        };
        fields.next().is_none().then_some(result)
    }
}

impl Plan {
    fn decode(value: Value, inputs: &[Input], remaining: &mut Option<u64>) -> Option<Self> {
        let Value::Record(mut fields) = value else {
            return None;
        };
        let Value::Array(roots) = fields.remove("roots")? else {
            return None;
        };
        let Value::Array(limits) = fields.remove("limits")? else {
            return None;
        };
        if roots.is_empty() || roots.len() != limits.len() || !fields.is_empty() {
            return None;
        }
        let roots = roots
            .into_iter()
            .map(|value| Expression::decode(value, inputs, false, remaining))
            .collect::<Option<_>>()?;
        let limits = limits
            .into_iter()
            .map(|value| {
                let Value::Int(limit) = value else {
                    return None;
                };
                (limit.sign() == Sign::Plus
                    && limit.bits() > 1
                    && limit.trailing_zeros() == Some(limit.bits() - 1))
                .then_some(limit)
            })
            .collect::<Option<_>>()?;
        Some(Self { roots, limits })
    }
}

impl Computation {
    fn decode(value: Value, inputs: &[Input], remaining: &mut Option<u64>) -> Option<Self> {
        match value {
            Value::Tag(name, mut items) if items.len() == 1 => match name.as_str() {
                "Invalid" => LayoutError::decode(items.pop()?, inputs).map(Self::Invalid),
                "Fixed" => Plan::decode(items.pop()?, inputs, remaining).map(Self::Fixed),
                "Integer" => {
                    Expression::decode(items.pop()?, inputs, true, remaining).map(Self::Integer)
                }
                _ => None,
            },
            // A planner with an explicit limits projection returns a fixed plan.
            record @ Value::Record(_) => Plan::decode(record, inputs, remaining).map(Self::Fixed),
            _ => None,
        }
    }
}

/// Plan a layout using an already checked dependency environment.
/// A same-named user declaration cannot substitute for the embedded planner.
pub fn plan(
    program: &TypedProgram,
    caller: Span,
    view: &View,
) -> Result<Computation, Vec<Diagnostic>> {
    plan_with(
        program,
        caller,
        standard_planner(&program.hir, caller)?,
        view,
    )
}

fn standard_planner(
    program: &lang_hir::Program,
    caller: Span,
) -> Result<lang_hir::DefinitionId, Vec<Diagnostic>> {
    let declaration = program.standard_layout().map_err(|error| vec![error])?;
    if !program.is_embedded_stdlib_file(declaration.caller.file) {
        return Err(vec![Diagnostic::error(
            Code::E0202,
            caller,
            "expected the embedded bit layout declaration",
        )]);
    }
    Ok(declaration.planner)
}

pub fn plan_with(
    program: &TypedProgram,
    caller: Span,
    function: lang_hir::DefinitionId,
    view: &View,
) -> Result<Computation, Vec<Diagnostic>> {
    let mut budget = program.static_budget();
    let result = program.evaluate_meta_function_metered(
        caller,
        function,
        vec![view.value()],
        &mut budget,
    )?;
    let mut remaining = Some(budget);
    Computation::decode(result, &view.inputs, &mut remaining).ok_or_else(|| {
        if remaining.is_none() {
            return vec![Diagnostic::error(
                Code::E0811,
                caller,
                "integer reduction exceeds the remaining static budget",
            )];
        }
        vec![Diagnostic::error(
            Code::E0301,
            caller,
            "invalid bit layout plan",
        )]
    })
}

fn planner() -> Result<&'static crate::library::StaticEntry, Diagnostic> {
    static ENTRY: std::sync::OnceLock<crate::library::StaticEntry> = std::sync::OnceLock::new();
    let module = lang_hir::domain::prelude_layout_module()?;
    Ok(ENTRY.get_or_init(|| crate::library::StaticEntry::new(module, standard_planner)))
}

/// Entry for a source invocation. The returned operations still need ordinary
/// host type checking, including proofs for every referenced input slot.
pub fn plan_for_call(
    source: &SourceFile,
    span: Span,
    target: CompileTarget,
    budget: Option<u64>,
    inputs: Vec<Input>,
    nodes: &[TokenTree],
) -> Result<Computation, Diagnostic> {
    let view = View::from_tokens(source, inputs, nodes)?;
    let anchor = |diagnostics: Vec<Diagnostic>| {
        let mut first = diagnostics
            .into_iter()
            .next()
            .unwrap_or_else(|| Diagnostic::error(Code::E0814, span, "bit layout planning failed"));
        first.project_spans(|_| span);
        first
    };
    let prepared = planner()?.load(target, budget, span).map_err(anchor)?;
    let program = &prepared.program;
    let caller = program.hir.file(program.hir.entry).source().span(0, 0);
    match plan_with(program, caller, prepared.root, &view).map_err(anchor)? {
        Computation::Invalid(error) => Err(error.diagnostic(source, nodes, span)),
        plan => Ok(plan),
    }
}
