//! Data boundary between the host's bound integer expressions and `std/bit_layout`.
//! The Ril module owns the fixed-width grammar, width checks, and layout optimization.
//! This module never evaluates host expressions or marks an operation as proved.

mod integer;

pub use integer::integer_plan;

use std::{
    collections::HashSet,
    path::Path,
    sync::{Arc, Mutex},
};

use lang_source::{
    diag::{Code, Diagnostic},
    span::{SourceFile, Span},
    target::CompileTarget,
};
use lang_syntax::{
    lexer::{self, Kind},
    macro_syntax::{TokenGroup, TokenTree},
    parser::{self, FileKind},
    syntax::{Literal, LiteralKind, Visibility},
};
use lang_ty::{TypedProgram, Value, tir::TirBinaryOp};
use num_bigint::{BigInt, Sign};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Input {
    pub name: Option<String>,
    /// Stable width of the declared unsigned domain, independent of branch narrowing.
    pub width: Option<usize>,
    /// Smallest proven unsigned width at this use. None for an unproved domain.
    pub required_width: Option<usize>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Token {
    Word(String),
    Number(BigInt),
    Input(usize),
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
pub enum Expression {
    Constant(BigInt),
    /// Index and required unsigned width. Zero requests an unbounded integer.
    Input(usize, usize),
    BitNot(Box<Expression>),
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
        let unproved_names = inputs
            .iter()
            .filter(|input| input.required_width.is_none())
            .filter_map(|input| input.name.as_deref())
            .collect();
        let nodes = convert_tokens(source, nodes, &inputs, &unproved_names, &mut next)?;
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

fn number(source: &SourceFile, token: lexer::Token) -> Result<BigInt, Diagnostic> {
    let literal = Literal {
        kind: LiteralKind::Int,
        text: token.text(source).to_owned(),
    };
    match lang_ty::literal(&literal) {
        Ok(Value::Int(value)) if value.sign() != Sign::Minus => Ok(value),
        _ => Err(Diagnostic::error(
            Code::E0120,
            token.span,
            "expected an unsigned integer literal",
        )),
    }
}

fn strict_input<'a>(
    source: &SourceFile,
    group: &TokenGroup,
    inputs: &'a [Input],
    next: &mut usize,
) -> Result<(usize, &'a Input), Diagnostic> {
    let mut contents = group
        .content
        .iter()
        .filter(|item| !matches!(item, TokenTree::Token(token) if token.kind == Kind::Newline));
    let first = contents.next().ok_or_else(|| {
        Diagnostic::error(Code::E0120, group.span(), "expected a strict bit input")
    })?;
    if matches!(first, TokenTree::Token(token) if token.text(source) == "quote")
        && contents.next().is_some_and(|node| match node {
            TokenTree::Token(token) => !token.tight_left,
            TokenTree::Group(group) => !group.open.tight_left,
        })
    {
        return Err(Diagnostic::error(
            Code::E0120,
            group.span(),
            "bit layouts require strict inputs",
        ));
    }
    let index = *next;
    let input = inputs.get(index).ok_or_else(|| {
        Diagnostic::error(Code::E0314, group.span(), "missing strict input binding")
    })?;
    *next += 1;
    Ok((index, input))
}

fn convert_tokens(
    source: &SourceFile,
    nodes: &[TokenTree],
    inputs: &[Input],
    unproved_names: &HashSet<&str>,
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
                Kind::Ident(_) => {
                    let name = token.text(source);
                    if unproved_names.contains(name) {
                        return Err(Diagnostic::error(
                            Code::E0832,
                            span,
                            "expected a bounded unsigned input",
                        ));
                    }
                    Token::Word(name.to_owned())
                }
                Kind::Pipe | Kind::Arrow | Kind::DotDot | Kind::Colon => {
                    Token::Word(token.text(source).to_owned())
                }
                _ => return Err(invalid()),
            },
            TokenTree::Group(group) => match group.open.kind {
                Kind::LParen => Token::Parentheses(convert_tokens(
                    source,
                    &group.content,
                    inputs,
                    unproved_names,
                    next,
                )?),
                Kind::LBracket => Token::Brackets(convert_tokens(
                    source,
                    &group.content,
                    inputs,
                    unproved_names,
                    next,
                )?),
                Kind::LBrace => {
                    let (index, input) = strict_input(source, group, inputs, next)?;
                    if input.required_width.is_none() {
                        return Err(Diagnostic::error(
                            Code::E0832,
                            span,
                            "expected a bounded unsigned input",
                        ));
                    }
                    Token::Input(index)
                }
                _ => return Err(invalid()),
            },
        };
        converted.push(value);
    }
    Ok(converted)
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
                    Token::Parentheses(nodes) => ("Parentheses", token_values(nodes)),
                    Token::Brackets(nodes) => ("Brackets", token_values(nodes)),
                };
                Value::Tag(tag.into(), vec![payload])
            })
            .collect(),
    )
}

impl Expression {
    fn decode(value: Value, inputs: &[Input]) -> Option<Self> {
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
            "Input" => {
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
            "Binary" => {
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
                let left = Self::decode(fields.next()?, inputs)?;
                let right = Self::decode(fields.next()?, inputs)?;
                Self::Binary(operator, Box::new(left), Box::new(right))
            }
            _ => return None,
        };
        fields.next().is_none().then_some(result)
    }
}

impl Plan {
    fn decode(value: Value, inputs: &[Input]) -> Option<Self> {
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
            .map(|value| Expression::decode(value, inputs))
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

/// Plan a fixed-width layout using an already checked dependency environment.
/// A same-named user declaration cannot substitute for the embedded planner.
pub fn plan(program: &TypedProgram, caller: Span, view: &View) -> Result<Plan, Vec<Diagnostic>> {
    let hir = &program.hir;
    let function = hir
        .module_scopes()
        .find(|(path, scope)| {
            path == &Path::new("std/bit_layout")
                && hir.is_embedded_stdlib_file(hir.scope_file(*scope))
        })
        .and_then(|(_, scope)| {
            hir.scope_entries(scope)
                .into_iter()
                .find_map(|(name, entry, visibility)| {
                    if name != "plan" || visibility != Visibility::Public {
                        return None;
                    }
                    let id = entry.definition()?;
                    (hir.definition(id).scope == scope).then_some(id)
                })
        })
        .ok_or_else(|| {
            vec![Diagnostic::error(
                Code::E0202,
                caller,
                "missing std/bit_layout planner",
            )]
        })?;
    let result = program.evaluate_meta_function(caller, function, vec![view.value()])?;
    Plan::decode(result, &view.inputs).ok_or_else(|| {
        vec![Diagnostic::error(
            Code::E0301,
            caller,
            "invalid fixed-width bit layout plan",
        )]
    })
}

struct Dependencies {
    target: CompileTarget,
    budget: Option<u64>,
    program: Arc<TypedProgram>,
}

// Only the fixed, embedded dependency graph is shared. Each call receives its
// own arguments, checker and static fuel. No caller data enters the cache.
fn dependencies(
    target: CompileTarget,
    budget: Option<u64>,
) -> Result<Arc<TypedProgram>, Vec<Diagnostic>> {
    static CACHE: Mutex<Option<Dependencies>> = Mutex::new(None);
    let mut cached = CACHE
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    if let Some(entry) = cached.as_ref()
        && entry.target == target
        && entry.budget == budget
    {
        return Ok(Arc::clone(&entry.program));
    }

    // A regular import supplies the same scope and module visibility as a Ril call.
    // No part of the user's source is reparsed, and this cannot reenter the driver.
    let path = Path::new("pkg/bit_layout_dependency.ril");
    let file = lang_source::span::FileId::from_path(path);
    let source = SourceFile::from_bytes(file, path.to_owned(), b"use std/bit_layout\n")
        .map_err(|error| vec![error])?;
    let tokens = lexer::lex(&source).map_err(|error| vec![error])?;
    let syntax = parser::parse(&source, &tokens, FileKind::Module).map_err(|error| vec![error])?;
    let mut module = lang_hir::File::new(source, FileKind::Module, syntax, tokens);
    module.set_expansion_budget(budget);
    let hir = lang_hir::lower_for_target(vec![module], file, target)?;
    let program = Arc::new(lang_ty::check(hir, budget)?);
    *cached = Some(Dependencies {
        target,
        budget,
        program: Arc::clone(&program),
    });
    Ok(program)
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
) -> Result<Plan, Diagnostic> {
    let anchor = |diagnostics: Vec<Diagnostic>| {
        let mut first = diagnostics
            .into_iter()
            .next()
            .unwrap_or_else(|| Diagnostic::error(Code::E0814, span, "bit layout planning failed"));
        first.project_spans(|_| span);
        first
    };
    let view = View::from_tokens(source, inputs, nodes)?;
    let program = dependencies(target, budget).map_err(anchor)?;
    let caller = program.hir.file(program.hir.entry).source().span(0, 0);
    plan(&program, caller, &view).map_err(anchor)
}
