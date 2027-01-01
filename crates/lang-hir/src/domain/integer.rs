//! Unbounded integer expressions. The host proves the shift domain and performs
//! arithmetic shifts. No fixed-width masks or zero-extension are inserted.

use std::collections::HashMap;

use lang_source::{
    diag::{Code, Diagnostic},
    span::{SourceFile, Span},
};
use lang_syntax::{
    lexer::Kind,
    macro_syntax::{TokenGroup, TokenTree},
};

use super::{Argument, Expression, Operator};

/// Bind a strict brace group without interpreting the host expression inside.
pub fn strict_input<'a>(
    source: &SourceFile,
    group: &TokenGroup,
    inputs: &'a [Argument],
    next: &mut usize,
) -> Result<(usize, &'a Argument), Diagnostic> {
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

/// Parse the explicit `integer` prefix and its expression. Slot widths do not
/// affect this mode. The host rechecks each input as an ordinary integer.
pub fn integer_plan(
    source: &SourceFile,
    span: Span,
    inputs: &[Argument],
    nodes: &[TokenTree],
) -> Result<Expression, Diagnostic> {
    let mut names = HashMap::new();
    for (index, input) in inputs.iter().enumerate() {
        if let Some(name) = input.name.as_deref() {
            if index != names.len() {
                return Err(Diagnostic::error(
                    Code::E0120,
                    span,
                    "expected named inputs before brace inputs",
                ));
            }
            if names.insert(name, index).is_some() {
                return Err(Diagnostic::error(
                    Code::E0832,
                    span,
                    format!("duplicate bit input {name}"),
                ));
            }
        }
    }
    let mut parser = Parser {
        source,
        inputs,
        next: names.len(),
        names,
    };
    let Some((first, rest)) = skip_lines(nodes).split_first() else {
        return Err(Diagnostic::error(
            Code::E0120,
            span,
            "expected integer mode",
        ));
    };
    if !matches!(first, TokenTree::Token(token) if token.span.file == source.id()
        && token.kind.word().is_some() && token.text(source) == "integer")
    {
        return Err(Diagnostic::error(
            Code::E0120,
            first.span(),
            "expected integer mode",
        ));
    }
    let result = parser.expression(rest, first.span())?;
    if parser.next != inputs.len() {
        return Err(Diagnostic::error(
            Code::E0314,
            span,
            "brace input count differs from its bindings",
        ));
    }
    Ok(result)
}

fn skip_lines(mut nodes: &[TokenTree]) -> &[TokenTree] {
    while let [TokenTree::Token(token), rest @ ..] = nodes
        && token.kind == Kind::Newline
    {
        nodes = rest;
    }
    nodes
}

struct Parser<'a> {
    source: &'a SourceFile,
    inputs: &'a [Argument],
    names: HashMap<&'a str, usize>,
    next: usize,
}

impl Parser<'_> {
    fn expression(&mut self, nodes: &[TokenTree], origin: Span) -> Result<Expression, Diagnostic> {
        let terms: Vec<_> = nodes
            .iter()
            .filter(|tree| !matches!(tree, TokenTree::Token(token) if token.kind == Kind::Newline))
            .collect();
        let Some((first, rest)) = terms.split_first() else {
            return Err(Diagnostic::error(
                Code::E0120,
                origin,
                "expected an integer expression",
            ));
        };
        let head = match first {
            TokenTree::Token(token)
                if token.span.file == self.source.id() && token.kind.word().is_some() =>
            {
                token.text(self.source)
            }
            _ => "",
        };
        match (head, rest) {
            ("not", [value]) => Ok(Expression::Complement(Box::new(self.operand(value)?))),
            ("shift_left" | "shift_right", [value, count]) => {
                let operator = if head == "shift_left" {
                    Operator::ShiftLeft
                } else {
                    Operator::ShiftRight
                };
                Ok(Expression::Binary(
                    operator,
                    Box::new(self.operand(value)?),
                    Box::new(self.operand(count)?),
                ))
            }
            ("and" | "or" | "xor", [_, _, ..]) => {
                let operator = match head {
                    "and" => Operator::And,
                    "or" => Operator::Or,
                    _ => Operator::Xor,
                };
                self.combine(operator, rest, first.span())
            }
            ("not" | "and" | "or" | "xor" | "shift_left" | "shift_right", _) => {
                Err(Diagnostic::error(
                    Code::E0314,
                    first.span(),
                    format!("wrong operand count for {head}"),
                ))
            }
            (_, []) => self.operand(first),
            (_, [extra, ..]) => Err(Diagnostic::error(
                Code::E0120,
                extra.span(),
                "unexpected token in integer expression",
            )),
        }
    }

    // The variadic operations are associative. Keep the input order while
    // bounding the depth of subsequent recursive lowering passes.
    fn combine(
        &mut self,
        operator: Operator,
        terms: &[&TokenTree],
        origin: Span,
    ) -> Result<Expression, Diagnostic> {
        match terms {
            [] => Err(Diagnostic::error(
                Code::E0314,
                origin,
                "missing integer operand",
            )),
            [single] => self.operand(single),
            _ => {
                let (first, second) = terms.split_at(terms.len().div_ceil(2));
                let left = self.combine(operator, first, origin)?;
                let right = self.combine(operator, second, origin)?;
                Ok(Expression::Binary(
                    operator,
                    Box::new(left),
                    Box::new(right),
                ))
            }
        }
    }

    fn operand(&mut self, node: &TokenTree) -> Result<Expression, Diagnostic> {
        let span = node.span();
        let invalid = || {
            Diagnostic::error(
                Code::E0120,
                span,
                "expected an integer, input or grouped operation",
            )
        };
        if span.file != self.source.id() || self.source.text().get(span.start..span.end).is_none() {
            return Err(invalid());
        }
        match node {
            TokenTree::Token(token) => match token.kind {
                Kind::Int => Ok(Expression::IntegerLiteral(token.span)),
                Kind::Ident(_) => {
                    let name = token.text(self.source);
                    let index = self.names.get(name).ok_or_else(|| {
                        Diagnostic::error(Code::E0832, span, format!("unknown bit input {name}"))
                    })?;
                    Ok(Expression::Input(*index))
                }
                _ => Err(invalid()),
            },
            TokenTree::Group(group) => match group.open.kind {
                Kind::LParen => self.expression(&group.content, span),
                Kind::LBrace => {
                    let (index, _) = strict_input(self.source, group, self.inputs, &mut self.next)?;
                    Ok(Expression::Input(index))
                }
                _ => Err(invalid()),
            },
        }
    }
}
