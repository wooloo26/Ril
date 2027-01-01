//! Read-only projections of syntax supplied at a macro invocation. An
//! expression handle is not a fragment. Looking at an operand or reordering
//! the returned data never grants permission to evaluate that operand.
use super::{Evaluator, Result, Value, error};
use crate::{ExpressionView, File};
use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};
use lang_syntax::{
    lexer::Kind,
    macro_syntax::{MacroParameter, TokenGroup, TokenTree},
    syntax::{Expr, ExprId, Pattern, StmtKind},
};
use std::rc::Rc;

impl Value {
    pub(super) fn record<const N: usize>(entries: [(&'static str, Value); N]) -> Self {
        Self::Record(Rc::new(
            entries
                .into_iter()
                .map(|(key, value)| (key.to_owned(), value))
                .collect(),
        ))
    }

    pub(super) fn text(value: &str) -> Self {
        Self::String(value.into(), None)
    }
}

impl Evaluator<'_> {
    pub(super) fn source(&mut self, span: Span) -> Result<Value> {
        let original = self.file.origin(span).authored;
        self.spend(span, original.end.saturating_sub(original.start))?;
        if original.file == self.file.id
            && let Some(text) = self
                .file
                .original()
                .source_text()
                .get(original.start..original.end)
        {
            return Ok(Value::text(text));
        }
        Err(error(span, "the source of this input is unavailable"))
    }

    pub(super) fn location(&self, span: Span) -> Result<Value> {
        let original = self.file.origin(span).authored;
        let Some((original, location)) = self.file.original().source().observed_location(original)
        else {
            return Err(error(span, "the position of this input is unavailable"));
        };
        Ok(Value::record([
            ("start", Value::Integer(original.start.into())),
            ("end", Value::Integer(original.end.into())),
            ("line", Value::Integer(location.line.into())),
            ("column", Value::Integer(location.column.into())),
        ]))
    }
}

impl ExpressionView {
    pub fn authored(self, file: &File) -> Span {
        file.origin(file.ast.expr(file.forwarded_input(self.0)).span)
            .authored
    }

    pub fn source(self, file: &File) -> Option<&str> {
        let original = self.authored(file);
        if original.file != file.id {
            return None;
        }
        file.original()
            .source_text()
            .get(original.start..original.end)
    }

    pub fn location(self, file: &File) -> Option<(Span, lang_source::span::Location)> {
        file.original()
            .source()
            .observed_location(self.authored(file))
    }

    pub fn shape(self, file: &File) -> (&'static str, &str, Vec<Self>) {
        let node = file.ast.expr(file.forwarded_input(self.0));
        let mut operator = "";
        let mut children = Vec::new();
        let kind = match &node.value {
            Expr::Binary { op, left, right } => {
                operator = &op.value;
                children.extend([*left, *right]);
                "binary"
            }
            Expr::Unary { op, value } => {
                operator = &op.value;
                children.push(*value);
                "unary"
            }
            Expr::Call { callee, args } => {
                children.push(*callee);
                children.extend(args.iter().map(|input| input.value));
                "call"
            }
            Expr::Member { base, .. } => {
                children.push(*base);
                "member"
            }
            Expr::Index { base, index, .. } => {
                children.extend([*base, *index]);
                "index"
            }
            Expr::Pipeline { value, target, .. } => {
                children.extend([*value, *target]);
                "pipeline"
            }
            Expr::Array(items) => {
                children.extend(items);
                "array"
            }
            Expr::Tuple(items) => {
                children.extend(items);
                "tuple"
            }
            Expr::Closure { body, .. } => {
                children.push(*body);
                "closure"
            }
            Expr::Literal(_) => "literal",
            Expr::Path(_) => "path",
            Expr::Block { .. } => "block",
            Expr::If { .. } => "if",
            Expr::Match { .. } | Expr::GuardMatch { .. } => "match",
            Expr::Record { .. } => "record",
            Expr::Macro(_) => "macro",
            _ => "expression",
        };
        (kind, operator, children.into_iter().map(Self).collect())
    }
}

impl Evaluator<'_> {
    fn syntax_shape(&mut self, expression: ExprId) -> Result<Value> {
        let (kind, operator, children) = ExpressionView(expression).shape(self.file);
        let node = self.file.ast.expr(expression);
        self.spend(node.span, children.len())?;
        Ok(Value::record([
            ("kind", Value::text(kind)),
            ("operator", Value::text(operator)),
            (
                "children",
                Value::Sequence(
                    children
                        .into_iter()
                        .map(|child| Value::Observed(child.0))
                        .collect(),
                ),
            ),
        ]))
    }
}
impl File {
    // Only a reference to an actual generated input binding is transparent.
    // A newly computed expression, including a user-written alias, has its
    // own source. Walk backwards so every step precedes the previous one.
    fn forwarded_input(&self, mut expression: ExprId) -> ExprId {
        let tree = &self.ast;
        while let Expr::Path(path) = &tree.expr(expression).value {
            let [segment] = path.segments.as_slice() else {
                break;
            };
            let mark = self.origin(segment.name.span).context;
            if mark == 0 || !segment.arguments.is_empty() {
                break;
            }
            let binding = tree
                .statements()
                .filter_map(|node| {
                    let StmtKind::Binding(binding) = &node.value.kind else {
                        return None;
                    };
                    let Pattern::Binding(_, name) = &tree.pattern(binding.pattern).value else {
                        return None;
                    };
                    (node.span.end <= path.span.start
                        && name.value == segment.name.value
                        && self.origin(name.span).context == mark)
                        .then_some((node.span, binding.value))
                })
                .max_by_key(|(span, _)| span.start);
            let Some((span, Some(value))) = binding else {
                break;
            };
            if !self.origin(span).strict {
                break;
            }
            expression = value;
        }
        expression
    }
}

impl Evaluator<'_> {
    pub(super) fn observe(&mut self, query: &str, argument: &Value, span: Span) -> Result<Value> {
        if let Value::Captured { expression, .. } = argument {
            return match query {
                "source" => self.source(*expression),
                "span" => self.location(*expression),
                _ => Err(error(
                    span,
                    "expected an expression with a resolved syntax tree",
                )),
            };
        }
        let expression = match argument {
            Value::Slot { expression, .. }
            | Value::Quoted { expression, .. }
            | Value::Observed(expression) => *expression,
            _ => {
                return Err(error(
                    span,
                    "observation requires an expression from the caller",
                ));
            }
        };
        let expression = self.file.forwarded_input(expression);
        let original = self.file.ast.expr(expression).span;
        match query {
            "source" => self.source(original),
            "span" => self.location(original),
            "shape" => self.syntax_shape(expression),
            _ => Err(error(span, "unknown expression observation")),
        }
    }

    pub(super) fn body_view(
        &mut self,
        parameter: &MacroParameter,
        body: &TokenGroup,
    ) -> Result<Value> {
        match super::super::body::view_kind(self.file, parameter) {
            Some("Text") => self.source(body.contents_span()),
            Some("Body") => Ok(Value::Body(Rc::new(body.clone()))),
            _ => Err(Diagnostic::error(
                Code::E0405,
                body.span(),
                "expected a domain body parameter",
            )),
        }
    }

    pub(super) fn body_member(
        &mut self,
        body: &TokenGroup,
        field: &str,
        span: Span,
    ) -> Result<Value> {
        match field {
            "view" => self.group_view(&body.content),
            "text" => self.source(body.contents_span()),
            "span" => self.location(body.span()),
            _ => Err(error(span, "unknown body projection")),
        }
    }

    pub(super) fn group_view(&mut self, content: &[TokenTree]) -> Result<Value> {
        let mut terms = Vec::new();
        for node in content {
            let (kind, children) = match node {
                TokenTree::Token(token) if token.kind == Kind::Newline => continue,
                TokenTree::Token(token) => {
                    let kind = if token.kind.word().is_some() {
                        "word"
                    } else if token.kind.is_punctuation() {
                        "punctuation"
                    } else {
                        "literal"
                    };
                    (kind, Value::Sequence(Rc::from([])))
                }
                TokenTree::Group(group) => {
                    let kind = match group.open.kind {
                        Kind::LParen => "parentheses",
                        Kind::LBracket => "brackets",
                        Kind::StringStart => "string",
                        Kind::InterpolationStart => "interpolation",
                        _ => "braces",
                    };
                    (kind, self.group_view(&group.content)?)
                }
            };
            self.spend(node.span(), 1)?;
            terms.push(Value::record([
                ("kind", Value::text(kind)),
                ("text", self.source(node.span())?),
                ("span", self.location(node.span())?),
                ("children", children),
            ]));
        }
        Ok(Value::Sequence(terms.into()))
    }
}
