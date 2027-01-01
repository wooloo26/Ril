//! Checked expression builders for library-defined layouts. A strict slot
//! carries its original lexical identity; a number can never select a slot.

use std::sync::Arc;

use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};
use lang_syntax::{
    lexer::{IdentKind, Kind},
    syntax::{Argument, Ast, Expr, ExprId, LiteralKind, Mode, Path},
};

use super::{Environment, Evaluator, Result, Value, fragments::Piece};
use crate::domain::Operator;

pub(in crate::expansion) enum Operation {
    Input(ExprId),
    Lookup(ExprId, ExprId),
    Binary(Operator, ExprId, ExprId),
}

fn member(path: &Path) -> Option<&str> {
    let [module, name] = path.segments.as_slice() else {
        return None;
    };
    (module.name.value == "Macro" && module.arguments.is_empty() && name.arguments.is_empty())
        .then_some(&name.name.value)
}

pub(in crate::expansion) fn parse(
    tree: &Ast,
    path: &Path,
    arguments: &[Argument],
    piped: bool,
) -> Result<Option<Operation>> {
    let Some(name @ ("input" | "binary")) = member(path) else {
        return Ok(None);
    };
    if piped
        || arguments
            .iter()
            .any(|argument| argument.name.is_some() || argument.mode != Mode::Plain)
    {
        return Err(Diagnostic::error(
            Code::E0405,
            path.span,
            "expected plain, positional builder arguments",
        ));
    }
    match (name, arguments) {
        ("input", [source]) => Ok(Some(Operation::Input(source.value))),
        ("input", [site, key]) => Ok(Some(Operation::Lookup(site.value, key.value))),
        ("binary", [operator, left, right]) => {
            let selected = tree.expr(operator.value);
            let name = match &selected.value {
                Expr::Path(path) => member(path),
                _ => None,
            };
            let operation = match name {
                Some("BitAnd") => Operator::And,
                Some("BitOr") => Operator::Or,
                Some("BitXor") => Operator::Xor,
                Some("ShiftLeft") => Operator::ShiftLeft,
                Some("ShiftRight") => Operator::ShiftRight,
                _ => {
                    return Err(Diagnostic::error(
                        Code::E0301,
                        selected.span,
                        "expected a Macro integer operation",
                    ));
                }
            };
            Ok(Some(Operation::Binary(operation, left.value, right.value)))
        }
        _ => Err(Diagnostic::error(
            Code::E0314,
            path.span,
            "wrong number of builder arguments",
        )),
    }
}

impl Evaluator<'_> {
    fn strict_slot(&self, value: Value, span: Span) -> Result<Piece> {
        let Value::Slot { name, context, .. } = value else {
            return Err(Diagnostic::error(
                Code::E0301,
                span,
                "expected a strict macro input",
            ));
        };
        let [token] = self.file.tokens_in(name) else {
            return Err(Diagnostic::error(
                Code::E0816,
                span,
                "missing input binding",
            ));
        };
        if token.kind != Kind::Ident(IdentKind::Value) {
            return Err(Diagnostic::error(
                Code::E0816,
                span,
                "invalid input binding",
            ));
        }
        Ok(Piece::Source(*token, context))
    }

    fn bit_operand(
        &mut self,
        tree: &Arc<Ast>,
        expression: ExprId,
        environment: &Environment,
        context: usize,
    ) -> Result<Piece> {
        let node = tree.expr(expression);
        // Preserve the radix and magnitude of an authored integer token.
        if matches!(&node.value, Expr::Literal(value) if value.kind == LiteralKind::Int)
            && let [token] = self.file.tokens_in(node.span)
            && token.kind == Kind::Int
        {
            return Ok(Piece::Source(*token, context));
        }
        match self.evaluate(tree, expression, environment, context)? {
            Value::Fragment(fragment) => Ok(Piece::Nested(fragment)),
            Value::Integer(number) => Ok(Piece::Inserted(
                Kind::Int,
                number.to_string(),
                false,
                self.origin(node.span, context),
            )),
            input @ Value::Slot { .. } => self.strict_slot(input, node.span),
            _ => Err(Diagnostic::error(
                Code::E0301,
                node.span,
                "expected an integer expression or a strict input",
            )),
        }
    }

    pub(super) fn bit_expression(
        &mut self,
        tree: &Arc<Ast>,
        operation: Operation,
        environment: &Environment,
        context: usize,
        span: Span,
    ) -> Result<Value> {
        let origin = self.origin(span, context);
        let open = || Piece::Inserted(Kind::LParen, "(".into(), false, origin);
        let close = || Piece::Inserted(Kind::RParen, ")".into(), false, origin);
        let pieces = match operation {
            Operation::Input(expression) => {
                let value = self.evaluate(tree, expression, environment, context)?;
                vec![self.strict_slot(value, tree.expr(expression).span)?]
            }
            Operation::Lookup(site, key) => {
                let call = self.evaluate(tree, site, environment, context)?;
                let selected = self.evaluate(tree, key, environment, context)?;
                vec![self.call_input(call, selected, tree.expr(key).span)?]
            }
            Operation::Binary(operator, left, right) => {
                let left = self.bit_operand(tree, left, environment, context)?;
                let right = self.bit_operand(tree, right, environment, context)?;
                let mut pieces = vec![open(), open(), left, close()];
                pieces.push(Piece::Inserted(
                    Kind::BitOperation(operator),
                    operator.spelling().into(),
                    false,
                    origin,
                ));
                pieces.extend([open(), right, close(), close()]);
                pieces
            }
        };
        self.spend(span, pieces.len())?;
        let fragment = self.fragments.len();
        self.fragments.push(pieces);
        Ok(Value::Fragment(fragment))
    }
}
