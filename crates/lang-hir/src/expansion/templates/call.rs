//! Open argument lists. The view contains only ordinary data. An executable
//! reference can be obtained only from the call that owns the slot.
use super::{Evaluator, Origin, Result, Value, Writer, error, fragments::Piece};
use crate::File;
use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};
use lang_syntax::{
    lexer::{IdentKind, Kind, Kw},
    macro_syntax::{MacroCall, TokenGroup},
    syntax::{ExprId, Mode},
};
use std::{collections::BTreeMap, rc::Rc};

struct Argument {
    context: usize,
    symbol: String,
    expression: ExprId,
    name: Option<String>,
}

pub(super) struct Call {
    path: Span,
    arguments: Vec<Argument>,
    names: BTreeMap<String, usize>,
    body: Option<Rc<TokenGroup>>,
}

impl Call {
    pub(super) fn bind(evaluator: &mut Evaluator<'_>, call: &MacroCall) -> Result<Rc<Self>> {
        let file = evaluator.file;
        let mut names = BTreeMap::new();
        let mut arguments = Vec::new();
        for input in &call.arguments {
            let expression = input.argument.value;
            let span = file.ast.expr(expression).span;
            if input.quote.is_some() || input.argument.mode != Mode::Plain {
                return Err(Diagnostic::error(
                    Code::E0405,
                    span,
                    "an open argument list accepts strict values",
                ));
            }
            let name = super::super::body::argument_name(file, input);
            if let Some(name) = &name
                && names.insert(name.clone(), arguments.len()).is_some()
            {
                return Err(Diagnostic::error(
                    Code::E0203,
                    span,
                    "duplicate macro input name",
                ));
            }
            let (context, symbol) = evaluator.fresh_name(span)?;
            arguments.push(Argument {
                expression,
                name,
                context,
                symbol,
            });
        }
        Ok(Rc::new(Self {
            path: call.path.span,
            arguments,
            names,
            body: call.body.clone().map(Rc::new),
        }))
    }

    pub(super) fn write(&self, writer: &mut Writer, file: &File, origin: Origin) {
        for argument in &self.arguments {
            writer.punctuation(
                Kind::Keyword(Kw::Let),
                Origin {
                    strict: true,
                    ..origin
                },
            );
            writer.binding(
                &argument.symbol,
                Origin {
                    context: argument.context,
                    ..origin
                },
            );
            writer.punctuation(Kind::Eq, origin);
            writer.punctuation(Kind::LParen, origin);
            for &token in file.tokens_in(file.ast.expr(argument.expression).span) {
                writer.copy(file, token);
            }
            writer.punctuation(Kind::RParen, origin);
            writer.punctuation(Kind::Semi, origin);
        }
    }
}

impl Evaluator<'_> {
    pub(super) fn call_input(&mut self, call: Value, key: Value, span: Span) -> Result<Piece> {
        let Value::Call(call) = call else {
            return Err(Diagnostic::error(
                Code::E0301,
                span,
                "expected an open macro call",
            ));
        };
        let index = match key {
            Value::Integer(index) => usize::try_from(index).ok(),
            Value::String(name, _) => call.names.get(name.as_ref()).copied(),
            _ => return Err(error(span, "expected an input index or name")),
        };
        let Some(argument) = index.and_then(|index| call.arguments.get(index)) else {
            return Err(Diagnostic::error(
                Code::E0204,
                span,
                "unknown input in this macro call",
            ));
        };
        Ok(Piece::Inserted(
            Kind::Ident(IdentKind::Value),
            argument.symbol.clone(),
            false,
            Origin {
                context: argument.context,
                ..self.generated
            },
        ))
    }

    pub(super) fn call_member(&mut self, call: &Call, field: &str, span: Span) -> Result<Value> {
        if field == "body" {
            return call
                .body
                .clone()
                .map(Value::Body)
                .ok_or_else(|| error(span, "expected a domain body"));
        }
        if !matches!(field, "view" | "arguments") {
            return Err(error(span, "unknown call projection"));
        }
        self.spend(span, call.arguments.len())?;
        let mut entries = Vec::new();
        for (index, argument) in call.arguments.iter().enumerate() {
            let source = self.file.ast.expr(argument.expression).span;
            entries.push(Value::record([
                ("index", Value::Integer(index.into())),
                ("named", Value::Boolean(argument.name.is_some())),
                (
                    "name",
                    Value::text(argument.name.as_deref().unwrap_or_default()),
                ),
                ("source", self.source(source)?),
                ("span", self.location(source)?),
            ]));
        }
        let arguments = Value::Sequence(entries.into());
        if field == "arguments" {
            return Ok(arguments);
        }
        let body = self.group_view(
            call.body
                .as_ref()
                .map_or(&[], |group| group.content.as_slice()),
        )?;
        Ok(Value::record([
            ("arguments", arguments),
            ("body", body),
            ("has_body", Value::Boolean(call.body.is_some())),
            ("span", self.location(call.path)?),
        ]))
    }
}
