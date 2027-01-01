//! A domain function exposes its declared parameters to its macro. Materialize
//! one ordinary call inside its body before resolution. No call-site expression
//! from a later invocation of that function is available to the macro.
use super::{File, Origin, Writer};
use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};
use lang_syntax::{
    lexer::{Kind, Kw},
    macro_syntax::MacroExpression,
    syntax::{Expr, Mode, StmtKind},
};

pub(super) fn expand(file: &mut File) -> Result<(), Diagnostic> {
    let mut functions = Vec::new();
    for statement in file.ast.statements() {
        let StmtKind::Function(function) = &statement.value.kind else {
            continue;
        };
        let Some(id) = function.body else {
            continue;
        };
        let Expr::Macro(expression) = &file.ast.expr(id).value else {
            continue;
        };
        let MacroExpression::FunctionBody { path, body } = expression.as_ref() else {
            continue;
        };
        let prefix = file.tokens_in(Span::new(
            file.id,
            statement.span.start,
            function.name.span.start,
        ));
        let start = prefix.iter().rev().find(|token| {
            token.kind == Kind::Keyword(Kw::Macro) && token.span.end <= path.span.start
        });
        let end = prefix
            .iter()
            .find(|token| token.kind == Kind::RParen && token.span.start >= path.span.end);
        let (Some(start), Some(end)) = (start, end) else {
            return Err(Diagnostic::error(
                Code::E0120,
                path.span,
                "expected a macro function prefix",
            ));
        };
        functions.push((start.span.join(end.span), function, path, body));
    }
    if functions.is_empty() {
        return Ok(());
    }
    functions.sort_by_key(|(prefix, ..)| prefix.start);
    let mut tokens = file.tokens().iter().copied().peekable();
    let mut writer = Writer::default();
    for (prefix, function, path, body) in functions {
        while let Some(token) = tokens.next_if(|token| token.span.start < body.span().start) {
            if !(prefix.start <= token.span.start && token.span.end <= prefix.end) {
                writer.copy(file, token);
            }
        }
        while tokens
            .next_if(|token| token.span.start < body.span().end)
            .is_some()
        {}
        let invocation = file.authored_span(body.span());
        let generated = Origin {
            authored: invocation,
            context: 0,
            invocation: Some(invocation),
            probe: false,
            strict: false,
            inferred: false,
        };
        writer.punctuation(Kind::LBrace, generated);
        writer.push(Kind::Keyword(Kw::Macro), "macro", false, generated);
        writer.push(Kind::LParen, "(", true, generated);
        for &token in file.tokens_in(path.span) {
            writer.copy(file, token);
        }
        writer.push(Kind::LParen, "(", true, generated);
        for parameter in &function.signature.params {
            let Some(name) = &parameter.name else {
                return Err(Diagnostic::error(
                    Code::E0120,
                    function.name.span,
                    "a domain function requires parameter names",
                ));
            };
            if parameter.mode != Mode::Plain {
                return Err(Diagnostic::error(
                    Code::E0405,
                    name.span,
                    "a domain function requires plain value parameters",
                ));
            }
            for &token in file.tokens_in(name.span) {
                writer.copy(file, token);
            }
            writer.punctuation(Kind::Comma, generated);
        }
        writer.punctuation(Kind::RParen, generated);
        for &token in file.tokens_in(body.span()) {
            writer.copy(file, token);
        }
        writer.punctuation(Kind::RParen, generated);
        writer.punctuation(Kind::RBrace, generated);
    }
    for token in tokens {
        writer.copy(file, token);
    }
    writer.finish(file)
}
