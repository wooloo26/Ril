//! A source view is data, never an input to the parser. Encode it as one
//! literal token so braces, quotes and comments cannot become syntax.
use super::{File, MacroArgument, MacroParameter, Origin, Writer};
use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};
use lang_syntax::{
    lexer::{IdentKind, Kind, Kw},
    macro_syntax::{TokenGroup, TokenTree},
};

pub(super) struct Observation<'a> {
    binding: Span,
    parameter: &'a str,
}

pub(super) fn collect<'a>(
    file: &'a File,
    group: &'a TokenGroup,
) -> Result<(Vec<Observation<'a>>, &'a [TokenTree]), Diagnostic> {
    let mut rest = group.content.as_slice();
    let mut observations = Vec::new();
    loop {
        while let [TokenTree::Token(token), tail @ ..] = rest
            && matches!(token.kind, Kind::Newline | Kind::Semi)
        {
            rest = tail;
        }
        let [
            TokenTree::Token(keyword),
            TokenTree::Token(binding),
            TokenTree::Token(equal),
            TokenTree::Token(module),
            TokenTree::Token(separator),
            TokenTree::Token(function),
            TokenTree::Group(inputs),
            tail @ ..,
        ] = rest
        else {
            break;
        };
        if keyword.kind != Kind::Keyword(Kw::Let)
            || binding.kind != Kind::Ident(IdentKind::Value)
            || equal.kind != Kind::Eq
            || module.text(file.source()) != "Meta"
            || separator.kind != Kind::ColonColon
            || function.text(file.source()) != "source"
            || inputs.open.kind != Kind::LParen
        {
            break;
        }
        let [TokenTree::Token(argument)] = inputs.content.as_slice() else {
            return Err(Diagnostic::error(
                Code::E0314,
                inputs.span(),
                "expected a single macro parameter",
            ));
        };
        observations.push(Observation {
            binding: binding.span,
            parameter: argument.text(file.source()),
        });
        rest = tail;
    }
    Ok((observations, rest))
}

impl Observation<'_> {
    pub(super) fn bind(
        &self,
        writer: &mut Writer,
        file: &File,
        arguments: &[(&MacroParameter, &MacroArgument)],
        generated: Origin,
    ) -> Result<(), Diagnostic> {
        let (_, input) = arguments
            .iter()
            .find(|(parameter, _)| parameter.name.value == self.parameter)
            .ok_or_else(|| {
                Diagnostic::error(
                    Code::E0204,
                    self.binding,
                    "source observation requires a macro parameter",
                )
            })?;
        let span = file.ast.expr(input.argument.value).span;
        let source = file.authored_span(span);
        let text = file
            .original()
            .source_text()
            .get(source.start..source.end)
            .ok_or_else(|| {
                Diagnostic::error(Code::E0814, span, "source unavailable for this input")
            })?;
        let mut hashes = 1;
        for suffix in text.split('"').skip(1) {
            hashes = hashes.max(suffix.bytes().take_while(|&byte| byte == b'#').count() + 1);
        }
        let fence = "#".repeat(hashes);
        writer.punctuation(Kind::Keyword(Kw::Let), generated);
        writer.fragment(
            file,
            self.binding,
            generated.context,
            generated.invocation.unwrap_or(self.binding),
        );
        writer.punctuation(Kind::Eq, generated);
        writer.push(
            Kind::RawString,
            &format!("{fence}\"{text}\"{fence}"),
            false,
            generated,
        );
        writer.punctuation(Kind::Semi, generated);
        Ok(())
    }
}
