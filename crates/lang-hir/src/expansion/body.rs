//! Match structured macro input without reparsing domain text as Ril.
//! Capture only complete groups requested by the selected pattern.
use super::{File, Origin, Writer, blocks::Block};
use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};
use lang_syntax::{
    lexer::{IdentKind, Kind, Kw, Token},
    macro_syntax::{InputKind, MacroParameter, MacroParameterType, TokenGroup, TokenTree},
    syntax::Type,
};

#[derive(Default)]
pub(super) struct Captures {
    pub inputs: Vec<Input>,
    pub blocks: Vec<Block>,
    pub groups: Vec<(String, Vec<TokenTree>)>,
}

pub(super) struct Input {
    pub name: Span,
    pub ty: Span,
    pub expression: Span,
    pub quoted: bool,
    pub context: usize,
}

fn trim_lines(mut content: &[TokenTree]) -> &[TokenTree] {
    while let [TokenTree::Token(token), rest @ ..] = content
        && matches!(token.kind, Kind::Newline | Kind::Semi)
    {
        content = rest;
    }
    content
}

fn binder(file: &File, pattern: &TokenGroup) -> Result<Option<(Token, Span)>, Diagnostic> {
    let mut tokens = trim_lines(&pattern.content);
    if let [TokenTree::Token(quote), rest @ ..] = tokens
        && quote.text(file.source()) == "quote"
    {
        tokens = trim_lines(rest);
    }
    let [TokenTree::Token(keyword), rest @ ..] = tokens else {
        return Ok(None);
    };
    if keyword.kind != Kind::Keyword(Kw::Let) {
        return Ok(None);
    }
    let [TokenTree::Token(name), TokenTree::Token(colon), ty @ ..] = rest else {
        return Err(Diagnostic::error(
            Code::E0120,
            pattern.span(),
            "expected a typed pattern binding",
        ));
    };
    if name.kind != Kind::Ident(IdentKind::Value) || colon.kind != Kind::Colon || ty.is_empty() {
        return Err(Diagnostic::error(
            Code::E0120,
            name.span,
            "expected a name and input type",
        ));
    }
    let span = Span::new(file.id, colon.span.end, pattern.close.span.start);
    Ok(Some((*name, span)))
}

fn matches_body(
    file: &File,
    pattern: &[TokenTree],
    input: &[TokenTree],
    captures: &mut Captures,
) -> Result<bool, Diagnostic> {
    let mut pattern = trim_lines(pattern);
    let mut input = trim_lines(input);
    while let [part, rest @ ..] = pattern {
        if let TokenTree::Token(dots) = part
            && dots.kind == Kind::DotDot
            && let [TokenTree::Token(name), tail @ ..] = rest
            && name.kind == Kind::Ident(IdentKind::Value)
            && trim_lines(tail).is_empty()
        {
            captures
                .groups
                .push((name.text(file.source()).to_owned(), input.to_vec()));
            return Ok(true);
        }
        let [actual, remaining @ ..] = input else {
            return Ok(false);
        };
        match (part, actual) {
            (TokenTree::Token(keyword), _)
                if keyword.kind == Kind::Keyword(Kw::Let)
                    && let [TokenTree::Token(name), tail @ ..] = rest
                    && name.kind == Kind::Ident(IdentKind::Value) =>
            {
                captures
                    .groups
                    .push((name.text(file.source()).to_owned(), vec![actual.clone()]));
                pattern = trim_lines(tail);
                input = trim_lines(remaining);
                continue;
            }
            (TokenTree::Token(expected), TokenTree::Token(actual))
                if expected.kind == actual.kind
                    && expected.text(file.source()) == actual.text(file.source()) => {}
            (TokenTree::Group(expected), TokenTree::Group(group))
                if expected.open.kind == group.open.kind =>
            {
                let quoted = matches!(trim_lines(&expected.content).first(),
                    Some(TokenTree::Token(token)) if token.text(file.source()) == "quote");
                if let Some((name, ty)) = binder(file, expected)? {
                    if trim_lines(&group.content).is_empty() {
                        return Err(Diagnostic::error(
                            Code::E0120,
                            group.span(),
                            "expected a host expression",
                        ));
                    }
                    match group.open.kind {
                        Kind::LBrace => {
                            let mut content = trim_lines(&group.content);
                            let granted = matches!(content.first(), Some(TokenTree::Token(token)) if token.text(file.source()) == "quote" && content.len() > 1);
                            if granted != quoted {
                                return Ok(false);
                            }
                            if quoted {
                                content = trim_lines(content.get(1..).unwrap_or_default());
                            }
                            let (Some(first), Some(last)) = (content.first(), content.last())
                            else {
                                return Err(Diagnostic::error(
                                    Code::E0120,
                                    group.span(),
                                    "expected a host expression",
                                ));
                            };
                            captures.inputs.push(Input {
                                name: name.span,
                                ty,
                                expression: first.span().join(last.span()),
                                quoted,
                                context: 0,
                            });
                        }
                        Kind::LBracket if !quoted => {
                            let before = file.tokens().partition_point(|token| {
                                token.span.start < expected.open.span.start
                            });
                            if !matches!(before.checked_sub(1).and_then(|index|file.tokens().get(index)),Some(token) if token.kind==Kind::Keyword(Kw::Macro))
                            {
                                return Err(Diagnostic::error(
                                    Code::E0405,
                                    expected.span(),
                                    "an inline pattern requires macro[let name: Type]",
                                ));
                            }
                            captures.blocks.push(Block::expression(
                                name.text(file.source()),
                                ty,
                                group.contents_span(),
                            ));
                        }
                        _ => {
                            return Err(Diagnostic::error(
                                Code::E0120,
                                expected.span(),
                                "expected a brace or inline input",
                            ));
                        }
                    }
                } else if !matches_body(file, &expected.content, &group.content, captures)? {
                    return Ok(false);
                }
            }
            _ => return Ok(false),
        }
        pattern = trim_lines(rest);
        input = trim_lines(remaining);
    }
    Ok(input.is_empty())
}

pub(super) fn view_kind<'a>(file: &'a File, parameter: &MacroParameter) -> Option<&'a str> {
    let MacroParameterType::Input(input) = &parameter.ty else {
        return None;
    };
    let Type::Named(path) = &file.ast.ty(input.ty).value else {
        return None;
    };
    let [module, name] = path.segments.as_slice() else {
        return None;
    };
    (input.kind == InputKind::Value
        && module.name.value == "Macro"
        && module.arguments.is_empty()
        && name.arguments.is_empty()
        && matches!(name.name.value.as_str(), "Body" | "Text" | "Call"))
    .then_some(&name.name.value)
}

impl Captures {
    pub(super) fn select(
        file: &File,
        pattern: &TokenGroup,
        actual: &[TokenTree],
    ) -> Result<Option<Self>, Diagnostic> {
        let mut captures = Self::default();
        if !matches_body(file, &pattern.content, actual, &mut captures)? {
            return Ok(None);
        }
        let mut names = std::collections::BTreeSet::new();
        for key in captures
            .inputs
            .iter()
            .map(|slot| slot.name(file))
            .chain(captures.blocks.iter().map(Block::name))
            .chain(captures.groups.iter().map(|(name, _)| name.as_str()))
        {
            if !names.insert(key) {
                return Err(Diagnostic::error(
                    Code::E0347,
                    pattern.span(),
                    "duplicate macro pattern binding",
                ));
            }
        }
        Ok(Some(captures))
    }
}

impl Input {
    pub(super) fn name<'a>(&self, file: &'a File) -> &'a str {
        file.source_text()
            .get(self.name.start..self.name.end)
            .unwrap_or_default()
    }

    pub(super) fn bind(&self, writer: &mut Writer, file: &File, generated: Origin) {
        let origin = Origin {
            context: self.context,
            ..generated
        };
        let invocation = origin.invocation.unwrap_or(origin.authored);
        writer.punctuation(
            Kind::Keyword(Kw::Let),
            Origin {
                probe: self.quoted,
                strict: !self.quoted,
                ..generated
            },
        );
        if self.quoted {
            writer.push(Kind::Ident(IdentKind::Wildcard), "_", false, origin);
        } else {
            writer.fragment(file, self.name, origin.context, invocation);
        }
        writer.punctuation(Kind::Colon, origin);
        writer.fragment(file, self.ty, origin.context, invocation);
        writer.punctuation(Kind::Eq, origin);
        writer.punctuation(Kind::LParen, origin);
        for &token in file.tokens_in(self.expression) {
            writer.copy(file, token);
        }
        writer.punctuation(Kind::RParen, origin);
        writer.punctuation(Kind::Semi, origin);
    }
}

pub(super) fn open_call(file: &File, definition: &super::MacroDefinition) -> bool {
    matches!(definition.parameters.as_slice(), [parameter] if view_kind(file, parameter) == Some("Call"))
}

pub(super) fn argument_name(file: &File, input: &super::MacroArgument) -> Option<String> {
    let argument = &input.argument;
    if let Some(name) = &argument.name {
        return Some(name.value.clone());
    }
    if file.ast.is_grouped(argument.value) {
        return None;
    }
    let lang_syntax::syntax::Expr::Path(path) = &file.ast.expr(argument.value).value else {
        return None;
    };
    let [segment] = path.segments.as_slice() else {
        return None;
    };
    segment
        .arguments
        .is_empty()
        .then(|| segment.name.value.clone())
}
