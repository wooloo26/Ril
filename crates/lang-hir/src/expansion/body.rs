//! Match structured macro input without reparsing domain text as Ril.
//! Capture only complete groups requested by the selected pattern.
use super::{File, Origin, Writer};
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

fn quoted(group: &TokenGroup) -> Option<&TokenGroup> {
    let [TokenTree::Token(keyword), TokenTree::Group(inner)] = trim_lines(&group.content) else {
        return None;
    };
    (keyword.kind == Kind::Keyword(Kw::Quote)
        && matches!(inner.open.kind, Kind::LParen | Kind::LBrace))
    .then_some(inner)
}

fn binder(pattern: &TokenGroup) -> Result<Option<(Token, Span)>, Diagnostic> {
    let tokens = trim_lines(&pattern.content);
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
    let span = Span::new(colon.span.file, colon.span.end, pattern.close.span.start);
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
                let pattern_input = quoted(expected);
                if expected.open.kind == Kind::LBrace
                    && let Some((name, ty)) = binder(pattern_input.unwrap_or(expected))?
                {
                    let value = quoted(group);
                    if pattern_input.is_some() != value.is_some() {
                        return Ok(false);
                    }
                    let expression = match value {
                        Some(inner) if inner.open.kind == Kind::LBrace => inner.span(),
                        _ => {
                            let content = trim_lines(&value.unwrap_or(group).content);
                            let (Some(first), Some(last)) = (content.first(), content.last())
                            else {
                                return Err(Diagnostic::error(
                                    Code::E0120,
                                    group.span(),
                                    "expected a host expression",
                                ));
                            };
                            first.span().join(last.span())
                        }
                    };
                    captures.inputs.push(Input {
                        name: name.span,
                        ty,
                        expression,
                        quoted: value.is_some(),
                        context: 0,
                    });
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
