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

pub(super) struct Body<'a> {
    pub template: &'a TokenGroup,
    pub blocks: Vec<Block<'a>>,
    inputs: Vec<Input>,
}

struct Input {
    name: Span,
    ty: Span,
    expression: Span,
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
    let [TokenTree::Token(keyword), rest @ ..] = trim_lines(&pattern.content) else {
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

fn matches_body<'a>(
    file: &'a File,
    pattern: &[TokenTree],
    input: &'a [TokenTree],
    captures: &mut Body<'a>,
) -> Result<bool, Diagnostic> {
    let mut pattern = trim_lines(pattern);
    let mut input = trim_lines(input);
    while let [part, rest @ ..] = pattern {
        let [actual, remaining @ ..] = input else {
            return Ok(false);
        };
        match (part, actual) {
            (TokenTree::Token(expected), TokenTree::Token(actual))
                if expected.kind == actual.kind
                    && expected.text(file.source()) == actual.text(file.source()) => {}
            (TokenTree::Group(expected), TokenTree::Group(group))
                if expected.open.kind == group.open.kind =>
            {
                if let Some((name, ty)) = binder(file, expected)? {
                    if trim_lines(&group.content).is_empty() {
                        return Err(Diagnostic::error(
                            Code::E0120,
                            group.span(),
                            "expected a host expression",
                        ));
                    }
                    match group.open.kind {
                        Kind::LBrace => captures.inputs.push(Input {
                            name: name.span,
                            ty,
                            expression: group.contents_span(),
                        }),
                        Kind::LBracket => {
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
        && matches!(name.name.value.as_str(), "Body" | "Text"))
    .then_some(&name.name.value)
}

pub(super) fn is_match(group: &TokenGroup) -> bool {
    matches!(trim_lines(&group.content).first(), Some(TokenTree::Token(token)) if token.kind == Kind::Keyword(Kw::Match))
}

impl<'a> Body<'a> {
    pub(super) fn select(
        file: &'a File,
        parameter: &MacroParameter,
        program: &'a TokenGroup,
        input: &'a TokenGroup,
    ) -> Result<Self, Diagnostic> {
        let [
            TokenTree::Token(keyword),
            TokenTree::Token(name),
            TokenTree::Group(arms),
            trailing @ ..,
        ] = trim_lines(&program.content)
        else {
            return Err(Diagnostic::error(
                Code::E0810,
                program.span(),
                "expected a match on the macro body",
            ));
        };
        if keyword.kind != Kind::Keyword(Kw::Match)
            || name.text(file.source()) != parameter.name.value
            || arms.open.kind != Kind::LBrace
            || !trim_lines(trailing).is_empty()
        {
            return Err(Diagnostic::error(
                Code::E0810,
                program.span(),
                "expected a match on the macro body",
            ));
        }
        let mut rest = trim_lines(&arms.content);
        while !rest.is_empty() {
            let (pattern, tail) = match rest {
                [
                    TokenTree::Token(marker),
                    TokenTree::Group(pattern),
                    tail @ ..,
                ] if marker.kind == Kind::Keyword(Kw::Macro)
                    && pattern.open.kind == Kind::LBrace =>
                {
                    (Some(pattern), tail)
                }
                [TokenTree::Token(wildcard), tail @ ..]
                    if wildcard.kind == Kind::Ident(IdentKind::Wildcard) =>
                {
                    (None, tail)
                }
                _ => {
                    return Err(Diagnostic::error(
                        Code::E0120,
                        arms.span(),
                        "expected macro pattern or wildcard",
                    ));
                }
            };
            let [TokenTree::Token(arrow), tail @ ..] = trim_lines(tail) else {
                return Err(Diagnostic::error(
                    Code::E0120,
                    arms.span(),
                    "missing match result",
                ));
            };
            if arrow.kind != Kind::Arrow {
                return Err(Diagnostic::error(Code::E0120, arrow.span, "expected '->'"));
            }
            match trim_lines(tail) {
                [
                    TokenTree::Token(marker),
                    TokenTree::Group(template),
                    tail @ ..,
                ] if marker.kind == Kind::Keyword(Kw::Macro)
                    && template.open.kind == Kind::LBrace =>
                {
                    let mut capture = Self {
                        template,
                        blocks: Vec::new(),
                        inputs: Vec::new(),
                    };
                    if let Some(pattern) = pattern
                        && !matches_body(file, &pattern.content, &input.content, &mut capture)?
                    {
                        rest = trim_lines(tail);
                        continue;
                    }
                    let mut names = std::collections::BTreeSet::new();
                    for key in capture
                        .inputs
                        .iter()
                        .map(|slot| {
                            file.source_text()
                                .get(slot.name.start..slot.name.end)
                                .unwrap_or_default()
                        })
                        .chain(capture.blocks.iter().map(Block::name))
                    {
                        if !names.insert(key) {
                            return Err(Diagnostic::error(
                                Code::E0347,
                                arms.span(),
                                "duplicate macro pattern binding",
                            ));
                        }
                    }
                    return Ok(capture);
                }
                [
                    TokenTree::Token(module),
                    TokenTree::Token(separator),
                    TokenTree::Token(function),
                    TokenTree::Group(arguments),
                    ..,
                ] if pattern.is_none()
                    && module.text(file.source()) == "Meta"
                    && separator.kind == Kind::ColonColon
                    && function.text(file.source()) == "compile_error" =>
                {
                    let text = arguments.contents_span();
                    let message = file
                        .source_text()
                        .get(text.start..text.end)
                        .unwrap_or_default()
                        .trim()
                        .trim_matches('"');
                    return Err(Diagnostic::error(Code::E0832, input.span(), message));
                }
                _ => {
                    return Err(Diagnostic::error(
                        Code::E0120,
                        arrow.span,
                        "expected template or compile-time error",
                    ));
                }
            }
        }
        Err(Diagnostic::error(
            Code::E0303,
            input.span(),
            "no matching macro pattern",
        ))
    }

    pub(super) fn bind_values(&self, writer: &mut Writer, file: &File, origin: Origin) {
        let invocation = origin.invocation.unwrap_or(origin.authored);
        for slot in &self.inputs {
            writer.punctuation(Kind::Keyword(Kw::Let), origin);
            writer.fragment(file, slot.name, origin.context, invocation);
            writer.punctuation(Kind::Colon, origin);
            writer.fragment(file, slot.ty, origin.context, invocation);
            writer.punctuation(Kind::Eq, origin);
            writer.punctuation(Kind::LParen, origin);
            for &token in file.tokens_in(slot.expression) {
                writer.copy(file, token);
            }
            writer.punctuation(Kind::RParen, origin);
            writer.punctuation(Kind::Semi, origin);
        }
    }
}
