//! Structural expansion between source parsing and name resolution. The
//! immutable parsed file remains available to source tools and interfaces.
mod blocks;
pub(crate) mod domain;
mod observation;
pub(super) mod origins;

use crate::File;
use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};
use lang_syntax::{
    lexer::{IdentKind, Kind, Kw, Token},
    macro_syntax::{
        InputKind, MacroArgument, MacroCall, MacroDefinition, MacroExpression, MacroParameter,
        MacroParameterType, TokenGroup, TokenTree,
    },
    syntax::{Expr, ExprId, Mode, StmtKind, TypeId},
};
use origins::{Origin, Writer};
use std::collections::{BTreeMap, BTreeSet};

pub(super) type QuoteChecks = std::collections::HashMap<ExprId, Vec<(TypeId, ExprId)>>;

impl File {
    pub fn quoted_inputs(&self, block: ExprId) -> &[(TypeId, ExprId)] {
        self.quote_checks
            .get(&block)
            .map(Vec::as_slice)
            .unwrap_or_default()
    }

    fn isolate_quotations(&mut self) {
        let probes: BTreeSet<_> = self
            .tokens()
            .iter()
            .zip(self.origins.iter())
            .filter_map(|(token, origin)| origin.probe.then_some(token.span.start))
            .collect();
        if !probes.is_empty() {
            self.quote_checks = std::sync::Arc::new(
                std::sync::Arc::make_mut(&mut self.ast)
                    .take_quote_probes(|span| probes.contains(&span.start)),
            );
        }
    }

    pub(super) fn tokens_in(&self, span: Span) -> &[Token] {
        let tokens = self.tokens();
        let first = tokens.partition_point(|token| token.span.start < span.start);
        let last =
            tokens.partition_point(|token| token.span.end <= span.end && token.kind != Kind::Eof);
        tokens.get(first..last).unwrap_or_default()
    }
}

fn arguments<'a>(
    definition: &'a MacroDefinition,
    call: &'a MacroCall,
    block: bool,
) -> Result<Vec<(&'a MacroParameter, &'a MacroArgument)>, Diagnostic> {
    let parameters = if block {
        let Some((_, rest)) = definition.parameters.split_last() else {
            return Err(Diagnostic::error(
                Code::E0301,
                call.path.span,
                "unexpected macro body",
            ));
        };
        rest
    } else {
        definition.parameters.as_slice()
    };
    let mut bindings = Vec::new();
    let mut seen = BTreeSet::new();
    for (index, input) in call.arguments.iter().enumerate() {
        let parameter = if let Some(name) = &input.argument.name {
            parameters
                .iter()
                .find(|parameter| parameter.name.value == name.value)
        } else {
            parameters.get(index)
        };
        let Some(parameter) = parameter else {
            return Err(Diagnostic::error(
                Code::E0301,
                call.path.span,
                "unexpected macro argument",
            ));
        };
        if !seen.insert(&parameter.name.value) {
            return Err(Diagnostic::error(
                Code::E0301,
                call.path.span,
                format!("duplicate argument '{}'", parameter.name.value),
            ));
        }
        bindings.push((parameter, input));
    }
    if let Some(missing) = parameters
        .iter()
        .find(|parameter| !seen.contains(&parameter.name.value))
    {
        return Err(Diagnostic::error(
            Code::E0301,
            call.path.span,
            format!("missing argument '{}'", missing.name.value),
        ));
    }
    Ok(bindings)
}

fn single_template(content: &[TokenTree], span: Span) -> Result<&TokenGroup, Diagnostic> {
    let mut nodes = content
        .iter()
        .filter(|tree| !matches!(tree,TokenTree::Token(token) if token.kind==Kind::Newline));
    if let (Some(TokenTree::Token(keyword)), Some(TokenTree::Group(body)), None) =
        (nodes.next(), nodes.next(), nodes.next())
        && keyword.kind == Kind::Keyword(Kw::Macro)
        && body.open.kind == Kind::LBrace
    {
        return Ok(body);
    }
    Err(Diagnostic::error(
        Code::E0810,
        span,
        "expected an expression template",
    ))
}

fn expand_call(
    writer: &mut Writer,
    file: &File,
    span: Span,
    context: usize,
    call: &MacroCall,
    definition: &MacroDefinition,
) -> Result<(), Diagnostic> {
    let invocation = file.authored_span(span);
    let (observations, body) = observation::collect(file, &definition.body)?;
    let template = single_template(body, definition.body.span())?;
    let generated = Origin {
        context,
        authored: file.origin(template.span()).authored,
        invocation: Some(invocation),
        probe: false,
    };
    if !definition.generics.is_empty()
        || !call
            .path
            .segments
            .iter()
            .all(|segment| segment.arguments.is_empty())
    {
        return Err(Diagnostic::error(
            Code::E0810,
            span,
            "expected a macro with ordinary value inputs",
        ));
    }
    writer.punctuation(Kind::LBrace, generated);
    let block = call
        .body
        .as_ref()
        .map(|body| {
            let parameter = definition.parameters.last().ok_or_else(|| {
                Diagnostic::error(Code::E0301, body.span(), "unexpected macro body")
            })?;
            blocks::Block::bind(file, parameter, body)
        })
        .transpose()?;
    let bindings = arguments(definition, call, block.is_some())?;
    for &(parameter, input) in &bindings {
        let MacroParameterType::Input(ty) = &parameter.ty else {
            return Err(Diagnostic::error(
                Code::E0810,
                span,
                "expected a value input",
            ));
        };
        let value = file.ast.expr(input.argument.value);
        let quoted = ty.kind == InputKind::Quote;
        if input.argument.mode != Mode::Plain || input.quote.is_some() != quoted {
            return Err(Diagnostic::error(
                Code::E0405,
                value.span,
                "macro argument mode does not match the parameter",
            ));
        }
        writer.punctuation(
            Kind::Keyword(Kw::Let),
            Origin {
                probe: quoted,
                ..generated
            },
        );
        if quoted {
            writer.push(Kind::Ident(IdentKind::Wildcard), "_", false, generated);
        } else {
            writer.fragment(file, parameter.name.span, context, invocation);
        }
        writer.punctuation(Kind::Colon, generated);
        writer.fragment(file, file.ast.ty(ty.ty).span, context, invocation);
        writer.punctuation(Kind::Eq, generated);
        if ty.kind == InputKind::Static {
            writer.punctuation(Kind::Keyword(Kw::Meta), generated);
        }
        writer.punctuation(Kind::LParen, generated);
        for &token in file.tokens_in(value.span) {
            writer.copy(file, token);
        }
        writer.punctuation(Kind::RParen, generated);
        writer.punctuation(Kind::Semi, generated);
    }
    for observation in observations {
        observation.bind(writer, file, &bindings, generated)?;
    }
    // Isolate the result binding from formal parameters, including a
    // parameter named macro_result. The ordinary checker verifies both
    // directions of the signature, also for unused inputs.
    writer.punctuation(Kind::LBrace, generated);
    writer.punctuation(Kind::Keyword(Kw::Let), generated);
    writer.push(
        Kind::Ident(IdentKind::Value),
        "macro_result",
        false,
        generated,
    );
    writer.punctuation(Kind::Colon, generated);
    writer.fragment(
        file,
        file.ast.ty(definition.result).span,
        context,
        invocation,
    );
    writer.punctuation(Kind::Eq, generated);
    if let Some(block) = block {
        block.insert(writer, file, template, generated)?;
    } else {
        writer.fragment(file, template.span(), context, invocation);
    }
    writer.punctuation(Kind::Semi, generated);
    writer.push(
        Kind::Ident(IdentKind::Value),
        "macro_result",
        false,
        generated,
    );
    writer.punctuation(Kind::RBrace, generated);
    writer.punctuation(Kind::RBrace, generated);
    Ok(())
}

/// Expand outer calls first: a quoted argument need not be expanded at all.
/// Each round uses the same normal parser, with no global state. A fresh
/// context is assigned even to consecutive uses of the same template.
pub(super) fn expand(file: &mut File) -> Result<(), Diagnostic> {
    let mut context = 0;
    let mut remaining = BTreeMap::new();
    let mut ancestors = BTreeMap::new();
    if !file
        .tokens()
        .iter()
        .any(|token| token.kind == Kind::Keyword(Kw::Macro))
    {
        return Ok(());
    }
    loop {
        let mut definitions = BTreeMap::new();
        for &item in &file.ast.items {
            let StmtKind::Macro(definition) = &file.ast.stmt(item).value.kind else {
                continue;
            };
            let mut parameters = BTreeSet::new();
            for parameter in &definition.parameters {
                if !parameters.insert(&parameter.name.value) {
                    return Err(Diagnostic::error(
                        Code::E0203,
                        parameter.name.span,
                        "duplicate macro parameter",
                    ));
                }
            }
            if definitions
                .insert(&definition.name.value, definition.as_ref())
                .is_some()
            {
                return Err(Diagnostic::error(
                    Code::E0203,
                    definition.name.span,
                    "duplicate macro definition",
                ));
            }
        }
        let mut calls = Vec::new();
        for node in file.ast.expressions() {
            if let Expr::Macro(expression) = &node.value
                && let MacroExpression::Call(call) = expression.as_ref()
            {
                calls.push((node.span, call));
            }
        }
        if calls.is_empty() {
            file.isolate_quotations();
            return Ok(());
        }
        calls.sort_by_key(|(span, _)| (span.start, std::cmp::Reverse(span.end)));
        let mut writer = Writer::default();
        let mut tokens = file.tokens().iter().copied().peekable();
        let mut end = 0;
        for (span, call) in calls {
            if span.start < end {
                continue;
            }
            while tokens
                .peek()
                .is_some_and(|token| token.span.start < span.start)
            {
                if let Some(token) = tokens.next() {
                    writer.copy(file, token);
                }
            }
            while tokens
                .peek()
                .is_some_and(|token| token.kind != Kind::Eof && token.span.start < span.end)
            {
                tokens.next();
            }
            let [segment] = call.path.segments.as_slice() else {
                return Err(Diagnostic::error(
                    Code::E0204,
                    call.path.span,
                    "unresolved macro path",
                ));
            };
            let Some(definition) = definitions.get(&segment.name.value) else {
                return Err(Diagnostic::error(
                    Code::E0204,
                    call.path.span,
                    format!("unresolved macro '{}'", segment.name.value),
                ));
            };
            context += 1;
            let root = file.authored_span(span);
            let previous = file.origin(call.path.span).context;
            let name = file.origin(definition.name.span).authored;
            let mut ancestor = previous;
            while let Some(&(parent, source)) = ancestors.get(&ancestor) {
                if source == name {
                    return Err(
                        Diagnostic::error(Code::E0811, span, "recursive macro expansion")
                            .with_label(definition.name.span, "macro defined here"),
                    );
                }
                ancestor = parent;
            }
            ancestors.insert(context, (previous, name));
            let budget = remaining.entry(root).or_insert(file.expansion_budget);
            let Some(rest) = budget.checked_sub(1) else {
                return Err(Diagnostic::error(
                    Code::E0811,
                    span,
                    "macro expansion budget exhausted",
                ));
            };
            *budget = rest;
            expand_call(&mut writer, file, span, context, call, definition)?;
            end = span.end;
        }
        for token in tokens {
            writer.copy(file, token);
        }
        writer.finish(file)?;
    }
}
