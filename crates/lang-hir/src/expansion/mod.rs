//! Structural expansion between source parsing and name resolution. The
//! immutable parsed file remains available to source tools and interfaces.
mod blocks;
mod body;
mod contracts;
mod control;
pub(crate) mod domain;
mod functions;
pub(crate) mod imports;
pub(crate) mod libraries;
pub(super) mod origins;
mod slots;
mod templates;
pub(crate) mod trace;

use crate::File;
use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};
use lang_syntax::{
    lexer::{IdentKind, Kind, Kw, Token},
    macro_syntax::{
        InputKind, MacroArgument, MacroCall, MacroDefinition, MacroExpression, MacroParameter,
        MacroParameterType, MacroPosition, TokenGroup, TokenTree,
    },
    syntax::{Expr, ExprId, Mode, StmtId, StmtKind},
};
use origins::{Origin, Writer};
use std::collections::{BTreeMap, BTreeSet};

pub(super) type QuoteChecks =
    std::collections::HashMap<ExprId, Vec<lang_syntax::syntax::InputCheck>>;

impl File {
    pub fn quoted_inputs(&self, block: ExprId) -> &[lang_syntax::syntax::InputCheck] {
        self.quote_checks
            .get(&block)
            .map(Vec::as_slice)
            .unwrap_or_default()
    }

    /// A strict input is evaluated in source order. Its linear ownership
    /// passes to the generated program only once all strict inputs succeed.
    /// An empty slice delays handoff. The final slot names the whole group.
    pub fn strict_input_handoff(&self, statement: Span) -> Option<&[ExprId]> {
        self.input_handoffs.get(&statement).map(Vec::as_slice)
    }

    fn collect_input_handoffs(&mut self) {
        if !self.origins.iter().any(|origin| origin.strict) {
            return;
        }
        let mut groups = BTreeMap::<usize, Vec<(Span, ExprId)>>::new();
        for node in self.ast.statements() {
            if let StmtKind::Binding(binding) = &node.value.kind
                && let Some(value) = binding.value
            {
                let origin = self.origin(node.span);
                if origin.strict {
                    groups
                        .entry(origin.context)
                        .or_default()
                        .push((node.span, value));
                }
            }
        }
        let mut handoffs = BTreeMap::new();
        for mut inputs in groups.into_values().filter(|inputs| inputs.len() > 1) {
            inputs.sort_by_key(|(span, _)| span.start);
            if let Some(((last, _), before)) = inputs.split_last() {
                for &(span, _) in before {
                    handoffs.insert(span, Vec::new());
                }
                handoffs.insert(*last, inputs.iter().map(|(_, id)| *id).collect());
            }
        }
        self.input_handoffs = std::sync::Arc::new(handoffs);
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

/// An annotation in a macro signature can refer to its generic parameters.
/// Preserve the caller's binding for explicit type arguments, even for a
/// locally shadowed type with the same spelling as a definition-site type.
fn write_signature_type(
    writer: &mut Writer,
    file: &File,
    span: Span,
    call: &MacroCall,
    definition: &MacroDefinition,
    context: usize,
    invocation: Span,
) -> Result<(), Diagnostic> {
    let Some(segment) = call.path.segments.last() else {
        return Err(Diagnostic::error(
            Code::E0204,
            call.path.span,
            "expected macro name",
        ));
    };
    let mut previous = span.start;
    for &token in file.tokens_in(span) {
        if token.kind != Kind::Ident(IdentKind::Pascal) {
            continue;
        }
        let Some((index, parameter)) = definition
            .generics
            .iter()
            .enumerate()
            .find(|(_, parameter)| parameter.name.value == token.text(file.source()))
        else {
            continue;
        };
        if segment.arguments.is_empty()
            && parameter.bound.is_empty()
            && !parameter.is_effect
            && parameter.default.is_none()
        {
            writer.fragment(
                file,
                Span::new(span.file, previous, token.span.start),
                context,
                invocation,
            );
            writer.push(
                token.kind,
                token.text(file.source()),
                token.tight_left,
                Origin {
                    authored: file.origin(parameter.name.span).authored,
                    context,
                    invocation: Some(invocation),
                    inferred: true,
                    strict: false,
                    probe: false,
                },
            );
            previous = token.span.end;
            continue;
        }
        let Some(argument) = segment
            .arguments
            .get(index)
            .and_then(lang_syntax::syntax::GenericArg::as_type_id)
        else {
            return Err(Diagnostic::error(
                Code::E0306,
                call.path.span,
                "expected an explicit macro type argument",
            ));
        };
        writer.fragment(
            file,
            Span::new(span.file, previous, token.span.start),
            context,
            invocation,
        );
        for &actual in file.tokens_in(file.ast.ty(argument).span) {
            writer.copy(file, actual);
        }
        previous = token.span.end;
    }
    writer.fragment(
        file,
        Span::new(span.file, previous, span.end),
        context,
        invocation,
    );
    Ok(())
}

struct CallSite<'a> {
    span: Span,
    position: Option<MacroPosition>,
    call: &'a MacroCall,
    definition: &'a MacroDefinition,
}

fn expand_call(
    writer: &mut Writer,
    file: &File,
    site: CallSite<'_>,
    remaining: &mut u64,
    next_context: &mut usize,
) -> Result<(), Diagnostic> {
    let CallSite {
        span,
        position,
        call,
        definition,
    } = site;
    let context = *next_context;
    let invocation = file.authored_span(domain::invocation_span(file, span));
    let template = single_template(&definition.body.content, definition.body.span()).ok();
    let computed = position.is_some()
        || template.is_none()
        || !definition.generics.is_empty()
        || definition
            .parameters
            .iter()
            .any(|parameter| {
                matches!(&parameter.ty, MacroParameterType::Generator { .. })
                    || matches!(&parameter.ty, MacroParameterType::Input(input) if input.kind == InputKind::Quote)
                    || body::view_kind(file, parameter).is_some()
            });
    let generated = Origin {
        context,
        authored: file.origin(definition.body.span()).authored,
        invocation: Some(invocation),
        probe: false,
        strict: false,
        inferred: false,
    };
    if position.is_some_and(|position| position != MacroPosition::Statements) {
        return templates::expand(
            writer,
            file,
            call,
            definition,
            position,
            generated,
            remaining,
            next_context,
        );
    }
    if !computed
        && call
            .path
            .segments
            .iter()
            .any(|segment| !segment.arguments.is_empty())
    {
        return Err(Diagnostic::error(
            Code::E0314,
            call.path.span,
            "unexpected macro type arguments",
        ));
    }
    writer.punctuation(Kind::LBrace, generated);
    contracts::witness(writer, file, definition, call, generated);
    let mut block = None;
    if let Some(input) = &call.body {
        let parameter = definition
            .parameters
            .last()
            .ok_or_else(|| Diagnostic::error(Code::E0301, input.span(), "unexpected macro body"))?;
        if body::view_kind(file, parameter).is_none() && !computed {
            block = Some(blocks::Block::bind(file, parameter, input)?);
        }
    }
    let bindings = if body::open_call(file, definition) {
        Vec::new()
    } else {
        arguments(definition, call, call.body.is_some())?
    };
    contracts::shared_types(writer, file, definition, call, &bindings, generated);
    for &(parameter, input) in &bindings {
        let MacroParameterType::Input(ty) = &parameter.ty else {
            contracts::generator(writer, file, definition, call, generated, parameter, input)?;
            continue;
        };
        let detached = computed && ty.kind == InputKind::Static;
        if detached
            && call
                .path
                .segments
                .last()
                .is_none_or(|segment| segment.arguments.is_empty())
        {
            continue;
        }
        let value = file.ast.expr(input.argument.value);
        let quoted = ty.kind == InputKind::Quote;
        if input.argument.mode != Mode::Plain || input.quote.is_some() != quoted {
            return Err(Diagnostic::error(
                Code::E0405,
                value.span,
                "macro argument mode does not match the parameter",
            ));
        }
        if detached {
            writer.punctuation(
                Kind::Keyword(Kw::Meta),
                Origin {
                    probe: true,
                    ..generated
                },
            );
        }
        writer.punctuation(
            Kind::Keyword(Kw::Let),
            Origin {
                probe: quoted,
                strict: ty.kind == InputKind::Value,
                ..generated
            },
        );
        if quoted || detached {
            writer.push(Kind::Ident(IdentKind::Wildcard), "_", false, generated);
        } else {
            writer.fragment(file, parameter.name.span, context, invocation);
        }
        writer.punctuation(Kind::Colon, generated);
        write_signature_type(
            writer,
            file,
            file.ast.ty(ty.ty).span,
            call,
            definition,
            context,
            invocation,
        )?;
        writer.punctuation(Kind::Eq, generated);
        if ty.kind == InputKind::Static && !detached {
            writer.punctuation(Kind::Keyword(Kw::Meta), generated);
        }
        // Grouping preserves precedence, but an input mismatch belongs to
        // the caller's expression, never to the generated let declaration.
        let input_origin = file.origin(value.span);
        writer.punctuation(Kind::LParen, input_origin);
        for &token in file.tokens_in(value.span) {
            writer.copy(file, token);
        }
        writer.punctuation(Kind::RParen, input_origin);
        writer.punctuation(Kind::Semi, generated);
    }
    if position == Some(MacroPosition::Statements) {
        templates::expand(
            writer,
            file,
            call,
            definition,
            position,
            generated,
            remaining,
            next_context,
        )?;
        // Keep generated locals within this invocation. A statement sequence
        // cannot supply an accidental tail value to the surrounding block.
        writer.punctuation(Kind::Semi, generated);
        writer.punctuation(Kind::LParen, generated);
        writer.punctuation(Kind::RParen, generated);
        writer.punctuation(Kind::RBrace, generated);
        return Ok(());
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
    write_signature_type(
        writer,
        file,
        file.ast.ty(definition.result).span,
        call,
        definition,
        context,
        invocation,
    )?;
    writer.punctuation(Kind::Eq, generated);
    {
        match (template, block) {
            (Some(template), Some(block)) => {
                blocks::Block::insert_all(&[block], writer, file, template, generated)?;
            }

            (Some(template), None) if !computed => {
                writer.fragment(file, template.span(), context, invocation);
            }
            (_, None) => templates::expand(
                writer,
                file,
                call,
                definition,
                position,
                generated,
                remaining,
                next_context,
            )?,
            _ => {
                return Err(Diagnostic::error(
                    Code::E0810,
                    span,
                    "expected a template for an inline block",
                ));
            }
        }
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
pub(super) fn expand(file: &mut File, program: &crate::Program) -> Result<(), Diagnostic> {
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
    let extra = libraries::attach(program, file)?;
    loop {
        // A declaration template may itself define a domain function.
        // The new body must be an invocation before scanning this round.
        functions::expand(file)?;
        let mut positions: BTreeMap<_, _> = file
            .ast
            .macro_insertions()
            .iter()
            .map(|insertion| (file.ast.expr(insertion.expression).span, insertion.position))
            .collect();
        // Whole expression statements stay ordinary expressions unless the
        // resolved signature explicitly requests statement insertion.
        let mut record = |items: &[StmtId], position| {
            for &id in items {
                if let StmtKind::Expr(expression) = file.ast.stmt(id).value.kind
                    && !file.ast.is_grouped(expression)
                    && matches!(file.ast.expr(expression).value, Expr::Macro(_))
                {
                    positions.insert(file.ast.expr(expression).span, position);
                }
            }
        };
        record(&file.ast.items, MacroPosition::Declarations);
        for statement in file.ast.statements() {
            if let StmtKind::Sub { items, .. } = &statement.value.kind {
                record(items, MacroPosition::Declarations);
            }
        }
        for expression in file.ast.expressions() {
            if let Expr::Block { statements, .. } = &expression.value {
                record(statements, MacroPosition::Statements);
            }
        }
        let mut tuples = slots::Tuples::collect(file, &mut positions);
        let mut calls = Vec::new();
        for node in file.ast.expressions() {
            if let Expr::Macro(expression) = &node.value
                && let MacroExpression::Call(call) = expression.as_ref()
            {
                calls.push((node.span, call));
            }
        }
        if calls.is_empty() {
            libraries::detach(file, extra)?;
            file.isolate_quotations();
            file.collect_input_handoffs();
            control::check(file)?;
            return Ok(());
        }
        calls.sort_by_key(|(span, _)| (span.start, std::cmp::Reverse(span.end)));
        let mut writer = Writer::default();
        let mut tokens = file.tokens().iter().copied().peekable();
        let mut end = 0;
        let mut traces = Vec::new();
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
            let definition =
                libraries::resolve(file, &call.path, file.origin(call.path.span).authored)?;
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
            let result = templates::result_position(&file.ast, definition.result);
            let tuple = tuples.resolve(file, span, definition, result);
            let position = tuple
                .or_else(|| positions.get(&span).copied())
                .filter(|&position| {
                    !matches!(
                        position,
                        MacroPosition::Statements | MacroPosition::Declarations
                    ) || result == Some(position)
                        || templates::returns_sequence(file, definition)
                });
            if result.is_some() && result != position {
                return Err(Diagnostic::error(
                    Code::E0301,
                    span,
                    "macro output does not match the insertion position",
                ));
            }
            let site = CallSite {
                span,
                position,
                call,
                definition,
            };
            let mut trace = trace::MacroExpansion::call(file, &site, context);
            if let Some(position) = position
                && (position.comma_separated() || position == MacroPosition::Type)
            {
                let count = slots::expand(&mut writer, file, site, budget, &mut context, position)?;
                if tuple.is_some() {
                    tuples.account(span, count);
                }
                if count == 0 && position.comma_separated() {
                    while tokens
                        .peek()
                        .is_some_and(|token| token.kind == Kind::Newline)
                    {
                        tokens.next();
                    }
                    tokens.next_if(|token| token.kind == Kind::Comma);
                }
            } else {
                expand_call(&mut writer, file, site, budget, &mut context)?;
            }
            if !writer.macro_inputs.is_empty() {
                writer.macro_inputs.sort_by_key(|input| input.span.start);
                // The selected body describes its actual holes. The whole
                // body placeholder must not count as a second input.
                trace.inputs.truncate(call.arguments.len());
                trace.inputs.append(&mut writer.macro_inputs);
            }
            traces.push(trace);
            end = span.end;
        }
        tuples.validate()?;
        for token in tokens {
            writer.copy(file, token);
        }
        writer.finish(file)?;
        file.record_expansions(traces);
        domain::expand(file, program.target)?;
    }
}
