//! Type-only checks for an explicit specialization. Copy the declaration
//! and application into a detached lexical scope. The ordinary generic
//! checker then handles aliases, user predicates, and dependent constraints
//! even when no value in the chosen template mentions the parameter.
use super::{File, MacroCall, MacroDefinition, Origin, Writer};
use lang_source::span::Span;
use lang_syntax::lexer::{IdentKind, Kind, Kw};

pub(super) fn witness(
    writer: &mut Writer,
    file: &File,
    definition: &MacroDefinition,
    call: &MacroCall,
    generated: Origin,
) {
    let Some(segment) = call.path.segments.last() else {
        return;
    };
    if definition.generics.is_empty() {
        return;
    }
    let infer = segment.arguments.is_empty();
    if infer
        && !definition
            .generics
            .iter()
            .any(|parameter| !parameter.bound.is_empty())
    {
        return;
    }
    let header = Span::new(
        file.id,
        definition.name.span.end,
        definition
            .parameters
            .first()
            .map_or(file.ast.ty(definition.result).span.start, |input| {
                input.name.span.start
            }),
    );
    let Some(close) = file
        .tokens_in(header)
        .iter()
        .rfind(|token| token.kind == Kind::Gt)
    else {
        return;
    };
    let Some(site) = generated.invocation else {
        return;
    };
    let formal = Span::new(file.id, header.start, close.span.end);
    let actual = Span::new(file.id, segment.name.span.end, call.path.span.end);
    let type_name = Kind::Ident(IdentKind::Pascal);
    // let _: () = { () where type Parameters<T ...> = ()
    //                       type Application = Parameters<...> }
    writer.punctuation(
        Kind::Keyword(Kw::Let),
        Origin {
            probe: true,
            ..generated
        },
    );
    writer.push(Kind::Ident(IdentKind::Wildcard), "_", false, generated);
    writer.punctuation(Kind::Colon, generated);
    let unit = |writer: &mut Writer| {
        writer.punctuation(Kind::LParen, generated);
        writer.punctuation(Kind::RParen, generated);
    };
    unit(writer);
    writer.punctuation(Kind::Eq, generated);
    writer.punctuation(Kind::LBrace, generated);
    unit(writer);
    writer.push(Kind::Newline, "\n", false, generated);
    writer.push(Kind::Keyword(Kw::Where), "where", false, generated);
    writer.push(Kind::Keyword(Kw::Type), "type", false, generated);
    writer.push(type_name, "Parameters", false, generated);
    writer.fragment(file, formal, generated.context, site);
    writer.punctuation(Kind::Eq, generated);
    unit(writer);
    writer.punctuation(Kind::Semi, generated);
    writer.push(Kind::Keyword(Kw::Type), "type", false, generated);
    writer.push(type_name, "Application", false, generated);
    writer.punctuation(Kind::Eq, generated);
    writer.push(type_name, "Parameters", false, generated);
    if infer {
        writer.push(Kind::Lt, "<", true, generated);
        for (index, parameter) in definition.generics.iter().enumerate() {
            if index > 0 {
                writer.punctuation(Kind::Comma, generated);
            }
            writer.push(
                type_name,
                &parameter.name.value,
                false,
                Origin {
                    inferred: true,
                    authored: file.origin(parameter.name.span).authored,
                    ..generated
                },
            );
        }
        writer.push(Kind::Gt, ">", true, generated);
    } else {
        for &token in file.tokens_in(actual) {
            writer.copy(file, token);
        }
    }
    writer.punctuation(Kind::RBrace, generated);
    writer.punctuation(Kind::Semi, generated);
}

use super::{MacroArgument, MacroParameter, templates};
use lang_source::diag::Diagnostic;
use lang_syntax::{
    macro_syntax::{InputKind, MacroExpression, MacroParameterType},
    syntax::{Expr, Type, TypeId},
};

fn start_probe(writer: &mut Writer, origin: Origin, is_static: bool) {
    let marked = Origin {
        probe: true,
        ..origin
    };
    if is_static {
        writer.punctuation(Kind::Keyword(Kw::Meta), marked);
    }
    writer.punctuation(
        Kind::Keyword(Kw::Let),
        if is_static { origin } else { marked },
    );
    writer.push(Kind::Ident(IdentKind::Wildcard), "_", false, origin);
    writer.punctuation(Kind::Colon, origin);
}

fn type_parameter<'a>(
    file: &'a File,
    definition: &'a MacroDefinition,
    ty: TypeId,
) -> Option<&'a str> {
    let Type::Named(path) = &file.ast.ty(ty).value else {
        return None;
    };
    let [segment] = path.segments.as_slice() else {
        return None;
    };
    definition
        .generics
        .iter()
        .find(|parameter| parameter.name.value == segment.name.value)
        .map(|parameter| parameter.name.value.as_str())
}

/// Ask the ordinary element inference rule to unify repeated occurrences
/// of an unknown static parameter. The array exists only in the check.
pub(super) fn shared_types(
    writer: &mut Writer,
    file: &File,
    definition: &MacroDefinition,
    call: &MacroCall,
    inputs: &[(&MacroParameter, &MacroArgument)],
    origin: Origin,
) {
    if definition.generics.is_empty()
        || call
            .path
            .segments
            .last()
            .is_some_and(|name| !name.arguments.is_empty())
    {
        return;
    }
    let mut groups = std::collections::BTreeMap::<&str, Vec<Span>>::new();
    for (parameter, input) in inputs {
        if let MacroParameterType::Input(ty) = &parameter.ty
            && ty.kind == InputKind::Static
            && let Some(name) = type_parameter(file, definition, ty.ty)
        {
            groups
                .entry(name)
                .or_default()
                .push(file.ast.expr(input.argument.value).span);
        }
    }
    for spans in groups.values().filter(|values| values.len() > 1) {
        start_probe(writer, origin, true);
        writer.punctuation(Kind::LParen, origin);
        writer.punctuation(Kind::RParen, origin);
        writer.punctuation(Kind::Eq, origin);
        writer.punctuation(Kind::LBrace, origin);
        writer.punctuation(Kind::Keyword(Kw::Let), origin);
        writer.push(Kind::Ident(IdentKind::Wildcard), "_", false, origin);
        writer.punctuation(Kind::Eq, origin);
        writer.push(Kind::LBracket, "[", false, origin);
        for span in spans {
            super::block::probe_operand(writer, file, call, *span, origin);
            writer.punctuation(Kind::Comma, origin);
        }
        writer.push(Kind::RBracket, "]", true, origin);
        writer.punctuation(Kind::Semi, origin);
        writer.punctuation(Kind::LParen, origin);
        writer.punctuation(Kind::RParen, origin);
        writer.punctuation(Kind::RBrace, origin);
        writer.punctuation(Kind::Semi, origin);
    }
}

/// A static callback may compute ordinary data or generate structure.
/// Use the retained result type rather than guessing from its argument.
pub(super) fn data_callback(
    file: &File,
    definition: &MacroDefinition,
    parameter: &MacroParameterType,
) -> Option<TypeId> {
    let MacroParameterType::Generator {
        result, signature, ..
    } = parameter
    else {
        return None;
    };
    let Type::Callable(callable) = &file.ast.ty(*signature).value else {
        return None;
    };
    (callable.result == Some(*result)
        && templates::result_position(&file.ast, *result).is_none()
        && type_parameter(file, definition, *result).is_none())
    .then_some(*signature)
}

/// A structural slot has no expression block of its own. Keep its callback
/// checks beside the containing statement, in the same lexical scope. The
/// ordinary quote-probe pass detaches these bindings before evaluation.
pub(super) struct Detached<'a> {
    call: &'a MacroCall,
    definition: &'a MacroDefinition,
    invocation: Span,
    module: bool,
}

pub(super) fn detached<'a>(
    file: &'a File,
    calls: &[(Span, &'a MacroCall, &'a MacroDefinition)],
) -> Result<std::collections::BTreeMap<usize, Vec<Detached<'a>>>, Diagnostic> {
    use lang_syntax::{macro_syntax::MacroPosition, syntax::StmtKind};
    let mut checks = std::collections::BTreeMap::<_, Vec<_>>::new();
    for &(span, call, definition) in calls {
        if call.arguments.is_empty()
            || !(templates::result_position(&file.ast, definition.result)
                .is_some_and(|position| position != MacroPosition::Statements)
                || templates::returns_sequence(file, definition))
            || !definition
                .parameters
                .iter()
                .any(|p| matches!(p.ty, MacroParameterType::Generator { .. }))
            || super::body::open_call(file, definition)
        {
            continue;
        }
        let bindings = super::arguments(definition, call, call.body.is_some())?;
        if !bindings.iter().any(|(parameter, argument)| {
            let MacroParameterType::Generator { result, inputs, .. } = &parameter.ty else {
                return false;
            };
            templates::result_position(&file.ast, *result).is_none()
                && type_parameter(file, definition, *result).is_none()
                || matches!(file.ast.expr(argument.argument.value).value, Expr::Path(_))
                    && inputs
                        .iter()
                        .any(|input| type_parameter(file, definition, input.ty).is_some())
        }) {
            continue;
        }
        let items = file.ast.items.iter();
        let modules = file
            .ast
            .statements()
            .flat_map(|node| match &node.value.kind {
                StmtKind::Sub { items, .. } => items.as_slice(),
                _ => &[],
            });
        let blocks = file.ast.expressions().flat_map(|node| match &node.value {
            Expr::Block { statements, .. } => statements.as_slice(),
            _ => &[],
        });
        let (owner, module) = items
            .chain(modules)
            .map(|&id| (id, true))
            .chain(blocks.map(|&id| (id, false)))
            .map(|(id, module)| (file.ast.stmt(id).span, module))
            .filter(|(owner, _)| owner.start <= span.start && span.end <= owner.end)
            .min_by_key(|(owner, _)| owner.end - owner.start)
            .ok_or_else(|| {
                Diagnostic::error(
                    lang_source::diag::Code::E0810,
                    span,
                    "expected a statement containing the generated slot",
                )
            })?;
        checks.entry(owner.start).or_default().push(Detached {
            call,
            definition,
            invocation: file.authored_span(span),
            module,
        });
    }
    Ok(checks)
}

impl Detached<'_> {
    pub(super) fn emit(
        &self,
        writer: &mut Writer,
        file: &File,
        context: usize,
    ) -> Result<(), Diagnostic> {
        let origin = Origin {
            context,
            authored: file.origin(self.definition.name.span).authored,
            invocation: Some(self.invocation),
            probe: false,
            strict: false,
            inferred: false,
        };
        if self.module {
            writer.punctuation(Kind::Keyword(Kw::Meta), origin);
            writer.punctuation(Kind::LBrace, origin);
        }
        let bindings = super::arguments(self.definition, self.call, self.call.body.is_some())?;
        for &(parameter, argument) in &bindings {
            let MacroParameterType::Generator { inputs, .. } = &parameter.ty else {
                continue;
            };
            generator(
                writer,
                file,
                self.definition,
                self.call,
                origin,
                parameter,
                argument,
            )?;
            // If an array and a callback share an element parameter, the
            // expression carries evidence even when its evaluated array is empty.
            let Expr::Path(path) = &file.ast.expr(argument.argument.value).value else {
                continue;
            };
            let Ok(actual) = super::libraries::resolve(file, path, file.origin(path.span).authored)
            else {
                continue;
            };
            if !actual.generics.is_empty() {
                continue;
            }
            for (formal, declared) in inputs.iter().zip(&actual.parameters) {
                let Some(name) = type_parameter(file, self.definition, formal.ty) else {
                    continue;
                };
                let MacroParameterType::Input(input) = &declared.ty else {
                    continue;
                };
                for &(parameter, argument) in &bindings {
                    let MacroParameterType::Input(array) = &parameter.ty else {
                        continue;
                    };
                    if let Type::Array(storage, element) = &file.ast.ty(array.ty).value
                        && storage.is_plain()
                        && array.kind == InputKind::Static
                        && type_parameter(file, self.definition, *element) == Some(name)
                    {
                        start_probe(writer, origin, true);
                        writer.push(Kind::LBracket, "[", false, origin);
                        writer.push(Kind::RBracket, "]", true, origin);
                        writer.fragment(file, file.ast.ty(input.ty).span, context, self.invocation);
                        writer.punctuation(Kind::Eq, origin);
                        super::block::probe_operand(
                            writer,
                            file,
                            self.call,
                            file.ast.expr(argument.argument.value).span,
                            origin,
                        );
                        writer.punctuation(Kind::Semi, origin);
                    }
                }
            }
        }
        if self.module {
            writer.punctuation(Kind::LParen, origin);
            writer.punctuation(Kind::RParen, origin);
            writer.punctuation(Kind::RBrace, origin);
            writer.punctuation(Kind::Semi, origin);
        }
        Ok(())
    }
}

/// A generator returning an expression has a result contract even if the
/// receiver ignores it. Type-check its signature or direct expression
/// template in isolation. Never execute a generator merely to check it.
pub(super) fn generator(
    writer: &mut Writer,
    file: &File,
    definition: &MacroDefinition,
    call: &MacroCall,
    origin: Origin,
    parameter: &MacroParameter,
    input: &MacroArgument,
) -> Result<(), Diagnostic> {
    let MacroParameterType::Generator { inputs, result, .. } = &parameter.ty else {
        return Ok(());
    };
    if let Some(ty) = data_callback(file, definition, &parameter.ty)
        && let Some(invocation) = origin.invocation
    {
        start_probe(writer, origin, true);
        super::write_signature_type(
            writer,
            file,
            file.ast.ty(ty).span,
            call,
            definition,
            origin.context,
            invocation,
        )?;
        writer.punctuation(Kind::Eq, origin);
        super::block::probe_operand(
            writer,
            file,
            call,
            file.ast.expr(input.argument.value).span,
            origin,
        );
        writer.punctuation(Kind::Semi, origin);
        return Ok(());
    }
    if templates::result_position(&file.ast, *result).is_some() {
        return Ok(());
    }
    let implicit = call
        .path
        .segments
        .last()
        .is_none_or(|segment| segment.arguments.is_empty());
    if implicit
        && (type_parameter(file, definition, *result).is_some()
            || inputs
                .iter()
                .any(|ty| type_parameter(file, definition, ty.ty).is_some()))
    {
        return Ok(());
    }
    let Some(invocation) = origin.invocation else {
        return Ok(());
    };
    let node = file.ast.expr(input.argument.value);
    let callable = |writer: &mut Writer, types: &[TypeId]| -> Result<(), Diagnostic> {
        start_probe(writer, origin, false);
        writer.push(Kind::Keyword(Kw::Fn), "fn", false, origin);
        writer.punctuation(Kind::LParen, origin);
        for &ty in types {
            super::write_signature_type(
                writer,
                file,
                file.ast.ty(ty).span,
                call,
                definition,
                origin.context,
                invocation,
            )?;
            writer.punctuation(Kind::Comma, origin);
        }
        writer.punctuation(Kind::RParen, origin);
        writer.push(Kind::Arrow, "->", false, origin);
        super::write_signature_type(
            writer,
            file,
            file.ast.ty(*result).span,
            call,
            definition,
            origin.context,
            invocation,
        )?;
        writer.punctuation(Kind::Eq, origin);
        Ok(())
    };
    match &node.value {
        Expr::Closure { params, body, .. } if params.len() == inputs.len() => {
            let Expr::Macro(expression) = &file.ast.expr(*body).value else {
                return Ok(());
            };
            let MacroExpression::Template(template) = expression.as_ref() else {
                return Ok(());
            };
            // Code insertions are checked only after their dependencies have
            // supplied a category. They cannot be run as ordinary expressions.
            if file.tokens_in(template.span()).iter().any(|token| {
                matches!(
                    token.kind,
                    Kind::Keyword(
                        Kw::Macro | Kw::Quote | Kw::Return | Kw::Leave | Kw::Onward | Kw::Recur
                    ) | Kind::Caret
                )
            }) {
                return Ok(());
            }
            let types = inputs.iter().map(|input| input.ty).collect::<Vec<_>>();
            callable(writer, &types)?;
            for &token in file.tokens_in(Span::new(
                file.id,
                node.span.start,
                file.ast.expr(*body).span.start,
            )) {
                writer.copy(file, token);
            }
            for &token in file.tokens_in(template.span()) {
                writer.copy(file, token);
            }
        }
        Expr::Path(path) => {
            let actual = super::libraries::resolve(file, path, file.origin(path.span).authored)?;
            if !actual.generics.is_empty()
                || templates::result_position(&file.ast, actual.result).is_some()
            {
                return Ok(());
            }
            // A typed identity witnesses that the declared output can flow
            // into the requested output without a conversion.
            callable(writer, &[actual.result])?;
            writer.push(Kind::Backslash, "\\", false, origin);
            writer.push(Kind::Ident(IdentKind::Value), "output", true, origin);
            writer.push(Kind::Arrow, "->", false, origin);
            writer.binding("output", origin);
        }
        _ => return Ok(()),
    }
    writer.punctuation(Kind::Semi, origin);
    Ok(())
}

impl File {
    /// Only the preliminary checker needs to inspect unresolved calls.
    /// No input from this pass contributes facts to a published program.
    pub fn probing_template_inputs(&self) -> bool {
        self.probe_template_inputs
    }

    /// Use the ordinary function checker to verify templates whose body
    /// does not depend on expansion. Preserve every authored coordinate.
    /// Only this provisional file receives the function declarations.
    pub fn template_contracts(&self) -> Result<(Self, Vec<Span>), Diagnostic> {
        use lang_syntax::macro_syntax::TokenTree;
        use lang_syntax::syntax::StmtKind;
        let mut markers = std::collections::BTreeSet::new();
        let mut contracts = Vec::new();
        for node in self.ast.statements() {
            let StmtKind::Macro(definition) = &node.value.kind else {
                continue;
            };
            if templates::result_position(&self.ast, definition.result).is_some()
                || definition.parameters.iter().any(|p| {
                    matches!(p.ty, MacroParameterType::Generator { .. })
                        || super::body::view_kind(self, p).is_some()
                })
            {
                continue;
            }
            let mut omitted = Vec::new();
            let prefix = self.tokens_in(Span::new(
                self.id,
                node.span.start,
                definition.name.span.start,
            ));
            let marker = if definition.is_template {
                Kw::Quote
            } else {
                Kw::Meta
            };
            let Some(keyword) = prefix
                .iter()
                .rfind(|token| token.kind == Kind::Keyword(marker))
            else {
                continue;
            };
            omitted.push(keyword.span);
            // Check data matches as ordinary code, including all arms and
            // guards. The provisional copy erases only the quotation wrappers.
            let has_match = |body: &lang_syntax::macro_syntax::TokenGroup| {
                body.content.iter().any(|term| {
                    matches!(term, TokenTree::Token(token) if token.kind == Kind::Keyword(Kw::Match))
                })
            };
            let mut terms =
                definition.body.content.iter().filter(
                    |t| !matches!(t, TokenTree::Token(token) if token.kind == Kind::Newline),
                );
            let wrapper = match (terms.next(), terms.next(), terms.next()) {
                (Some(TokenTree::Token(keyword)), Some(TokenTree::Group(group)), None)
                    if keyword.kind == Kind::Keyword(Kw::Quote) =>
                {
                    Some((keyword, group))
                }
                _ => None,
            };
            let (body, matching) = match wrapper {
                Some((keyword, group))
                    if definition.is_template
                        && group.open.kind == Kind::LBracket
                        && has_match(group) =>
                {
                    omitted.extend([keyword.span, group.open.span, group.close.span]);
                    (group, true)
                }
                _ if definition.is_template => (&definition.body, false),
                Some((keyword, group))
                    if matches!(group.open.kind, Kind::LBrace | Kind::LParen) =>
                {
                    omitted.push(keyword.span);
                    (group, false)
                }
                _ if has_match(&definition.body) => (&definition.body, true),
                // Plain data leading up to a quotation can be checked just
                // like a match guard. Never turn a structural local or a
                // quoted parameter into an executable initializer.
                _ if definition.generics.is_empty()
                    && definition.parameters.iter().all(|p| {
                        matches!(&p.ty, MacroParameterType::Input(input) if input.kind == InputKind::Static)
                    })
                    && definition.body.content.iter().any(|term| {
                        matches!(term, TokenTree::Token(token)
                            if matches!(token.kind, Kind::Keyword(Kw::Let | Kw::If)))
                    })
                    && self.has_data_prefix(definition) => (&definition.body, true),
                _ => continue,
            };
            // A direct insertion has the type of the parameter's quoted
            // result. Check the entire surrounding expression, including
            // operations after an insertion, in the ordinary checker.
            if !self.direct_insertions(definition, body, matching, &mut omitted) {
                continue;
            }
            if !definition.is_template
                && !self.unwrap_contract_type(definition, definition.result, &mut omitted)
            {
                continue;
            }
            markers.extend(omitted);
            contracts.push(node.span);
        }
        let mut candidate = self.clone();
        candidate.probe_template_inputs = true;
        if contracts.is_empty() {
            return Ok((candidate, contracts));
        }
        let mut tokens = self.tokens().to_vec();
        tokens.retain(|token| !markers.contains(&token.span));
        let ast = lang_syntax::parser::parse(self.source(), &tokens, self.kind)?;
        candidate.ast = std::sync::Arc::new(ast);
        candidate.tokens = std::sync::Arc::new(tokens);
        Ok((candidate, contracts))
    }

    fn has_data_prefix(&self, definition: &MacroDefinition) -> bool {
        let mut previous = None;
        let mut quotation = false;
        for token in self.tokens_in(definition.body.contents_span()) {
            if token.kind == Kind::Newline {
                continue;
            }
            if token.kind == Kind::Keyword(Kw::Quote) {
                if matches!(previous, Some(Kind::Eq | Kind::Colon)) {
                    return false;
                }
                quotation = true;
            }
            previous = Some(token.kind);
        }
        quotation
    }

    fn unwrap_contract_type(
        &self,
        definition: &MacroDefinition,
        ty: TypeId,
        omitted: &mut Vec<Span>,
    ) -> bool {
        let inner = self.ast.ty(ty).span;
        let mut before = self
            .tokens_in(Span::new(self.id, definition.name.span.end, inner.start))
            .iter()
            .rev()
            .filter(|token| token.kind != Kind::Newline);
        let after = self.tokens_in(Span::new(
            self.id,
            inner.end,
            definition.body.open.span.start,
        ));
        let (Some(open), Some(name), Some(close)) = (
            before.next(),
            before.next(),
            after.iter().find(|t| t.kind != Kind::Newline),
        ) else {
            return false;
        };
        if name.kind != Kind::Keyword(Kw::Quote) || open.kind != Kind::Lt || close.kind != Kind::Gt
        {
            return false;
        }
        omitted.extend([name.span, open.span, close.span]);
        true
    }

    fn direct_insertions(
        &self,
        definition: &MacroDefinition,
        body: &lang_syntax::macro_syntax::TokenGroup,
        matching: bool,
        omitted: &mut Vec<Span>,
    ) -> bool {
        let mut unwrapped = std::collections::BTreeSet::new();
        let mut tokens = self
            .tokens_in(body.contents_span())
            .iter()
            .filter(|token| token.kind != Kind::Newline)
            .peekable();
        while let Some(token) = tokens.next() {
            match token.kind {
                Kind::Keyword(Kw::Quote)
                    if matching
                        && tokens.peek().is_some_and(|token| {
                            matches!(token.kind, Kind::LParen | Kind::LBrace)
                        }) =>
                {
                    omitted.push(token.span);
                }
                Kind::Keyword(Kw::Quote) => {
                    let (Some(open), Some(name), Some(close)) =
                        (tokens.next(), tokens.next(), tokens.next())
                    else {
                        return false;
                    };
                    if open.kind != Kind::LBracket || close.kind != Kind::RBracket {
                        return false;
                    }
                    let Some(input) = definition.parameters.iter().find_map(|p| {
                        let MacroParameterType::Input(ty) = &p.ty else {
                            return None;
                        };
                        (ty.kind == InputKind::Quote && p.name.value == name.text(self.source()))
                            .then_some(ty)
                    }) else {
                        return false;
                    };
                    if unwrapped.insert(self.ast.ty(input.ty).span)
                        && !self.unwrap_contract_type(definition, input.ty, omitted)
                    {
                        return false;
                    }
                    omitted.extend([token.span, open.span, close.span]);
                }
                // Nested expansions, computed structure and control targets
                // are rechecked in the scope where they become concrete.
                Kind::Keyword(
                    Kw::Macro | Kw::Meta | Kw::Return | Kw::Leave | Kw::Onward | Kw::Recur,
                )
                | Kind::Caret => return false,
                _ => {}
            }
        }
        true
    }
}
