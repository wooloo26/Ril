use super::{Environment, Evaluator, Origin, Result, Value, Writer, error};
use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};
use lang_syntax::{
    lexer::{IdentKind, Kind, Kw, Token},
    macro_syntax::{MacroPosition, TokenTree},
    syntax::{GenericArg, Type, TypeId},
};

pub(super) enum Piece {
    Source(Token, usize),
    Inserted(Kind, String, bool, Origin),
    Nested(usize),
}

impl Evaluator<'_> {
    // An expression-producing helper preserves both precedence and its
    // declared result type, even when inserted as an operand in a template.
    // A list-producing helper contributes members directly to its owner.
    pub(super) fn finish_fragment(
        &mut self,
        value: Value,
        result: TypeId,
        nested: bool,
    ) -> Result<Value> {
        let span = self.file.ast.ty(result).span;
        let fragment = match value {
            Value::Fragment(index) => index,
            Value::Quoted { expression, .. } => {
                let mut pieces = Vec::new();
                self.splice_input(self.file.ast.expr(expression).span, &mut pieces)?;
                let index = self.fragments.len();
                self.fragments.push(pieces);
                self.observed_fragments.insert(index, value.clone());
                index
            }
            _ => return Err(error(span, "a generator must return a typed fragment")),
        };
        let position = super::result_position(&self.file.ast, result);
        if position == Some(MacroPosition::MatchArms) {
            return self.arm_contract(fragment, result);
        }
        if position.is_some() {
            return Ok(value);
        }
        if self.generic_parameter(result) {
            let Type::Named(path) = &self.file.ast.ty(result).value else {
                return Ok(value);
            };
            let Some(binding) = path
                .segments
                .first()
                .and_then(|name| self.active.last()?.types.get(&name.name.value))
            else {
                return Ok(value);
            };
            if super::result_position(&binding.tree, binding.ty).is_some() {
                return Ok(value);
            }
        }
        if self.fragments.get(fragment).is_none_or(|pieces| {
            pieces.iter().all(
                |piece| matches!(piece, Piece::Source(token, _) if token.kind == Kind::Newline),
            )
        }) {
            return Err(error(span, "an expression template requires a result"));
        }
        if !nested {
            return Ok(value);
        }
        self.typed_fragment(&self.file.ast, fragment, result)
    }

    pub(super) fn typed_fragment(
        &mut self,
        tree: &lang_syntax::syntax::Ast,
        fragment: usize,
        result: TypeId,
    ) -> Result<Value> {
        let span = tree.ty(result).span;
        let context = self.fresh_context(span)?;
        let origin = self.origin(span, context);
        let generated = |kind, text: &str| Piece::Inserted(kind, text.to_owned(), false, origin);
        let binding = Kind::Ident(IdentKind::Value);
        let mut pieces = vec![
            generated(Kind::LBrace, "{"),
            generated(Kind::Keyword(Kw::Let), "let"),
            generated(binding, "macro_result"),
            generated(Kind::Colon, ":"),
        ];
        self.signature_type(tree, result, self.active.len(), &mut pieces)?;
        pieces.extend([
            generated(Kind::Eq, "="),
            generated(Kind::LBrace, "{"),
            Piece::Nested(fragment),
            generated(Kind::RBrace, "}"),
            generated(Kind::Semi, ";"),
            generated(binding, "macro_result"),
            generated(Kind::RBrace, "}"),
        ]);
        let index = self.fragments.len();
        self.fragments.push(pieces);
        if let Some(value) = self.observed_fragments.get(&fragment).cloned() {
            self.observed_fragments.insert(index, value);
        }
        Ok(Value::Fragment(index))
    }

    /// Keep the two declared types with this sequence through nested splices,
    /// including the case where the generator contributes no arms at all.
    fn arm_contract(&mut self, fragment: usize, result: TypeId) -> Result<Value> {
        let declaration = self.file.ast.ty(result);
        let span = declaration.span;
        let Type::Named(path) = &declaration.value else {
            lang_source::ice!("missing match arm type")
        };
        let Some([GenericArg::Type(subject), GenericArg::Type(output)]) = path
            .segments
            .last()
            .map(|segment| segment.arguments.as_slice())
        else {
            return Err(Diagnostic::error(
                Code::E0314,
                span,
                "Macro::Arms requires a subject type and a result type",
            ));
        };
        let context = self.fresh_context(span)?;
        let origin = self.origin(span, context);
        let marker = |kind, text: &str| Piece::Inserted(kind, text.to_owned(), false, origin);
        let mut pieces = vec![marker(Kind::TemplateArms, "arms")];
        for (separator, ty) in [
            (marker(Kind::LParen, "("), subject),
            (marker(Kind::Comma, ","), output),
        ] {
            pieces.push(separator);
            self.signature_type(&self.file.ast, *ty, self.active.len(), &mut pieces)?;
        }
        pieces.extend([
            marker(Kind::RParen, ")"),
            marker(Kind::LBrace, "{"),
            Piece::Nested(fragment),
            marker(Kind::RBrace, "}"),
        ]);
        let index = self.fragments.len();
        self.fragments.push(pieces);
        Ok(Value::Fragment(index))
    }

    /// Each insertion copies syntax with the caller's lexical identities.
    /// Ordinary checking sees separate execution sites for the same input.
    fn splice_input(&mut self, span: Span, output: &mut Vec<Piece>) -> Result<()> {
        let source = self.file.tokens_in(span);
        self.spend(span, source.len())?;
        let origin = self.file.origin(span);
        output.push(Piece::Inserted(Kind::LParen, "(".into(), false, origin));
        for &token in source {
            output.push(Piece::Inserted(
                token.kind,
                token.text(self.file.source()).into(),
                token.tight_left,
                self.file.origin(token.span),
            ));
        }
        output.push(Piece::Inserted(Kind::RParen, ")".into(), true, origin));
        Ok(())
    }

    pub(super) fn render(
        &mut self,
        mut input: &[TokenTree],
        environment: &Environment,
        context: usize,
        output: &mut Vec<Piece>,
        shadowed: &std::collections::BTreeSet<Span>,
    ) -> Result<()> {
        let mut previous = None;
        while let Some((node, rest)) = input.split_first() {
            self.spend(node.span(), 1)?;
            if let TokenTree::Token(marker) = node
                && marker.kind == Kind::Keyword(Kw::Quote)
                && let [TokenTree::Group(group), tail @ ..] = rest
                && group.open.kind == Kind::LBracket
            {
                let (tree, expression) = self.parse(group.contents_span())?;
                let value = self.evaluate(&tree, expression, environment, context)?;
                match value {
                    Value::Fragment(fragment) => {
                        if matches!(output.last(), Some(Piece::Nested(_))) {
                            output.push(Piece::Inserted(
                                Kind::Newline,
                                "\n".to_owned(),
                                false,
                                self.generated,
                            ));
                        }
                        output.push(Piece::Nested(fragment));
                    }
                    Value::Quoted { expression, .. } => {
                        self.splice_input(self.file.ast.expr(expression).span, output)?;
                    }
                    Value::Captured {
                        expression,
                        quoted: true,
                        ..
                    } => {
                        self.splice_input(expression, output)?;
                    }
                    Value::DeferredIdentifier(expression) => {
                        output.push(Piece::Inserted(
                            Kind::TemplateIdentifier,
                            "(".into(),
                            false,
                            self.generated,
                        ));
                        output.push(Piece::Nested(expression));
                        output.push(Piece::Inserted(
                            Kind::RParen,
                            ")".into(),
                            true,
                            self.generated,
                        ));
                    }
                    Value::Identifier {
                        kind,
                        spelling,
                        context,
                        explicit,
                    } => {
                        let origin = self.origin(marker.span, context);
                        if explicit {
                            self.explicit_names.insert(origin.authored);
                        }
                        output.push(Piece::Inserted(
                            kind,
                            spelling.to_string(),
                            marker.tight_left,
                            origin,
                        ));
                    }
                    _ => {
                        return Err(error(
                            marker.span,
                            "expected a fragment or identifier to insert",
                        ));
                    }
                }
                input = tail;
                previous = None;
                continue;
            }
            match node {
                TokenTree::Group(group) => {
                    output.push(Piece::Source(group.open, context));
                    self.render(&group.content, environment, context, output, shadowed)?;
                    output.push(Piece::Source(group.close, context));
                    previous = Some(group.close.kind);
                }
                TokenTree::Token(token) => {
                    let name = token.text(self.file.source());
                    if matches!(token.kind, Kind::Ident(_))
                        && !shadowed.contains(&token.span)
                        && !matches!(previous, Some(Kind::Dot | Kind::ColonColon))
                        && !matches!(rest.first(), Some(TokenTree::Token(next)) if next.kind == Kind::Colon)
                        && let Some(value) = environment.get(name)
                    {
                        if let Value::Variant { .. } = value
                            && let [TokenTree::Token(dot), TokenTree::Token(field), tail @ ..] =
                                rest
                            && dot.kind == Kind::Dot
                        {
                            let member =
                                value.member(field.text(self.file.source()), field.span)?;
                            self.literal(&member, *token, context, output)?;
                            input = tail;
                            previous = Some(field.kind);
                            continue;
                        }
                        self.literal(value, *token, context, output)?;
                    } else {
                        output.push(Piece::Source(*token, context));
                    }
                    previous = Some(token.kind);
                }
            }
            input = rest;
        }
        Ok(())
    }

    pub(super) fn origin(&self, span: Span, context: usize) -> Origin {
        Origin {
            authored: self.file.origin(span).authored,
            context,
            ..self.generated
        }
    }

    pub(super) fn write_data(
        &mut self,
        writer: &mut Writer,
        token: Token,
        origin: Origin,
        value: &Value,
    ) -> Result<()> {
        self.spend(token.span, 1)?;
        match value {
            Value::Sequence(items) | Value::Tuple(items) => {
                let tuple = matches!(value, Value::Tuple(_));
                if tuple {
                    writer.punctuation(Kind::LParen, origin);
                } else {
                    writer.push(Kind::LBracket, "[", false, origin);
                }
                for (i, item) in items.iter().enumerate() {
                    if i != 0 {
                        writer.punctuation(Kind::Comma, origin);
                    }
                    self.write_data(writer, token, origin, item)?;
                }
                if tuple {
                    writer.punctuation(Kind::RParen, origin);
                } else {
                    writer.push(Kind::RBracket, "]", true, origin);
                }
            }
            Value::Record(fields) => {
                writer.push(Kind::DotLBrace, ".{", false, origin);
                for (name, item) in fields.iter() {
                    writer.binding(name, origin);
                    writer.punctuation(Kind::Colon, origin);
                    self.write_data(writer, token, origin, item)?;
                    writer.punctuation(Kind::Comma, origin);
                }
                writer.punctuation(Kind::RBrace, origin);
            }
            _ => {
                let mut pieces = Vec::new();
                self.literal(value, token, origin.context, &mut pieces)?;
                for piece in pieces {
                    match piece {
                        Piece::Source(token, _) => writer.copy(self.file, token),
                        Piece::Inserted(kind, spelling, _, _) => {
                            writer.push(kind, &spelling, false, origin);
                        }
                        Piece::Nested(index) => self.write(writer, index)?,
                    }
                }
            }
        }
        Ok(())
    }

    fn literal(
        &self,
        value: &Value,
        token: Token,
        context: usize,
        output: &mut Vec<Piece>,
    ) -> Result<()> {
        let (kind, spelling) = match value {
            Value::String(value, _) => {
                let hashes = value
                    .split('"')
                    .skip(1)
                    .map(|suffix| suffix.bytes().take_while(|&byte| byte == b'#').count())
                    .max()
                    .unwrap_or(0)
                    + 1;
                let fence = "#".repeat(hashes);
                (Kind::RawString, format!("{fence}\"{value}\"{fence}"))
            }
            Value::Integer(number) => (Kind::Int, number.to_string()),
            Value::Boolean(value) => (Kind::Bool, value.to_string()),
            Value::Captured {
                binding: name,
                context,
                quoted: false,
                ..
            }
            | Value::Slot { name, context, .. } => {
                let spelling = self
                    .file
                    .source_text()
                    .get(name.start..name.end)
                    .ok_or_else(|| error(token.span, "invalid strict macro input"))?;
                output.push(Piece::Inserted(
                    token.kind,
                    spelling.to_owned(),
                    token.tight_left,
                    self.origin(token.span, *context),
                ));
                return Ok(());
            }
            Value::Deferred(expression) => {
                output.push(Piece::Nested(*expression));
                return Ok(());
            }
            Value::InferredType(_, owner) => {
                output.push(Piece::Source(token, *owner));
                return Ok(());
            }
            Value::Type(span) => {
                for (index, source) in self.file.tokens_in(*span).iter().enumerate() {
                    let mut actual = *source;
                    if index == 0 {
                        actual.tight_left = token.tight_left;
                    }
                    output.push(Piece::Source(actual, context));
                }
                return Ok(());
            }
            _ => {
                return Err(error(
                    token.span,
                    "this macro binding requires explicit insertion",
                ));
            }
        };
        output.push(Piece::Inserted(
            kind,
            spelling,
            token.tight_left,
            self.origin(token.span, context),
        ));
        Ok(())
    }

    // Validate a complete declaration or statement sequence independently
    // before joining it to a caller. A partial last item cannot take syntax
    // from its neighbor, and expansions cannot change module dependencies.
    pub(super) fn write_items(
        &mut self,
        writer: &mut Writer,
        fragment: usize,
        call: Span,
    ) -> Result<()> {
        use lang_syntax::{macro_syntax::MacroPosition, parser::FileKind, syntax::StmtKind};

        use lang_syntax::syntax::{Expr, Visibility};
        let declarations = self.position == Some(MacroPosition::Declarations);
        // A caller can opt into exporting declarations, never promote a
        // private helper from another module. Limit the outer items only.
        let limit = if declarations {
            self.file
                .ast
                .statements()
                .find_map(|node| {
                    let StmtKind::Expr(id) = node.value.kind else {
                        return None;
                    };
                    let expr = self.file.ast.expr(id);
                    (matches!(expr.value, Expr::Macro(_))
                        && expr.span.start <= call.start
                        && call.end <= expr.span.end)
                        .then_some(node.value.visibility)
                })
                .unwrap_or(Visibility::Private)
        } else {
            Visibility::Private
        };
        let mut restricted = std::collections::BTreeSet::new();
        let mut pending = Writer::default();
        self.write(&mut pending, fragment)?;
        pending.push(Kind::Eof, "", false, self.generated);
        let mut temporary = self.file.clone();
        temporary.kind = if declarations {
            FileKind::Module
        } else {
            FileKind::Snippet
        };
        pending.finish(&mut temporary).map_err(|mut diagnostic| {
            diagnostic.project_spans(|_| call);
            diagnostic
        })?;
        for &statement in &temporary.ast.items {
            let node = temporary.ast.stmt(statement);
            if declarations {
                let name = match &node.value.kind {
                    StmtKind::Function(function) if function.body.is_some() => &function.name,
                    StmtKind::Type(declaration) => &declaration.name,
                    _ => {
                        return Err(error(
                            call,
                            "expected a complete function or type declaration",
                        ));
                    }
                };
                if node.value.visibility > limit {
                    let Some(modifier) = temporary
                        .tokens_in(node.span)
                        .iter()
                        .take_while(|token| token.span.start < name.span.start)
                        .find(|token| matches!(token.kind, Kind::Keyword(Kw::Pkg | Kw::Pub)))
                    else {
                        return Err(error(node.span, "expected declaration visibility"));
                    };
                    restricted.insert(modifier.span);
                }
                if !self
                    .explicit_names
                    .contains(&temporary.origin(name.span).authored)
                {
                    return Err(error(
                        call,
                        "a generated declaration requires an explicit identifier",
                    ));
                }
            } else if !matches!(
                node.value.kind,
                StmtKind::Expr(_)
                    | StmtKind::Binding(_)
                    | StmtKind::Defer { .. }
                    | StmtKind::With(_)
                    | StmtKind::WithCall { .. }
            ) {
                return Err(error(call, "expected a complete block statement"));
            }
        }
        for &token in temporary.tokens() {
            if token.kind == Kind::Keyword(Kw::Use) {
                return Err(error(call, "a template cannot generate an import"));
            }
            if restricted.contains(&token.span) {
                if limit == Visibility::Package {
                    writer.push(
                        Kind::Keyword(Kw::Pkg),
                        "pkg",
                        false,
                        temporary.origin(token.span),
                    );
                }
            } else if token.kind != Kind::Eof {
                writer.copy(&temporary, token);
            }
        }
        Ok(())
    }

    // Links point to preceding fragments. The accumulator never copies its
    // prefix and traversal is iterative even for very long folds.
    pub(super) fn write(&mut self, writer: &mut Writer, fragment: usize) -> Result<()> {
        let mut stack = vec![(fragment, 0)];
        let list = self
            .position
            .is_some_and(|position| position.comma_separated());
        let mut comma = false;
        let mut previous = None;
        while let Some((id, index)) = stack.last_mut() {
            self.spend(self.generated.authored, 1)?;
            let pieces = self
                .fragments
                .get(*id)
                .ok_or_else(|| error(self.generated.authored, "missing nested template"))?;
            let Some(piece) = pieces.get(*index) else {
                stack.pop();
                continue;
            };
            *index += 1;
            let (kind, text, tight, origin) = match piece {
                Piece::Nested(child) => {
                    // Concatenation supplies a delimiter between complete
                    // members. Delay it until a nonempty child contributes
                    // syntax. An empty prefix, suffix or filter emits none.
                    if list
                        && !matches!(previous, None | Some(Kind::Comma))
                        && matches!(
                            pieces
                                .iter()
                                .take(*index - 1)
                                .rev()
                                .find(|piece| match piece {
                                    Piece::Source(token, _) => token.kind != Kind::Newline,
                                    Piece::Inserted(kind, ..) => *kind != Kind::Newline,
                                    Piece::Nested(_) => true,
                                }),
                            Some(Piece::Nested(_))
                        )
                    {
                        comma = true;
                    }
                    stack.push((*child, 0));
                    continue;
                }
                Piece::Source(token, context) => (
                    token.kind,
                    token.text(self.file.source()),
                    token.tight_left,
                    self.origin(token.span, *context),
                ),
                Piece::Inserted(kind, text, tight, origin) => {
                    (*kind, text.as_str(), *tight, *origin)
                }
            };
            if kind != Kind::Newline {
                if comma && kind != Kind::Comma {
                    writer.punctuation(Kind::Comma, self.generated);
                }
                comma = false;
                previous = Some(kind);
            }
            writer.push(kind, text, tight, origin);
        }
        Ok(())
    }
}
