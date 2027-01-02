//! Macro input boundaries. Parse Ril arguments normally, but keep the domain
//! body as a tree until its consumer and the expected syntax are known.
use super::{Angle, Layout, Parser, Result};
use crate::{
    lexer::{IdentKind, Kind, Word},
    macro_syntax::{
        InputKind, InputType, MacroArgument, MacroCall, MacroDefinition, MacroExpression,
        MacroInsertion, MacroParameter, MacroParameterType, MacroPosition, TokenGroup,
    },
    syntax::{Argument, Expr, ExprId, Path, Stmt, StmtKind, Visibility},
};
use lang_source::{diag::Code, span::Span};

/// Validate a completed template independently of the calling syntax.
/// A comma-separated fragment is enclosed by its owner's delimiters so
/// that its first and last members must both be complete.
pub fn parse_template_slot(
    file: &lang_source::span::SourceFile,
    tokens: &[crate::lexer::Token],
    position: MacroPosition,
) -> Result<usize> {
    use crate::syntax::Type;
    let mut parser = super::new_parser(file, tokens, super::FileKind::Snippet);
    parser.skip_lines();
    let count = match position {
        MacroPosition::RecordFields => {
            // Actual field visibility is checked in the enclosing owner.
            parser.allow_record_field_vis = true;
            let owner = parser.ty()?;
            let Type::Record { fields, tail: None } = &parser.ast.ty(owner).value else {
                return Err(parser.error(
                    Code::E0301,
                    parser.ast.ty(owner).span,
                    "expected a list of record fields",
                ));
            };
            fields.len()
        }
        MacroPosition::RecordValues => {
            let owner = parser.expr()?;
            let Expr::Record {
                fields,
                spread: None,
                ..
            } = &parser.ast.expr(owner).value
            else {
                return Err(parser.error(
                    Code::E0301,
                    parser.ast.expr(owner).span,
                    "expected a list of field initializers",
                ));
            };
            fields.len()
        }
        MacroPosition::TupleTypes => {
            parser.open("(", ")", Layout::List)?;
            parser
                .list(")", |p| {
                    p.storage(false)?;
                    p.ty()
                })?
                .len()
        }
        MacroPosition::TupleValues => {
            parser.open("(", ")", Layout::List)?;
            parser.list(")", Parser::list_expression)?.len()
        }
        MacroPosition::Type => {
            parser.ty()?;
            1
        }
        _ => return Err(parser.unexpected("unexpected template position")),
    };
    parser.skip_lines();
    if !parser.at_kind(Kind::Eof) {
        return Err(parser.unexpected("expected the end of the template"));
    }
    Ok(count)
}

/// Return only the binding sites of a complete pattern. References in
/// computed members and range bounds never become caller-visible names.
pub fn parse_template_pattern(
    file: &lang_source::span::SourceFile,
    tokens: &[crate::lexer::Token],
) -> Result<std::collections::BTreeSet<Span>> {
    use crate::syntax::Pattern;
    let mut parser = super::new_parser(file, tokens, super::FileKind::Snippet);
    parser.skip_lines();
    parser.pattern(true)?;
    parser.skip_lines();
    if !parser.at_kind(Kind::Eof) {
        return Err(parser.unexpected("expected one complete pattern"));
    }
    let mut bindings = std::collections::BTreeSet::new();
    for node in parser.ast.patterns() {
        match &node.value {
            Pattern::Binding(_, name) | Pattern::Rest(Some(name)) | Pattern::TypeBinding(name) => {
                bindings.insert(name.span);
            }
            Pattern::Record { fields, rest } => {
                bindings.extend(
                    fields
                        .iter()
                        .filter(|field| field.pattern.is_none())
                        .map(|field| field.name.span),
                );
                if let Some(name) = rest.binding() {
                    bindings.insert(name.span);
                }
            }
            _ => {}
        }
    }
    Ok(bindings)
}

impl Parser<'_> {
    // A complete call alone supplies arms. A guard or arrow after the
    // closing parenthesis belongs to an ordinary arm with a macro pattern.
    pub(super) fn macro_pattern_ahead(&self) -> bool {
        if self.template_patterns && self.is("quote") && matches!(self.next_text(), "{" | "[") {
            return true;
        }
        let mut look = self.lookahead();
        look.advance();
        let close = match look.kind() {
            Some(Kind::LParen) => Kind::RParen,
            Some(Kind::LBrace) => Kind::RBrace,
            _ => return false,
        };
        let mut depth = 0usize;
        while let Some(token) = look.current() {
            match token.kind {
                Kind::LParen if close == Kind::RParen => depth += 1,
                Kind::LBrace | Kind::DotLBrace if close == Kind::RBrace => depth += 1,
                kind if kind == close => {
                    depth -= 1;
                    if depth == 0 {
                        look.advance();
                        if matches!(
                            look.kind(),
                            Some(Kind::Pipe | Kind::Keyword(crate::lexer::Kw::If))
                        ) {
                            return true;
                        }
                        look.skip_newlines();
                        return look.kind() == Some(Kind::Arrow);
                    }
                }
                Kind::Eof => return false,
                _ => {}
            }
            look.advance();
        }
        false
    }

    pub(super) fn template_expansion<Item>(
        &mut self,
        mut block: impl FnMut(&mut Self) -> Result<Vec<Item>>,
    ) -> Result<crate::syntax::TemplateExpansion<Item>> {
        use crate::syntax::TemplateExpansion;
        let start = self.current().span;
        if self.at_kind(Kind::TemplateIteration) {
            let (_, _, pattern, source) = self.parse_per_clause(false)?;
            self.skip_lines();
            let items = block(self)?;
            Ok(TemplateExpansion::Each {
                pattern,
                source,
                items,
                span: start.join(self.last),
            })
        } else {
            self.bump();
            let condition = self.condition()?;
            self.skip_lines();
            let yes = block(self)?;
            self.skip_lines();
            self.require("else")?;
            self.skip_lines();
            let no = block(self)?;
            Ok(TemplateExpansion::Select {
                condition,
                yes,
                no,
                span: start.join(self.last),
            })
        }
    }

    pub(super) fn macro_insertion(
        &mut self,
        position: MacroPosition,
        opening: Span,
        index: usize,
    ) -> Result<()> {
        if !matches!(self.next_text(), "(" | "{") {
            return Err(self.unexpected("expected a macro invocation in this list"));
        }
        let expression = self.macro_expression()?;
        self.ast.add_macro_insertion(MacroInsertion {
            expression,
            position,
            opening,
            index,
        });
        Ok(())
    }

    pub(super) fn token_group(&mut self) -> Result<TokenGroup> {
        let (group, next) = TokenGroup::parse(
            self.tokens,
            self.pos,
            super::MAX_DEPTH - self.depth,
            self.recover.then_some(&mut self.diagnostics),
        )?;
        self.pos = next;
        self.last = group.close.span;
        Ok(group)
    }

    // Only declaration headers participate in classification. A matching
    // word inside a nested module, a template or a DSL is not a declaration
    // in this scope. Imports may follow their uses.
    fn fragment_names(&self, start: usize) -> std::collections::BTreeMap<String, bool> {
        use crate::{lexer::Kw, syntax::ImportTarget};
        let mut names = std::collections::BTreeMap::new();
        let mut depth = 0usize;
        for (i, token) in self.tokens.iter().enumerate().skip(start) {
            match token.kind {
                Kind::RBrace if depth == 0 => break,
                Kind::LParen
                | Kind::LBrace
                | Kind::DotLBrace
                | Kind::LBracket
                | Kind::StringStart
                | Kind::InterpolationStart => depth += 1,
                Kind::RParen
                | Kind::RBrace
                | Kind::RBracket
                | Kind::StringEnd
                | Kind::InterpolationEnd => depth = depth.saturating_sub(1),
                Kind::Keyword(Kw::Sub) if depth == 0 => {
                    if let Some(name) = self.tokens.get(i + 1)
                        && name.kind == Kind::Ident(IdentKind::Pascal)
                    {
                        names.insert(name.text(self.file).to_owned(), false);
                    }
                }
                Kind::Keyword(Kw::Use) if depth == 0 => {
                    let mut reader = super::new_parser(self.file, self.tokens, self.kind);
                    reader.pos = i;
                    let Ok(import) = reader.import() else {
                        continue;
                    };
                    let standard = matches!(import.file.as_deref(),Some([root,member]) if root.value=="std" && member.value=="macro")
                        && import.modules.is_empty();
                    match import.target {
                        ImportTarget::Module(Some(name)) => {
                            names.insert(name.value, standard);
                        }
                        ImportTarget::Module(None)
                            if import
                                .file
                                .as_ref()
                                .and_then(|path| path.last())
                                .is_some_and(|name| name.value == "macro") =>
                        {
                            names.insert("Macro".to_owned(), standard);
                        }
                        ImportTarget::Items(items) => {
                            for (name, alias) in items {
                                names.insert(alias.unwrap_or(name).value, false);
                            }
                        }
                        _ => {}
                    }
                }
                _ => {}
            }
        }
        names
    }

    fn bind_fragment_type(&mut self, ty: crate::syntax::TypeId) -> bool {
        let crate::syntax::Type::Named(path) = &self.ast.ty(ty).value else {
            return false;
        };
        let [module, member] = path.segments.as_slice() else {
            return false;
        };
        if MacroPosition::from_type_name(&member.name.value).is_none() {
            return false;
        }
        let key = module.name.span.start;
        if let Some(known) = self.ast.fragment_module(key) {
            return known;
        }
        let start = self
            .delimiters
            .iter()
            .rev()
            .find(|item| item.close == "}")
            .map_or(0, |item| {
                self.tokens
                    .partition_point(|token| token.span.start < item.opening.end)
            });
        if !self.fragment_scopes.contains_key(&start) {
            let names = self.fragment_names(start);
            self.fragment_scopes.insert(start, names);
        }
        let actual = self
            .fragment_scopes
            .get(&start)
            .and_then(|names| names.get(&module.name.value))
            .copied()
            .unwrap_or(module.name.value == "Macro");
        self.ast.fragment_modules.insert(key, actual);
        actual
    }

    fn macro_parameter(&mut self, template: bool) -> Result<MacroParameter> {
        let known = !template || self.eat("meta");
        let name = self.name(Some(Word::Value), false)?;
        self.require(":")?;
        self.skip_lines();
        let ty = self.ty()?;
        let ty = if let Some(inner) = self.ast.quoted_type(ty) {
            if known && template {
                return Err(self.error(
                    Code::E0120,
                    name.span,
                    "a quotation already describes a static input",
                ));
            }
            MacroParameterType::Input(InputType {
                kind: InputKind::Quote,
                ty: inner,
            })
        } else if known && let crate::syntax::Type::Callable(signature) = &self.ast.ty(ty).value {
            let mut inputs = Vec::new();
            for parameter in &signature.params {
                let Some(ty) = parameter.ty else {
                    return Err(self.unexpected("expected a callback input type"));
                };
                if parameter.mode != crate::syntax::Mode::Plain || parameter.is_meta {
                    return Err(self.error(
                        Code::E0405,
                        self.ast.ty(ty).span,
                        "expected an ordinary static callback input",
                    ));
                }
                let input = if let Some(inner) = self.ast.quoted_type(ty) {
                    InputType {
                        kind: InputKind::Quote,
                        ty: inner,
                    }
                } else {
                    InputType {
                        kind: InputKind::Static,
                        ty,
                    }
                };
                inputs.push(input);
            }
            let result = signature
                .result
                .ok_or_else(|| self.unexpected("expected a callback result"))?;
            MacroParameterType::Generator {
                signature: ty,
                inputs,
                result: self.ast.quoted_type(result).unwrap_or(result),
            }
        } else {
            MacroParameterType::Input(InputType {
                kind: if known {
                    InputKind::Static
                } else {
                    InputKind::Value
                },
                ty,
            })
        };
        Ok(MacroParameter { name, ty })
    }

    /// Static functions can return a typed expression, a list of elements,
    /// or a constrained generic fragment. No spelling of the function name
    /// participates in recognition.
    pub(super) fn structural_function(&mut self) -> Option<MacroDefinition> {
        let checkpoint = self.checkpoint();
        match self.macro_definition(false) {
            Ok(definition) => {
                self.commit(checkpoint);
                Some(definition)
            }
            Err(_) => {
                self.rollback(checkpoint);
                None
            }
        }
    }

    pub(super) fn macro_definition(&mut self, is_template: bool) -> Result<MacroDefinition> {
        if is_template {
            self.require("quote")?;
        }
        self.require("fn")?;
        let name = self.name(Some(Word::Value), false)?;
        if name.value == "main" {
            return Err(self.error(Code::E0904, name.span, "main must be an ordinary function"));
        }
        let generics = self.generics()?;
        self.open("(", ")", Layout::List)?;
        let parameters = self.list(")", |p| p.macro_parameter(is_template))?;
        self.skip_lines();
        self.require("->")?;
        self.skip_lines();
        let result = self.ty()?;
        self.skip_lines();
        if !self.at_kind(Kind::LBrace) {
            return Err(self.unexpected("expected a macro definition body"));
        }
        let body = self.token_group()?;
        let structural = self.bind_fragment_type(result);
        for param in &parameters {
            if let MacroParameterType::Generator { result, .. } = param.ty {
                self.bind_fragment_type(result);
            }
        }
        let result = if is_template {
            result
        } else if let Some(inner) = self.ast.quoted_type(result) {
            inner
        } else if let crate::syntax::Type::Named(path) = &self.ast.ty(result).value
            && (structural
                || matches!(&path.segments[..], [name] if generics.iter().any(|p| p.name.value==name.name.value)
                && self.tokens.iter().take(self.pos).rev().take_while(|t| t.span.start>=body.open.span.start).any(|t| t.kind==Kind::Keyword(crate::lexer::Kw::Quote))))
        {
            result
        } else {
            return Err(self.unexpected("expected a structural result"));
        };
        Ok(MacroDefinition {
            is_template,
            name,
            generics,
            parameters,
            result,
            body,
        })
    }

    /// A declaration prefix contains a bare path, unlike a macro invocation
    /// which must also have an argument list or a domain body.
    pub(super) fn function_macro_prefix(&mut self) -> Result<Option<Path>> {
        if !self.is("macro") || self.next_text() != "(" {
            return Ok(None);
        }
        let checkpoint = self.checkpoint();
        self.bump();
        self.open("(", ")", Layout::List)?;
        self.skip_lines();
        if let Ok(path) = self.path(Angle::Type, false) {
            self.skip_lines();
            if self.at_kind(Kind::RParen) {
                self.close(")")?;
                self.skip_lines();
                if self.is_fn_decl_start_at(self.pos) {
                    self.commit(checkpoint);
                    return Ok(Some(path));
                }
            }
        }
        self.rollback(checkpoint);
        Ok(None)
    }

    pub(super) fn macro_function_body(&mut self, path: Path) -> Result<ExprId> {
        if !self.at_kind(Kind::LBrace) {
            return Err(self.unexpected("expected a domain body for the function"));
        }
        let body = self.token_group()?;
        Ok(self.ast.add_expr(
            body.span(),
            Expr::Macro(Box::new(MacroExpression::FunctionBody { path, body })),
        ))
    }

    fn macro_argument(&mut self) -> Result<MacroArgument> {
        let name =
            if self.current().kind == Kind::Ident(IdentKind::Value) && self.next_text() == ":" {
                let name = self.name(Some(Word::Value), false)?;
                self.require(":")?;
                self.skip_lines();
                Some(name)
            } else {
                None
            };
        let quote = if self.is("quote") && matches!(self.next_text(), "(" | "{") {
            Some(self.bump().span)
        } else {
            None
        };
        let mut argument = if quote.is_some() && self.at_kind(Kind::LParen) {
            self.open("(", ")", Layout::List)?;
            self.skip_lines();
            let argument = self.argument()?;
            self.skip_lines();
            self.close(")")?;
            argument
        } else {
            self.argument()?
        };
        if argument.name.is_some() || quote.is_some() && argument.mode_span.is_some() {
            return Err(self.error(
                Code::E0120,
                self.ast.expr(argument.value).span,
                "invalid macro argument modifier",
            ));
        }
        argument.name = name;
        Ok(MacroArgument { quote, argument })
    }

    fn macro_call(&mut self) -> Result<MacroCall> {
        self.open("(", ")", Layout::List)?;
        self.skip_lines();
        let call = self.macro_target()?;
        self.close(")")?;
        Ok(call)
    }

    fn macro_target(&mut self) -> Result<MacroCall> {
        let path = self.path(Angle::Type, false)?;
        self.skip_lines();
        let explicit_arguments = self.at_kind(Kind::LParen);
        let arguments = if explicit_arguments {
            self.open("(", ")", Layout::List)?;
            self.list(")", Self::macro_argument)?
        } else {
            Vec::new()
        };
        self.skip_lines();
        let body = if self.at_kind(Kind::LBrace) {
            Some(self.token_group()?)
        } else {
            None
        };
        if !explicit_arguments && body.is_none() {
            return Err(self.unexpected("a macro call needs arguments or a domain body"));
        }
        self.skip_lines();
        Ok(MacroCall {
            block: None,
            path,
            arguments,
            body,
        })
    }

    fn macro_block(&mut self) -> Result<MacroExpression> {
        let start = self.open("{", "}", Layout::Block)?;
        self.separators();
        let mut statements = Vec::new();
        while self.is("let") {
            statements.push(self.nested(|parser| parser.statement(super::decl::Context::Block))?);
            if !self.separators() && !self.is("}") {
                return Err(self.unexpected("expected a newline or semicolon after the binding"));
            }
        }
        if self.is("}") {
            return Err(self.unexpected("expected a final macro call or fragment"));
        }

        // A domain body belongs to its consumer, so try the ordinary macro
        // invocation grammar before parsing the tail as a Ril expression.
        if matches!(self.current().kind, Kind::Ident(_)) {
            let checkpoint = self.checkpoint();
            if let Ok(mut call) = self.macro_target() {
                self.separators();
                if self.is("}") {
                    self.commit(checkpoint);
                    self.close("}")?;
                    call.block = Some(statements);
                    return Ok(MacroExpression::Call(call));
                }
            }
            self.rollback(checkpoint);
        }

        let tail = self.expr()?;
        self.separators();
        if !self.is("}") {
            return Err(self.unexpected("expected one final macro call or fragment"));
        }
        self.close("}")?;
        let node = self.ast.expr(tail);
        if let Expr::Pipeline {
            value,
            pipe_span,
            mode,
            mode_span,
            target,
            propagate,
        } = &node.value
        {
            if propagate.is_some() {
                return Err(self.error(Code::E0120, *pipe_span, "a macro target cannot propagate"));
            }
            let (callee, rest) = match &self.ast.expr(*target).value {
                Expr::Call { callee, args } => (*callee, args.as_slice()),
                _ => (*target, &[][..]),
            };
            if let Expr::Path(path) = &self.ast.expr(callee).value {
                let mut arguments = vec![MacroArgument {
                    quote: None,
                    argument: Argument {
                        name: None,
                        mode: *mode,
                        mode_span: *mode_span,
                        pipe_span: Some(*pipe_span),
                        value: *value,
                    },
                }];
                arguments.extend(rest.iter().cloned().map(|argument| MacroArgument {
                    quote: None,
                    argument,
                }));
                let path = path.clone();
                for argument in &mut arguments {
                    self.quotation_in_pipeline(argument)?;
                }
                return Ok(MacroExpression::Call(MacroCall {
                    block: Some(statements),
                    path,
                    arguments,
                    body: None,
                }));
            }
        }
        statements.push(self.ast.add_stmt(
            node.span,
            Stmt {
                attrs: Vec::new(),
                visibility: Visibility::Private,
                kind: StmtKind::Expr(tail),
            },
        ));
        let block = self.ast.add_expr(
            start.join(self.last),
            Expr::Block {
                statements,
                helpers: Vec::new(),
            },
        );
        Ok(MacroExpression::Block(block))
    }

    // A pipeline first parses as an ordinary expression. Reopen only a
    // top-level quotation at the macro boundary, using the exact same
    // argument grammar and source coordinates as a direct invocation.
    fn quotation_in_pipeline(&mut self, input: &mut MacroArgument) -> Result<()> {
        let value = input.argument.value;
        let node = self.ast.expr(value);
        if self.ast.is_grouped(value)
            || !matches!(&node.value, Expr::Macro(expression) if matches!(expression.as_ref(),MacroExpression::Template(_)))
        {
            return Ok(());
        }
        if let Some(span) = input.argument.mode_span {
            return Err(self.error(Code::E0120, span, "invalid macro argument modifier"));
        }
        let saved = (self.pos, self.last);
        self.pos = self
            .tokens
            .partition_point(|token| token.span.start < node.span.start);
        let result = if self.next_text() == "{" {
            input.quote = Some(self.bump().span);
            self.block()
        } else {
            self.macro_argument().map(|parsed| {
                input.quote = parsed.quote;
                parsed.argument.value
            })
        };
        (self.pos, self.last) = saved;
        input.argument.value = result?;
        Ok(())
    }

    pub(super) fn macro_expression(&mut self) -> Result<ExprId> {
        let quote = self.is("quote");
        let start = self.require(if quote { "quote" } else { "macro" })?.span;
        let expression = match self.current().kind {
            Kind::LParen if !quote => MacroExpression::Call(self.macro_call()?),
            Kind::LBrace if !quote => self.macro_block()?,
            _ if !quote => return Err(self.unexpected("expected a macro invocation")),
            Kind::LBrace | Kind::LParen => MacroExpression::Template(self.token_group()?),
            Kind::LBracket => {
                let group = self.token_group()?;
                if group.content.iter().all(|tree| matches!(tree, crate::macro_syntax::TokenTree::Token(token) if token.kind == Kind::Newline)) {
                    return Err(self.error(
                        Code::E0120,
                        group.span(),
                        "expected a fragment to insert",
                    ));
                }
                MacroExpression::Splice(group)
            }
            _ => return Err(self.unexpected("expected a quoted expression, template or insertion")),
        };
        Ok(self
            .ast
            .add_expr(start.join(self.last), Expr::Macro(Box::new(expression))))
    }
}

#[cfg(test)]
mod tests {
    use crate::{
        lexer::{Kind, lex},
        macro_syntax::{InputKind, MacroExpression, MacroParameterType, MacroPosition, TokenTree},
        parser::{FileKind, parse, parse_with_recovery},
        syntax::{Ast, Expr, StmtKind},
    };
    use lang_source::{
        diag::Code,
        span::{FileId, SourceFile},
    };

    fn parse_input(text: &str) -> Result<Ast, String> {
        let source = SourceFile::from_bytes(FileId(1), "macros.ril".into(), text.as_bytes())
            .map_err(|error| error.to_string())?;
        let tokens = lex(&source).map_err(|error| error.to_string())?;
        parse(&source, &tokens, FileKind::Module).map_err(|error| error.to_string())
    }

    #[test]
    fn higher_order_signature_preserves_input_stages() -> Result<(), String> {
        let tree = parse_input(
            r"pub meta fn each<Element, Fragment |> Macro::Sequence>(
    elements: []Element,
    generate: fn(Element) -> Fragment,
) -> Fragment {
    per elements as element, quote {} as previous {
        quote { quote[previous] quote[generate(element)] }
    }
}
quote fn source_of(value: quote<int>) -> str { quote[value] }",
        )?;
        let [each, source_of] = tree.items.as_slice() else {
            return Err("expected two declarations".into());
        };
        let StmtKind::Macro(definition) = &tree.stmt(*each).value.kind else {
            return Err("missing macro".into());
        };
        let [elements, generate] = definition.parameters.as_slice() else {
            return Err("expected two parameters".into());
        };
        assert!(
            matches!(&elements.ty, MacroParameterType::Input(ty) if ty.kind == InputKind::Static)
        );
        assert!(
            matches!(&generate.ty, MacroParameterType::Generator{inputs,..} if inputs.first().is_some_and(|input| input.kind == InputKind::Static))
        );
        let StmtKind::Macro(quoted) = &tree.stmt(*source_of).value.kind else {
            return Err("missing quotation".into());
        };
        assert!(quoted.parameters.first().is_some_and(|parameter|matches!(&parameter.ty,MacroParameterType::Input(input) if input.kind == InputKind::Quote)));
        Ok(())
    }

    #[test]
    fn balanced_domain_trees_retain_exact_input() -> Result<(), String> {
        let text = r##"fn example(value: int) -> int { macro(custom(value, quote(next())) {
    ({value} xor 4) -- a closing brace } in a comment
    (record .{x: #"literal }"#, y: "{value}"})[0..8]
}) }"##;
        let source = SourceFile::from_bytes(FileId(1), "macros.ril".into(), text.as_bytes())
            .map_err(|error| error.to_string())?;
        let tree = parse_input(text)?;
        let call = tree
            .expressions()
            .find_map(|node| match &node.value {
                Expr::Macro(expression) => match expression.as_ref() {
                    MacroExpression::Call(call) => Some(call),
                    _ => None,
                },
                _ => None,
            })
            .ok_or("missing macro call")?;
        assert_eq!(call.arguments.len(), 2);
        assert!(call.arguments.last().is_some_and(|arg| arg.quote.is_some()));
        let body = call.body.as_ref().ok_or("missing domain")?;
        let span = body.span();
        let expected: Vec<_> = lex(&source)
            .map_err(|error| error.to_string())?
            .into_iter()
            .filter(|token| token.span.start >= span.start && token.span.end <= span.end)
            .collect();
        let mut flattened = Vec::new();
        TokenTree::Group(body.clone()).flatten_into(&mut flattened);
        assert_eq!(flattened, expected);
        assert!(
            body.content.iter().any(
                |item| matches!(item,TokenTree::Group(group) if group.open.kind==Kind::LBracket)
            )
        );
        Ok(())
    }

    #[test]
    fn macro_function_retains_ordinary_signature() -> Result<(), String> {
        let tree = parse_input(
            "macro(bits) fn header(byte: U8) -> (0..2, 0..8, 0..16) { byte -> 1 | 3 | 4 }",
        )?;
        let [id] = tree.items.as_slice() else {
            return Err("missing function".into());
        };
        let StmtKind::Function(function) = &tree.stmt(*id).value.kind else {
            return Err("expected ordinary function".into());
        };
        assert!(!function.is_meta);
        assert!(
            matches!(&tree.expr(function.body.ok_or("missing body")?).value,Expr::Macro(expression) if matches!(expression.as_ref(), MacroExpression::FunctionBody{..}))
        );
        Ok(())
    }

    #[test]
    fn list_insertions_keep_owner_and_order_without_dummy_members() -> Result<(), String> {
        use crate::syntax::TypeDefinition;
        let mut tree = parse_input(
            r"
type sum Event {
    Start
    macro(enter())
    macro(exit())
    Stop
}
fn name(event: Event) -> str {
    match event { macro(names<Event>()) }
}
ffi(c) Input {
    macro(declarations())
    fn read() @io -> int
    macro(remaining())
}
",
        )?;
        let [event, _, input] = tree.items.as_slice() else {
            return Err("expected three declarations".into());
        };
        assert!(
            matches!(&tree.stmt(*event).value.kind, StmtKind::Type(declaration)
            if matches!(&declaration.definition, TypeDefinition::Sum(items) if items.len() == 2))
        );
        assert!(
            matches!(&tree.stmt(*input).value.kind, StmtKind::ForeignUse { items, .. } if items.len() == 1)
        );
        assert!(
            tree.expressions()
                .any(|node| matches!(&node.value, Expr::Match { arms, .. } if arms.is_empty()))
        );
        let [enter, exit, names, declarations, remaining] = tree.macro_insertions() else {
            return Err("missing list insertions".into());
        };
        assert_eq!((enter.position, enter.index), (MacroPosition::Variants, 1));
        assert_eq!(enter.opening, exit.opening);
        assert_eq!(exit.index, 1);
        assert!(tree.expr(enter.expression).span.end < tree.expr(exit.expression).span.start);
        assert_eq!((names.position, names.index), (MacroPosition::MatchArms, 0));
        assert_eq!(
            (declarations.position, declarations.index),
            (MacroPosition::ForeignFunctions, 0)
        );
        assert_eq!(declarations.opening, remaining.opening);
        assert_eq!(remaining.index, 1);
        let extra = *remaining;
        let saved = tree.snapshot_len();
        tree.add_macro_insertion(extra);
        tree.truncate(saved);
        assert_eq!(tree.macro_insertions().len(), 5);
        Ok(())
    }

    #[test]
    fn list_insertions_require_calls_and_statement_boundaries() {
        for text in [
            "type sum Only { macro(variants()) }",
            "ffi(c) Only { macro(functions()) }",
            "fn only(n: int) -> int { match n { macro(arms()) } }",
        ] {
            assert!(parse_input(text).is_ok(), "{text}");
        }
        for text in [
            "type sum Invalid { macro[variants] }",
            "ffi(c) Invalid { macro { fn read() -> int } }",
            "fn invalid(n: int) -> int { match n { macro(name()) _ -> 0 } }",
        ] {
            assert!(parse_input(text).is_err(), "{text}");
        }
    }

    #[test]
    fn malformed_macro_is_diagnosed_without_losing_the_next_item() -> Result<(), String> {
        let text = "quote fn wrong(value: int) -> int { (value] }\nfn after() -> int { 42 }";
        let source = SourceFile::from_bytes(FileId(1), "macros.ril".into(), text.as_bytes())
            .map_err(|error| error.to_string())?;
        let tokens = lex(&source).map_err(|error| error.to_string())?;
        let output = parse_with_recovery(&source, &tokens, FileKind::Module);
        assert!(
            output
                .diagnostics
                .iter()
                .any(|error| error.code == Some(Code::E0123))
        );
        assert!(output.ast.statements().any(|item|matches!(&item.value.kind,StmtKind::Function(function) if function.name.value=="after")));
        Ok(())
    }
}
