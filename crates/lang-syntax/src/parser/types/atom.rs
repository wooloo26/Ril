use lang_source::diag::Code;

use crate::{
    lexer::{IdentKind, Kind, Kw, Word},
    syntax::{Expr, LiteralKind, Mode, Storage, SumVariantPattern, Type},
};

use super::super::{Angle, Layout, Parser, Result};

impl Parser<'_> {
    pub(super) fn type_atom(&mut self, pattern: bool) -> Result<Type> {
        self.layout();
        let start = self.current().span;
        if !pattern && self.current().kind == Kind::Float {
            return Err(self.error(
                Code::E0318,
                start,
                "floating-point literal is not a valid singleton type",
            ));
        }
        let ty = match self.text() {
            "linear" if !pattern && self.next_text() == "fn" => {
                self.bump();
                self.bump();
                let mut sig = self.signature(false, true, false)?;
                sig.is_linear = true;
                Type::Callable(Box::new(sig))
            }
            "fn" if !pattern => {
                self.bump();
                Type::Callable(Box::new(self.signature(false, true, false)?))
            }
            "fn" if pattern => self.callable_pattern()?,
            "sum"
                if !pattern
                    && self.current().kind == Kind::Ident(IdentKind::Value)
                    && self.next_text() == "{" =>
            {
                self.sum_literal_type()?
            }
            "type" if self.next_text() == "fn" => self.type_fn_type(pattern)?,
            "type" => {
                self.bump();
                if self.tight("<") {
                    self.open("<", ">", Layout::List)?;
                    self.skip_lines();
                    if self.at_end(">") {
                        return Err(self.error(
                            Code::E0120,
                            start.join(self.current().span),
                            "'type<...>' requires a type argument",
                        ));
                    }
                    let inner = self.type_expr(pattern)?;
                    self.skip_lines();
                    if self.eat(",") {
                        self.skip_lines();
                        if !self.at_end(">") {
                            return Err(self.error(
                                Code::E0340,
                                start.join(self.current().span),
                                "type takes at most one argument",
                            ));
                        }
                    }
                    self.close(">")?;
                    Type::TypeValue(Some(inner))
                } else {
                    Type::TypeValue(None)
                }
            }
            "!" if self.at_glue(Kind::Bang, Kind::Lt) => {
                self.open_result_angle()?;
                let ok = self.type_expr(pattern)?;
                self.skip_lines();
                self.require(",")?;
                let err = self.type_expr(pattern)?;
                self.skip_lines();
                self.eat(",");
                self.skip_lines();
                self.close(">")?;
                Type::Result(ok, err)
            }
            "quote" if !pattern => {
                let token = self.bump();
                let name = self.owned(token);
                // A quotation has a type slot even when its spelling could
                // also denote a value, such as a tuple of integer ranges.
                self.open("<", ">", Layout::List)?;
                let types = self.list(">", Self::ty)?;
                let [inner] = types.as_slice() else {
                    return Err(self.error(
                        Code::E0314,
                        start.join(self.last),
                        "quote requires one result type",
                    ));
                };
                let arguments = vec![crate::syntax::GenericArg::Type(*inner)];
                Type::Named(crate::syntax::Path {
                    segments: vec![crate::syntax::Segment { name, arguments }],
                    span: start.join(self.last),
                })
            }
            "macro" if !pattern && matches!(self.next_text(), "(" | "{") => {
                Type::Macro(self.macro_expression()?)
            }
            "(" => self.paren_type_or_static_expr(pattern)?,
            ".{" => self.record_type(pattern)?,
            "let" if pattern => {
                self.bump();
                let outer = self.name(None, false)?;
                if self.is("::") && matches!(self.next_text(), "(" | "{") {
                    self.nominal_or_sum_pattern(Some(outer))?
                } else {
                    Type::PatternBinding(outer)
                }
            }
            "_" if pattern => {
                self.bump();
                if self.is("::") && matches!(self.next_text(), "(" | "{") {
                    self.nominal_or_sum_pattern(None)?
                } else {
                    Type::PatternWildcard
                }
            }
            "-" => {
                let minus_tok = self.bump();
                if !pattern && self.current().kind == Kind::Float {
                    return Err(self.error(
                        Code::E0318,
                        start.join(self.current().span),
                        "floating-point literal is not a valid singleton type",
                    ));
                }
                if self.current().kind == Kind::Int
                    || (pattern && self.current().kind == Kind::Float)
                {
                    let mut literal = self.literal()?;
                    literal.text.insert(0, '-');
                    if pattern {
                        Type::PatternLiteral(literal)
                    } else {
                        Type::Literal(literal)
                    }
                } else if !pattern {
                    let op = self.owned(minus_tok);
                    let value = self.static_unary()?;
                    let expr = self.ast.add_expr(
                        start.join(self.ast.expr(value).span),
                        Expr::Unary { op, value },
                    );
                    Type::StaticExpr(expr)
                } else {
                    let mut literal = self.literal()?;
                    literal.text.insert(0, '-');
                    Type::PatternLiteral(literal)
                }
            }
            _ if matches!(
                self.current().kind,
                Kind::Int
                    | Kind::Char
                    | Kind::Bool
                    | Kind::RawString
                    | Kind::Bytes
                    | Kind::RawBytes
            ) || (pattern && self.current().kind == Kind::Float) =>
            {
                let lit = self.literal()?;
                if pattern {
                    Type::PatternLiteral(lit)
                } else {
                    Type::Literal(lit)
                }
            }
            _ if self.current().kind == Kind::StringStart => {
                let expr = self.string()?;
                let text = match &self.ast.expr(expr).value {
                    crate::syntax::Expr::Literal(literal) => literal.text.clone(),
                    _ => {
                        return Err(self.error(
                            if pattern { Code::E0120 } else { Code::E0318 },
                            start.join(self.last),
                            "interpolated string is not a valid literal type",
                        ));
                    }
                };
                let lit = crate::syntax::Literal {
                    text,
                    kind: LiteralKind::String,
                };
                if pattern {
                    Type::PatternLiteral(lit)
                } else {
                    Type::Literal(lit)
                }
            }
            _ if pattern => Type::Named(self.type_pattern_path()?),
            _ => Type::Named(self.path(Angle::Type, true)?),
        };
        Ok(ty)
    }

    pub(super) fn type_fn_type(&mut self, pattern: bool) -> Result<Type> {
        self.bump(); // consume `type`
        self.require("fn")?;
        self.open("(", ")", Layout::List)?;
        self.skip_lines();
        let mut any_params = false;
        let mut params = Vec::new();
        if pattern && self.eat("..") {
            any_params = true;
            self.skip_lines();
        } else {
            while !self.at_end(")") {
                params.push(self.type_expr(pattern)?);
                self.skip_lines();
                if !self.eat(",") {
                    break;
                }
                self.skip_lines();
            }
        }
        self.close(")")?;
        self.require("->")?;
        let result = self.type_expr(pattern)?;
        Ok(Type::TypeFn {
            any_params,
            params,
            result,
        })
    }

    pub(super) fn paren_type_or_static_expr(&mut self, pattern: bool) -> Result<Type> {
        self.open("(", ")", Layout::List)?;
        self.skip_lines();
        if pattern && self.eat("..") {
            self.skip_lines();
            self.close(")")?;
            return Ok(Type::TupleAny);
        }
        if self.is(")") {
            self.close(")")?;
            return Ok(Type::Unit);
        }
        // Check for type-level tuple comprehension `(per iter as pat -> Elem)` before `has_expr_op` prescan.
        if !pattern && self.is("per") {
            let (_, _, pat, iterable) = self.parse_per_clause(false)?;
            self.skip_lines();
            self.require("->")?;
            self.skip_lines();
            let mapped_storage = self.parse_mapped_field_storage()?;
            let elem = self.ty()?;
            self.skip_lines();
            self.close(")")?;
            return Ok(Type::MappedTuple {
                storage: mapped_storage,
                pattern: pat,
                iterable,
                elem,
            });
        }
        // Depth-0 prescan inside `(...)` to distinguish:
        // - Tuple (contains depth-0 `,`)
        // - TypeStaticExpr (contains expr-only op at depth 0, and no `|`, `|>`, `..`, `..=`, `->`)
        // - Grouped TypeExpression
        let mut has_comma = false;
        let mut has_expr_op = false;
        let mut has_type_only = false;
        let mut depth = 0usize;
        let first_pos = self.pos;
        let mut look = self.lookahead();
        while let Some(tok) = look.current() {
            if depth == 0 && tok.kind == Kind::RParen {
                break;
            }
            if tok.kind == Kind::Eof {
                break;
            }
            if depth == 0 {
                match tok.kind {
                    Kind::Comma => {
                        has_comma = true;
                        break;
                    }
                    Kind::Pipe
                    | Kind::PipeGt
                    | Kind::DotDot
                    | Kind::DotDotEq
                    | Kind::Arrow
                    | Kind::Keyword(Kw::Fn | Kw::Type)
                    | Kind::Question => {
                        has_type_only = true;
                    }
                    Kind::Plus
                    | Kind::Star
                    | Kind::Slash
                    | Kind::Percent
                    | Kind::BitOperation(_)
                    | Kind::EqEq
                    | Kind::BangEq
                    | Kind::AmpAmp
                    | Kind::PipePipe
                    | Kind::BitComplement
                    | Kind::Keyword(Kw::In) => {
                        has_expr_op = true;
                    }
                    Kind::Caret if !look.at_glue(Kind::Caret, Kind::Keyword(Kw::Mut)) => {
                        has_expr_op = true;
                    }
                    Kind::Bang if !look.at_glue(Kind::Bang, Kind::Lt) => {
                        has_expr_op = true;
                    }
                    Kind::Minus => {
                        // Infix `-` or unary `-` before a non-literal (e.g. `(-n)`) is an expression operator;
                        // leading `-1` is a negative int literal.
                        let is_neg_lit = look.pos() == first_pos
                            && look.peek(1).is_some_and(|next| {
                                next.kind == Kind::Int || (pattern && next.kind == Kind::Float)
                            });
                        if !is_neg_lit {
                            has_expr_op = true;
                        }
                    }
                    Kind::Lt | Kind::Gt => {
                        // Distinguish comparison `a < b` from generic args `Foo<T>`, `!<T, E>`, `foo<T, U>(x)`.
                        let prev = (look.pos() > first_pos)
                            .then(|| self.tokens.get(look.pos() - 1))
                            .flatten();
                        let prev_is_pascal_or_type = prev.is_some_and(|p| {
                            matches!(
                                p.kind,
                                Kind::Ident(IdentKind::Pascal) | Kind::Keyword(Kw::Type)
                            )
                        });
                        let prev_is_value =
                            prev.is_some_and(|p| matches!(p.kind, Kind::Ident(IdentKind::Value)));
                        let prev_is_bang = prev.is_some_and(|p| p.kind == Kind::Bang);
                        if tok.kind == Kind::Lt
                            && tok.tight_left
                            && (prev_is_pascal_or_type || prev_is_bang)
                        {
                            depth += 1;
                            look.advance();
                            continue;
                        }
                        if tok.kind == Kind::Lt && tok.tight_left && prev_is_value {
                            // Check if `<...>` closes before `(` or `::` (generic call / path).
                            let mut a_depth = 1usize;
                            let mut scan = look;
                            scan.advance();
                            let mut is_generic_call = false;
                            while let Some(t) = scan.current() {
                                match t.kind {
                                    Kind::Lt => a_depth += 1,
                                    Kind::Gt => {
                                        a_depth -= 1;
                                        if a_depth == 0 {
                                            is_generic_call = matches!(
                                                scan.peek_kind(1),
                                                Some(Kind::LParen | Kind::ColonColon)
                                            );
                                            break;
                                        }
                                    }
                                    Kind::Semi | Kind::RBrace | Kind::RParen | Kind::Eof => break,
                                    _ => {}
                                }
                                scan.advance();
                            }
                            if is_generic_call {
                                has_expr_op = true;
                                depth += 1;
                                look.advance();
                                continue;
                            }
                        }
                        has_expr_op = true;
                    }
                    Kind::LParen | Kind::LBracket if look.pos() > first_pos && tok.tight_left => {
                        let prev_is_dot = tok.kind == Kind::LBracket
                            && self
                                .tokens
                                .get(look.pos().saturating_sub(1))
                                .is_some_and(|t| t.kind == Kind::Dot);
                        if !prev_is_dot {
                            has_expr_op = true;
                        }
                    }
                    _ => {}
                }
            }
            match tok.kind {
                Kind::LParen | Kind::LBracket | Kind::LBrace | Kind::DotLBrace => depth += 1,
                Kind::Lt if depth > 0 && tok.tight_left => depth += 1,
                Kind::RParen | Kind::RBracket | Kind::RBrace => depth = depth.saturating_sub(1),
                Kind::Gt if depth > 0 => depth -= 1,
                _ => {}
            }
            look.advance();
        }
        if !pattern && !has_comma && has_expr_op && !has_type_only {
            let expr = self.type_static_expr_allow_piped_in()?;
            self.skip_lines();
            self.close(")")?;
            return Ok(Type::StaticExpr(expr));
        }
        let mut elements = self.list(")", |p| {
            let storage_span = p.current().span;
            let storage = p.storage(false)?;
            let ty = p.type_expr(pattern)?;
            if matches!(p.text(), "@" | "&") {
                return Err(p.error(
                    Code::E0613,
                    p.current().span,
                    "element effect/state belongs on a callable type",
                ));
            }
            Ok((storage_span, storage, ty))
        })?;
        match elements.len() {
            0 => Ok(Type::Unit),
            1 if has_comma
                && elements.first().is_some_and(|(_, storage, ty)| {
                    storage.is_plain() && matches!(self.ast.ty(*ty).value, Type::Macro(_))
                }) =>
            {
                Ok(Type::Tuple(
                    elements
                        .into_iter()
                        .map(|(_, storage, ty)| (storage, ty))
                        .collect(),
                ))
            }
            1 => {
                let (storage_span, storage, only) = elements
                    .pop()
                    .unwrap_or_else(|| lang_source::ice!("missing grouped type"));
                if !storage.is_plain() {
                    return Err(self.error(
                        Code::E0356,
                        storage_span,
                        "parenthesized single type cannot carry a member storage mode",
                    ));
                }
                Ok(self.ast.ty(only).value.clone())
            }
            _ => Ok(Type::Tuple(
                elements
                    .into_iter()
                    .map(|(_, storage, ty)| (storage, ty))
                    .collect(),
            )),
        }
    }

    pub(super) fn nominal_or_sum_pattern(
        &mut self,
        outer: Option<crate::syntax::Name>,
    ) -> Result<Type> {
        self.require("::")?;
        if self.is("(") {
            let start = self.open("(", ")", Layout::List)?;
            let mut items = self.list(")", |p| p.type_expr(true))?;
            let span = start.join(self.last);
            let payload = match items.len() {
                0 => self.ast.add_ty(span, Type::Unit),
                1 => items
                    .pop()
                    .unwrap_or_else(|| lang_source::ice!("missing nominal pattern payload")),
                _ => self.ast.add_ty(
                    span,
                    Type::Tuple(
                        items
                            .into_iter()
                            .map(|ty| (Storage::default(), ty))
                            .collect(),
                    ),
                ),
            };
            Ok(Type::NominalPattern { outer, payload })
        } else {
            self.open("{", "}", Layout::List)?;
            self.skip_lines();
            let mut variants = Vec::new();
            let mut rest = false;
            while !self.is("}") {
                if self.eat("..") {
                    rest = true;
                    self.skip_lines();
                    let _ = self.eat(",") || self.eat(";");
                    self.skip_lines();
                    break;
                }
                let name = self.name(Some(Word::Pascal), false)?;
                let payload = if self.tight("(") {
                    self.open("(", ")", Layout::List)?;
                    Some(self.list(")", |p| p.type_expr(true))?)
                } else {
                    None
                };
                variants.push(SumVariantPattern { name, payload });
                self.skip_lines();
                if !(self.eat(",") || self.eat(";")) {
                    break;
                }
                self.skip_lines();
            }
            self.close("}")?;
            Ok(Type::SumPattern {
                outer,
                variants,
                rest,
            })
        }
    }

    pub(super) fn callable_pattern(&mut self) -> Result<Type> {
        self.bump();
        self.callable_pattern_after_fn()
    }

    pub(super) fn callable_pattern_after_fn(&mut self) -> Result<Type> {
        self.open("(", ")", Layout::List)?;
        self.skip_lines();
        let (any_params, params) = if self.eat("..") {
            self.skip_lines();
            self.close(")")?;
            (true, Vec::new())
        } else {
            let params = self.list(")", |p| {
                let (mode, _) =
                    p.mode_spanned(&[Mode::Ref, Mode::Mut, Mode::Shared, Mode::New, Mode::Via]);
                let ty = p.type_expr(true)?;
                Ok((mode, ty))
            })?;
            (false, params)
        };
        let obligations = self.obligations(false)?;
        self.continue_lines(|rest| rest.first().is_some_and(|t| t.kind == Kind::Arrow));
        self.require("->")?;
        self.skip_lines();
        let (rm, rm_span) = self.mode_spanned(&[Mode::New, Mode::Ref, Mode::Shared, Mode::Via]);
        let result_mode = rm_span.map(|_| rm);
        let result = self.type_expr(true)?;
        Ok(Type::CallablePattern {
            any_params,
            params,
            obligations,
            result_mode,
            result,
        })
    }

    pub(super) fn sum_literal_type(&mut self) -> Result<Type> {
        self.bump();
        Ok(Type::SumLiteral(self.sum_literal_items()?))
    }

    fn sum_literal_items(&mut self) -> Result<Vec<crate::syntax::SumLiteralItem>> {
        let opening = self.open("{", "}", Layout::Block)?;
        let mut items = Vec::new();
        self.separators();
        while !self.is("}") {
            if self.is("macro") {
                self.macro_insertion(
                    crate::macro_syntax::MacroPosition::Variants,
                    opening,
                    items.len(),
                )?;
                if !self.separators() {
                    break;
                }
                continue;
            }
            let item = if matches!(
                self.current().kind,
                Kind::TemplateIteration | Kind::TemplateSelection
            ) {
                crate::syntax::SumLiteralItem::Expansion(
                    self.template_expansion(Self::sum_literal_items)?,
                )
            } else if self.at_kind(Kind::TemplateIdentifier) {
                self.open("(", ")", Layout::List)?;
                self.skip_lines();
                let tag = self.expr()?;
                self.skip_lines();
                self.close(")")?;
                let payload = self.parse_sum_variant_payload()?;
                crate::syntax::SumLiteralItem::Generated { tag, payload }
            } else {
                crate::syntax::SumLiteralItem::Static(self.parse_sum_variant(false)?)
            };
            items.push(item);
            if !self.separators() {
                break;
            }
        }
        self.close("}")?;
        Ok(items)
    }
}
