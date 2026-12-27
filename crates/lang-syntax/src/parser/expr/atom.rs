use crate::{
    lexer::{IdentKind, Kind, Kw, Word},
    syntax::{Expr, ExprId, InTarget, QuoteTarget, RecurArg, RecurInit, Transfer},
};
use lang_source::diag::Code;

use super::super::{Angle, Layout, Parser, Result};

use super::{ARGUMENT, ExprContext, RANGE};

impl Parser<'_> {
    pub(in crate::parser) fn atom(&mut self, context: ExprContext) -> Result<ExprId> {
        let start = self.current().span;
        if context.static_only {
            let expression = match self.current().kind {
                Kind::LParen => {
                    self.open("(", ")", Layout::List)?;
                    self.skip_lines();
                    if self.is(")") {
                        self.close(")")?;
                        Expr::Unit
                    } else {
                        let inner = self.type_static_expr_allow_piped_in()?;
                        self.skip_lines();
                        self.close(")")?;
                        return Ok(self.ast.add_group(start.join(self.last), inner));
                    }
                }
                Kind::Lt => {
                    self.open("<", ">", Layout::List)?;
                    let target = self.quote_target()?;
                    self.skip_lines();
                    self.close(">")?;
                    Expr::Quote(target)
                }
                Kind::Keyword(Kw::In) => self.in_expr()?,
                Kind::StringStart => return self.string(),
                Kind::Int
                | Kind::Char
                | Kind::Float
                | Kind::Bool
                | Kind::RawString
                | Kind::Bytes
                | Kind::RawBytes => Expr::Literal(self.literal()?),
                Kind::Ident(IdentKind::Pascal | IdentKind::Value) => {
                    let path = self.path(Angle::Expression, false)?;
                    Expr::Path(path)
                }
                _ => return Err(self.unexpected("expected static expression")),
            };
            return Ok(self.ast.add_expr(start.join(self.last), expression));
        }
        let expression = match self.text() {
            "{" => return self.block(),
            "\\" => return self.closure(context),
            "meta" if self.next_text() == "if" => {
                self.bump();
                self.if_expr(true, context)?
            }
            "meta" if self.next_text() == "match" => {
                self.bump();
                self.match_expr(true)?
            }
            "if" => self.if_expr(false, context)?,
            "in" => self.in_expr()?,
            "derive" => self.derive_expr()?,
            "recur" => {
                self.bump();
                if self.tight("(") {
                    self.open("(", ")", Layout::List)?;
                    let args = self.list(")", |p| {
                        let name = if p.current().kind.word().is_some()
                            && p.peek_token(1).is_some_and(|t| t.kind == Kind::Colon)
                        {
                            let name = p.name(Some(Word::Value), false)?;
                            p.require(":")?;
                            p.skip_lines();
                            Some(name)
                        } else {
                            None
                        };
                        let (mode, mode_span) = p.mode_spanned(ARGUMENT);
                        let value = p.expression(
                            1,
                            ExprContext {
                                allow_range: true,
                                ..ExprContext::default()
                            },
                        )?;
                        Ok(RecurArg {
                            name,
                            mode,
                            mode_span,
                            value,
                        })
                    })?;
                    Expr::RecurJump { args }
                } else {
                    let mut allow_diverge = false;
                    if self.current().kind == Kind::At {
                        let is_tight_diverge = self.peek_token(1).is_some_and(|t| {
                            t.tight_left
                                && t.kind == Kind::Ident(IdentKind::Value)
                                && self.next_text() == "diverge"
                        });
                        if !is_tight_diverge {
                            return Err(self.error(
                                Code::E0120,
                                self.current().span,
                                "expected '@diverge' after 'recur'",
                            ));
                        }
                        self.bump();
                        self.bump();
                        allow_diverge = true;
                        if self.tight("(") {
                            return Err(self.error(
                                Code::E0120,
                                self.current().span,
                                "'@diverge' is only allowed on a 'recur' loop header, not a 'recur(...)' jump",
                            ));
                        }
                    }
                    self.skip_lines();
                    if self.at_in_let_clause() {
                        if allow_diverge {
                            return Err(self.error(
                                Code::E0120,
                                start,
                                "'@diverge' is not allowed on 'recur in(let ...)' because iteration is guaranteed to terminate",
                            ));
                        }
                        let (mode, mode_span, pattern, source) = self.parse_in_let_clause(true)?;
                        let spec = self.loop_spec()?;
                        let body = self.block()?;
                        Expr::RecurIn {
                            mode,
                            mode_span,
                            pattern,
                            source,
                            spec,
                            body,
                        }
                    } else {
                        let mut inits = Vec::new();
                        if !self.is("{") && !self.is("where") {
                            loop {
                                let started_with_paren = self.is("(");
                                let (mode, mode_span) = self.mode_spanned(ARGUMENT);
                                let value = self.expression(
                                    1,
                                    ExprContext {
                                        stop_at_as: true,
                                        allow_range: true,
                                        ..ExprContext::default()
                                    },
                                )?;
                                if !self.is("as") && started_with_paren && inits.is_empty() {
                                    return Err(self.error(
                                        Code::E0124,
                                        self.current().span,
                                        "missing 'as' in recur initializer (recur jump requires tight 'recur(...)')",
                                    ));
                                }
                                self.require("as")?;
                                self.skip_lines();
                                let pattern = self.pattern_for_recur()?;
                                if let Some(var_span) = Self::pattern_var_span(&self.ast, pattern) {
                                    return Err(self.error(
                                        Code::E0120,
                                        var_span,
                                        "'var' is not allowed on recur state bindings; update state via recur(...)",
                                    ));
                                }
                                inits.push(RecurInit {
                                    value,
                                    mode,
                                    mode_span,
                                    pattern,
                                });
                                if !self.eat(",") {
                                    break;
                                }
                                self.skip_lines();
                                if self.is("{") || self.is("where") {
                                    break;
                                }
                            }
                        }
                        let spec = self.loop_spec()?;
                        let body = self.block()?;
                        self.continue_lines(|rest| {
                            rest.first()
                                .is_some_and(|t| t.kind == Kind::Keyword(Kw::Else))
                        });
                        let exit = if self.eat("else") {
                            self.skip_lines();
                            Some(self.block()?)
                        } else {
                            None
                        };
                        Expr::RecurLoop {
                            allow_diverge,
                            inits,
                            spec,
                            body,
                            exit,
                        }
                    }
                }
            }
            "match" => self.match_expr(false)?,
            "with" => {
                return Err(self.error(
                    Code::E0120,
                    start,
                    "'with' is only valid as a statement inside a block; wrap in '{ with ...; expr }'",
                ));
            }
            "return" => {
                self.bump();
                let value = if !matches!(self.current().kind, Kind::Newline | Kind::Eof)
                    && !matches!(self.text(), ";" | "," | ")" | "]" | "}")
                {
                    Some(self.expression(1, context)?)
                } else {
                    None
                };
                Expr::Transfer {
                    kind: Transfer::Return,
                    value,
                }
            }
            "(" => {
                self.open("(", ")", Layout::List)?;
                self.skip_lines();
                if self.at_in_let_clause() {
                    let (_, _, pattern, iterable) = self.parse_in_let_clause(false)?;
                    self.skip_lines();
                    self.require("->")?;
                    self.skip_lines();
                    let value = self.expr()?;
                    self.skip_lines();
                    self.close(")")?;
                    Expr::MappedTuple {
                        pattern,
                        iterable,
                        value,
                    }
                } else {
                    let mut elements = self.list(")", Self::expr)?;
                    match elements.len() {
                        0 => Expr::Unit,
                        1 => {
                            let value = elements
                                .pop()
                                .unwrap_or_else(|| lang_source::ice!("missing grouped expression"));
                            return Ok(self.ast.add_group(start.join(self.last), value));
                        }
                        _ => Expr::Tuple(elements),
                    }
                }
            }
            "[" => return self.collection(),
            ".{" => self.parse_record_or_mapped(None)?,
            "<" => {
                self.open("<", ">", Layout::List)?;
                let target = self.quote_target()?;
                self.skip_lines();
                self.close(">")?;
                Expr::Quote(target)
            }
            "..." => {
                self.bump();
                Expr::Hole
            }
            _ => match self.current().kind {
                Kind::StringStart => return self.string(),
                Kind::Int
                | Kind::Char
                | Kind::Float
                | Kind::Bool
                | Kind::RawString
                | Kind::Bytes
                | Kind::RawBytes => Expr::Literal(self.literal()?),
                Kind::Ident(IdentKind::Wildcard) => {
                    return Err(self.error(
                        Code::E0322,
                        self.current().span,
                        "'_' is not allowed as an expression; use named 'recur(slot: expr)' to omit unchanged loop slots",
                    ));
                }
                Kind::Keyword(Kw::Let) => {
                    return Err(self.error(
                        Code::E0120,
                        self.current().span,
                        "'let' is only valid as a statement or at top level of a condition chain separated by '&&'",
                    ));
                }
                Kind::Ident(IdentKind::Pascal | IdentKind::Value) | Kind::Primitive(_) => {
                    let path = self.path(Angle::Expression, true)?;
                    if self.is("::") && self.next_text() == "(" {
                        if !self.tight("::") {
                            return Err(self.error(
                                Code::E0120,
                                self.current().span,
                                "nominal wrap requires tightly attached '::('",
                            ));
                        }
                        self.bump();
                        if !self.tight("(") {
                            return Err(self.error(
                                Code::E0120,
                                self.current().span,
                                "nominal wrap requires tightly attached '::('",
                            ));
                        }
                        self.open("(", ")", Layout::List)?;
                        let args = self.list(")", Self::argument)?;
                        Expr::Wrap { path, args }
                    } else if self.is("::") && self.next_text() == "[" {
                        if !self.tight("::") {
                            return Err(self.error(
                                Code::E0120,
                                self.current().span,
                                "dynamic member lookup requires tightly attached '::['",
                            ));
                        }
                        self.bump();
                        if !self.tight("[") {
                            return Err(self.error(
                                Code::E0120,
                                self.current().span,
                                "dynamic member lookup requires tightly attached '::['",
                            ));
                        }
                        self.open("[", "]", Layout::List)?;
                        let member = self.expr()?;
                        self.skip_lines();
                        self.close("]")?;
                        let args = if self.tight("(") {
                            self.open("(", ")", Layout::List)?;
                            Some(self.list(")", Self::argument)?)
                        } else {
                            None
                        };
                        Expr::DynamicMember { path, member, args }
                    } else {
                        Expr::Path(path)
                    }
                }
                _ => return Err(self.unexpected("expected expression")),
            },
        };
        Ok(self.ast.add_expr(start.join(self.last), expression))
    }

    fn has_top_level_quote_dynamic_member(&self) -> bool {
        let mut depth = 0usize;
        let mut look = self.lookahead();
        while let Some(tok) = look.current() {
            match tok.kind {
                Kind::Eof | Kind::Semi | Kind::RBrace => return false,
                Kind::Gt if depth == 0 => return false,
                Kind::ColonColon if depth == 0 && look.peek_kind(1) == Some(Kind::LBracket) => {
                    return true;
                }
                Kind::LParen | Kind::LBracket | Kind::LBrace | Kind::DotLBrace => depth += 1,
                Kind::Lt if tok.tight_left => depth += 1,
                Kind::RParen | Kind::RBracket => depth = depth.saturating_sub(1),
                Kind::Gt if depth > 0 => depth -= 1,
                _ => {}
            }
            look.advance();
        }
        false
    }

    fn quote_target(&mut self) -> Result<QuoteTarget> {
        self.skip_lines();
        let is_effect = self.eat("@");
        if is_effect {
            let path = self.path(Angle::Type, false)?;
            if self.is("::") && self.peek_token(1).is_some_and(|t| t.kind == Kind::LBracket) {
                if !self.tight("::") {
                    return Err(self.error(
                        Code::E0120,
                        self.current().span,
                        "dynamic member lookup requires tightly attached '::['",
                    ));
                }
                self.bump();
                if !self.tight("[") {
                    return Err(self.error(
                        Code::E0120,
                        self.current().span,
                        "dynamic member lookup requires tightly attached '::['",
                    ));
                }
                self.open("[", "]", Layout::List)?;
                let member = self.expr()?;
                self.skip_lines();
                self.close("]")?;
                return Ok(QuoteTarget::DynamicMember {
                    is_effect: true,
                    path,
                    member,
                });
            }
            return Ok(QuoteTarget::Effect(path));
        }
        if matches!(
            self.current().kind,
            Kind::Ident(IdentKind::Pascal | IdentKind::Value)
        ) && self.has_top_level_quote_dynamic_member()
        {
            let path = self.path(Angle::Type, false)?;
            if !self.tight("::") {
                return Err(self.error(
                    Code::E0120,
                    self.current().span,
                    "dynamic member lookup requires tightly attached '::['",
                ));
            }
            self.bump();
            if !self.tight("[") {
                return Err(self.error(
                    Code::E0120,
                    self.current().span,
                    "dynamic member lookup requires tightly attached '::['",
                ));
            }
            self.open("[", "]", Layout::List)?;
            let member = self.expr()?;
            self.skip_lines();
            self.close("]")?;
            return Ok(QuoteTarget::DynamicMember {
                is_effect: false,
                path,
                member,
            });
        }
        Ok(QuoteTarget::Type(self.type_set(false)?))
    }

    pub(in crate::parser) fn in_expr(&mut self) -> Result<Expr> {
        self.bump();
        if !self.tight("(") {
            return Err(self.error(
                Code::E0120,
                self.current().span,
                "'in' requires tightly attached '(' as 'in(value, target)'",
            ));
        }
        self.open("(", ")", Layout::List)?;
        self.skip_lines();
        let value = self.expr()?;
        self.skip_lines();
        self.require(",")?;
        self.skip_lines();
        let target = self.parse_in_target()?;
        self.skip_lines();
        let _ = self.eat(",");
        self.skip_lines();
        self.close(")")?;
        Ok(Expr::In {
            value,
            target,
            pipe_span: None,
        })
    }

    pub(super) fn in_expr_piped(
        &mut self,
        value: ExprId,
        pipe_span: lang_source::span::Span,
    ) -> Result<Expr> {
        self.bump();
        if !self.tight("(") {
            return Err(self.error(
                Code::E0120,
                self.current().span,
                "piped 'in' requires tightly attached '(' as 'value |> in(target)'",
            ));
        }
        self.open("(", ")", Layout::List)?;
        self.skip_lines();
        let target = self.parse_in_target()?;
        self.skip_lines();
        let _ = self.eat(",");
        self.skip_lines();
        self.close(")")?;
        Ok(Expr::In {
            value,
            target,
            pipe_span: Some(pipe_span),
        })
    }

    pub(in crate::parser) fn derive_expr(&mut self) -> Result<Expr> {
        self.bump();
        if self.tight("(") {
            self.open("(", ")", Layout::List)?;
            self.skip_lines();
            let base = self.expr()?;
            self.skip_lines();
            if self.is(")") {
                return Err(self.error(
                    Code::E0120,
                    self.current().span,
                    "'derive(expr, ident) { ... }' requires a draft binding name after ','; use 'derive ident { ... }' for same-name shorthand",
                ));
            }
            self.require(",")?;
            self.skip_lines();
            let draft = self.name(Some(Word::Value), true)?;
            self.skip_lines();
            let _ = self.eat(",");
            self.skip_lines();
            self.close(")")?;
            self.skip_lines();
            let body = self.block()?;
            return Ok(Expr::Derive {
                base,
                draft,
                body,
                shorthand: false,
                pipe_span: None,
            });
        }
        if self.is("(") {
            return Err(self.error(
                Code::E0120,
                self.current().span,
                "'derive(...)' requires tightly attached '(' as 'derive(expr, ident) { ... }'",
            ));
        }
        if self.current().kind.word() != Some(Word::Value) {
            return Err(self.error(
                Code::E0120,
                self.current().span,
                "shorthand 'derive ident { ... }' only accepts a local variable name; use 'derive(expr, ident) { ... }' or 'expr |> derive(ident) { ... }'",
            ));
        }
        let draft = self.name(Some(Word::Value), false)?;
        self.skip_lines();
        if !self.is("{") {
            return Err(self.error(
                Code::E0120,
                self.current().span,
                "shorthand 'derive ident { ... }' only accepts a local variable name; use 'derive(expr, ident) { ... }' or 'expr |> derive(ident) { ... }'",
            ));
        }
        let base = self.ast.add_expr(
            draft.span,
            Expr::Path(crate::syntax::Path {
                segments: vec![crate::syntax::Segment {
                    name: draft.clone(),
                    arguments: Vec::new(),
                }],
                span: draft.span,
            }),
        );
        let body = self.block()?;
        Ok(Expr::Derive {
            base,
            draft,
            body,
            shorthand: true,
            pipe_span: None,
        })
    }

    pub(super) fn derive_expr_piped(
        &mut self,
        base: ExprId,
        pipe_span: lang_source::span::Span,
    ) -> Result<Expr> {
        self.bump();
        if !self.tight("(") {
            return Err(self.error(
                Code::E0120,
                self.current().span,
                "piped 'derive' requires tightly attached '(' as 'value |> derive(ident) { ... }'",
            ));
        }
        self.open("(", ")", Layout::List)?;
        self.skip_lines();
        let draft = self.name(Some(Word::Value), true)?;
        self.skip_lines();
        let _ = self.eat(",");
        self.skip_lines();
        if !self.is(")") {
            return Err(self.error(
                Code::E0120,
                self.current().span,
                "piped 'derive(ident) { ... }' takes only the draft binding name; the base expression comes from the left of '|>'",
            ));
        }
        self.close(")")?;
        self.skip_lines();
        let body = self.block()?;
        Ok(Expr::Derive {
            base,
            draft,
            body,
            shorthand: false,
            pipe_span: Some(pipe_span),
        })
    }

    pub(in crate::parser) fn parse_in_target(&mut self) -> Result<InTarget> {
        if matches!(self.text(), ".." | "..=") {
            let op_tok = self.bump();
            let inclusive = op_tok.text(self.file) == "..=";
            self.skip_lines();
            if self.is(")") || self.is(",") {
                return Err(self.error(
                    Code::E0120,
                    op_tok.span,
                    "range target requires at least one bound",
                ));
            }
            let end = self.expression(RANGE + 1, ExprContext::default())?;
            return Ok(InTarget::Range {
                start: None,
                end: Some(end),
                inclusive,
                span: op_tok.span.join(self.last),
            });
        }
        let expr = self.expression(
            1,
            ExprContext {
                allow_range: true,
                in_range: true,
                ..ExprContext::default()
            },
        )?;
        let node = self.ast.expr(expr);
        if let Expr::Range {
            start,
            end,
            inclusive,
        } = node.value
        {
            Ok(InTarget::Range {
                start,
                end,
                inclusive,
                span: node.span,
            })
        } else {
            Ok(InTarget::Expr(expr))
        }
    }
}
