use crate::{
    lexer::{IdentKind, Kind, Kw, Word},
    syntax::{
        Argument, Condition, ConditionItem, Expr, ExprId, InTarget, Literal, LiteralKind, MatchArm,
        Member, Mode, RecurArg, RecurInit, Spanned, StringPart, Transfer, ValueField,
    },
};
use lang_source::{diag::Code, span::Span};

use super::{Angle, Layout, Parser, Result, decl::Context, is_glue};

#[derive(Clone, Copy, Default)]
pub(super) struct ExprContext {
    pub angle: bool,
    pub stop_at_as: bool,
    pub allow_range: bool,
    pub in_range: bool,
    pub slice: bool,
    pub static_only: bool,
}

pub(super) fn member_span(member: &Member, fallback: Span) -> Span {
    match member {
        Member::Name(n) | Member::Index(n) => n.span,
        Member::Computed(_) => fallback,
    }
}

pub(super) const ARGUMENT: &[Mode] = &[Mode::Mut, Mode::Ref, Mode::Shared];

#[derive(Clone, Copy, Eq, PartialEq)]
enum Assoc {
    Left,
    Right,
    Non,
}

const PIPE: u8 = 6;
const RANGE: u8 = 7;
const UNARY: u8 = 14;

fn precedence(op: &str) -> Option<(u8, Assoc)> {
    use Assoc::{Left, Non, Right};
    Some(match op {
        "*" | "/" | "%" => (13, Left),
        "+" | "-" => (12, Left),
        "<<" | ">>" => (11, Left),
        "&" => (10, Left),
        "^" => (9, Left),
        "|" => (8, Left),
        ".." | "..=" => (RANGE, Non),
        "|>" | "as" => (PIPE, Left),
        "==" | "!=" | "<" | "<=" | ">" | ">=" => (5, Non),
        "&&" => (4, Left),
        "||" => (3, Left),
        "??" => (2, Right),
        "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "&=" | "|=" | "^=" | "<<=" | ">>=" => (1, Non),
        _ => return None,
    })
}

impl Parser<'_> {
    pub(super) fn expr(&mut self) -> Result<ExprId> {
        self.expression(1, ExprContext::default())
    }

    /// Restricted static expression grammar for `(TypeStaticExpr)` and `[TypeStaticExpr]T`.
    /// Forbids top-level `|`, `..`, `..=`, `|>`, `as`, `??`, assignments, blocks, and closures.
    pub(super) fn type_static_expr(&mut self) -> Result<ExprId> {
        self.expression(
            3,
            ExprContext {
                static_only: true,
                ..ExprContext::default()
            },
        )
    }

    pub(super) fn range_bound_expr(&mut self) -> Result<ExprId> {
        self.expression(
            9,
            ExprContext {
                static_only: true,
                ..ExprContext::default()
            },
        )
    }

    pub(super) fn static_unary(&mut self) -> Result<ExprId> {
        self.nested(|p| {
            p.prefix(ExprContext {
                static_only: true,
                ..ExprContext::default()
            })
        })
    }

    pub(super) fn expression(&mut self, min: u8, context: ExprContext) -> Result<ExprId> {
        self.nested(|p| p.expr_inner(min, context))
    }

    fn expr_inner(&mut self, min: u8, context: ExprContext) -> Result<ExprId> {
        self.layout();
        let left = self.prefix(context)?;
        self.expr_tail(left, min, context)
    }

    fn expr_tail(&mut self, mut left: ExprId, min: u8, context: ExprContext) -> Result<ExprId> {
        let mut previous_nonassoc = None;
        loop {
            if !context.static_only {
                self.layout();
                self.continue_lines(|rest| {
                    matches!(
                        rest.first().map(|t| t.kind),
                        Some(Kind::PipeGt | Kind::Keyword(Kw::As))
                    ) || is_glue(rest, Kind::Question, Kind::Question)
                });
            }
            if context.angle && self.at_kind(Kind::Gt)
                || context.stop_at_as && self.at_kind(Kind::Keyword(Kw::As))
            {
                break;
            }
            let Some((op_str, op_count)) = self.peek_binary_op() else {
                break;
            };
            if context.static_only
                && matches!(
                    op_str,
                    "|" | ".."
                        | "..="
                        | "|>"
                        | "as"
                        | "??"
                        | "="
                        | "+="
                        | "-="
                        | "*="
                        | "/="
                        | "%="
                        | "&="
                        | "|="
                        | "^="
                        | "<<="
                        | ">>="
                )
            {
                break;
            }
            let Some((power, assoc)) = precedence(op_str) else {
                break;
            };
            if power < min {
                break;
            }
            if previous_nonassoc == Some(power) {
                let code = if power == 1 { Code::E0701 } else { Code::E0120 };
                let end_span = self
                    .peek_token(op_count - 1)
                    .map_or(self.current().span, |t| t.span);
                return Err(self.error(
                    code,
                    self.current().span.join(end_span),
                    "non-associative operators require parentheses",
                ));
            }
            previous_nonassoc = (assoc == Assoc::Non).then_some(power);
            let op_span = self.bump_tokens(op_count);
            let op = Spanned::new(op_str.to_owned(), op_span);
            self.skip_lines();
            let start = self.ast.expr(left).span;
            let node = match op.value.as_str() {
                "as" => Expr::Cast {
                    value: left,
                    target: self.type_prefix(false)?,
                },
                "|>" => {
                    let (mode, mode_span) = self.mode_spanned(ARGUMENT);
                    if self.is("in") {
                        if mode != Mode::Plain {
                            return Err(self.error(
                                Code::E0120,
                                mode_span.unwrap_or(self.current().span),
                                "piped 'in(...)' does not accept an access mode modifier",
                            ));
                        }
                        self.in_expr_piped(left, op_span)?
                    } else if self.is("derive") {
                        if mode != Mode::Plain {
                            return Err(self.error(
                                Code::E0120,
                                mode_span.unwrap_or(self.current().span),
                                "piped 'derive(...)' does not accept an access mode modifier",
                            ));
                        }
                        self.derive_expr_piped(left, op_span)?
                    } else {
                        let target = self.atom(context)?;
                        let target = self.postfix(target, false, context)?;
                        let propagate = self.eat_tight_propagate();
                        Expr::Pipeline {
                            value: left,
                            pipe_span: op_span,
                            mode,
                            mode_span,
                            target,
                            propagate,
                        }
                    }
                }
                ".." | "..=" => {
                    if !context.allow_range && !context.slice && !context.in_range {
                        return Err(self.error(
                            Code::E0120,
                            op_span,
                            "range syntax '..' / '..=' is only valid in 'in(...)', 'recur' loops, slices, and match patterns",
                        ));
                    }
                    let inclusive = op.value == "..=";
                    let at_open_end = (context.slice && self.is("]"))
                        || (context.in_range
                            && (self.is(")")
                                || self.is(",")
                                || (context.angle && (self.at_end(">") || self.is("->")))));
                    let end = if at_open_end {
                        if inclusive && !context.slice {
                            return Err(self.error(
                                Code::E0120,
                                op_span,
                                "inclusive range '..=' requires an upper bound",
                            ));
                        }
                        None
                    } else {
                        Some(self.expression(power + 1, context)?)
                    };
                    Expr::Range {
                        start: Some(left),
                        end,
                        inclusive,
                    }
                }
                _ => {
                    let right = self.expression(
                        if assoc == Assoc::Right {
                            power
                        } else {
                            power + 1
                        },
                        context,
                    )?;
                    if op.value == "??"
                        && matches!(self.ast.expr(right).value, Expr::Transfer { .. })
                    {
                        return Err(self.error(
                            Code::E0120,
                            self.ast.expr(right).span,
                            "control transfer is not allowed in '??' fallback; use 'let ... else { ... }'",
                        ));
                    }
                    Expr::Binary { op, left, right }
                }
            };
            left = self.ast.add_expr(start.join(self.last), node);
            if power == PIPE {
                left = self.postfix(left, true, context)?;
            }
        }
        Ok(left)
    }

    fn eat_tight_propagate(&mut self) -> bool {
        if self.tight_kind(Kind::Question)
            && !self.at_glue(Kind::Question, Kind::Question)
            && !self.at_glue(Kind::Question, Kind::Dot)
            && !self.at_glue(Kind::Question, Kind::LBracket)
        {
            self.bump();
            true
        } else {
            false
        }
    }

    fn prefix(&mut self, context: ExprContext) -> Result<ExprId> {
        if !context.static_only
            && self.at_kind(Kind::Keyword(Kw::Meta))
            && !matches!(
                self.peek_token(1).map(|t| t.kind),
                Some(Kind::Keyword(Kw::If | Kw::Match))
            )
        {
            let token = self.bump();
            if self.tight("(") {
                if self.meta_paren_followed_by_brace(self.pos) {
                    self.open("(", ")", Layout::List)?;
                    let deps = self.list(")", |p| p.name(None, false))?;
                    self.skip_lines();
                    let body = self.block()?;
                    return Ok(self
                        .ast
                        .add_expr(token.span.join(self.last), Expr::MetaBlock { deps, body }));
                }
                return Err(self.error(
                    Code::E0120,
                    self.current().span,
                    "meta expression requires whitespace before '('; tight 'meta(...)' is reserved for declaration metadata",
                ));
            }
            self.skip_lines();
            let value = self.expression(UNARY, context)?;
            return Ok(self
                .ast
                .add_expr(token.span.join(self.last), Expr::Meta(value)));
        }
        if !context.static_only && (self.at_kind(Kind::Keyword(Kw::Ref)) || self.at_shared_mut()) {
            let (op_str, op_span) = if let Some(span) = self.eat_shared_mut() {
                ("^mut", span)
            } else {
                ("ref", self.bump().span)
            };
            let op = Spanned::new(op_str.to_owned(), op_span);
            self.skip_lines();
            let atom = self.atom(context)?;
            let value = self.postfix(atom, true, context)?;
            return Ok(self
                .ast
                .add_expr(op_span.join(self.last), Expr::Unary { op, value }));
        }
        if matches!(self.current().kind, Kind::Minus | Kind::Bang | Kind::Tilde) {
            let token = self.bump();
            let op = self.owned(token);
            if !context.static_only {
                self.skip_lines();
            }
            let value = if context.static_only {
                self.nested(|p| p.prefix(context))?
            } else {
                self.expression(UNARY, context)?
            };
            return Ok(self
                .ast
                .add_expr(token.span.join(self.last), Expr::Unary { op, value }));
        }
        let atom = self.atom(context)?;
        self.postfix(atom, true, context)
    }

    fn postfix(
        &mut self,
        mut value: ExprId,
        propagate: bool,
        context: ExprContext,
    ) -> Result<ExprId> {
        loop {
            if !context.static_only {
                self.layout();
                self.continue_lines(|rest| {
                    rest.first().is_some_and(|t| t.kind == Kind::Dot)
                        || is_glue(rest, Kind::Question, Kind::Dot)
                });
            }
            let start = self.ast.expr(value).span;
            let expr = if self.tight("(") {
                self.open("(", ")", Layout::List)?;
                let mut args = self.list(")", Self::argument)?;
                if !context.static_only && self.is("\\") {
                    args.push(Argument {
                        name: None,
                        mode: Mode::Plain,
                        mode_span: None,
                        pipe_span: None,
                        value: self.closure(context)?,
                    });
                }
                Expr::Call {
                    callee: value,
                    args,
                }
            } else if self.tight("[")
                || (!context.static_only
                    && self.tight_kind(Kind::Question)
                    && self.at_glue(Kind::Question, Kind::LBracket))
            {
                let safe = self.eat_kind(Kind::Question);
                self.open("[", "]", Layout::List)?;
                self.skip_lines();
                let index = if context.static_only {
                    self.type_static_expr()?
                } else {
                    let index_context = ExprContext {
                        slice: true,
                        ..ExprContext::default()
                    };
                    if matches!(self.current().kind, Kind::DotDot | Kind::DotDotEq) {
                        let token = self.bump();
                        self.skip_lines();
                        let end = if self.is("]") {
                            None
                        } else {
                            Some(self.expression(RANGE + 1, index_context)?)
                        };
                        self.ast.add_expr(
                            token.span.join(self.last),
                            Expr::Range {
                                start: None,
                                end,
                                inclusive: token.kind == Kind::DotDotEq,
                            },
                        )
                    } else {
                        self.expression(1, index_context)?
                    }
                };
                self.skip_lines();
                self.close("]")?;
                Expr::Index {
                    base: value,
                    index,
                    safe,
                }
            } else if self.tight_kind(Kind::ColonColon)
                && self.at_glue(Kind::ColonColon, Kind::Ident(IdentKind::Wildcard))
            {
                self.bump_tokens(2);
                Expr::Raw(value)
            } else if (!context.static_only
                && (self.at_kind(Kind::Dot) || self.at_glue(Kind::Question, Kind::Dot)))
                || (context.static_only && self.tight_kind(Kind::Dot))
            {
                let safe = self.eat_glue(Kind::Question, Kind::Dot).is_some();
                if !safe {
                    self.bump();
                }
                if !context.static_only {
                    self.skip_lines();
                }
                let (first, second) = self.members(false)?;
                if let Some(second) = second {
                    let first_end = member_span(&first, self.last);
                    value = self.ast.add_expr(
                        start.join(first_end),
                        Expr::Member {
                            base: value,
                            member: first,
                            safe,
                        },
                    );
                    Expr::Member {
                        base: value,
                        member: second,
                        safe: false,
                    }
                } else {
                    Expr::Member {
                        base: value,
                        member: first,
                        safe,
                    }
                }
            } else if !context.static_only && self.tight(".{") {
                let Expr::Path(name) = &self.ast.expr(value).value else {
                    break;
                };
                let name = name.clone();
                self.parse_record_or_mapped(Some(name))?
            } else if !context.static_only && propagate && self.eat_tight_propagate() {
                Expr::Unary {
                    op: Spanned::new("?".to_owned(), self.last),
                    value,
                }
            } else if !context.static_only && self.is("\\") {
                Expr::Call {
                    callee: value,
                    args: vec![Argument {
                        name: None,
                        mode: Mode::Plain,
                        mode_span: None,
                        pipe_span: None,
                        value: self.closure(context)?,
                    }],
                }
            } else {
                break;
            };
            value = self.ast.add_expr(start.join(self.last), expr);
        }
        Ok(value)
    }

    pub(super) fn argument(&mut self) -> Result<Argument> {
        let name = if self.current().kind.word().is_some()
            && self.peek_token(1).is_some_and(|t| t.kind == Kind::Colon)
        {
            let name = self.name(Some(Word::Value), false)?;
            self.require(":")?;
            self.skip_lines();
            Some(name)
        } else {
            None
        };
        let (mode, mode_span) = self.mode_spanned(ARGUMENT);
        Ok(Argument {
            name,
            mode,
            mode_span,
            pipe_span: None,
            value: self.expr()?,
        })
    }

    pub(super) fn members(&mut self, type_member: bool) -> Result<(Member, Option<Member>)> {
        if self.at_kind(Kind::LParen) {
            self.open("(", ")", Layout::List)?;
            let expression = self.expr()?;
            self.skip_lines();
            self.close(")")?;
            Ok((Member::Computed(expression), None))
        } else if self.at_kind(Kind::Int) {
            let token = self.current();
            let text = token.text(self.file);
            if !text.bytes().all(|b| b.is_ascii_digit()) {
                return Err(self.error(
                    Code::E0120,
                    token.span,
                    "tuple index must be a plain decimal integer without prefix or underscores",
                ));
            }
            self.bump();
            Ok((Member::Index(self.owned(token)), None))
        } else if self.at_kind(Kind::Float) {
            let token = self.current();
            let text = token.text(self.file);
            let Some((first, second)) = text.split_once('.') else {
                return Err(self.error(
                    Code::E0120,
                    token.span,
                    "tuple index must be a plain decimal integer",
                ));
            };
            if first.is_empty()
                || second.is_empty()
                || !first.bytes().all(|b| b.is_ascii_digit())
                || !second.bytes().all(|b| b.is_ascii_digit())
            {
                return Err(self.error(
                    Code::E0120,
                    token.span,
                    "tuple index must be a plain decimal integer without underscores or exponent",
                ));
            }
            self.bump();
            let first_span = Span::new(
                token.span.file,
                token.span.start,
                token.span.start + first.len(),
            );
            let second_span = Span::new(
                token.span.file,
                token.span.start + first.len() + 1,
                token.span.end,
            );
            self.last = second_span;
            Ok((
                Member::Index(Spanned::new(first.to_owned(), first_span)),
                Some(Member::Index(Spanned::new(second.to_owned(), second_span))),
            ))
        } else {
            Ok((
                Member::Name(self.name(if type_member { None } else { Some(Word::Value) }, false)?),
                None,
            ))
        }
    }

    pub(super) fn atom(&mut self, context: ExprContext) -> Result<ExprId> {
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
                        let inner = self.type_static_expr()?;
                        self.skip_lines();
                        self.close(")")?;
                        return Ok(self.ast.add_group(start.join(self.last), inner));
                    }
                }
                Kind::Lt => {
                    self.open("<", ">", Layout::List)?;
                    let ty = self.type_set(false)?;
                    self.skip_lines();
                    self.close(">")?;
                    Expr::Quote(ty)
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
                Kind::Ident(IdentKind::Pascal | IdentKind::Constant | IdentKind::Value) => {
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
            "match" => self.match_expr(false)?,
            "with" => self.with_expr()?,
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
                if self.looks_like_mapped_clause(")") && self.eat("[") {
                    let iterable = self.expression(
                        1,
                        ExprContext {
                            stop_at_as: true,
                            allow_range: true,
                            ..ExprContext::default()
                        },
                    )?;
                    self.require("as")?;
                    let pattern = self.pattern(false)?;
                    self.require("]")?;
                    self.require(":")?;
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
                let ty = self.type_set(false)?;
                self.skip_lines();
                self.close(">")?;
                Expr::Quote(ty)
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
                        Code::E0120,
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
                Kind::Ident(IdentKind::Pascal | IdentKind::Constant | IdentKind::Value)
                | Kind::Primitive(_) => {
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

    pub(super) fn in_expr(&mut self) -> Result<Expr> {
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

    fn in_expr_piped(&mut self, value: ExprId, pipe_span: lang_source::span::Span) -> Result<Expr> {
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

    pub(super) fn derive_expr(&mut self) -> Result<Expr> {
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

    fn derive_expr_piped(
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

    fn parse_in_target(&mut self) -> Result<InTarget> {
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

    fn if_expr(&mut self, is_meta: bool, _context: ExprContext) -> Result<Expr> {
        self.bump();
        let condition = self.condition()?;
        self.skip_lines();
        let yes = self.block()?;
        self.continue_lines(|rest| {
            rest.first()
                .is_some_and(|t| t.kind == Kind::Keyword(Kw::Else))
        });
        let no = if self.eat("else") {
            self.skip_lines();
            if self.is("if") || (self.is("meta") && self.next_text() == "if") {
                return Err(self.error(
                    Code::E0120,
                    self.current().span,
                    "'else if' is not supported; use 'match { cond1 -> ...; cond2 -> ...; _ -> ... }' (or 'meta match { ... }') for multi-way branches",
                ));
            }
            Some(self.block()?)
        } else {
            None
        };
        Ok(Expr::If {
            is_meta,
            condition,
            yes,
            no,
        })
    }

    fn match_expr(&mut self, is_meta: bool) -> Result<Expr> {
        self.bump();
        self.skip_lines();
        if self.is("{") {
            return self.guard_match_expr(is_meta);
        }
        let mode = self.mode(&[Mode::Ref, Mode::Mut, Mode::Shared, Mode::Via]);
        let value = self.expr()?;
        self.skip_lines();
        self.open("{", "}", Layout::Block)?;
        self.separators();
        let mut arms = Vec::new();
        while !self.is("}") {
            if self.eat("|") {
                self.skip_lines();
            }
            let pattern = self.pattern(true)?;
            let guard = if self.eat("if") {
                Some(self.condition()?)
            } else {
                None
            };
            self.continue_lines(|rest| rest.first().is_some_and(|t| t.kind == Kind::Arrow));
            self.require("->")?;
            self.skip_lines();
            arms.push(MatchArm {
                pattern,
                guard,
                body: self.expr()?,
            });
            if !self.separators() {
                break;
            }
        }
        self.close("}")?;
        Ok(Expr::Match {
            is_meta,
            mode,
            value,
            arms,
        })
    }

    fn guard_match_expr(&mut self, is_meta: bool) -> Result<Expr> {
        self.open("{", "}", Layout::Block)?;
        self.separators();
        let mut arms = Vec::new();
        while !self.is("}") && !self.is("where") {
            let arm = if self.eat("_") {
                self.continue_lines(|rest| rest.first().is_some_and(|t| t.kind == Kind::Arrow));
                self.require("->")?;
                self.skip_lines();
                crate::syntax::GuardArm::Wildcard(self.expr()?)
            } else {
                let condition = self.condition()?;
                self.continue_lines(|rest| rest.first().is_some_and(|t| t.kind == Kind::Arrow));
                self.require("->")?;
                self.skip_lines();
                let body = self.expr()?;
                crate::syntax::GuardArm::Cond { condition, body }
            };
            arms.push(arm);
            if !self.separators() {
                break;
            }
        }
        let helpers = if self.eat("where") {
            if self.is("{") {
                return Err(self.error(
                    Code::E0120,
                    self.current().span,
                    "'where' clauses do not use '{ ... }'",
                ));
            }
            self.sequence(Some("}"), Context::GuardWhere)?
        } else {
            Vec::new()
        };
        self.close("}")?;
        Ok(Expr::GuardMatch {
            is_meta,
            arms,
            helpers,
        })
    }

    fn with_expr(&mut self) -> Result<Expr> {
        self.require("with")?;
        self.skip_lines();
        let start = self.open("{", "}", Layout::Block)?;
        self.separators();
        let mut handlers = Vec::new();
        while self.is_handler_arm() {
            handlers.push(self.handler()?);
            if !self.separators() {
                break;
            }
        }
        if handlers.is_empty() {
            return Err(self.unexpected("expected at least one handler arm in 'with { ... }'"));
        }
        if self.is("}") || self.is("where") {
            return Err(self.unexpected("'with { ... }' block requires a body after handler arms"));
        }
        let statements = self.sequence(Some("}"), Context::Block)?;
        if statements.is_empty() {
            return Err(self.unexpected("'with { ... }' block requires a body after handler arms"));
        }
        let helpers = if self.eat("where") {
            self.skip_lines();
            self.sequence(Some("}"), Context::BlockWhere)?
        } else {
            Vec::new()
        };
        self.close("}")?;
        let block_span = start.join(self.last);
        self.desugar_with_exprs(&statements, block_span);
        Ok(Expr::With {
            handlers,
            statements,
            helpers,
        })
    }

    fn condition(&mut self) -> Result<Condition> {
        self.skip_lines();
        let start = self.current().span;
        let mut items = Vec::new();
        let mut op_spans = Vec::new();
        let mut has_let = false;
        items.push(self.condition_item(&mut has_let)?);
        loop {
            if !self.at_kind(Kind::AmpAmp) {
                break;
            }
            let op_token = self.bump();
            op_spans.push(op_token);
            self.skip_lines();
            items.push(self.condition_item(&mut has_let)?);
        }
        if has_let {
            self.continue_lines(|rest| {
                rest.first().is_some_and(|t| t.kind == Kind::PipePipe)
                    || is_glue(rest, Kind::Question, Kind::Question)
            });
            if self.at_kind(Kind::PipePipe) {
                return Err(self.error(
                    Code::E0120,
                    self.current().span,
                    "'||' cannot be combined with 'let' conditions; parenthesize boolean sub-expressions or split into separate branches",
                ));
            }
            if self.at_glue(Kind::Question, Kind::Question) {
                let end_span = self.peek_token(1).map_or(self.current().span, |t| t.span);
                return Err(self.error(
                    Code::E0120,
                    self.current().span.join(end_span),
                    "parenthesize '??' in a 'let' condition: 'let pat = (a ?? b)'",
                ));
            }
            return Ok(Condition {
                items,
                span: start.join(self.last),
            });
        }
        let mut iter = items.into_iter();
        let Some(ConditionItem::Expr(mut folded)) = iter.next() else {
            lang_source::ice!("empty non-let condition chain");
        };
        for (item, op_token) in iter.zip(op_spans) {
            let ConditionItem::Expr(right) = item else {
                lang_source::ice!("unexpected let item in pure boolean condition");
            };
            let op = self.owned(op_token);
            let span = self.ast.expr(folded).span.join(self.ast.expr(right).span);
            folded = self.ast.add_expr(
                span,
                Expr::Binary {
                    op,
                    left: folded,
                    right,
                },
            );
        }
        let full = self.expr_tail(folded, 1, ExprContext::default())?;
        let span = self.ast.expr(full).span;
        Ok(Condition {
            items: vec![ConditionItem::Expr(full)],
            span,
        })
    }

    fn condition_item(&mut self, has_let: &mut bool) -> Result<ConditionItem> {
        self.skip_lines();
        let start = self.current().span;
        if self.eat("let") {
            *has_let = true;
            let mode = self.mode(&[Mode::Mut, Mode::Shared, Mode::Ref, Mode::Via]);
            let pattern = self.pattern(false)?;
            self.require("=")?;
            self.skip_lines();
            let value = self.expression(5, ExprContext::default())?;
            Ok(ConditionItem::Let {
                mode,
                pattern,
                value,
                span: start.join(self.last),
            })
        } else {
            Ok(ConditionItem::Expr(
                self.expression(5, ExprContext::default())?,
            ))
        }
    }

    pub(super) fn block(&mut self) -> Result<ExprId> {
        let start = self.open("{", "}", Layout::Block)?;
        let statements = self.sequence(Some("}"), Context::Block)?;
        let helpers = if self.eat("where") {
            self.skip_lines();
            self.sequence(Some("}"), Context::BlockWhere)?
        } else {
            Vec::new()
        };
        self.close("}")?;
        let block_span = start.join(self.last);
        self.desugar_with_exprs(&statements, block_span);
        Ok(self.ast.add_expr(
            block_span,
            Expr::Block {
                statements,
                helpers,
            },
        ))
    }

    fn desugar_with_exprs(
        &mut self,
        statements: &[crate::syntax::StmtId],
        block_span: lang_source::span::Span,
    ) {
        use crate::syntax::{Argument, Mode, Obligations, StmtKind};
        for idx in (0..statements.len()).rev() {
            let Some(&stmt_id) = statements.get(idx) else {
                continue;
            };
            let stmt_node = self.ast.stmt(stmt_id);
            let stmt_span = stmt_node.span;
            let StmtKind::WithExpr { expr, .. } = stmt_node.value.kind else {
                continue;
            };
            // Guarantee three strictly distinct spans anchored inside the 4-byte ASCII `with`
            // keyword (`s..end`, `s+1..end`, `s+2..end`) so `TypedProgram::types` and
            // `Hir::resolutions` never collide with real source nodes or with one another.
            let desugared_span =
                lang_source::span::Span::new(stmt_span.file, stmt_span.start, block_span.end);
            let closure_span =
                lang_source::span::Span::new(stmt_span.file, stmt_span.start + 1, block_span.end);
            let rest_span =
                lang_source::span::Span::new(stmt_span.file, stmt_span.start + 2, block_span.end);
            let rest = statements.get(idx + 1..).unwrap_or_default().to_vec();
            let rest_block = self.ast.add_expr(
                rest_span,
                Expr::Block {
                    statements: rest,
                    helpers: Vec::new(),
                },
            );
            self.ast.mark_synthetic(rest_block);
            let closure = self.ast.add_expr(
                closure_span,
                Expr::Closure {
                    params: Vec::new(),
                    obligations: Obligations::default(),
                    body: rest_block,
                },
            );
            self.ast.mark_synthetic(closure);
            let closure_arg = Argument {
                name: None,
                mode: Mode::Plain,
                mode_span: None,
                pipe_span: None,
                value: closure,
            };
            let call_expr = match &self.ast.expr(expr).value {
                Expr::Call { callee, args } => {
                    let mut new_args = args.clone();
                    new_args.push(closure_arg);
                    Expr::Call {
                        callee: *callee,
                        args: new_args,
                    }
                }
                _ => Expr::Call {
                    callee: expr,
                    args: vec![closure_arg],
                },
            };
            let desugared = self.ast.add_expr(desugared_span, call_expr);
            self.ast.mark_synthetic(desugared);
            if let StmtKind::WithExpr {
                desugared: slot, ..
            } = &mut self.ast.stmt_mut(stmt_id).value.kind
            {
                *slot = desugared;
            }
        }
    }

    fn parse_record_or_mapped(&mut self, name: Option<crate::syntax::Path>) -> Result<Expr> {
        self.open(".{", "}", Layout::List)?;
        self.skip_lines();
        if self.looks_like_mapped_clause("}") {
            let cp = self.checkpoint();
            if let Ok(storage) = self.storage(false)
                && self.eat("[")
            {
                self.commit(cp);
                let iterable = self.expression(
                    1,
                    ExprContext {
                        stop_at_as: true,
                        allow_range: true,
                        ..ExprContext::default()
                    },
                )?;
                self.require("as")?;
                let pattern = self.pattern(false)?;
                self.require("]")?;
                self.require(":")?;
                let value = self.expr()?;
                self.skip_lines();
                self.close("}")?;
                return Ok(Expr::MappedRecord {
                    name,
                    storage,
                    pattern,
                    iterable,
                    value,
                });
            }
            self.rollback(cp);
        }
        let mut fields = Vec::new();
        let mut spread = None;
        while !self.is("}") {
            if self.eat("..") {
                spread = Some(self.expr()?);
                self.skip_lines();
                self.eat(",");
                self.skip_lines();
                break;
            }
            let storage = self.storage(false)?;
            let name = self.name(Some(Word::Value), false)?;
            let value = if self.eat(":") {
                Some(self.expr()?)
            } else {
                None
            };
            fields.push(ValueField {
                name,
                storage,
                value,
            });
            self.skip_lines();
            if !self.eat(",") {
                break;
            }
            self.skip_lines();
        }
        self.close("}")?;
        Ok(Expr::Record {
            name,
            fields,
            spread,
        })
    }

    fn collection(&mut self) -> Result<ExprId> {
        let start = self.open("[", "]", Layout::List)?;
        self.skip_lines();
        let expression = if self.eat(":") {
            self.skip_lines();
            self.close("]")?;
            Expr::Map(Vec::new())
        } else if self.is("]") {
            self.close("]")?;
            Expr::Array(Vec::new())
        } else {
            let first = self.expr()?;
            if self.eat(":") {
                let value = self.expr()?;
                let mut entries = vec![(first, value)];
                if self.eat(",") {
                    entries.extend(self.list("]", |p| {
                        let key = p.expr()?;
                        p.require(":")?;
                        Ok((key, p.expr()?))
                    })?);
                } else {
                    self.close("]")?;
                }
                Expr::Map(entries)
            } else {
                let mut elements = vec![first];
                if self.eat(",") {
                    elements.extend(self.list("]", Self::expr)?);
                } else {
                    self.close("]")?;
                }
                Expr::Array(elements)
            }
        };
        Ok(self.ast.add_expr(start.join(self.last), expression))
    }

    fn closure(&mut self, context: ExprContext) -> Result<ExprId> {
        self.nested(|p| {
            let start = p.require("\\")?.span;
            let expression = if p.at_kind(Kind::Dot) || p.at_glue(Kind::Question, Kind::Dot) {
                let mut path = Vec::new();
                while p.at_kind(Kind::Dot) || p.at_glue(Kind::Question, Kind::Dot) {
                    let safe = p.eat_glue(Kind::Question, Kind::Dot).is_some();
                    if !safe {
                        p.bump();
                    }
                    let (first, second) = p.members(false)?;
                    path.push((safe, first));
                    if let Some(second) = second {
                        path.push((false, second));
                    }
                }
                Expr::Accessor(path)
            } else {
                let mut params = Vec::new();
                if !matches!(p.text(), "->" | "@" | "&") {
                    loop {
                        params.push(p.parameter(false, false)?);
                        if !p.eat(",") || matches!(p.text(), "->" | "@" | "&") {
                            break;
                        }
                    }
                }
                let obligations = p.obligations()?;
                p.require("->")?;
                p.skip_lines();
                let body = if p.is("{") {
                    p.block()?
                } else {
                    p.expression(1, context)?
                };
                Expr::Closure {
                    params,
                    obligations,
                    body,
                }
            };
            Ok(p.ast.add_expr(start.join(p.last), expression))
        })
    }

    fn pattern_var_span(
        ast: &crate::syntax::Ast,
        id: crate::syntax::PatternId,
    ) -> Option<lang_source::span::Span> {
        use crate::syntax::Pattern;
        let node = ast.pattern(id);
        match &node.value {
            Pattern::Binding(storage, _) if storage.variable => {
                Some(storage.keyword_span.unwrap_or(node.span))
            }
            Pattern::Tuple(items) | Pattern::Wrap(_, items) | Pattern::Or(items) => {
                items.iter().find_map(|&p| Self::pattern_var_span(ast, p))
            }
            Pattern::Slice { elements, .. } => elements
                .iter()
                .find_map(|&p| Self::pattern_var_span(ast, p)),
            Pattern::Constructor(_, Some(items)) => {
                items.iter().find_map(|&p| Self::pattern_var_span(ast, p))
            }
            Pattern::Record { fields, .. } => fields.iter().find_map(|f| {
                if f.storage.variable {
                    Some(f.storage.keyword_span.unwrap_or(f.name.span))
                } else {
                    f.pattern.and_then(|p| Self::pattern_var_span(ast, p))
                }
            }),
            Pattern::Subset { binding, .. }
            | Pattern::Typed {
                pattern: binding, ..
            } => Self::pattern_var_span(ast, *binding),
            _ => None,
        }
    }

    pub(super) fn literal(&mut self) -> Result<Literal> {
        let kind = match self.current().kind {
            Kind::Int => LiteralKind::Int,
            Kind::Char => LiteralKind::Char,
            Kind::Float => LiteralKind::F64,
            Kind::Bool => LiteralKind::Bool,
            Kind::RawString => LiteralKind::RawString,
            Kind::Bytes => LiteralKind::Bytes,
            Kind::RawBytes => LiteralKind::RawBytes,
            _ => return Err(self.unexpected("expected literal")),
        };
        let token = self.bump();
        Ok(Literal {
            kind,
            text: token.text(self.file).into(),
        })
    }

    pub(super) fn string(&mut self) -> Result<ExprId> {
        let start = self.bump().span;
        let mut parts = Vec::new();
        let mut interpolated = false;
        loop {
            match self.current().kind {
                Kind::StringChunk => {
                    parts.push(StringPart::Text(self.bump().text(self.file).into()));
                }
                Kind::InterpolationStart => {
                    self.bump();
                    let expression = self.expr()?;
                    if self.current().kind != Kind::InterpolationEnd {
                        return Err(self.error(
                            Code::E0112,
                            self.current().span,
                            "expected the end of interpolation",
                        ));
                    }
                    self.bump();
                    parts.push(StringPart::Interpolation(expression));
                    interpolated = true;
                }
                Kind::StringEnd => {
                    self.bump();
                    let node = if interpolated {
                        Expr::Interpolated(parts)
                    } else {
                        let text = self
                            .file
                            .text()
                            .get(start.end..self.last.start)
                            .unwrap_or_default()
                            .into();
                        Expr::Literal(Literal {
                            kind: LiteralKind::String,
                            text,
                        })
                    };
                    return Ok(self.ast.add_expr(start.join(self.last), node));
                }
                _ => return Err(self.unexpected("expected string continuation")),
            }
        }
    }
}
