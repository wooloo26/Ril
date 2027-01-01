mod atom;
mod control;

use crate::{
    lexer::{IdentKind, Kind, Kw, Word},
    syntax::{Argument, Expr, ExprId, Member, Mode, Spanned},
};
use lang_source::{diag::Code, span::Span};

use super::{Layout, Parser, Result, is_glue};

#[derive(Clone, Copy, Default)]
pub(in crate::parser) struct ExprContext {
    pub angle: bool,
    pub stop_at_as: bool,
    pub allow_range: bool,
    pub in_range: bool,
    pub slice: bool,
    pub static_only: bool,
    pub allow_piped_in: bool,
}

pub(in crate::parser) fn member_span(member: &Member, fallback: Span) -> Span {
    match member {
        Member::Name(n) | Member::Index(n) => n.span,
        Member::Computed(_) => fallback,
    }
}

pub(in crate::parser) const ARGUMENT: &[Mode] = &[Mode::Mut, Mode::Ref, Mode::Shared];

#[derive(Clone, Copy, Eq, PartialEq)]
enum Assoc {
    Left,
    Right,
    Non,
}

const PIPE: u8 = 6;
pub(super) const RANGE: u8 = 7;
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
    pub(in crate::parser) fn expr(&mut self) -> Result<ExprId> {
        self.expression(1, ExprContext::default())
    }

    pub(super) fn list_expression(&mut self) -> Result<ExprId> {
        self.checked_expr(1, ExprContext::default(), true)
    }

    /// Retry only the expression that owns a possible comma or shift.
    /// Suppress further trials while replaying and accept an alternative
    /// only if it consumes the entire original expression in this context.
    fn checked_expr(&mut self, min: u8, context: ExprContext, list: bool) -> Result<ExprId> {
        let start = self.pos;
        let last = self.last;
        let mark = self.angles.choices.len();
        let parsed = self.nested(|p| p.expr_inner(min, context));
        if parsed.is_err() {
            self.angles.choices.truncate(mark);
            return parsed;
        }
        while self.angles.choices.len() > mark {
            let Some(choice) = self.angles.choices.pop() else {
                break;
            };
            if choice.depth != self.delimiters.len()
                || !(choice.shift || list && !self.at_kind(Kind::Colon))
            {
                continue;
            }
            let end = self.pos;
            let cp = self.checkpoint();
            self.pos = start;
            self.last = last;
            self.angles.trial = Some(choice);
            let complete = self.comparison_alternative(min, context, list, end);
            self.angles.trial = None;
            self.rollback(cp);
            if complete {
                self.angles.choices.truncate(mark);
                let opening = self.tokens.get(choice.opening).map_or(last, |t| t.span);
                let closing = self.tokens.get(choice.closing).map_or(last, |t| t.span);
                return Err(self.error(
                    Code::E0120,
                    opening.join(closing),
                    if choice.shift {
                        "ambiguous angle brackets and shift, group as 'a < (b >> c)' or '(a<b>) > c'"
                    } else {
                        "ambiguous angle brackets and comparisons, group as '(a<b, c>)(d)' or '(a < b), c > (d)'"
                    },
                ));
            }
        }
        parsed
    }

    fn comparison_alternative(
        &mut self,
        min: u8,
        context: ExprContext,
        list: bool,
        end: usize,
    ) -> bool {
        loop {
            if self.nested(|p| p.expr_inner(min, context)).is_err() {
                return false;
            }
            if self.pos >= end {
                return self.pos == end;
            }
            if !list || !self.eat(",") {
                return false;
            }
            self.skip_lines();
        }
    }

    /// Restricted static expression grammar for `(TypeStaticExpr)` and `[TypeStaticExpr]T`.
    /// Forbids top-level `|`, `..`, `..=`, `|>`, `as`, `??`, assignments, blocks, and closures.
    /// Inside `<...>` delimiters, top-level `>`, `>=`, and `>>` stop parsing so angle brackets close cleanly.
    pub(in crate::parser) fn type_static_expr(&mut self) -> Result<ExprId> {
        let angle = self.delimiters.last().is_some_and(|d| d.close == ">");
        self.expression(
            3,
            ExprContext {
                angle,
                static_only: true,
                ..ExprContext::default()
            },
        )
    }

    /// Static expression grammar that also accepts piped `x |> in(target)` (used in `where`
    /// predicates and parenthesized static expressions where no outer type `|>` chain exists).
    pub(in crate::parser) fn type_static_expr_allow_piped_in(&mut self) -> Result<ExprId> {
        let angle = self.delimiters.last().is_some_and(|d| d.close == ">");
        self.expression(
            3,
            ExprContext {
                angle,
                static_only: true,
                allow_piped_in: true,
                ..ExprContext::default()
            },
        )
    }

    fn peek_pipe_gt_is_in(&self) -> bool {
        let mut look = self.lookahead();
        if look.kind() != Some(Kind::PipeGt) {
            return false;
        }
        look.advance();
        look.skip_newlines();
        look.kind() == Some(Kind::Keyword(Kw::In))
            && look
                .peek(1)
                .is_some_and(|t| t.kind == Kind::LParen && t.tight_left)
    }

    pub(in crate::parser) fn range_bound_expr(&mut self) -> Result<ExprId> {
        self.expression(
            9,
            ExprContext {
                static_only: true,
                ..ExprContext::default()
            },
        )
    }

    pub(in crate::parser) fn static_unary(&mut self) -> Result<ExprId> {
        self.nested(|p| {
            p.prefix(ExprContext {
                static_only: true,
                ..ExprContext::default()
            })
        })
    }

    pub(in crate::parser) fn expression(
        &mut self,
        min: u8,
        context: ExprContext,
    ) -> Result<ExprId> {
        if min <= 5 && !context.angle && self.angles.trial.is_none() {
            self.checked_expr(min, context, false)
        } else {
            self.nested(|p| p.expr_inner(min, context))
        }
    }

    fn expr_inner(&mut self, min: u8, context: ExprContext) -> Result<ExprId> {
        self.layout();
        let left = self.prefix(context)?;
        self.expr_tail(left, min, context)
    }

    pub(in crate::parser) fn expr_tail(
        &mut self,
        mut left: ExprId,
        min: u8,
        context: ExprContext,
    ) -> Result<ExprId> {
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
                && (matches!(
                    op_str,
                    "|" | ".."
                        | "..="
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
                ) || (op_str == "|>" && !(context.allow_piped_in && self.peek_pipe_gt_is_in())))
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
                let end_span = self
                    .peek_token(op_count - 1)
                    .map_or(self.current().span, |t| t.span);
                let diagnostic = self.error(
                    Code::E0120,
                    self.current().span.join(end_span),
                    "non-associative operators require parentheses",
                );
                return Err(if op_str == ">" {
                    diagnostic.with_help("enclose a generic argument computation in '{ ... }'")
                } else {
                    diagnostic
                });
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
                        let propagate = self.eat_kind(Kind::Caret).then_some(self.last);
                        if propagate.is_some() {
                            self.skip_lines();
                        }
                        let target = self.atom(context)?;
                        let target = self.postfix(target, context)?;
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
                            "range syntax '..' / '..=' is only valid in 'in(...)', 'per'/'loop', slices, and match patterns",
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
                        && matches!(
                            self.ast.expr(right).value,
                            Expr::Transfer { .. } | Expr::TailJump { .. }
                        )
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
                left = self.postfix(left, context)?;
            }
        }
        Ok(left)
    }

    fn prefix(&mut self, context: ExprContext) -> Result<ExprId> {
        if !context.static_only && (self.at_kind(Kind::Keyword(Kw::Ref)) || self.at_shared_mut()) {
            let (op_str, op_span) = if let Some(span) = self.eat_shared_mut() {
                ("^mut", span)
            } else {
                ("ref", self.bump().span)
            };
            let op = Spanned::new(op_str.to_owned(), op_span);
            self.skip_lines();
            let atom = self.atom(context)?;
            let value = self.postfix(atom, context)?;
            return Ok(self
                .ast
                .add_expr(op_span.join(self.last), Expr::Unary { op, value }));
        }
        // ^mut is a mode. A standalone caret at the start of an operand
        // propagates the entire following unary expression.
        if matches!(self.current().kind, Kind::Minus | Kind::Bang | Kind::Tilde)
            || (!context.static_only && self.at_kind(Kind::Caret))
        {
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
        self.postfix(atom, context)
    }

    fn postfix(&mut self, mut value: ExprId, context: ExprContext) -> Result<ExprId> {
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
                if self.eat_kind(Kind::Ident(IdentKind::Wildcard)) {
                    Expr::Raw { base: value, safe }
                } else {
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
                }
            } else if !context.static_only && self.tight(".{") {
                let Expr::Path(name) = &self.ast.expr(value).value else {
                    break;
                };
                let name = name.clone();
                self.parse_record_or_mapped(Some(name))?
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

    pub(in crate::parser) fn argument(&mut self) -> Result<Argument> {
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
            value: self.list_expression()?,
        })
    }

    pub(in crate::parser) fn members(
        &mut self,
        type_member: bool,
    ) -> Result<(Member, Option<Member>)> {
        if self.at_kind(Kind::LBracket) {
            self.open("[", "]", Layout::List)?;
            let expression = self.expr()?;
            self.skip_lines();
            self.close("]")?;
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
}
