use crate::{
    lexer::{IdentKind, Kind, Kw, Word},
    syntax::{
        AccessorStep, Condition, ConditionItem, Expr, ExprId, Literal, LiteralKind, MatchArm, Mode,
        Path, Segment, StringPart, ValueField,
    },
};
use lang_source::diag::Code;

use super::super::{Layout, Parser, Result, decl::Context, is_glue};

use super::ExprContext;

impl Parser<'_> {
    pub(super) fn if_expr(&mut self, is_meta: bool, _context: ExprContext) -> Result<Expr> {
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
                return Err(self
                    .error(
                        Code::E0120,
                        self.current().span,
                        "'else if' is not supported; use 'match { cond1 -> ...; cond2 -> ...; _ -> ... }' (or 'meta match { ... }') for multi-way branches",
                    )
                    .with_help("write `match { cond1 -> ...; cond2 -> ...; _ -> ... }`"));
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

    pub(super) fn per_expr(
        &mut self,
        is_meta: bool,
        start: lang_source::span::Span,
    ) -> Result<Expr> {
        use crate::syntax::{LoopInit, LoopSpec};
        if self.peek_token(1).is_some_and(|t| t.kind == Kind::At) {
            return Err(self
                .error(
                    Code::E0120,
                    self.peek_token(1).map_or(start, |t| t.span),
                    "'@diverge' is not allowed on 'per' because finite iteration is guaranteed to terminate",
                )
                .with_help(
                    "remove `@diverge`, or use `loop @diverge ...` for potentially non-terminating loops",
                ));
        }
        let (mode, mode_span, pattern, source) = self.parse_per_clause(!is_meta)?;
        self.skip_lines();
        if is_meta {
            if self.is(",") {
                return Err(self.error(
                    Code::E0120,
                    self.current().span,
                    "'meta per' does not accept an accumulator state",
                ));
            }
            if self.is("where") {
                return Err(self.error(
                    Code::E0120,
                    self.current().span,
                    "'where' loop clauses are not allowed on 'meta per'",
                ));
            }
            let body = self.block()?;
            self.continue_lines(|rest| {
                rest.first()
                    .is_some_and(|t| t.kind == Kind::Keyword(Kw::Else))
            });
            if self.is("else") {
                return Err(self.error(
                    Code::E0120,
                    self.current().span,
                    "'else' exit block is not allowed on 'meta per'",
                ));
            }
            return Ok(Expr::Per {
                is_meta: true,
                source,
                mode,
                mode_span,
                pattern,
                state: None,
                spec: LoopSpec::default(),
                body,
                exit: None,
            });
        }
        let mut state = None;
        if self.eat(",") {
            self.skip_lines();
            if !self.is("{") && !self.is("where") {
                let (s_mode, s_mode_span) = self.mode_spanned(super::ARGUMENT);
                let value = self.expression(
                    1,
                    ExprContext {
                        stop_at_as: true,
                        allow_range: false,
                        ..ExprContext::default()
                    },
                )?;
                self.require("as")?;
                self.skip_lines();
                let s_pat = self.pattern_for_recur()?;
                if let Some(var_span) = Self::pattern_var_span(&self.ast, s_pat) {
                    return Err(self
                        .error(
                            Code::E0120,
                            var_span,
                            "'var' is not allowed on 'per' accumulator bindings; update the accumulator by returning or continuing with the next value",
                        )
                        .with_help(
                            "remove `var` and return the updated accumulator value at the end of the body or via `onward next_val`",
                        ));
                }
                state = Some(Box::new(LoopInit {
                    value,
                    mode: s_mode,
                    mode_span: s_mode_span,
                    pattern: s_pat,
                }));
                if self.eat(",") {
                    self.skip_lines();
                    if !self.is("{") && !self.is("where") {
                        return Err(self
                            .error(
                                Code::E0120,
                                self.current().span,
                                "fold 'per' accepts a single accumulator state; group multiple states into a tuple pattern or use 'loop'",
                            )
                            .with_help(
                                "combine states into a tuple `(a, b)` or switch to `loop a0 as a, b0 as b { ... recur(...) }`",
                            ));
                    }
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
            let else_span = self.last;
            if state.is_some() {
                return Err(self
                    .error(
                        Code::E0120,
                        else_span,
                        "fold 'per' returns its final accumulator on normal exit and does not accept an 'else' block",
                    )
                    .with_help(
                        "remove `else`, or omit the accumulator state if you want a search loop with `leave val` / `else`",
                    ));
            }
            self.skip_lines();
            Some(self.block()?)
        } else {
            None
        };
        Ok(Expr::Per {
            is_meta: false,
            source,
            mode,
            mode_span,
            pattern,
            state,
            spec,
            body,
            exit,
        })
    }

    pub(super) fn loop_expr(&mut self, _start: lang_source::span::Span) -> Result<Expr> {
        use crate::syntax::LoopInit;
        self.bump();
        let mut allow_diverge = false;
        if self.current().kind == Kind::At {
            let is_tight_diverge = self.peek_token(1).is_some_and(|t| {
                t.tight_left
                    && t.kind == Kind::Ident(IdentKind::Value)
                    && self.next_text() == "diverge"
            });
            if !is_tight_diverge {
                return Err(self
                    .error(
                        Code::E0120,
                        self.current().span,
                        "expected '@diverge' after 'loop'",
                    )
                    .with_help("only `@diverge` is valid directly after `loop`"));
            }
            self.bump();
            self.bump();
            allow_diverge = true;
        }
        self.skip_lines();
        let mut inits = Vec::new();
        if !self.is("{") && !self.is("where") {
            loop {
                let (mode, mode_span) = self.mode_spanned(super::ARGUMENT);
                let value = self.expression(
                    1,
                    ExprContext {
                        stop_at_as: true,
                        allow_range: true,
                        ..ExprContext::default()
                    },
                )?;
                self.require("as")?;
                self.skip_lines();
                let pattern = self.pattern_for_recur()?;
                if let Some(var_span) = Self::pattern_var_span(&self.ast, pattern) {
                    return Err(self
                        .error(
                            Code::E0120,
                            var_span,
                            "'var' is not allowed on loop state bindings; update state via 'recur(...)'",
                        )
                        .with_help("remove `var` and pass updated values in `recur(next_val)`"));
                }
                inits.push(LoopInit {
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
        Ok(Expr::Loop {
            allow_diverge,
            inits,
            spec,
            body,
            exit,
        })
    }

    pub(super) fn recur_jump_expr(&mut self, start: lang_source::span::Span) -> Result<Expr> {
        use crate::syntax::RecurArg;
        self.bump();
        if !self.is("(") {
            return Err(self
                .error(
                    Code::E0120,
                    start,
                    "'recur' jumps require '(...)' arguments; use 'loop' or 'per' to start a loop",
                )
                .with_help(
                    "use `per xs as x { ... }` for finite iteration, `loop s0 as s { ... recur(s1) }` for general loops, or `recur(args)` inside a `loop`",
                ));
        }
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
            let (mode, mode_span) = p.mode_spanned(super::ARGUMENT);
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
        Ok(Expr::RecurJump { args })
    }

    pub(super) fn match_expr(&mut self, is_meta: bool) -> Result<Expr> {
        self.bump();
        self.skip_lines();
        if self.is("{") {
            return self.guard_match_expr(is_meta);
        }
        let mode = self.mode(&[Mode::Ref, Mode::Mut, Mode::Shared, Mode::Via]);
        let value = self.expr()?;
        self.skip_lines();
        let arms = self.parse_match_arms_block()?;
        Ok(Expr::Match {
            is_meta,
            mode,
            value,
            arms,
        })
    }

    fn parse_match_arms_block(&mut self) -> Result<Vec<MatchArm>> {
        let opening = self.open("{", "}", Layout::Block)?;
        self.separators();
        let mut arms = Vec::new();
        while !self.is("}") {
            if self.is("macro") {
                self.macro_insertion(
                    crate::macro_syntax::MacroPosition::MatchArms,
                    opening,
                    arms.len(),
                )?;
            } else if (self.is("meta") && self.next_text() == "per") || self.is("per") {
                let start = self.current().span;
                let is_meta = self.eat("meta");
                let (_, _, pattern, source) = self.parse_per_clause(false)?;
                self.skip_lines();
                let inner = self.parse_match_arms_block()?;
                arms.push(MatchArm::MetaPer {
                    is_meta,
                    pattern,
                    source,
                    arms: inner,
                    span: start.join(self.last),
                });
            } else if (self.is("meta") && self.next_text() == "if") || self.is("if") {
                let start = self.current().span;
                let is_meta = self.eat("meta");
                self.bump();
                let condition = self.condition()?;
                self.skip_lines();
                let yes = self.parse_match_arms_block()?;
                self.continue_lines(|rest| {
                    rest.first()
                        .is_some_and(|t| t.kind == Kind::Keyword(Kw::Else))
                });
                let no = if self.eat("else") {
                    self.skip_lines();
                    if self.is("if") || (self.is("meta") && self.next_text() == "if") {
                        let nested = if is_meta { "meta if" } else { "if" };
                        return Err(self
                            .error(
                                Code::E0120,
                                self.current().span,
                                format!("'else if' is not supported; use nested 'else {{ {nested} ... }}'"),
                            )
                            .with_help(format!("write `else {{ {nested} cond {{ ... }} }}`")));
                    }
                    self.parse_match_arms_block()?
                } else {
                    Vec::new()
                };
                arms.push(MatchArm::MetaIf {
                    is_meta,
                    condition,
                    yes,
                    no,
                    span: start.join(self.last),
                });
            } else {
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
                arms.push(MatchArm::Case {
                    pattern,
                    guard,
                    body: self.expr()?,
                });
            }
            if !self.separators() {
                break;
            }
        }
        self.close("}")?;
        Ok(arms)
    }

    pub(super) fn guard_match_expr(&mut self, is_meta: bool) -> Result<Expr> {
        self.open("{", "}", Layout::Block)?;
        self.separators();
        let mut arms = Vec::new();
        while !self.is("}") {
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
        self.close("}")?;
        Ok(Expr::GuardMatch { is_meta, arms })
    }

    pub(super) fn condition(&mut self) -> Result<Condition> {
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
                return Err(self
                    .error(
                        Code::E0120,
                        self.current().span,
                        "'||' cannot be combined with 'let' conditions; parenthesize boolean sub-expressions or split into separate branches",
                    )
                    .with_help("split into separate `match` arms or wrap boolean conditions in parentheses"));
            }
            if self.at_glue(Kind::Question, Kind::Question) {
                let end_span = self.peek_token(1).map_or(self.current().span, |t| t.span);
                return Err(self
                    .error(
                        Code::E0120,
                        self.current().span.join(end_span),
                        "parenthesize '??' in a 'let' condition: 'let pat = (a ?? b)'",
                    )
                    .with_help("write `if let pat = (a ?? b)`"));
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

    pub(in crate::parser) fn block(&mut self) -> Result<ExprId> {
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
        Ok(self.ast.add_expr(
            block_span,
            Expr::Block {
                statements,
                helpers,
            },
        ))
    }

    pub(super) fn parse_record_or_mapped(
        &mut self,
        name: Option<crate::syntax::Path>,
    ) -> Result<Expr> {
        self.open(".{", "}", Layout::List)?;
        self.skip_lines();
        if self.is("per") {
            let (_, _, pattern, iterable) = self.parse_per_clause(false)?;
            self.skip_lines();
            self.require("->")?;
            self.skip_lines();
            let storage = self.parse_mapped_record_storage()?;
            self.skip_lines();
            self.open("(", ")", Layout::List)?;
            self.skip_lines();
            let key = self.expr()?;
            self.skip_lines();
            self.close(")")?;
            self.skip_lines();
            self.require(":")?;
            self.skip_lines();
            let value = self.expr()?;
            self.skip_lines();
            self.close("}")?;
            return Ok(Expr::MappedRecord {
                name,
                storage,
                pattern,
                iterable,
                key,
                value,
            });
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
            let shorthand = !self.eat(":");
            let expression = if shorthand {
                self.ast.add_expr(
                    name.span,
                    Expr::Path(Path {
                        span: name.span,
                        segments: vec![Segment {
                            name: name.clone(),
                            arguments: Vec::new(),
                        }],
                    }),
                )
            } else {
                self.expr()?
            };
            fields.push(ValueField {
                name,
                storage,
                expression,
                shorthand,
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

    pub(super) fn collection(&mut self) -> Result<ExprId> {
        let start = self.open("[", "]", Layout::List)?;
        self.skip_lines();
        let expression = if self.eat(":") {
            self.skip_lines();
            self.close("]")?;
            Expr::Map(Vec::new())
        } else if self.is("]") {
            self.close("]")?;
            Expr::Array(Vec::new())
        } else if self.is("per") {
            let (mode, mode_span, pattern, source) = self.parse_per_clause(true)?;
            self.skip_lines();
            self.require("->")?;
            self.skip_lines();
            let first = self.expr()?;
            self.skip_lines();
            if self.eat(":") {
                self.skip_lines();
                let value = self.expr()?;
                self.skip_lines();
                self.close("]")?;
                Expr::MapComp {
                    mode,
                    mode_span,
                    pattern,
                    source,
                    key: first,
                    value,
                }
            } else {
                self.close("]")?;
                Expr::ArrayComp {
                    mode,
                    mode_span,
                    pattern,
                    source,
                    body: first,
                }
            }
        } else {
            let first = self.list_expression()?;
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
                    elements.extend(self.list("]", Self::list_expression)?);
                } else {
                    self.close("]")?;
                }
                Expr::Array(elements)
            }
        };
        Ok(self.ast.add_expr(start.join(self.last), expression))
    }

    pub(super) fn closure(&mut self, context: ExprContext) -> Result<ExprId> {
        self.nested(|p| {
            let start = p.require("\\")?.span;
            let expression = if p.at_kind(Kind::Dot) || p.at_glue(Kind::Question, Kind::Dot) {
                let mut path = Vec::new();
                while p.at_kind(Kind::Dot) || p.at_glue(Kind::Question, Kind::Dot) {
                    let safe = p.eat_glue(Kind::Question, Kind::Dot).is_some();
                    if !safe {
                        p.bump();
                    }
                    if p.eat_kind(Kind::Ident(IdentKind::Wildcard)) {
                        path.push((safe, AccessorStep::Raw));
                    } else {
                        let (first, second) = p.members(false)?;
                        path.push((safe, AccessorStep::Member(first)));
                        if let Some(second) = second {
                            path.push((false, AccessorStep::Member(second)));
                        }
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
                let obligations = p.obligations(false)?;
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

    pub(in crate::parser) fn pattern_var_span(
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
            Pattern::DynamicConstructor {
                payload: Some(p), ..
            } => Self::pattern_var_span(ast, *p),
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

    pub(in crate::parser) fn pattern_forbidden_mode_span(
        ast: &crate::syntax::Ast,
        id: crate::syntax::PatternId,
        allow_read_mode: bool,
    ) -> Option<lang_source::span::Span> {
        use crate::syntax::{Mode, Pattern};
        let is_forbidden = |mode: Mode| {
            matches!(mode, Mode::Mut | Mode::Shared)
                || (!allow_read_mode && matches!(mode, Mode::Ref | Mode::Via))
        };
        let node = ast.pattern(id);
        match &node.value {
            Pattern::Binding(storage, _) if is_forbidden(storage.mode) => {
                Some(storage.mode_span.unwrap_or(node.span))
            }
            Pattern::Tuple(items) | Pattern::Wrap(_, items) | Pattern::Or(items) => items
                .iter()
                .find_map(|&p| Self::pattern_forbidden_mode_span(ast, p, allow_read_mode)),
            Pattern::Slice { elements, .. } => elements
                .iter()
                .find_map(|&p| Self::pattern_forbidden_mode_span(ast, p, allow_read_mode)),
            Pattern::Constructor(_, Some(items)) => items
                .iter()
                .find_map(|&p| Self::pattern_forbidden_mode_span(ast, p, allow_read_mode)),
            Pattern::DynamicConstructor {
                payload: Some(p), ..
            } => Self::pattern_forbidden_mode_span(ast, *p, allow_read_mode),
            Pattern::Record { fields, .. } => fields.iter().find_map(|f| {
                if is_forbidden(f.storage.mode) {
                    Some(f.storage.mode_span.unwrap_or(f.name.span))
                } else {
                    f.pattern
                        .and_then(|p| Self::pattern_forbidden_mode_span(ast, p, allow_read_mode))
                }
            }),
            Pattern::Subset { binding, .. }
            | Pattern::Typed {
                pattern: binding, ..
            } => Self::pattern_forbidden_mode_span(ast, *binding, allow_read_mode),
            _ => None,
        }
    }

    pub(in crate::parser) fn literal(&mut self) -> Result<Literal> {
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

    pub(in crate::parser) fn string(&mut self) -> Result<ExprId> {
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
