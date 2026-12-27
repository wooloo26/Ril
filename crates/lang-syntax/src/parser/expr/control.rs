use crate::{
    lexer::{IdentKind, Kind, Kw, Word},
    syntax::{
        AccessorStep, Condition, ConditionItem, Expr, ExprId, Literal, LiteralKind, MatchArm, Mode,
        StringPart, ValueField,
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

    pub(super) fn recur_expr(
        &mut self,
        is_meta: bool,
        start: lang_source::span::Span,
    ) -> Result<Expr> {
        use crate::syntax::{LoopSpec, RecurArg, RecurInit};
        self.bump();
        if self.tight("(") {
            if is_meta {
                return Err(self.error(
                    Code::E0120,
                    start,
                    "'meta recur' is a compile-time unrolling loop, not a 'recur(...)' jump",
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
            return Ok(Expr::RecurJump { args });
        }
        if is_meta {
            self.skip_lines();
            if self.current().kind == Kind::At {
                return Err(self.error(
                    Code::E0120,
                    self.current().span,
                    "'@diverge' is not allowed on 'meta recur'",
                ));
            }
            if !self.at_in_gen_clause() {
                return Err(self.error(
                    Code::E0120,
                    self.current().span,
                    "'meta recur' requires a single compile-time iterator 'in(source) as pat'",
                ));
            }
            let (mode, mode_span, pattern, source) = self.parse_in_gen_clause(false)?;
            self.skip_lines();
            if self.is(",") {
                return Err(self.error(
                    Code::E0120,
                    self.current().span,
                    "'meta recur' accepts a single 'in(source) as pat' iterator",
                ));
            }
            if self.is("where") {
                return Err(self.error(
                    Code::E0120,
                    self.current().span,
                    "'where' loop clauses are not allowed on 'meta recur'",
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
                    "'else' exit block is not allowed on 'meta recur'",
                ));
            }
            return Ok(Expr::RecurLoop {
                is_meta: true,
                allow_diverge: false,
                inits: vec![RecurInit {
                    is_iter: true,
                    value: source,
                    mode,
                    mode_span,
                    pattern,
                }],
                spec: LoopSpec::default(),
                body,
                exit: None,
            });
        }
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
                if self.at_in_gen_clause() {
                    let (mode, mode_span, pattern, source) = self.parse_in_gen_clause(true)?;
                    inits.push(RecurInit {
                        is_iter: true,
                        value: source,
                        mode,
                        mode_span,
                        pattern,
                    });
                } else {
                    let started_with_paren = self.is("(");
                    let (mode, mode_span) = self.mode_spanned(super::ARGUMENT);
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
                        is_iter: false,
                        value,
                        mode,
                        mode_span,
                        pattern,
                    });
                }
                if !self.eat(",") {
                    break;
                }
                self.skip_lines();
                if self.is("{") || self.is("where") {
                    break;
                }
            }
        }
        if allow_diverge && inits.iter().any(|init| init.is_iter) {
            return Err(self.error(
                Code::E0120,
                start,
                "'@diverge' is not allowed on 'recur' with 'in(...)' iterators because iteration is guaranteed to terminate",
            ));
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
        Ok(Expr::RecurLoop {
            is_meta: false,
            allow_diverge,
            inits,
            spec,
            body,
            exit,
        })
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
        self.open("{", "}", Layout::Block)?;
        self.separators();
        let mut arms = Vec::new();
        while !self.is("}") {
            if self.is("meta") && self.next_text() == "recur" {
                let start = self.current().span;
                self.bump();
                self.bump();
                self.skip_lines();
                if !self.at_in_gen_clause() {
                    return Err(self.error(
                        Code::E0120,
                        self.current().span,
                        "'meta recur' inside 'match' requires 'in(source) as pat'",
                    ));
                }
                let (_, _, pattern, source) = self.parse_in_gen_clause(false)?;
                self.skip_lines();
                let inner = self.parse_match_arms_block()?;
                arms.push(MatchArm::MetaRecur {
                    pattern,
                    source,
                    arms: inner,
                    span: start.join(self.last),
                });
            } else if self.is("meta") && self.next_text() == "if" {
                let start = self.current().span;
                self.bump();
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
                        return Err(self.error(
                            Code::E0120,
                            self.current().span,
                            "'else if' is not supported; use nested 'else { meta if ... }'",
                        ));
                    }
                    self.parse_match_arms_block()?
                } else {
                    Vec::new()
                };
                arms.push(MatchArm::MetaIf {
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
            let StmtKind::WithExpr { expr, params, .. } = &stmt_node.value.kind else {
                continue;
            };
            let expr = *expr;
            let params = params.clone();
            // Guarantee up to four strictly distinct spans anchored inside the 4-byte ASCII `with`
            // keyword (`s..end`, `s+1..end`, `s+2..end`, `s+3..end`) so `TypedProgram::types` and
            // `Hir::resolutions` never collide with real source nodes or with one another.
            let desugared_span =
                lang_source::span::Span::new(stmt_span.file, stmt_span.start, block_span.end);
            let closure_span =
                lang_source::span::Span::new(stmt_span.file, stmt_span.start + 1, block_span.end);
            let rest_span =
                lang_source::span::Span::new(stmt_span.file, stmt_span.start + 2, block_span.end);
            let inner_call_span =
                lang_source::span::Span::new(stmt_span.file, stmt_span.start + 3, block_span.end);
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
                    params,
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
            let (propagate_op, target_expr) = match &self.ast.expr(expr).value {
                Expr::Unary { op, value } if op.value == "?" => (Some(op.clone()), *value),
                _ => (None, expr),
            };
            let call_expr = match &self.ast.expr(target_expr).value {
                Expr::Call { callee, args } => {
                    let mut new_args = args.clone();
                    new_args.push(closure_arg);
                    Expr::Call {
                        callee: *callee,
                        args: new_args,
                    }
                }
                _ => Expr::Call {
                    callee: target_expr,
                    args: vec![closure_arg],
                },
            };
            let desugared = if let Some(op) = propagate_op {
                let inner_call = self.ast.add_expr(inner_call_span, call_expr);
                self.ast.mark_synthetic(inner_call);
                self.ast.add_expr(
                    desugared_span,
                    Expr::Unary {
                        op,
                        value: inner_call,
                    },
                )
            } else {
                self.ast.add_expr(desugared_span, call_expr)
            };
            self.ast.mark_synthetic(desugared);
            if let StmtKind::WithExpr {
                desugared: slot, ..
            } = &mut self.ast.stmt_mut(stmt_id).value.kind
            {
                *slot = desugared;
            }
        }
    }

    pub(super) fn parse_record_or_mapped(
        &mut self,
        name: Option<crate::syntax::Path>,
    ) -> Result<Expr> {
        self.open(".{", "}", Layout::List)?;
        self.skip_lines();
        if self.at_in_gen_clause() {
            let (_, _, pattern, iterable) = self.parse_in_gen_clause(false)?;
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
        } else if self.at_in_gen_clause() {
            let (mode, mode_span, pattern, source) = self.parse_in_gen_clause(true)?;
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
        allow_ref: bool,
    ) -> Option<lang_source::span::Span> {
        use crate::syntax::{Mode, Pattern};
        let is_forbidden = |mode: Mode| {
            matches!(mode, Mode::Mut | Mode::Shared | Mode::Via)
                || (!allow_ref && mode == Mode::Ref)
        };
        let node = ast.pattern(id);
        match &node.value {
            Pattern::Binding(storage, _) if is_forbidden(storage.mode) => {
                Some(storage.mode_span.unwrap_or(node.span))
            }
            Pattern::Tuple(items) | Pattern::Wrap(_, items) | Pattern::Or(items) => items
                .iter()
                .find_map(|&p| Self::pattern_forbidden_mode_span(ast, p, allow_ref)),
            Pattern::Slice { elements, .. } => elements
                .iter()
                .find_map(|&p| Self::pattern_forbidden_mode_span(ast, p, allow_ref)),
            Pattern::Constructor(_, Some(items)) => items
                .iter()
                .find_map(|&p| Self::pattern_forbidden_mode_span(ast, p, allow_ref)),
            Pattern::DynamicConstructor {
                payload: Some(p), ..
            } => Self::pattern_forbidden_mode_span(ast, *p, allow_ref),
            Pattern::Record { fields, .. } => fields.iter().find_map(|f| {
                if is_forbidden(f.storage.mode) {
                    Some(f.storage.mode_span.unwrap_or(f.name.span))
                } else {
                    f.pattern
                        .and_then(|p| Self::pattern_forbidden_mode_span(ast, p, allow_ref))
                }
            }),
            Pattern::Subset { binding, .. }
            | Pattern::Typed {
                pattern: binding, ..
            } => Self::pattern_forbidden_mode_span(ast, *binding, allow_ref),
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
