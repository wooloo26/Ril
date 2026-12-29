mod atom;
mod composite;

use lang_source::diag::Code;

use crate::{
    lexer::{IdentKind, Kind, Kw, Word},
    syntax::{ArrayLen, Expr, ExprId, RefinementPred, Storage, Type, TypeId},
};

use super::{Angle, Layout, Parser, Result, expr::member_span};

impl Parser<'_> {
    pub(in crate::parser) fn ty(&mut self) -> Result<TypeId> {
        self.type_expr(false)
    }

    /// Parses trailing `|> RefinementPred` clauses on a type slot (parameters, return types,
    /// `let` bindings, generic parameters, and nominal types), folding all predicates into
    /// `Type::Refined(base, preds)` in exact source order.
    pub(in crate::parser) fn parse_refined_type_slot(
        &mut self,
        base: Option<TypeId>,
    ) -> Result<Option<TypeId>> {
        self.nested(|p| {
            p.layout();
            p.continue_lines(|rest| rest.first().is_some_and(|t| t.kind == Kind::PipeGt));
            if !p.is("|>") {
                return Ok(base);
            }
            let first_pipe_span = p.current().span;
            let mut preds = Vec::new();
            while p.eat("|>") {
                p.skip_lines();
                preds.push(p.refinement_pred(true)?);
                p.layout();
                p.continue_lines(|rest| rest.first().is_some_and(|t| t.kind == Kind::PipeGt));
            }
            let span = base
                .map(|id| p.ast.ty(id).span)
                .unwrap_or(first_pipe_span)
                .join(p.last);
            Ok(Some(p.ast.add_ty(span, Type::Refined(base, preds))))
        })
    }

    /// Parses one or more `|> RefinementPred` clauses without a preceding `: BaseType`,
    /// producing `Type::Refined(None, preds)` whose base type is inferred from the leading pred.
    pub(in crate::parser) fn guard_only_type(&mut self) -> Result<TypeId> {
        self.nested(|p| {
            p.layout();
            let start = p.current().span;
            let mut preds = Vec::new();
            while p.eat("|>") {
                p.skip_lines();
                preds.push(p.refinement_pred(true)?);
                p.layout();
                p.continue_lines(|rest| rest.first().is_some_and(|t| t.kind == Kind::PipeGt));
            }
            Ok(p.ast.add_ty(start.join(p.last), Type::Refined(None, preds)))
        })
    }

    pub(super) fn paren_followed_by_range(&self) -> bool {
        let mut depth = 0usize;
        let mut look = self.lookahead();
        while let Some(tok) = look.current() {
            match tok.kind {
                Kind::LParen => depth += 1,
                Kind::RParen => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        return matches!(look.peek_kind(1), Some(Kind::DotDot | Kind::DotDotEq));
                    }
                }
                Kind::Eof => return false,
                _ => {}
            }
            look.advance();
        }
        false
    }

    pub(super) fn paren_starts_lambda(&self) -> bool {
        if !self.is("(") {
            return false;
        }
        let mut look = self.lookahead();
        look.advance();
        look.skip_newlines();
        look.kind() == Some(Kind::Backslash)
    }

    pub(in crate::parser) fn type_set(&mut self, pattern: bool) -> Result<TypeId> {
        self.type_expr(pattern)
    }

    pub(in crate::parser) fn type_expr(&mut self, pattern: bool) -> Result<TypeId> {
        self.nested(|p| p.type_refinement(pattern))
    }

    fn type_refinement(&mut self, pattern: bool) -> Result<TypeId> {
        let base = self.type_union(pattern)?;
        if pattern {
            return Ok(base);
        }
        self.layout();
        self.continue_lines(|rest| rest.first().is_some_and(|t| t.kind == Kind::PipeGt));
        if !self.is("|>") {
            return Ok(base);
        }
        let start = self.ast.ty(base).span;
        let mut preds = Vec::new();
        while self.eat("|>") {
            self.skip_lines();
            preds.push(self.refinement_pred(true)?);
            self.layout();
            self.continue_lines(|rest| rest.first().is_some_and(|t| t.kind == Kind::PipeGt));
        }
        Ok(self
            .ast
            .add_ty(start.join(self.last), Type::Refined(Some(base), preds)))
    }

    pub(in crate::parser) fn refinement_pred(
        &mut self,
        piped_subject: bool,
    ) -> Result<RefinementPred> {
        let start = self.current().span;
        if piped_subject
            && self.is("in")
            && self
                .peek_token(1)
                .is_some_and(|t| t.kind == Kind::LParen && t.tight_left)
        {
            self.bump();
            self.open("(", ")", Layout::List)?;
            self.skip_lines();
            let first = self.parse_in_target()?;
            self.skip_lines();
            if self.eat(",") {
                let crate::syntax::InTarget::Expr(value) = first else {
                    let err_span = match first {
                        crate::syntax::InTarget::Range { span, .. } => span,
                        crate::syntax::InTarget::Expr(e) => self.ast.expr(e).span,
                    };
                    return Err(self.error(
                        Code::E0120,
                        err_span,
                        "first argument to 'in(value, target)' cannot be a range",
                    ));
                };
                self.skip_lines();
                let target = self.parse_in_target()?;
                self.skip_lines();
                let _ = self.eat(",");
                self.skip_lines();
                self.close(")")?;
                let in_expr = self.ast.add_expr(
                    start.join(self.last),
                    Expr::In {
                        value,
                        target,
                        pipe_span: None,
                    },
                );
                let angle = self.delimiters.last().is_some_and(|d| d.close == ">");
                let expr = self.expr_tail(
                    in_expr,
                    3,
                    super::expr::ExprContext {
                        angle,
                        static_only: true,
                        ..super::expr::ExprContext::default()
                    },
                )?;
                return Ok(RefinementPred::Expr(expr));
            }
            self.close(")")?;
            return Ok(RefinementPred::In {
                target: first,
                span: start.join(self.last),
            });
        }
        if self.is("..") || self.is("..=") {
            let inclusive = self.bump().text(self.file) == "..=";
            if !inclusive && (self.current().kind == Kind::Newline || !self.starts_range_bound()) {
                return Err(self.error(
                    Code::E0120,
                    start,
                    "bare '..' is not a valid range refinement; write 'int' instead",
                ));
            }
            if inclusive {
                self.skip_lines();
            }
            let end_ty = self.type_range_bound_lhs()?;
            let end = self.type_to_static_expr(end_ty)?;
            return Ok(RefinementPred::Range {
                start: None,
                end: Some(end),
                inclusive,
                span: start.join(self.last),
            });
        }
        if self.is("\\") {
            self.bump();
            self.skip_lines();
            let param = self.name(Some(Word::Value), false)?;
            self.skip_lines();
            if !self.eat("->") {
                return Err(self.error(
                    Code::E0124,
                    self.current().span,
                    "expected '->' in refinement lambda",
                ));
            }
            self.skip_lines();
            let body = self.type_static_expr()?;
            return Ok(RefinementPred::Lambda {
                param,
                body,
                span: start.join(self.last),
            });
        }
        if self.is("(") {
            if self.paren_followed_by_range() {
                let lhs = self.type_postfix(false)?;
                return self.finish_range_refinement(start, lhs);
            }
            if self.paren_starts_lambda() {
                self.open("(", ")", Layout::List)?;
                self.skip_lines();
                self.bump();
                self.skip_lines();
                let param = self.name(Some(Word::Value), false)?;
                self.skip_lines();
                if !self.eat("->") {
                    return Err(self.error(
                        Code::E0124,
                        self.current().span,
                        "expected '->' in refinement lambda",
                    ));
                }
                self.skip_lines();
                let body = self.type_static_expr_allow_piped_in()?;
                self.skip_lines();
                self.close(")")?;
                return Ok(RefinementPred::Lambda {
                    param,
                    body,
                    span: start.join(self.last),
                });
            }
        }
        let lhs = if piped_subject {
            self.type_static_expr()?
        } else {
            self.type_static_expr_allow_piped_in()?
        };
        if self.is("..") || self.is("..=") {
            if !self.is_valid_range_bound_expr(lhs) {
                return Err(self.error(
                    Code::E0120,
                    self.ast.expr(lhs).span,
                    "compound range lower bound must be parenthesized; write '(expr)..hi'",
                ));
            }
            return self.finish_range_refinement_expr(start, lhs);
        }
        if !self.ast.is_grouped(lhs)
            && let Expr::Call { callee, .. } = &self.ast.expr(lhs).value
            && let Expr::Path(path) = &self.ast.expr(*callee).value
            && path.segments.last().is_some_and(|s| {
                matches!(crate::lexer::word_kind(&s.name.value), Some(Word::Pascal))
            })
        {
            let call_span = self.ast.expr(lhs).span;
            let callee_span = self.ast.expr(*callee).span;
            let paren_span =
                lang_source::span::Span::new(call_span.file, callee_span.end, call_span.end);
            return Err(self.error(
                Code::E0120,
                paren_span,
                "static proof arguments use '<...>', not '(...)'",
            ));
        }
        if !self.ast.is_grouped(lhs)
            && let Expr::Path(path) = self.ast.expr(lhs).value.clone()
            && path.segments.last().is_some_and(|s| {
                matches!(crate::lexer::word_kind(&s.name.value), Some(Word::Pascal))
            })
        {
            return Ok(RefinementPred::Named(path));
        }
        Ok(RefinementPred::Expr(lhs))
    }

    fn is_valid_range_bound_expr(&self, expr_id: ExprId) -> bool {
        if self.ast.is_grouped(expr_id) {
            return true;
        }
        match &self.ast.expr(expr_id).value {
            Expr::Literal(lit) => matches!(
                lit.kind,
                crate::syntax::LiteralKind::Int
                    | crate::syntax::LiteralKind::Char
                    | crate::syntax::LiteralKind::F64
            ),
            Expr::Unary { op, value } if op.value == "-" => matches!(
                &self.ast.expr(*value).value,
                Expr::Literal(lit)
                    if matches!(
                        lit.kind,
                        crate::syntax::LiteralKind::Int | crate::syntax::LiteralKind::F64
                    )
            ),
            Expr::Path(_) | Expr::Member { .. } | Expr::Raw { .. } => true,
            _ => false,
        }
    }

    fn finish_range_refinement(
        &mut self,
        start: lang_source::span::Span,
        lhs: TypeId,
    ) -> Result<RefinementPred> {
        let start_expr = self.type_to_static_expr(lhs)?;
        self.finish_range_refinement_expr(start, start_expr)
    }

    fn finish_range_refinement_expr(
        &mut self,
        start: lang_source::span::Span,
        start_expr: ExprId,
    ) -> Result<RefinementPred> {
        if !self.is("..") && !self.is("..=") {
            return Err(self.error(
                Code::E0120,
                self.current().span,
                "expected '..' or '..=' in range refinement",
            ));
        }
        let inclusive = self.bump().text(self.file) == "..=";
        let end = if inclusive {
            self.skip_lines();
            let end_ty = self.type_range_bound_lhs()?;
            Some(self.type_to_static_expr(end_ty)?)
        } else if self.current().kind != Kind::Newline && self.starts_range_bound() {
            let end_ty = self.type_range_bound_lhs()?;
            Some(self.type_to_static_expr(end_ty)?)
        } else {
            None
        };
        Ok(RefinementPred::Range {
            start: Some(start_expr),
            end,
            inclusive,
            span: start.join(self.last),
        })
    }

    pub(in crate::parser) fn type_union(&mut self, pattern: bool) -> Result<TypeId> {
        let first = self.type_prefix(pattern)?;
        self.layout();
        self.continue_lines(|rest| rest.first().is_some_and(|t| t.kind == Kind::Pipe));
        if !self.is("|") {
            return Ok(first);
        }
        let start = self.ast.ty(first).span;
        let mut members = vec![first];
        while self.eat("|") {
            self.skip_lines();
            members.push(self.type_prefix(pattern)?);
            self.layout();
            self.continue_lines(|rest| rest.first().is_some_and(|t| t.kind == Kind::Pipe));
        }
        Ok(self
            .ast
            .add_ty(start.join(self.last), Type::TypeSet(members)))
    }

    pub(in crate::parser) fn type_prefix(&mut self, pattern: bool) -> Result<TypeId> {
        self.layout();
        let start = self.current().span;
        match self.current().kind {
            Kind::Question => {
                self.bump();
                let inner = self.type_prefix(pattern)?;
                Ok(self.ast.add_ty(start.join(self.last), Type::Option(inner)))
            }
            Kind::LBracket => {
                let ty = self.bracket_type(pattern)?;
                Ok(self.ast.add_ty(start.join(self.last), ty))
            }
            _ => self.type_range(pattern),
        }
    }

    /// Depth-0 prescan inside `[...]` to dispatch Map (`:`), Dual-slot SizedArray (`;`),
    /// Empty Array (`[]`), Mode Array (`[mut]T`, `[A]T`), or SizedArray (`[n]T`, `[1..]T`).
    fn bracket_type(&mut self, pattern: bool) -> Result<Type> {
        self.open("[", "]", Layout::List)?;
        self.skip_lines();
        if self.is("]") {
            self.close("]")?;
            return Ok(Type::Array(Storage::default(), self.type_prefix(pattern)?));
        }
        // Depth-0 prescan for `:` (map) or `;` (dual-slot `[mode; len]T`).
        let mut has_colon = false;
        let mut has_semi = false;
        let mut paren_depth = 0usize;
        let mut angle_depth = 0usize;
        let mut look = self.lookahead();
        while let Some(tok) = look.current() {
            if paren_depth == 0 && angle_depth == 0 && tok.kind == Kind::RBracket {
                break;
            }
            match tok.kind {
                Kind::LParen | Kind::LBracket | Kind::LBrace | Kind::DotLBrace => {
                    paren_depth += 1;
                }
                Kind::RParen | Kind::RBracket | Kind::RBrace => {
                    paren_depth = paren_depth.saturating_sub(1);
                }
                Kind::Lt
                    if tok.tight_left
                        && !look.at_glue(Kind::Lt, Kind::Eq)
                        && !look.at_glue(Kind::Lt, Kind::Lt) =>
                {
                    angle_depth += 1;
                }
                Kind::Gt if angle_depth > 0 => angle_depth -= 1,
                Kind::Colon if paren_depth == 0 && angle_depth == 0 => {
                    has_colon = true;
                    break;
                }
                Kind::Semi if paren_depth == 0 && angle_depth == 0 => {
                    has_semi = true;
                    break;
                }
                Kind::Eof => break,
                _ => {}
            }
            look.advance();
        }
        if has_colon {
            let key = self.type_expr(pattern)?;
            self.skip_lines();
            self.require(":")?;
            self.skip_lines();
            let storage = self.type_storage(pattern, false, false)?;
            let value = self.type_expr(pattern)?;
            self.skip_lines();
            self.close("]")?;
            return Ok(Type::Map(key, storage, value));
        }
        if has_semi {
            let storage = self.type_storage(pattern, false, true)?;
            self.skip_lines();
            self.require(";")?;
            self.skip_lines();
            let len = self.array_len(pattern)?;
            self.skip_lines();
            self.close("]")?;
            let elem = self.type_prefix(pattern)?;
            return Ok(Type::SizedArray { storage, len, elem });
        }
        // Single-slot `[X]T`:
        // 1. Access keyword (`mut`, `^mut`, `ref`, `via`, `var` error)
        if matches!(
            self.current().kind,
            Kind::Keyword(Kw::Mut | Kw::Ref | Kw::Via | Kw::Var)
        ) || self.at_shared_mut()
        {
            let storage = self.type_storage(pattern, false, true)?;
            self.skip_lines();
            self.close("]")?;
            return Ok(Type::Array(storage, self.type_prefix(pattern)?));
        }
        // 2. Pattern mode binding (`[let A]T` binds access mode, `[let n]T` binds length, `[_]T` wildcard)
        if pattern && self.is("let") {
            let next_is_value = self.peek_token(1).is_some_and(|tok| {
                matches!(
                    tok.kind,
                    Kind::Ident(IdentKind::Value | IdentKind::Wildcard)
                )
            });
            if next_is_value {
                self.bump();
                let len = if self.eat("_") {
                    ArrayLen::PatternWildcard
                } else {
                    ArrayLen::PatternBinding(self.name(Some(Word::Value), false)?)
                };
                self.skip_lines();
                self.close("]")?;
                let elem = self.type_prefix(pattern)?;
                return Ok(Type::SizedArray {
                    storage: Storage::default(),
                    len,
                    elem,
                });
            }
            let storage = self.type_storage(pattern, false, true)?;
            self.skip_lines();
            self.close("]")?;
            return Ok(Type::Array(storage, self.type_prefix(pattern)?));
        }
        if pattern && self.is("_") && self.next_text() == "]" {
            self.bump();
            self.skip_lines();
            self.close("]")?;
            return Ok(Type::Array(
                Storage {
                    bind_mode: true,
                    ..Storage::default()
                },
                self.type_prefix(pattern)?,
            ));
        }
        // 3. Single Upper path (e.g. `[A]T` mode param, `[Nat]T` range alias, or `[Mod::SIZE]T` constant length).
        // Resolved in `lang-ty` according to the target definition's kind.
        if matches!(self.current().kind, Kind::Ident(IdentKind::Pascal)) {
            let cp = self.checkpoint();
            if let Ok(path) = self.path(Angle::Type, false) {
                self.skip_lines();
                if self.is("]") {
                    self.commit(cp);
                    let has_args = path.segments.iter().any(|s| !s.arguments.is_empty());
                    self.close("]")?;
                    let elem = self.type_prefix(pattern)?;
                    if has_args {
                        let expr = self.ast.add_expr(path.span, Expr::Path(path));
                        return Ok(Type::SizedArray {
                            storage: Storage::default(),
                            len: ArrayLen::Expr(expr),
                            elem,
                        });
                    }
                    return Ok(Type::Array(
                        Storage {
                            mode_path: Some(path),
                            ..Storage::default()
                        },
                        elem,
                    ));
                }
            }
            self.rollback(cp);
        }
        // 4. Sized / range-length array (`[n]T`, `[3]T`, `[1..]T`, `[..=n]T`, `[n + 1]T`)
        let len = self.array_len(pattern)?;
        self.skip_lines();
        self.close("]")?;
        let elem = self.type_prefix(pattern)?;
        Ok(Type::SizedArray {
            storage: Storage::default(),
            len,
            elem,
        })
    }

    fn array_len(&mut self, pattern: bool) -> Result<ArrayLen> {
        if pattern && self.eat("let") {
            return if self.eat("_") {
                Ok(ArrayLen::PatternWildcard)
            } else {
                Ok(ArrayLen::PatternBinding(
                    self.name(Some(Word::Value), false)?,
                ))
            };
        }
        if pattern && self.eat("_") {
            return Ok(ArrayLen::PatternWildcard);
        }
        if self.is("..") || self.is("..=") {
            let start = self.current().span;
            let inclusive = self.bump().text(self.file) == "..=";
            if !inclusive && (self.current().kind == Kind::Newline || !self.starts_range_bound()) {
                return Err(self.error(
                    Code::E0120,
                    start,
                    "bare '..' is not a valid array length range; write '[]T' instead",
                ));
            }
            let end = self.type_static_expr()?;
            return Ok(ArrayLen::Range {
                start: None,
                end: Some(end),
                inclusive,
            });
        }
        let lhs = self.type_static_expr()?;
        if self.is("..") || self.is("..=") {
            let inclusive = self.bump().text(self.file) == "..=";
            let end = if inclusive {
                self.skip_lines();
                Some(self.type_static_expr()?)
            } else if self.current().kind != Kind::Newline && self.starts_range_bound() {
                Some(self.type_static_expr()?)
            } else {
                None
            };
            Ok(ArrayLen::Range {
                start: Some(lhs),
                end,
                inclusive,
            })
        } else {
            Ok(ArrayLen::Expr(lhs))
        }
    }

    fn starts_range_bound(&self) -> bool {
        matches!(
            self.current().kind,
            Kind::Int
                | Kind::Char
                | Kind::Float
                | Kind::Ident(IdentKind::Value | IdentKind::Pascal)
                | Kind::LParen
        ) || (self.at_kind(Kind::Minus)
            && self.peek_token(1).is_some_and(|t| {
                matches!(
                    t.kind,
                    Kind::Int
                        | Kind::Float
                        | Kind::Ident(IdentKind::Value | IdentKind::Pascal)
                        | Kind::LParen
                )
            }))
    }

    fn type_range_bound_lhs(&mut self) -> Result<TypeId> {
        let start = self.current().span;
        if self.current().kind == Kind::Float {
            let lit = self.literal()?;
            let span = start.join(self.last);
            let expr = self.ast.add_expr(span, Expr::Literal(lit));
            return Ok(self.ast.add_ty(span, Type::StaticExpr(expr)));
        }
        if self.is("-")
            && self
                .tokens
                .get(self.pos + 1)
                .is_some_and(|t| t.kind == Kind::Float)
        {
            let minus_tok = self.bump();
            let op = self.owned(minus_tok);
            let lit_start = self.current().span;
            let lit = self.literal()?;
            let val = self
                .ast
                .add_expr(lit_start.join(self.last), Expr::Literal(lit));
            let expr = self
                .ast
                .add_expr(start.join(self.last), Expr::Unary { op, value: val });
            return Ok(self
                .ast
                .add_ty(start.join(self.last), Type::StaticExpr(expr)));
        }
        self.type_postfix(false)
    }

    fn starts_float_range(&self) -> bool {
        if self.current().kind == Kind::Float {
            return self
                .tokens
                .get(self.pos + 1)
                .is_some_and(|t| matches!(t.text(self.file), ".." | "..="));
        }
        if self.is("-")
            && self
                .tokens
                .get(self.pos + 1)
                .is_some_and(|t| t.kind == Kind::Float)
        {
            return self
                .tokens
                .get(self.pos + 2)
                .is_some_and(|t| matches!(t.text(self.file), ".." | "..="));
        }
        false
    }

    fn type_range(&mut self, pattern: bool) -> Result<TypeId> {
        self.layout();
        let start = self.current().span;
        if !pattern && (self.is("..") || self.is("..=")) {
            let inclusive = self.bump().text(self.file) == "..=";
            if !inclusive && (self.current().kind == Kind::Newline || !self.starts_range_bound()) {
                return Err(self.error(
                    Code::E0120,
                    start,
                    "bare '..' is not a valid range type; write 'int' instead",
                ));
            }
            if inclusive {
                self.skip_lines();
            }
            let end_ty = self.type_range_bound_lhs()?;
            let end = self.type_to_static_expr(end_ty)?;
            return Ok(self.ast.add_ty(
                start.join(self.last),
                Type::Range {
                    start: None,
                    end: Some(end),
                    inclusive,
                },
            ));
        }
        let lhs = if !pattern && self.starts_float_range() {
            self.type_range_bound_lhs()?
        } else {
            self.type_postfix(pattern)?
        };
        if pattern || (!self.is("..") && !self.is("..=")) {
            return Ok(lhs);
        }
        let inclusive = self.bump().text(self.file) == "..=";
        let start_expr = self.type_to_static_expr(lhs)?;
        let end = if inclusive {
            self.skip_lines();
            let end_ty = self.type_range_bound_lhs()?;
            Some(self.type_to_static_expr(end_ty)?)
        } else if self.current().kind != Kind::Newline && self.starts_range_bound() {
            let end_ty = self.type_range_bound_lhs()?;
            Some(self.type_to_static_expr(end_ty)?)
        } else {
            None
        };
        Ok(self.ast.add_ty(
            start.join(self.last),
            Type::Range {
                start: Some(start_expr),
                end,
                inclusive,
            },
        ))
    }

    pub(super) fn type_to_static_expr(&mut self, ty_id: TypeId) -> Result<ExprId> {
        let node = self.ast.ty(ty_id).clone();
        match node.value {
            Type::Literal(lit) => Ok(self.ast.add_expr(node.span, Expr::Literal(lit))),
            Type::Named(path) => Ok(self.ast.add_expr(node.span, Expr::Path(path))),
            Type::StaticExpr(expr) => Ok(expr),
            Type::Project { base, field } => {
                let base_expr = self.type_to_static_expr(base)?;
                Ok(self.ast.add_expr(
                    node.span,
                    Expr::Member {
                        base: base_expr,
                        member: field,
                        safe: false,
                    },
                ))
            }
            Type::Raw(base) => {
                let base_expr = self.type_to_static_expr(base)?;
                Ok(self.ast.add_expr(
                    node.span,
                    Expr::Raw {
                        base: base_expr,
                        safe: false,
                    },
                ))
            }
            _ => Err(self.error(
                Code::E0120,
                node.span,
                "range type bound must be an integer literal, path, or parenthesized static expression",
            )),
        }
    }

    fn type_postfix(&mut self, pattern: bool) -> Result<TypeId> {
        self.layout();
        let start = self.current().span;
        let ty = self.type_atom(pattern)?;
        let mut node = self.ast.add_ty(start.join(self.last), ty);
        loop {
            if self.tight_kind(Kind::Dot) {
                self.bump();
                if self.eat_kind(Kind::Ident(IdentKind::Wildcard)) {
                    node = self.ast.add_ty(start.join(self.last), Type::Raw(node));
                } else {
                    let (first, second) = self.members(true)?;
                    let first_end = member_span(&first, self.last);
                    node = self.ast.add_ty(
                        start.join(first_end),
                        Type::Project {
                            base: node,
                            field: first,
                        },
                    );
                    if let Some(second) = second {
                        node = self.ast.add_ty(
                            start.join(self.last),
                            Type::Project {
                                base: node,
                                field: second,
                            },
                        );
                    }
                }
            } else {
                break;
            }
        }
        Ok(node)
    }
}
