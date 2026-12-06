use lang_source::diag::Code;

use crate::{
    lexer::{Kind, Word},
    syntax::{
        ArrayLen, Expr, ExprId, FieldTail, GenericArg, GenericParam, LiteralKind, Mode,
        RefinementPred, Storage, SumVariantPattern, Type, TypeField, TypeId,
    },
};

use super::{Angle, Layout, Parser, Result, expr::ExprContext};

impl Parser<'_> {
    pub(super) fn ty(&mut self) -> Result<TypeId> {
        self.type_expr(false)
    }

    /// Parses trailing `|> RefinementPred` clauses on a slot that accepts both `Type::Refined`
    /// and `guards: Vec<Path>` (parameters, return types, `let` bindings, nominal/opaque types).
    /// Pure `|> Path` chains on an unrefined base remain in `guards`; any chain containing an
    /// inline `(expr)` or range `lo..hi` predicate folds into `Type::Refined` in exact order.
    pub(super) fn parse_guarded_type_slot(
        &mut self,
        base: Option<TypeId>,
    ) -> Result<(Option<TypeId>, Vec<crate::syntax::Path>)> {
        self.nested(|p| {
            p.layout();
            p.continue_lines(|tok| tok == "|>");
            if !p.is("|>") {
                return Ok((base, Vec::new()));
            }
            let first_pipe_span = p.current().span;
            let mut preds = Vec::new();
            while p.eat("|>") {
                p.skip_lines();
                preds.push(p.refinement_pred()?);
                p.layout();
                p.continue_lines(|tok| tok == "|>");
            }
            let all_named = preds
                .iter()
                .all(|pred| matches!(pred, RefinementPred::Named(_)));
            let base_is_refined =
                base.is_some_and(|id| matches!(p.ast.ty(id).value, Type::Refined(..)));
            if all_named && !base_is_refined {
                let paths = preds
                    .into_iter()
                    .filter_map(|pred| match pred {
                        RefinementPred::Named(path) => Some(path),
                        _ => None,
                    })
                    .collect();
                return Ok((base, paths));
            }
            let (final_base, mut merged) = match base {
                Some(id) => (Some(id), Vec::new()),
                None => (None, Vec::new()),
            };
            merged.extend(preds);
            let span = base
                .map(|id| p.ast.ty(id).span)
                .unwrap_or(first_pipe_span)
                .join(p.last);
            let refined = p.ast.add_ty(span, Type::Refined(final_base, merged));
            Ok((Some(refined), Vec::new()))
        })
    }

    /// Parses one or more `|> RefinementPred` clauses without a preceding `: BaseType`,
    /// producing `Type::Refined(None, preds)` whose base type is inferred from the leading pred.
    pub(super) fn guard_only_type(&mut self) -> Result<TypeId> {
        self.nested(|p| {
            p.layout();
            let start = p.current().span;
            let mut preds = Vec::new();
            while p.eat("|>") {
                p.skip_lines();
                preds.push(p.refinement_pred()?);
                p.layout();
                p.continue_lines(|tok| tok == "|>");
            }
            Ok(p.ast.add_ty(start.join(p.last), Type::Refined(None, preds)))
        })
    }

    fn paren_followed_by_range(&self) -> bool {
        let mut depth = 0usize;
        let mut i = self.pos;
        while let Some(tok) = self.tokens.get(i) {
            match tok.text(self.file) {
                "(" => depth += 1,
                ")" => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        return self
                            .tokens
                            .get(i + 1)
                            .is_some_and(|next| matches!(next.text(self.file), ".." | "..="));
                    }
                }
                _ => {}
            }
            i += 1;
        }
        false
    }

    pub(super) fn type_set(&mut self, pattern: bool) -> Result<TypeId> {
        self.type_expr(pattern)
    }

    pub(super) fn type_expr(&mut self, pattern: bool) -> Result<TypeId> {
        self.nested(|p| p.type_refinement(pattern))
    }

    fn type_refinement(&mut self, pattern: bool) -> Result<TypeId> {
        let base = self.type_union(pattern)?;
        if pattern {
            return Ok(base);
        }
        self.layout();
        self.continue_lines(|tok| tok == "|>");
        if !self.is("|>") {
            return Ok(base);
        }
        let start = self.ast.ty(base).span;
        let mut preds = Vec::new();
        while self.eat("|>") {
            self.skip_lines();
            preds.push(self.refinement_pred()?);
            self.layout();
            self.continue_lines(|tok| tok == "|>");
        }
        Ok(self
            .ast
            .add_ty(start.join(self.last), Type::Refined(Some(base), preds)))
    }

    pub(super) fn refinement_pred(&mut self) -> Result<RefinementPred> {
        let start = self.current().span;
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
        if self.is("(") {
            if self.paren_followed_by_range() {
                let lhs = self.type_postfix(false)?;
                return self.finish_range_refinement(start, lhs);
            }
            self.open("(", ")", Layout::List)?;
            self.skip_lines();
            let expr = self.type_static_expr()?;
            self.skip_lines();
            self.close(")")?;
            return Ok(RefinementPred::Expr(expr));
        }
        if matches!(self.current().kind, Kind::Int | Kind::Float) || self.is("-") {
            let lhs = self.type_range_bound_lhs()?;
            return self.finish_range_refinement(start, lhs);
        }
        if matches!(
            self.current().kind,
            Kind::Word(Word::Value | Word::Constant)
        ) {
            let lhs = self.type_postfix(false)?;
            if self.is("..") || self.is("..=") {
                return self.finish_range_refinement(start, lhs);
            }
            if let Type::Named(path) = self.ast.ty(lhs).value.clone() {
                return Ok(RefinementPred::Named(path));
            }
            return self.finish_range_refinement(start, lhs);
        }
        let path = self.path(Angle::Type, false)?;
        if self.is("..") || self.is("..=") {
            let lhs = self.ast.add_ty(path.span, Type::Named(path));
            return self.finish_range_refinement(start, lhs);
        }
        Ok(RefinementPred::Named(path))
    }

    fn finish_range_refinement(
        &mut self,
        start: lang_source::span::Span,
        lhs: TypeId,
    ) -> Result<RefinementPred> {
        if !self.is("..") && !self.is("..=") {
            return Err(self.error(
                Code::E0120,
                self.current().span,
                "expected '..' or '..=' in range refinement",
            ));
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
        Ok(RefinementPred::Range {
            start: Some(start_expr),
            end,
            inclusive,
            span: start.join(self.last),
        })
    }

    pub(super) fn type_union(&mut self, pattern: bool) -> Result<TypeId> {
        let first = self.type_prefix(pattern)?;
        self.layout();
        self.continue_lines(|tok| tok == "|");
        if !self.is("|") {
            return Ok(first);
        }
        let start = self.ast.ty(first).span;
        let mut members = vec![first];
        while self.eat("|") {
            self.skip_lines();
            members.push(self.type_prefix(pattern)?);
            self.layout();
            self.continue_lines(|tok| tok == "|");
        }
        Ok(self
            .ast
            .add_ty(start.join(self.last), Type::TypeSet(members)))
    }

    pub(super) fn type_prefix(&mut self, pattern: bool) -> Result<TypeId> {
        self.layout();
        let start = self.current().span;
        match self.text() {
            "?" | "??" => {
                self.consume_prefix();
                let inner = self.type_prefix(pattern)?;
                Ok(self.ast.add_ty(start.join(self.last), Type::Option(inner)))
            }
            "[" => {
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
        let mut i = self.pos;
        while let Some(tok) = self.tokens.get(i) {
            let txt = tok.text(self.file);
            if paren_depth == 0 && angle_depth == 0 && txt == "]" {
                break;
            }
            match txt {
                "(" | "[" | "{" | ".{" => paren_depth += 1,
                ")" | "]" | "}" => paren_depth = paren_depth.saturating_sub(1),
                "!<" | "<" => angle_depth += 1,
                ">" => angle_depth = angle_depth.saturating_sub(1),
                ">>" => angle_depth = angle_depth.saturating_sub(2),
                ">=" if angle_depth > 0 => angle_depth = angle_depth.saturating_sub(1),
                ":" if paren_depth == 0 && angle_depth == 0 => {
                    has_colon = true;
                    break;
                }
                ";" if paren_depth == 0 && angle_depth == 0 => {
                    has_semi = true;
                    break;
                }
                _ => {}
            }
            i += 1;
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
        if matches!(self.text(), "mut" | "^mut" | "ref" | "via" | "var") {
            let storage = self.type_storage(pattern, false, true)?;
            self.skip_lines();
            self.close("]")?;
            return Ok(Type::Array(storage, self.type_prefix(pattern)?));
        }
        // 2. Pattern mode binding (`[let A]T` binds access mode, `[let n]T` binds length, `[_]T` wildcard)
        if pattern && self.is("let") {
            let next_is_value = self
                .tokens
                .get(self.pos + 1)
                .is_some_and(|tok| matches!(tok.kind, Kind::Word(Word::Value | Word::Wildcard)));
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
        // 3. Single PascalCase path (e.g. `[A]T` mode param or `[Mod::Access]T` or `[Nat]T`)
        // Check if `[path]` ends directly at `]` with no `..`, `..=`, or binary operator.
        // Paths whose final segment is `Word::Constant` (e.g. `[Mod::SIZE]int`) are length expressions.
        if matches!(self.current().kind, Kind::Word(Word::Pascal)) {
            let checkpoint = (self.pos, self.split, self.last, self.delimiters.len());
            if let Ok(path) = self.path(Angle::Type, false) {
                self.skip_lines();
                if self.is("]") {
                    let has_args = path.segments.iter().any(|s| !s.arguments.is_empty());
                    let last_is_pascal = path.segments.last().is_some_and(|s| {
                        crate::lexer::word_kind(&s.name.value) == Some(Word::Pascal)
                    });
                    self.close("]")?;
                    let elem = self.type_prefix(pattern)?;
                    if has_args || !last_is_pascal {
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
            (self.pos, self.split, self.last) = (checkpoint.0, checkpoint.1, checkpoint.2);
            self.delimiters.truncate(checkpoint.3);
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
            Kind::Int | Kind::Float | Kind::Word(Word::Value | Word::Constant | Word::Pascal)
        ) || self.is("(")
            || (self.is("-")
                && self.tokens.get(self.pos + 1).is_some_and(|t| {
                    matches!(
                        t.kind,
                        Kind::Int
                            | Kind::Float
                            | Kind::Word(Word::Value | Word::Constant | Word::Pascal)
                    ) || t.text(self.file) == "("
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

    fn type_to_static_expr(&mut self, ty_id: TypeId) -> Result<ExprId> {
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
                Ok(self.ast.add_expr(node.span, Expr::Raw(base_expr)))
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
        while self.tight(".") || (self.is("::") && self.next_text() == "_") {
            if self.eat("::") {
                self.bump();
                node = self.ast.add_ty(start.join(self.last), Type::Raw(node));
            } else {
                self.bump();
                let field = self.member(true)?;
                node = self
                    .ast
                    .add_ty(start.join(self.last), Type::Project { base: node, field });
            }
        }
        Ok(node)
    }

    fn type_atom(&mut self, pattern: bool) -> Result<Type> {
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
            "fn" if !pattern => {
                self.bump();
                Type::Callable(Box::new(self.signature(false, true, false)?))
            }
            "fn" if pattern => self.callable_pattern(false)?,
            "ctl" if !pattern => {
                self.bump();
                Type::Callable(Box::new(self.signature(false, true, true)?))
            }
            "ctl" if pattern => self.callable_pattern(true)?,
            "type" => self.type_fn_type(pattern)?,
            "<" if !pattern => {
                self.open("<", ">", Layout::List)?;
                let value = self.expression(
                    1,
                    ExprContext {
                        angle: true,
                        ..ExprContext::default()
                    },
                )?;
                self.skip_lines();
                self.close(">")?;
                Type::Unquote(value)
            }
            "!<" => {
                self.open("!<", ">", Layout::List)?;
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
                Kind::Int | Kind::Bool | Kind::RawString | Kind::Bytes | Kind::RawBytes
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

    fn type_fn_type(&mut self, pattern: bool) -> Result<Type> {
        self.bump(); // consume `type`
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

    fn paren_type_or_static_expr(&mut self, pattern: bool) -> Result<Type> {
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
        // Check for type-level tuple comprehension `([S as pat]: Elem)` before `has_expr_op` prescan.
        if !pattern && self.looks_like_mapped_clause(")") {
            let checkpoint = (self.pos, self.split, self.last, self.delimiters.len());
            if let Ok(mut mapped_storage) = self.storage(true) {
                let mut exprs = Vec::new();
                while !self.is("[") && exprs.len() < 2 {
                    if mapped_storage.mode == Mode::Plain {
                        let (m, ms) =
                            self.mode_spanned(&[Mode::Mut, Mode::Shared, Mode::Ref, Mode::Via]);
                        if m != Mode::Plain {
                            mapped_storage.mode = m;
                            mapped_storage.mode_span = ms;
                            continue;
                        }
                    }
                    if matches!(
                        self.current().kind,
                        Kind::Word(Word::Value | Word::Pascal | Word::Constant)
                    ) {
                        if let Ok(expr) = self.mapped_mode_expr() {
                            exprs.push(expr);
                        } else {
                            break;
                        }
                    } else {
                        break;
                    }
                }
                if self.eat("[") {
                    match exprs.as_slice() {
                        [only] => {
                            if mapped_storage.mode_path.is_some() {
                                mapped_storage.slot_path = mapped_storage.mode_path.take();
                            }
                            mapped_storage.access_expr = Some(*only);
                        }
                        [first, second] => {
                            mapped_storage.slot_expr = Some(*first);
                            mapped_storage.access_expr = Some(*second);
                        }
                        _ => {}
                    }
                    let iterable = self.expression(
                        1,
                        ExprContext {
                            stop_at_as: true,
                            allow_range: true,
                            ..ExprContext::default()
                        },
                    )?;
                    self.require("as")?;
                    let pat = self.pattern(false)?;
                    self.require("]")?;
                    self.require(":")?;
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
            }
            (self.pos, self.split, self.last) = (checkpoint.0, checkpoint.1, checkpoint.2);
            self.delimiters.truncate(checkpoint.3);
        }
        // Depth-0 prescan inside `(...)` to distinguish:
        // - Tuple (contains depth-0 `,`)
        // - TypeStaticExpr (contains expr-only op at depth 0, and no `|`, `|>`, `..`, `..=`, `->`)
        // - Grouped TypeExpression
        let mut has_comma = false;
        let mut has_expr_op = false;
        let mut has_type_only = false;
        let mut depth = 0usize;
        let mut i = self.pos;
        let first_pos = self.pos;
        while let Some(tok) = self.tokens.get(i) {
            let txt = tok.text(self.file);
            if depth == 0 && txt == ")" {
                break;
            }
            if depth == 0 {
                match txt {
                    "," => {
                        has_comma = true;
                        break;
                    }
                    "|" | "|>" | ".." | "..=" | "->" | "fn" | "ctl" | "type" | "?" | "??" => {
                        has_type_only = true;
                    }
                    "+" | "*" | "/" | "%" | "<<" | ">>" | "&" | "^" | "==" | "!=" | "<=" | ">="
                    | "&&" | "||" | "!" | "~" => {
                        has_expr_op = true;
                    }
                    "-" => {
                        // Infix `-` or unary `-` before a non-literal (e.g. `(-n)`) is an expression operator;
                        // leading `-1` is a negative int literal.
                        let is_neg_lit = i == first_pos
                            && self.tokens.get(i + 1).is_some_and(|next| {
                                next.kind == Kind::Int || (pattern && next.kind == Kind::Float)
                            });
                        if !is_neg_lit {
                            has_expr_op = true;
                        }
                    }
                    "<" | ">" => {
                        // Distinguish comparison `a < b` from generic args `Foo<T>` / `foo<T, U>(x)`.
                        let prev = (i > first_pos).then(|| self.tokens.get(i - 1)).flatten();
                        let prev_is_pascal =
                            prev.is_some_and(|p| matches!(p.kind, Kind::Word(Word::Pascal)));
                        let prev_is_value =
                            prev.is_some_and(|p| matches!(p.kind, Kind::Word(Word::Value)));
                        if txt == "<" && tok.tight_left && prev_is_pascal {
                            depth += 1;
                            i += 1;
                            continue;
                        }
                        if txt == "<" && tok.tight_left && prev_is_value {
                            // Check if `<...>` closes before `(` or `::` (generic call / path).
                            let mut a_depth = 1usize;
                            let mut j = i + 1;
                            let mut is_generic_call = false;
                            while let Some(t) = self.tokens.get(j) {
                                match t.text(self.file) {
                                    "<" | "!<" => a_depth += 1,
                                    ">" => {
                                        a_depth -= 1;
                                        if a_depth == 0 {
                                            is_generic_call =
                                                self.tokens.get(j + 1).is_some_and(|n| {
                                                    matches!(n.text(self.file), "(" | "::")
                                                });
                                            break;
                                        }
                                    }
                                    ">>" => {
                                        a_depth = a_depth.saturating_sub(2);
                                        if a_depth == 0 {
                                            is_generic_call =
                                                self.tokens.get(j + 1).is_some_and(|n| {
                                                    matches!(n.text(self.file), "(" | "::")
                                                });
                                            break;
                                        }
                                    }
                                    ";" | "}" | ")" => break,
                                    _ => {}
                                }
                                j += 1;
                            }
                            if is_generic_call {
                                has_expr_op = true;
                                depth += 1;
                                i += 1;
                                continue;
                            }
                        }
                        has_expr_op = true;
                    }
                    "(" if i > first_pos && tok.tight_left => {
                        has_expr_op = true;
                    }
                    "[" if i > first_pos && tok.tight_left => {
                        has_expr_op = true;
                    }
                    _ => {}
                }
            }
            match txt {
                "(" | "[" | "{" | ".{" | "!<" => depth += 1,
                ")" | "]" | "}" => depth = depth.saturating_sub(1),
                ">" if depth > 0 => depth -= 1,
                ">>" if depth > 0 => depth = depth.saturating_sub(2),
                _ => {}
            }
            i += 1;
        }
        if !pattern && !has_comma && has_expr_op && !has_type_only {
            let expr = self.type_static_expr()?;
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
                    Code::E0333,
                    p.current().span,
                    "element effect/state belongs on a callable type",
                ));
            }
            Ok((storage_span, storage, ty))
        })?;
        match elements.len() {
            0 => Ok(Type::Unit),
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

    /// Restricted static expression grammar for `(TypeStaticExpr)` and `[TypeStaticExpr]T`.
    /// Forbids top-level `|`, `|>`, `as`, `??`, `=`, blocks, and closures.
    pub(super) fn type_static_expr(&mut self) -> Result<ExprId> {
        self.nested(Self::static_or)
    }

    fn static_or(&mut self) -> Result<ExprId> {
        let mut lhs = self.static_and()?;
        while self.is("||") {
            let tok = self.bump();
            let op = self.owned(tok);
            self.skip_lines();
            let rhs = self.static_and()?;
            let span = self.ast.expr(lhs).span.join(self.ast.expr(rhs).span);
            lhs = self.ast.add_expr(
                span,
                Expr::Binary {
                    op,
                    left: lhs,
                    right: rhs,
                },
            );
        }
        Ok(lhs)
    }

    fn static_and(&mut self) -> Result<ExprId> {
        let mut lhs = self.static_cmp()?;
        while self.is("&&") {
            let tok = self.bump();
            let op = self.owned(tok);
            self.skip_lines();
            let rhs = self.static_cmp()?;
            let span = self.ast.expr(lhs).span.join(self.ast.expr(rhs).span);
            lhs = self.ast.add_expr(
                span,
                Expr::Binary {
                    op,
                    left: lhs,
                    right: rhs,
                },
            );
        }
        Ok(lhs)
    }

    fn static_cmp(&mut self) -> Result<ExprId> {
        let lhs = self.static_bitxor()?;
        if matches!(self.text(), "==" | "!=" | "<" | "<=" | ">" | ">=") {
            let tok = self.bump();
            let op = self.owned(tok);
            self.skip_lines();
            let rhs = self.static_bitxor()?;
            let span = self.ast.expr(lhs).span.join(self.ast.expr(rhs).span);
            Ok(self.ast.add_expr(
                span,
                Expr::Binary {
                    op,
                    left: lhs,
                    right: rhs,
                },
            ))
        } else {
            Ok(lhs)
        }
    }

    pub(super) fn range_bound_expr(&mut self) -> Result<ExprId> {
        self.static_bitxor()
    }

    fn static_bitxor(&mut self) -> Result<ExprId> {
        let mut lhs = self.static_bitand()?;
        while self.is("^") {
            let tok = self.bump();
            let op = self.owned(tok);
            self.skip_lines();
            let rhs = self.static_bitand()?;
            let span = self.ast.expr(lhs).span.join(self.ast.expr(rhs).span);
            lhs = self.ast.add_expr(
                span,
                Expr::Binary {
                    op,
                    left: lhs,
                    right: rhs,
                },
            );
        }
        Ok(lhs)
    }

    fn static_bitand(&mut self) -> Result<ExprId> {
        let mut lhs = self.static_shift()?;
        while self.is("&") {
            let tok = self.bump();
            let op = self.owned(tok);
            self.skip_lines();
            let rhs = self.static_shift()?;
            let span = self.ast.expr(lhs).span.join(self.ast.expr(rhs).span);
            lhs = self.ast.add_expr(
                span,
                Expr::Binary {
                    op,
                    left: lhs,
                    right: rhs,
                },
            );
        }
        Ok(lhs)
    }

    fn static_shift(&mut self) -> Result<ExprId> {
        let mut lhs = self.static_add()?;
        while matches!(self.text(), "<<" | ">>") {
            let tok = self.bump();
            let op = self.owned(tok);
            self.skip_lines();
            let rhs = self.static_add()?;
            let span = self.ast.expr(lhs).span.join(self.ast.expr(rhs).span);
            lhs = self.ast.add_expr(
                span,
                Expr::Binary {
                    op,
                    left: lhs,
                    right: rhs,
                },
            );
        }
        Ok(lhs)
    }

    fn static_add(&mut self) -> Result<ExprId> {
        let mut lhs = self.static_mul()?;
        while matches!(self.text(), "+" | "-") {
            let tok = self.bump();
            let op = self.owned(tok);
            self.skip_lines();
            let rhs = self.static_mul()?;
            let span = self.ast.expr(lhs).span.join(self.ast.expr(rhs).span);
            lhs = self.ast.add_expr(
                span,
                Expr::Binary {
                    op,
                    left: lhs,
                    right: rhs,
                },
            );
        }
        Ok(lhs)
    }

    fn static_mul(&mut self) -> Result<ExprId> {
        let mut lhs = self.static_unary()?;
        while matches!(self.text(), "*" | "/" | "%") {
            let tok = self.bump();
            let op = self.owned(tok);
            self.skip_lines();
            let rhs = self.static_unary()?;
            let span = self.ast.expr(lhs).span.join(self.ast.expr(rhs).span);
            lhs = self.ast.add_expr(
                span,
                Expr::Binary {
                    op,
                    left: lhs,
                    right: rhs,
                },
            );
        }
        Ok(lhs)
    }

    fn static_unary(&mut self) -> Result<ExprId> {
        if matches!(self.text(), "-" | "!" | "~") {
            let tok = self.bump();
            let op = self.owned(tok);
            let value = self.static_unary()?;
            let span = tok.span.join(self.ast.expr(value).span);
            Ok(self.ast.add_expr(span, Expr::Unary { op, value }))
        } else {
            self.static_postfix()
        }
    }

    fn static_postfix(&mut self) -> Result<ExprId> {
        let start = self.current().span;
        let mut expr = self.static_primary()?;
        loop {
            if self.tight("(") {
                self.open("(", ")", Layout::List)?;
                let args = self.list(")", Self::argument)?;
                expr = self
                    .ast
                    .add_expr(start.join(self.last), Expr::Call { callee: expr, args });
            } else if self.tight("[") {
                self.open("[", "]", Layout::List)?;
                let index = self.type_static_expr()?;
                self.skip_lines();
                self.close("]")?;
                expr = self.ast.add_expr(
                    start.join(self.last),
                    Expr::Index {
                        base: expr,
                        index,
                        safe: false,
                    },
                );
            } else if self.tight(".") {
                self.bump();
                let member = self.member(false)?;
                expr = self.ast.add_expr(
                    start.join(self.last),
                    Expr::Member {
                        base: expr,
                        member,
                        safe: false,
                    },
                );
            } else if self.is("::") && self.next_text() == "_" {
                self.bump();
                self.bump();
                expr = self.ast.add_expr(start.join(self.last), Expr::Raw(expr));
            } else {
                break;
            }
        }
        Ok(expr)
    }

    fn static_primary(&mut self) -> Result<ExprId> {
        self.layout();
        let start = self.current().span;
        if self.is("(") {
            self.open("(", ")", Layout::List)?;
            self.skip_lines();
            if self.is(")") {
                self.close(")")?;
                return Ok(self.ast.add_expr(start.join(self.last), Expr::Unit));
            }
            let inner = self.type_static_expr()?;
            self.skip_lines();
            self.close(")")?;
            return Ok(self.ast.add_group(start.join(self.last), inner));
        }
        if self.is("<") {
            self.open("<", ">", Layout::List)?;
            let ty = self.type_expr(false)?;
            self.skip_lines();
            self.close(">")?;
            return Ok(self.ast.add_expr(start.join(self.last), Expr::Quote(ty)));
        }
        if self.is("in") {
            let node = self.in_expr()?;
            return Ok(self.ast.add_expr(start.join(self.last), node));
        }
        if matches!(
            self.current().kind,
            Kind::Int | Kind::Float | Kind::Bool | Kind::RawString | Kind::Bytes | Kind::RawBytes
        ) {
            let lit = self.literal()?;
            return Ok(self.ast.add_expr(start.join(self.last), Expr::Literal(lit)));
        }
        if self.current().kind == Kind::StringStart {
            return self.string();
        }
        let path = self.path(Angle::Expression, false)?;
        let span = path.span;
        Ok(self.ast.add_expr(span, Expr::Path(path)))
    }

    fn nominal_or_sum_pattern(&mut self, outer: Option<crate::syntax::Name>) -> Result<Type> {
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

    fn callable_pattern(&mut self, is_ctl: bool) -> Result<Type> {
        self.bump();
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
        let obligations = self.obligations()?;
        self.continue_lines(|tok| tok == "->");
        self.require("->")?;
        self.skip_lines();
        let (rm, rm_span) = self.mode_spanned(&[Mode::New, Mode::Ref, Mode::Shared]);
        let result_mode = rm_span.map(|_| rm);
        let result = self.type_expr(true)?;
        Ok(Type::CallablePattern {
            is_ctl,
            any_params,
            params,
            obligations,
            result_mode,
            result,
        })
    }

    fn record_type(&mut self, pattern: bool) -> Result<Type> {
        self.open(".{", "}", Layout::List)?;
        self.skip_lines();
        let mut fields = Vec::new();
        let mut tail = None;
        while !self.is("}") {
            if self.eat("..") {
                self.eat("let");
                tail = Some(if matches!(self.current().kind, Kind::Word(Word::Pascal)) {
                    FieldTail::Named(self.name(Some(Word::Pascal), false)?)
                } else {
                    FieldTail::Open
                });
                self.skip_lines();
                self.eat(",");
                self.skip_lines();
                break;
            }
            let attrs = self.attributes()?;
            if !pattern && attrs.is_empty() && fields.is_empty() {
                let checkpoint = (self.pos, self.split, self.last, self.delimiters.len());
                if let Ok(mut mapped_storage) = self.storage(true) {
                    let mut exprs = Vec::new();
                    while !self.is("[") && exprs.len() < 2 {
                        if mapped_storage.mode == Mode::Plain {
                            let (m, ms) =
                                self.mode_spanned(&[Mode::Mut, Mode::Shared, Mode::Ref, Mode::Via]);
                            if m != Mode::Plain {
                                mapped_storage.mode = m;
                                mapped_storage.mode_span = ms;
                                continue;
                            }
                        }
                        if matches!(
                            self.current().kind,
                            Kind::Word(Word::Value | Word::Pascal | Word::Constant)
                        ) {
                            if let Ok(expr) = self.mapped_mode_expr() {
                                exprs.push(expr);
                            } else {
                                break;
                            }
                        } else {
                            break;
                        }
                    }
                    if self.eat("[") {
                        match exprs.as_slice() {
                            [only] => {
                                if mapped_storage.mode_path.is_some() {
                                    mapped_storage.slot_path = mapped_storage.mode_path.take();
                                }
                                mapped_storage.access_expr = Some(*only);
                            }
                            [first, second] => {
                                mapped_storage.slot_expr = Some(*first);
                                mapped_storage.access_expr = Some(*second);
                            }
                            _ => {}
                        }
                        let iterable = self.expression(
                            6,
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
                        let field = self.ty()?;
                        self.skip_lines();
                        self.close("}")?;
                        return Ok(Type::Mapped {
                            storage: mapped_storage,
                            pattern,
                            iterable,
                            field,
                        });
                    }
                }
                (self.pos, self.split, self.last) = (checkpoint.0, checkpoint.1, checkpoint.2);
                self.delimiters.truncate(checkpoint.3);
            }
            let storage = self.type_storage(pattern, true, false)?;
            let name = self.name(Some(Word::Value), false)?;
            let ty = if !pattern && self.is("|>") {
                self.guard_only_type()?
            } else {
                self.require(":")?;
                self.type_expr(pattern)?
            };
            self.skip_lines();
            if matches!(self.text(), "@" | "&") {
                return Err(self.error(
                    Code::E0333,
                    self.current().span,
                    "field effect/state belongs on a callable type",
                ));
            }
            let default = if !pattern && self.eat("=") {
                Some(self.expr()?)
            } else {
                None
            };
            fields.push(TypeField {
                name,
                storage,
                ty,
                default,
                attrs,
            });
            self.skip_lines();
            if !self.eat(",") {
                break;
            }
            self.skip_lines();
        }
        self.close("}")?;
        Ok(Type::Record { fields, tail })
    }

    fn mapped_mode_expr(&mut self) -> Result<ExprId> {
        let start = self.current().span;
        let path = self.path(Angle::Expression, false)?;
        let mut node = self.ast.add_expr(start.join(self.last), Expr::Path(path));
        loop {
            if self.is(".") {
                self.bump();
                let member = self.member(false)?;
                node = self.ast.add_expr(
                    start.join(self.last),
                    Expr::Member {
                        base: node,
                        member,
                        safe: false,
                    },
                );
            } else if self.is("::") && self.next_text() == "_" {
                self.bump();
                self.bump();
                node = self.ast.add_expr(start.join(self.last), Expr::Raw(node));
            } else {
                break;
            }
        }
        Ok(node)
    }

    fn type_storage(
        &mut self,
        pattern: bool,
        record: bool,
        allow_bracket_mode: bool,
    ) -> Result<Storage> {
        if pattern && self.is("let") {
            let checkpoint = (self.pos, self.split, self.last, self.delimiters.len());
            self.bump();
            let parsed = if self.eat("_") {
                Some(None)
            } else if let Ok(path) = self.path(Angle::None, false) {
                Some(Some(path))
            } else {
                None
            };
            if let Some(first_path) = parsed {
                let is_mode = if record {
                    true
                } else if allow_bracket_mode {
                    self.is("]") || self.is(";")
                } else {
                    !matches!(
                        self.text(),
                        "]" | "," | ")" | ">" | "}" | ";" | ":" | "|" | "->" | "."
                    ) && !matches!(self.current().kind, Kind::Newline | Kind::Eof)
                };
                if is_mode {
                    if record && self.is("let") {
                        let cp2 = (self.pos, self.split, self.last, self.delimiters.len());
                        self.bump();
                        let second = if self.eat("_") {
                            Some(None)
                        } else if let Ok(path) = self.path(Angle::None, false) {
                            Some(Some(path))
                        } else {
                            None
                        };
                        if let Some(second_path) = second {
                            return Ok(Storage {
                                slot_path: first_path,
                                mode_path: second_path,
                                bind_slot: true,
                                bind_mode: true,
                                ..Storage::default()
                            });
                        }
                        (self.pos, self.split, self.last) = (cp2.0, cp2.1, cp2.2);
                        self.delimiters.truncate(cp2.3);
                    }
                    return Ok(Storage {
                        mode_path: first_path,
                        bind_mode: true,
                        ..Storage::default()
                    });
                }
            }
            (self.pos, self.split, self.last) = (checkpoint.0, checkpoint.1, checkpoint.2);
            self.delimiters.truncate(checkpoint.3);
            Ok(Storage::default())
        } else if record {
            self.storage(true)
        } else {
            if self.is("var") {
                return Err(self.error(
                    Code::E0356,
                    self.current().span,
                    "array and map elements cannot be var",
                ));
            }
            let (mode, mode_span) =
                self.mode_spanned(&[Mode::Mut, Mode::Ref, Mode::Shared, Mode::Via]);
            let mode_path = if allow_bracket_mode
                && mode == Mode::Plain
                && matches!(self.current().kind, Kind::Word(Word::Pascal))
                && matches!(self.next_text(), "]" | ";" | "::")
            {
                Some(self.path(Angle::None, false)?)
            } else if !allow_bracket_mode
                && mode == Mode::Plain
                && matches!(
                    self.current().kind,
                    Kind::Word(Word::Pascal | Word::Constant)
                )
            {
                let checkpoint = (self.pos, self.split, self.last, self.delimiters.len());
                if let Ok(path) = self.path(Angle::None, false)
                    && !matches!(
                        self.text(),
                        "]" | ","
                            | ")"
                            | ">"
                            | "}"
                            | ";"
                            | ":"
                            | "|"
                            | "|>"
                            | ".."
                            | "..="
                            | "::"
                            | "->"
                            | "."
                            | "<"
                            | "??"
                    )
                    && !matches!(self.current().kind, Kind::Newline | Kind::Eof)
                {
                    Some(path)
                } else {
                    (self.pos, self.split, self.last) = (checkpoint.0, checkpoint.1, checkpoint.2);
                    self.delimiters.truncate(checkpoint.3);
                    None
                }
            } else {
                None
            };
            Ok(Storage {
                variable: false,
                mode,
                mode_path,
                keyword_span: None,
                mode_span,
                ..Storage::default()
            })
        }
    }

    fn type_pattern_path(&mut self) -> Result<crate::syntax::Path> {
        use crate::syntax::{Path, Segment};

        let start = self.current().span;
        let mut segments = Vec::new();
        loop {
            let name = if matches!(self.current().kind, Kind::Word(Word::Primitive)) {
                let token = self.bump();
                self.owned(token)
            } else {
                self.name(Some(Word::Pascal), false)?
            };
            let arguments = if self.is("<") {
                self.open("<", ">", Layout::List)?;
                self.list(">", |p| {
                    if matches!(p.text(), "var" | "mut" | "^mut" | "ref") {
                        return Ok(GenericArg::Mode(p.storage(false)?));
                    }
                    Ok(GenericArg::Type(p.type_expr(true)?))
                })?
            } else {
                Vec::new()
            };
            segments.push(Segment { name, arguments });
            if !self.eat("::") {
                break;
            }
        }
        Ok(Path {
            segments,
            span: start.join(self.last),
        })
    }

    pub(super) fn generic_args(&mut self) -> Result<Vec<GenericArg>> {
        self.open("<", ">", Layout::List)?;
        self.list(">", Self::generic_arg)
    }

    fn generic_arg(&mut self) -> Result<GenericArg> {
        if self.is("@") {
            let start = self.current().span;
            let mut paths = Vec::new();
            while self.eat("@") {
                if self.is("(") && self.current().tight_left {
                    self.open("(", ")", Layout::List)?;
                    self.close(")")?;
                    break;
                }
                let path = self.path(Angle::Type, true)?;
                paths.push(path);
                self.skip_lines();
                if !self.is("@") {
                    break;
                }
            }
            return Ok(GenericArg::Effect(paths, start.join(self.last)));
        }
        if matches!(self.text(), "let" | "var" | "mut" | "^mut" | "ref") {
            return Ok(GenericArg::Mode(self.storage(false)?));
        }
        // A committed argument can be type or expression syntax. A full type ending at
        // the list separator is retained as such; static kind checking resolves names.
        let checkpoint = (self.pos, self.split, self.last, self.delimiters.len());
        if self.is("<") {
            // Distinguish type unquote `<tv>` (`Type::Unquote`) from type quote `<int>` / `<Point>` (`Expr::Quote`).
            let quote_ckpt = (self.pos, self.split, self.last, self.delimiters.len());
            let mut is_type_quote = false;
            if self.open("<", ">", Layout::List).is_ok() {
                self.skip_lines();
                if let Ok(inner_ty) = self.ty() {
                    self.skip_lines();
                    if self.at_end(">")
                        && self.close(">").is_ok()
                        && (self.is(",") || self.is("->") || self.at_end(">"))
                        && !self.is_likely_unquote_expr_type(inner_ty)
                    {
                        is_type_quote = true;
                    }
                }
            }
            (self.pos, self.split, self.last) = (quote_ckpt.0, quote_ckpt.1, quote_ckpt.2);
            self.delimiters.truncate(quote_ckpt.3);
            if !is_type_quote && let Ok(ty) = self.ty() {
                self.skip_lines();
                if self.is(",") || self.is("->") || self.at_end(">") {
                    return Ok(GenericArg::Type(ty));
                }
            }
            (self.pos, self.split, self.last) = (checkpoint.0, checkpoint.1, checkpoint.2);
            self.delimiters.truncate(checkpoint.3);
        } else if !matches!(
            self.current().kind,
            Kind::Word(Word::Value | Word::Constant)
        ) && let Ok(ty) = self.ty()
            && !self.is_likely_value_expr_type(ty)
        {
            self.skip_lines();
            if self.is(",") || self.is("->") || self.at_end(">") {
                return Ok(GenericArg::Type(ty));
            }
        }
        (self.pos, self.split, self.last) = (checkpoint.0, checkpoint.1, checkpoint.2);
        self.delimiters.truncate(checkpoint.3);
        let value = if matches!(self.text(), ".." | "..=") {
            let op_tok = self.bump();
            let inclusive = op_tok.text(self.file) == "..=";
            self.skip_lines();
            let end = self.expression(
                8,
                ExprContext {
                    angle: true,
                    ..ExprContext::default()
                },
            )?;
            self.ast.add_expr(
                op_tok.span.join(self.last),
                Expr::Range {
                    start: None,
                    end: Some(end),
                    inclusive,
                },
            )
        } else {
            self.expression(
                1,
                ExprContext {
                    angle: true,
                    allow_range: true,
                    in_range: true,
                    ..ExprContext::default()
                },
            )?
        };
        Ok(GenericArg::Value(value))
    }

    fn is_likely_unquote_expr_type(&self, id: TypeId) -> bool {
        match &self.ast.ty(id).value {
            Type::StaticExpr(_) => true,
            Type::Named(path) => path.segments.last().is_some_and(|seg| {
                matches!(
                    crate::lexer::word_kind(&seg.name.value),
                    Some(Word::Value | Word::Constant)
                )
            }),
            Type::Project { base, .. } | Type::Raw(base) => self.is_likely_unquote_expr_type(*base),
            _ => false,
        }
    }

    pub(super) fn looks_like_mapped_clause(&self, close: &str) -> bool {
        let mut i = self.pos;
        let mut depth = 0usize;
        let mut bracket_start = None;
        while let Some(tok) = self.tokens.get(i) {
            let txt = tok.text(self.file);
            if depth == 0 && txt == close {
                return false;
            }
            if depth == 0 && txt == "[" && bracket_start.is_none() {
                bracket_start = Some(i);
                depth = 1;
                i += 1;
                continue;
            }
            if bracket_start.is_some() {
                match txt {
                    "(" | "[" | "{" | ".{" => depth += 1,
                    ")" | "]" | "}" => {
                        depth = depth.saturating_sub(1);
                        if depth == 0 && txt == "]" {
                            let mut next = i + 1;
                            while matches!(
                                self.tokens.get(next).map(|t| t.kind),
                                Some(Kind::Newline)
                            ) {
                                next += 1;
                            }
                            return self
                                .tokens
                                .get(next)
                                .is_some_and(|t| t.text(self.file) == ":");
                        }
                    }
                    _ => {}
                }
            } else if matches!(txt, "," | ":" | "->" | ";") {
                return false;
            }
            i += 1;
        }
        false
    }

    fn is_likely_value_expr_type(&self, id: TypeId) -> bool {
        match &self.ast.ty(id).value {
            Type::Literal(_) | Type::StaticExpr(_) | Type::Range { .. } => true,
            Type::MappedTuple { elem, .. } => self.is_likely_value_expr_type(*elem),
            Type::Named(path) => path.segments.last().is_some_and(|seg| {
                matches!(
                    crate::lexer::word_kind(&seg.name.value),
                    Some(Word::Value | Word::Constant)
                )
            }),
            Type::Project { base, .. } => self.is_likely_value_expr_type(*base),
            Type::Tuple(items) => {
                !items.is_empty()
                    && items
                        .iter()
                        .all(|&(_, item)| self.is_likely_value_expr_type(item))
            }
            Type::Map(k, _, v) => {
                self.is_likely_value_expr_type(*k) && self.is_likely_value_expr_type(*v)
            }
            _ => false,
        }
    }

    pub(super) fn generics(&mut self) -> Result<Vec<GenericParam>> {
        if !self.is("<") {
            return Ok(Vec::new());
        }
        self.open("<", ">", Layout::List)?;
        self.list(">", Self::generic_param)
    }

    pub(super) fn generic_param(&mut self) -> Result<GenericParam> {
        if self.eat("@") {
            let name = self.name(Some(Word::Pascal), false)?;
            let direct_only = if self.eat(":") {
                self.require("fn")?;
                true
            } else {
                false
            };
            let default = if self.eat("=") {
                Some(self.generic_arg()?)
            } else {
                None
            };
            return Ok(GenericParam {
                name,
                is_effect: true,
                direct_only,
                bound: Vec::new(),
                guards: Vec::new(),
                default,
            });
        }
        let name = self.name(None, false)?;
        let mut bound = Vec::new();
        let mut guards = Vec::new();
        if self.eat(":") {
            if matches!(self.text(), "@" | "&") {
                return Err(self.error(
                    Code::E0334,
                    self.current().span,
                    "effect or state cannot be a generic bound",
                ));
            }
            loop {
                bound.push(self.type_prefix(false)?);
                self.layout();
                if !self.eat("|") {
                    break;
                }
                self.skip_lines();
            }
        }
        if self.is("|>") {
            let base = (bound.len() == 1).then(|| bound.first().copied()).flatten();
            let (refined, parsed_guards) = self.parse_guarded_type_slot(base)?;
            guards = parsed_guards;
            if let Some(ref_ty) = refined {
                if bound.len() == 1
                    && let Some(slot) = bound.first_mut()
                {
                    *slot = ref_ty;
                } else if bound.is_empty() {
                    bound.push(ref_ty);
                }
            }
        }
        let default = if self.eat("=") {
            Some(self.generic_arg()?)
        } else {
            None
        };
        Ok(GenericParam {
            name,
            is_effect: false,
            direct_only: false,
            bound,
            guards,
            default,
        })
    }
}
