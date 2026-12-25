use lang_source::{diag::Code, span::Span};

use crate::{
    lexer::{IdentKind, Kind, Kw, Word},
    syntax::{
        Expr, ExprId, FieldTail, GenericArg, GenericParam, Mode, StateKind, Storage, Type,
        TypeField, TypeId,
    },
};

use super::super::{
    Angle, Layout, Parser, Result,
    expr::{ExprContext, member_span},
};

impl Parser<'_> {
    pub(super) fn record_type(&mut self, pattern: bool) -> Result<Type> {
        let allow_field_vis = !pattern && self.allow_record_field_vis;
        self.allow_record_field_vis = false;
        self.open(".{", "}", Layout::List)?;
        self.skip_lines();
        let mut fields = Vec::new();
        let mut tail = None;
        while !self.is("}") {
            if self.eat("..") {
                self.eat("let");
                tail = Some(
                    if matches!(self.current().kind, Kind::Ident(IdentKind::Pascal)) {
                        FieldTail::Named(self.name(Some(Word::Pascal), false)?)
                    } else {
                        FieldTail::Open
                    },
                );
                self.skip_lines();
                self.eat(",");
                self.skip_lines();
                break;
            }
            let attrs = self.attributes()?;
            if !pattern && attrs.is_empty() && fields.is_empty() && self.at_in_let_clause() {
                let (_, _, pattern, iterable) = self.parse_in_let_clause(false)?;
                self.skip_lines();
                self.require("->")?;
                self.skip_lines();
                let mapped_storage = self.parse_mapped_record_storage()?;
                self.skip_lines();
                self.open("(", ")", Layout::List)?;
                self.skip_lines();
                let key = self.expr()?;
                self.skip_lines();
                self.close(")")?;
                self.skip_lines();
                self.require(":")?;
                self.skip_lines();
                let field = self.ty()?;
                self.skip_lines();
                self.close("}")?;
                return Ok(Type::Mapped {
                    storage: mapped_storage,
                    pattern,
                    iterable,
                    key,
                    field,
                });
            }
            let vis_span = self.current().span;
            if !pattern && self.is("pub") {
                return Err(self.error(
                    Code::E0120,
                    vis_span,
                    "record fields are transparent by default; omit 'pub'",
                ));
            }
            let visibility = if !pattern && self.eat("sub") {
                crate::syntax::RepVisibility::Sub
            } else if !pattern && self.eat("pkg") {
                crate::syntax::RepVisibility::Package
            } else {
                crate::syntax::RepVisibility::Transparent
            };
            if visibility != crate::syntax::RepVisibility::Transparent && !allow_field_vis {
                return Err(self.error(
                    Code::E0120,
                    vis_span,
                    "field visibility 'sub'/'pkg' is only allowed on root fields of a transparent nominal record type",
                ));
            }
            let storage = self.type_storage(pattern, true, false)?;
            if !pattern && matches!(self.text(), "sub" | "pkg") {
                return Err(self.error(
                    Code::E0120,
                    self.current().span,
                    "write 'sub' or 'pkg' before 'var' or access mode",
                ));
            }
            if self.is("fn") {
                let fn_span = self.current().span;
                if pattern {
                    return Err(self.error(
                        Code::E0120,
                        fn_span,
                        "method field syntax is not supported in record type patterns; use `name: fn(...) -> ...`",
                    ));
                }
                if storage.mode != Mode::Plain
                    || storage.mode_path.is_some()
                    || storage.slot_path.is_some()
                    || (!storage.variable && storage.keyword_span.is_some())
                {
                    return Err(self.error(
                        Code::E0120,
                        storage.mode_span.or(storage.keyword_span).unwrap_or(fn_span),
                        "record `fn` method fields take their access mode from `&up(ref)`, `&up(mut)`, or `&up(^mut)` instead of a leading mode prefix",
                    ));
                }
                self.bump();
                let name = self.name(Some(Word::Value), false)?;
                let mut sig = self.signature_with_method_up(false, true, false, true)?;
                let ty_end = self.last;
                if sig.obligations.open_state {
                    return Err(self.error(
                        Code::E0547,
                        fn_span.join(ty_end),
                        "record `fn` method fields cannot use open `&` or `@&` state clauses; declare explicit `&up(ref)`, `&up(mut)`, or `&up(^mut)`",
                    ));
                }
                let mut field_storage = storage;
                let mut up_count = 0usize;
                for clause in &mut sig.obligations.state {
                    if clause.kind != StateKind::Environment {
                        continue;
                    }
                    up_count += 1;
                    if up_count > 1 {
                        return Err(self.error(
                            Code::E0538,
                            clause.span,
                            "duplicate `&up(...)` clause on record `fn` method field",
                        ));
                    }
                    let [(up_storage, up_path)] = clause.bindings.as_slice() else {
                        return Err(self.error(
                            Code::E0538,
                            clause.span,
                            "record `fn` method field `&up` requires an explicit mode: `&up(ref)`, `&up(mut)`, or `&up(^mut)`",
                        ));
                    };
                    if !up_path.segments.is_empty()
                        || up_storage.variable
                        || !matches!(up_storage.mode, Mode::Ref | Mode::Mut | Mode::Shared)
                    {
                        return Err(self.error(
                            Code::E0538,
                            clause.span,
                            "record `fn` method field `&up(...)` only accepts `&up(ref)`, `&up(mut)`, or `&up(^mut)`",
                        ));
                    }
                    field_storage.mode = up_storage.mode;
                    field_storage.mode_span = up_storage.mode_span.or(Some(clause.span));
                    if matches!(up_storage.mode, Mode::Mut | Mode::Shared) {
                        clause.bindings.clear();
                    }
                }
                self.skip_lines();
                if matches!(self.text(), "@" | "&") {
                    return Err(self.error(
                        Code::E0333,
                        self.current().span,
                        "field effect/state belongs on a callable type",
                    ));
                }
                if self.is("=") {
                    return Err(self.error(
                        Code::E0120,
                        self.current().span,
                        "record `fn` method fields cannot declare default values",
                    ));
                }
                let ty = self
                    .ast
                    .add_ty(fn_span.join(ty_end), Type::Callable(Box::new(sig)));
                fields.push(TypeField {
                    name,
                    visibility,
                    storage: field_storage,
                    ty,
                    default: None,
                    attrs,
                    is_method: true,
                });
                self.skip_lines();
                if !self.eat(",") {
                    break;
                }
                self.skip_lines();
                continue;
            }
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
                visibility,
                storage,
                ty,
                default,
                attrs,
                is_method: false,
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

    pub(super) fn mapped_mode_expr(&mut self) -> Result<ExprId> {
        let start = self.current().span;
        let path = self.path(Angle::Expression, false)?;
        let mut node = self.ast.add_expr(start.join(self.last), Expr::Path(path));
        loop {
            if self.at_kind(Kind::Dot) {
                self.bump();
                if self.eat_kind(Kind::Ident(IdentKind::Wildcard)) {
                    node = self.ast.add_expr(
                        start.join(self.last),
                        Expr::Raw {
                            base: node,
                            safe: false,
                        },
                    );
                } else {
                    let (first, second) = self.members(false)?;
                    let first_end = member_span(&first, self.last);
                    node = self.ast.add_expr(
                        start.join(first_end),
                        Expr::Member {
                            base: node,
                            member: first,
                            safe: false,
                        },
                    );
                    if let Some(second) = second {
                        node = self.ast.add_expr(
                            start.join(self.last),
                            Expr::Member {
                                base: node,
                                member: second,
                                safe: false,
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

    pub(super) fn type_storage(
        &mut self,
        pattern: bool,
        record: bool,
        allow_bracket_mode: bool,
    ) -> Result<Storage> {
        if pattern && self.is("let") {
            let cp = self.checkpoint();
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
                        self.current().kind,
                        Kind::RBracket
                            | Kind::Comma
                            | Kind::RParen
                            | Kind::Gt
                            | Kind::RBrace
                            | Kind::Semi
                            | Kind::Colon
                            | Kind::Pipe
                            | Kind::Arrow
                            | Kind::Dot
                            | Kind::Newline
                            | Kind::Eof
                    )
                };
                if is_mode {
                    if record && self.is("let") {
                        let cp2 = self.checkpoint();
                        self.bump();
                        let second = if self.eat("_") {
                            Some(None)
                        } else if let Ok(path) = self.path(Angle::None, false) {
                            Some(Some(path))
                        } else {
                            None
                        };
                        if let Some(second_path) = second {
                            self.commit(cp2);
                            self.commit(cp);
                            return Ok(Storage {
                                slot_path: first_path,
                                mode_path: second_path,
                                bind_slot: true,
                                bind_mode: true,
                                ..Storage::default()
                            });
                        }
                        self.rollback(cp2);
                    }
                    self.commit(cp);
                    return Ok(Storage {
                        mode_path: first_path,
                        bind_mode: true,
                        ..Storage::default()
                    });
                }
            }
            self.rollback(cp);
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
                && matches!(self.current().kind, Kind::Ident(IdentKind::Pascal))
                && matches!(
                    self.peek_token(1).map(|t| t.kind),
                    Some(Kind::RBracket | Kind::Semi | Kind::ColonColon)
                ) {
                Some(self.path(Angle::None, false)?)
            } else if !allow_bracket_mode
                && mode == Mode::Plain
                && matches!(
                    self.current().kind,
                    Kind::Ident(IdentKind::Pascal | IdentKind::Constant)
                )
            {
                let cp = self.checkpoint();
                if let Ok(path) = self.path(Angle::None, false)
                    && !matches!(
                        self.current().kind,
                        Kind::RBracket
                            | Kind::Comma
                            | Kind::RParen
                            | Kind::Gt
                            | Kind::RBrace
                            | Kind::Semi
                            | Kind::Colon
                            | Kind::Pipe
                            | Kind::PipeGt
                            | Kind::DotDot
                            | Kind::DotDotEq
                            | Kind::ColonColon
                            | Kind::Arrow
                            | Kind::Dot
                            | Kind::Lt
                            | Kind::Newline
                            | Kind::Eof
                    )
                    && !self.at_glue(Kind::Question, Kind::Question)
                {
                    self.commit(cp);
                    Some(path)
                } else {
                    self.rollback(cp);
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

    pub(super) fn type_pattern_path(&mut self) -> Result<crate::syntax::Path> {
        use crate::syntax::{Path, Segment};

        let start = self.current().span;
        let mut segments = Vec::new();
        loop {
            let name = if matches!(self.current().kind, Kind::Primitive(_)) {
                let token = self.bump();
                self.owned(token)
            } else {
                self.name(Some(Word::Pascal), false)?
            };
            let arguments = if self.at_kind(Kind::Lt) {
                self.open("<", ">", Layout::List)?;
                self.list(">", |p| {
                    if matches!(p.current().kind, Kind::Keyword(Kw::Var | Kw::Mut | Kw::Ref))
                        || p.at_shared_mut()
                    {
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

    pub(in crate::parser) fn generic_args(&mut self) -> Result<Vec<GenericArg>> {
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
        if matches!(
            self.current().kind,
            Kind::Keyword(Kw::Let | Kw::Var | Kw::Mut | Kw::Ref)
        ) || self.at_shared_mut()
        {
            return Ok(GenericArg::Mode(self.storage(false)?));
        }
        // A committed argument can be type or expression syntax. A full type ending at
        // the list separator is retained as such; static kind checking resolves names.
        let cp = self.checkpoint();
        if self.at_kind(Kind::Lt) {
            let start_pos = self.pos;
            if let Some((arg, end_pos, end_last)) = self.angled_arg_memo.get(&start_pos).cloned() {
                self.pos = end_pos;
                self.last = end_last;
                self.commit(cp);
                return Ok(arg);
            }
            let start_span = self.current().span;
            // 1. Try parsing `<inner_ty>` as a standalone Quote argument.
            let mut quote_parsed: Option<(TypeId, ExprId, usize, Span)> = None;
            let quote_cp = self.cursor_checkpoint();
            if self.open("<", ">", Layout::List).is_ok() {
                self.skip_lines();
                if let Ok(inner_ty) = self.type_set(false) {
                    self.skip_lines();
                    if self.at_end(">") && self.close(">").is_ok() {
                        let end_span = start_span.join(self.last);
                        let after_pos = self.pos;
                        let after_last = self.last;
                        self.skip_lines();
                        if self.is(",") || self.is("->") || self.at_end(">") {
                            let quote_expr = self.ast.add_expr(end_span, Expr::Quote(inner_ty));
                            quote_parsed = Some((inner_ty, quote_expr, after_pos, after_last));
                        }
                    }
                }
            }
            self.rewind_cursor(quote_cp);

            // Non-ambiguous type syntax (`<int>`, `<1>`, `<.{ ... }>`, `<0..n>`, `<fn() -> int>`, etc.)
            // cannot evaluate to a `Type<U>` expression; emit `GenericArg::Value(Quote)` directly.
            if let Some((inner_ty, quote_expr, end_pos, end_last)) = quote_parsed
                && !self.can_also_be_type_value_expr(inner_ty)
            {
                self.pos = end_pos;
                self.last = end_last;
                self.commit(cp);
                let arg = GenericArg::Value(quote_expr);
                self.angled_arg_memo
                    .insert(start_pos, (arg.clone(), end_pos, end_last));
                return Ok(arg);
            }

            // 2. Try parsing `<inner_expr>` as a standalone `Type::Unquote` argument.
            let mut unquote_parsed: Option<(TypeId, usize, Span)> = None;
            let unq_cp = self.cursor_checkpoint();
            if self.open("<", ">", Layout::List).is_ok()
                && let Ok(inner_expr) = self.expression(
                    1,
                    ExprContext {
                        angle: true,
                        ..ExprContext::default()
                    },
                )
            {
                self.skip_lines();
                if self.at_end(">") && self.close(">").is_ok() {
                    let end_span = start_span.join(self.last);
                    let after_pos = self.pos;
                    let after_last = self.last;
                    self.skip_lines();
                    if self.is(",") || self.is("->") || self.at_end(">") {
                        let unq_ty = self.ast.add_ty(end_span, Type::Unquote(inner_expr));
                        unquote_parsed = Some((unq_ty, after_pos, after_last));
                    }
                }
            }
            self.rewind_cursor(unq_cp);

            match (quote_parsed, unquote_parsed) {
                (Some((_, quote_expr, q_pos, _)), Some((unq_ty, u_pos, u_last)))
                    if q_pos == u_pos =>
                {
                    let span = start_span.join(u_last);
                    self.pos = u_pos;
                    self.last = u_last;
                    self.commit(cp);
                    let arg = GenericArg::Angled {
                        unquote: unq_ty,
                        quote: quote_expr,
                        span,
                    };
                    self.angled_arg_memo
                        .insert(start_pos, (arg.clone(), u_pos, u_last));
                    return Ok(arg);
                }
                (Some((_, quote_expr, q_pos, q_last)), None) => {
                    self.pos = q_pos;
                    self.last = q_last;
                    self.commit(cp);
                    let arg = GenericArg::Value(quote_expr);
                    self.angled_arg_memo
                        .insert(start_pos, (arg.clone(), q_pos, q_last));
                    return Ok(arg);
                }
                (_, Some((unq_ty, u_pos, u_last))) => {
                    self.pos = u_pos;
                    self.last = u_last;
                    self.commit(cp);
                    let arg = GenericArg::Type(unq_ty);
                    self.angled_arg_memo
                        .insert(start_pos, (arg.clone(), u_pos, u_last));
                    return Ok(arg);
                }
                (None, None) => {
                    // Trailing continuation after `>` (e.g. `<tv>.x`, `<tv>._`, `<tv> |> P`, `<tv> | str`, `<int> == <str>`).
                    self.rollback(cp);
                    let ty_cp = self.checkpoint();
                    if let Ok(ty) = self.ty() {
                        self.skip_lines();
                        if self.is(",") || self.is("->") || self.at_end(">") {
                            self.commit(ty_cp);
                            return Ok(GenericArg::Type(ty));
                        }
                    }
                    self.rollback(ty_cp);
                }
            }
        } else if !matches!(
            self.current().kind,
            Kind::Ident(IdentKind::Value | IdentKind::Constant)
        ) && let Ok(ty) = self.ty()
            && !self.is_likely_value_expr_type(ty)
        {
            self.skip_lines();
            if self.is(",") || self.is("->") || self.at_end(">") {
                self.commit(cp);
                return Ok(GenericArg::Type(ty));
            }
            self.rollback(cp);
        } else {
            self.rollback(cp);
        }
        let value = if matches!(self.current().kind, Kind::DotDot | Kind::DotDotEq) {
            let op_tok = self.bump();
            let inclusive = op_tok.kind == Kind::DotDotEq;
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

    /// Reports whether `id` (already parsed inside `<...>`) could also legitimately evaluate
    /// as an expression of type `Type<U>` (e.g. a local/const/path/projection/unquote), requiring
    /// type-directed `GenericArg::Angled` disambiguation rather than an immediate `Expr::Quote`.
    pub(super) fn can_also_be_type_value_expr(&self, id: TypeId) -> bool {
        match &self.ast.ty(id).value {
            Type::StaticExpr(_) | Type::Unquote(_) | Type::Project { .. } | Type::Raw(_) => true,
            Type::Named(path) => !matches!(
                path.segments.as_slice(),
                [seg]
                    if seg.arguments.is_empty()
                        && matches!(
                            seg.name.value.as_str(),
                            "bool" | "int" | "f32" | "f64" | "str" | "bytes" | "never"
                        )
            ),
            _ => false,
        }
    }

    /// Parses optional storage/mode modifiers between `->` and `(key):` in mapped records
    /// `.{ in(let pat, iter) -> [modifiers] (key): Type_or_Expr }`.
    /// `(` is an exact LL(1) delimiter after `ModeModifier`, so no backtracking is required.
    pub(in crate::parser) fn parse_mapped_record_storage(&mut self) -> Result<Storage> {
        let mut storage = Storage::default();
        let has_slot_kw = if self.eat("var") {
            storage.variable = true;
            storage.keyword_span = Some(self.last);
            true
        } else if self.eat("let") {
            storage.keyword_span = Some(self.last);
            true
        } else {
            false
        };
        let (m, ms) = self.mode_spanned(&[Mode::Mut, Mode::Shared, Mode::Ref, Mode::Via]);
        storage.mode = m;
        storage.mode_span = ms;
        if storage.mode != Mode::Plain {
            return Ok(storage);
        }
        if !matches!(
            self.current().kind,
            Kind::Ident(IdentKind::Value | IdentKind::Pascal | IdentKind::Constant)
        ) {
            return Ok(storage);
        }
        let e1_span = self.current().span;
        let e1 = self.mapped_mode_expr()?;
        if self.is(":") {
            return Err(self.error(
                Code::E0120,
                e1_span.join(self.last),
                "mapped record key must be parenthesized as '(key): ...'",
            ));
        }
        if has_slot_kw {
            storage.access_expr = Some(e1);
            return Ok(storage);
        }
        let (m2, ms2) = self.mode_spanned(&[Mode::Mut, Mode::Shared, Mode::Ref, Mode::Via]);
        if m2 != Mode::Plain {
            storage.slot_expr = Some(e1);
            storage.mode = m2;
            storage.mode_span = ms2;
        } else if matches!(
            self.current().kind,
            Kind::Ident(IdentKind::Value | IdentKind::Pascal | IdentKind::Constant)
        ) {
            let e2_span = self.current().span;
            let e2 = self.mapped_mode_expr()?;
            if self.is(":") {
                return Err(self.error(
                    Code::E0120,
                    e2_span.join(self.last),
                    "mapped record key must be parenthesized as '(key): ...'",
                ));
            }
            storage.slot_expr = Some(e1);
            storage.access_expr = Some(e2);
        } else {
            storage.access_expr = Some(e1);
        }
        Ok(storage)
    }

    /// Parses optional storage/mode modifiers right of `->` in `(in(let pat, iter) -> [modifiers] Ty)`,
    /// stopping before the actual element type so invalid tuple storage modifiers reach `E0356`.
    pub(in crate::parser) fn parse_mapped_field_storage(&mut self) -> Result<Storage> {
        let mut storage = Storage::default();
        let let_span = if self.eat("let") {
            Some(self.last)
        } else {
            None
        };
        if self.eat("var") {
            storage.variable = true;
            storage.keyword_span = Some(self.last);
        } else {
            storage.keyword_span = let_span;
        }
        let (m, ms) = self.mode_spanned(&[Mode::Mut, Mode::Shared, Mode::Ref, Mode::Via]);
        storage.mode = m;
        storage.mode_span = ms;

        let mut exprs = Vec::new();
        while exprs.len() < 2 {
            if storage.mode == Mode::Plain {
                let (m2, ms2) = self.mode_spanned(&[Mode::Mut, Mode::Shared, Mode::Ref, Mode::Via]);
                if m2 != Mode::Plain {
                    storage.mode = m2;
                    storage.mode_span = ms2;
                    continue;
                }
            }
            if !matches!(
                self.current().kind,
                Kind::Ident(IdentKind::Value | IdentKind::Pascal | IdentKind::Constant)
            ) {
                break;
            }
            let cp = self.checkpoint();
            if let Ok(expr) = self.mapped_mode_expr() {
                let mut look = self.lookahead();
                look.skip_newlines();
                let is_stop = matches!(
                    look.kind(),
                    None | Some(
                        Kind::RBrace
                            | Kind::RParen
                            | Kind::RBracket
                            | Kind::Comma
                            | Kind::Semi
                            | Kind::Pipe
                            | Kind::PipeGt
                            | Kind::DotDot
                            | Kind::DotDotEq
                            | Kind::Arrow
                            | Kind::Eof
                    )
                ) || (look.kind() == Some(Kind::Question)
                    && look.peek_kind(1) == Some(Kind::Question));
                if !is_stop {
                    self.commit(cp);
                    exprs.push(expr);
                    continue;
                }
            }
            self.rollback(cp);
            break;
        }
        match exprs.as_slice() {
            [only] => {
                storage.access_expr = Some(*only);
            }
            [first, second] => {
                storage.slot_expr = Some(*first);
                storage.access_expr = Some(*second);
            }
            _ => {}
        }
        Ok(storage)
    }

    pub(super) fn is_likely_value_expr_type(&self, id: TypeId) -> bool {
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

    pub(in crate::parser) fn generics(&mut self) -> Result<Vec<GenericParam>> {
        if !self.is("<") {
            return Ok(Vec::new());
        }
        self.open("<", ">", Layout::List)?;
        self.list(">", Self::generic_param)
    }

    pub(in crate::parser) fn generic_param(&mut self) -> Result<GenericParam> {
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
