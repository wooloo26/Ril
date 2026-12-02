use lang_source::diag::Code;

use crate::{
    lexer::{Kind, Word},
    syntax::{
        Expr, ExprId, FieldTail, GenericArg, GenericParam, LiteralKind, Mode, Storage,
        SumVariantPattern, Type, TypeField, TypeId,
    },
};

use super::{Angle, Layout, Parser, Result, expr::ExprContext};

impl Parser<'_> {
    pub(super) fn ty(&mut self) -> Result<TypeId> {
        self.type_expr(false)
    }

    pub(super) fn type_set(&mut self, pattern: bool) -> Result<TypeId> {
        let first = self.type_expr(pattern)?;
        self.layout();
        self.continue_lines(|tok| tok == "|");
        if !self.is("|") {
            return Ok(first);
        }
        let start = self.ast.ty(first).span;
        let mut members = vec![first];
        while self.eat("|") {
            self.skip_lines();
            members.push(self.type_expr(pattern)?);
            self.layout();
            self.continue_lines(|tok| tok == "|");
        }
        Ok(self
            .ast
            .add_ty(start.join(self.last), Type::TypeSet(members)))
    }

    pub(super) fn type_expr(&mut self, pattern: bool) -> Result<TypeId> {
        self.nested(|p| p.type_inner(pattern))
    }

    fn type_inner(&mut self, pattern: bool) -> Result<TypeId> {
        self.layout();
        let start = self.current().span;
        if !pattern
            && matches!(
                self.current().kind,
                Kind::Int
                    | Kind::Float
                    | Kind::StringStart
                    | Kind::RawString
                    | Kind::Bytes
                    | Kind::RawBytes
            )
        {
            return Err(self.error(Code::E0318, start, "literal is not a data type"));
        }
        let ty = match self.text() {
            "?" | "??" => {
                self.consume_prefix();
                Type::Option(self.type_expr(pattern)?)
            }
            "typeof" if !pattern => {
                self.bump();
                Type::TypeOf(self.unary(self.delimiters.last().is_some_and(|d| d.close == ">"))?)
            }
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
            "(" => {
                self.open("(", ")", Layout::List)?;
                self.skip_lines();
                if pattern && self.eat("..") {
                    self.skip_lines();
                    self.close(")")?;
                    Type::TupleAny
                } else {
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
                        0 => Type::Unit,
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
                            self.ast.ty(only).value.clone()
                        }
                        _ => Type::Tuple(
                            elements
                                .into_iter()
                                .map(|(_, storage, ty)| (storage, ty))
                                .collect(),
                        ),
                    }
                }
            }
            "[" => {
                self.open("[", "]", Layout::List)?;
                self.skip_lines();
                let mode = self.type_storage(pattern, false, true)?;
                self.skip_lines();
                if self.is("]") {
                    self.close("]")?;
                    Type::Array(mode, self.type_expr(pattern)?)
                } else {
                    let key = self.type_expr(pattern)?;
                    self.skip_lines();
                    self.require(":")?;
                    self.skip_lines();
                    let storage = self.type_storage(pattern, false, false)?;
                    let value = self.type_expr(pattern)?;
                    self.skip_lines();
                    self.close("]")?;
                    Type::Map(key, storage, value)
                }
            }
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
            "-" if pattern => {
                self.bump();
                let mut literal = self.literal()?;
                literal.text.insert(0, '-');
                Type::PatternLiteral(literal)
            }
            _ if pattern
                && matches!(
                    self.current().kind,
                    Kind::Int | Kind::Float | Kind::RawString | Kind::Bytes | Kind::RawBytes
                ) =>
            {
                Type::PatternLiteral(self.literal()?)
            }
            "true" | "false" if pattern => Type::PatternLiteral(self.literal()?),
            _ if pattern && self.current().kind == Kind::StringStart => {
                let expr = self.string()?;
                let text = match &self.ast.expr(expr).value {
                    crate::syntax::Expr::Literal(literal) => literal.text.clone(),
                    _ => return Err(self.unexpected("interpolated string in type pattern")),
                };
                Type::PatternLiteral(crate::syntax::Literal {
                    text,
                    kind: LiteralKind::String,
                })
            }
            _ if pattern => Type::Named(self.type_pattern_path()?),
            _ => Type::Named(self.path(Angle::Type, true)?),
        };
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
                                for_iterable: true,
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
            self.require(":")?;
            let ty = self.type_expr(pattern)?;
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
                    self.is("]")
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
                && matches!(
                    self.current().kind,
                    Kind::Word(Word::Pascal | Word::Constant)
                )
                && matches!(self.next_text(), "]" | "::")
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
                        "]" | "," | ")" | ">" | "}" | ";" | ":" | "|" | "->" | "." | "<"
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
        if !self.is("<")
            && !matches!(
                self.current().kind,
                Kind::Word(Word::Value | Word::Constant)
            )
            && let Ok(ty) = self.ty()
            && !self.is_likely_value_expr_type(ty)
        {
            self.skip_lines();
            if self.is(",") || self.is("->") || self.at_end(">") {
                return Ok(GenericArg::Type(ty));
            }
        }
        (self.pos, self.split, self.last) = (checkpoint.0, checkpoint.1, checkpoint.2);
        self.delimiters.truncate(checkpoint.3);
        let value = self.expression(
            1,
            ExprContext {
                angle: true,
                ..ExprContext::default()
            },
        )?;
        Ok(GenericArg::Value(value))
    }

    fn is_likely_value_expr_type(&self, id: TypeId) -> bool {
        match &self.ast.ty(id).value {
            Type::Named(path) => path.segments.last().is_some_and(|seg| {
                seg.name.value.starts_with(|c: char| c.is_ascii_lowercase())
                    && !crate::lexer::PRIMITIVES.contains(&seg.name.value.as_str())
            }),
            Type::Project { base, field } => {
                !matches!(field, crate::syntax::Member::Computed(_))
                    || self.is_likely_value_expr_type(*base)
            }
            Type::Tuple(items) => items
                .iter()
                .any(|&(_, item)| self.is_likely_value_expr_type(item)),
            Type::Map(k, _, v) => {
                self.is_likely_value_expr_type(*k) || self.is_likely_value_expr_type(*v)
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
                bound.push(self.ty()?);
                self.layout();
                if !self.eat("|") {
                    break;
                }
                self.skip_lines();
            }
        }
        while self.eat("|>") {
            self.skip_lines();
            guards.push(self.path(Angle::Type, false)?);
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
