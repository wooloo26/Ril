use lang_source::diag::Code;

use crate::{
    lexer::{IdentKind, Kind, Kw, Word},
    syntax::{Expr, Literal, LiteralKind, Pattern, PatternField, PatternId, RecordRest, Storage},
};

use super::{Angle, Layout, Parser, Result};

#[derive(Clone, Copy)]
struct PatternContext {
    modified: bool,
    allow_typed: bool,
    allow_range_bind: bool,
}

impl Parser<'_> {
    pub(super) fn pattern(&mut self, modified: bool) -> Result<PatternId> {
        self.pattern_ctx(PatternContext {
            modified,
            allow_typed: false,
            allow_range_bind: false,
        })
    }

    pub(super) fn pattern_for_recur(&mut self) -> Result<PatternId> {
        self.pattern_ctx(PatternContext {
            modified: true,
            allow_typed: true,
            allow_range_bind: true,
        })
    }

    pub(super) fn pattern_for_with(&mut self) -> Result<PatternId> {
        self.pattern_ctx(PatternContext {
            modified: true,
            allow_typed: true,
            allow_range_bind: false,
        })
    }

    pub(super) fn pattern_for_in_let(&mut self, allow_typed: bool) -> Result<PatternId> {
        self.pattern_ctx(PatternContext {
            modified: false,
            allow_typed,
            allow_range_bind: false,
        })
    }

    pub(super) fn lookahead_is_range_pattern(&self) -> bool {
        let mut look = self.lookahead();
        look.skip_newlines();
        let Some(first) = look.current() else {
            return false;
        };
        if matches!(first.kind, Kind::DotDot | Kind::DotDotEq) {
            // Prefix half-open range pattern (`..hi`, `..=hi`), disallowing bare `..`
            look.advance();
            look.skip_newlines();
            return look.current().is_some_and(|t| {
                if first.kind == Kind::DotDot
                    && t.kind == Kind::Ident(IdentKind::Pascal)
                    && look.peek_kind(1) != Some(Kind::ColonColon)
                {
                    return false;
                }
                !matches!(
                    t.kind,
                    Kind::Pipe
                        | Kind::Arrow
                        | Kind::Keyword(Kw::If)
                        | Kind::Eq
                        | Kind::Comma
                        | Kind::Semi
                        | Kind::RParen
                        | Kind::RBracket
                        | Kind::RBrace
                        | Kind::PipeGt
                        | Kind::Colon
                        | Kind::Eof
                )
            });
        }
        if matches!(
            first.kind,
            Kind::Ident(IdentKind::Wildcard)
                | Kind::Lt
                | Kind::LBracket
                | Kind::DotLBrace
                | Kind::Keyword(Kw::Var | Kw::Mut | Kw::Ref | Kw::Via | Kw::Let)
        ) || look.at_glue(Kind::Caret, Kind::Keyword(Kw::Mut))
        {
            return false;
        }
        let mut depth: usize = 0;
        while let Some(tok) = look.current() {
            match tok.kind {
                Kind::Eof => return false,
                Kind::Newline if depth == 0 => return false,
                Kind::LParen | Kind::LBracket | Kind::DotLBrace => depth += 1,
                Kind::RParen | Kind::RBracket | Kind::RBrace => {
                    if depth == 0 {
                        return false;
                    }
                    depth -= 1;
                }
                Kind::DotDot | Kind::DotDotEq if depth == 0 => return true,
                Kind::Pipe
                | Kind::Arrow
                | Kind::Keyword(Kw::If | Kw::As)
                | Kind::Eq
                | Kind::Comma
                | Kind::Semi
                | Kind::PipeGt
                | Kind::Colon
                | Kind::LBrace
                    if depth == 0 =>
                {
                    return false;
                }
                _ => {}
            }
            look.advance();
        }
        false
    }

    fn pattern_ctx(&mut self, ctx: PatternContext) -> Result<PatternId> {
        self.nested(|p| {
            let first = p.pattern_atom_ctx(ctx)?;
            let mut alternatives = Vec::new();
            let alt_ctx = PatternContext {
                allow_range_bind: false,
                ..ctx
            };
            p.layout();
            p.continue_lines(|rest| rest.first().is_some_and(|t| t.kind == Kind::Pipe));
            while p.eat("|") {
                p.skip_lines();
                alternatives.push(p.pattern_atom_ctx(alt_ctx)?);
                p.layout();
                p.continue_lines(|rest| rest.first().is_some_and(|t| t.kind == Kind::Pipe));
            }
            if alternatives.is_empty() {
                return Ok(first);
            }
            alternatives.insert(0, first);
            let span = p.ast.pattern(first).span.join(p.last);
            Ok(p.ast.add_pattern(span, Pattern::Or(alternatives)))
        })
    }

    fn positional_pattern_item(&mut self) -> Result<PatternId> {
        if self.is("..") && !self.lookahead_is_range_pattern() {
            let span = self.bump().span;
            Ok(self.ast.add_pattern(span, Pattern::Rest(None)))
        } else {
            self.pattern(true)
        }
    }

    fn pattern_atom(&mut self, modified: bool) -> Result<PatternId> {
        self.pattern_atom_ctx(PatternContext {
            modified,
            allow_typed: false,
            allow_range_bind: false,
        })
    }

    fn pattern_atom_ctx(&mut self, ctx: PatternContext) -> Result<PatternId> {
        self.layout();
        let start = self.current().span;
        let modified = ctx.modified;
        let allow_typed = ctx.allow_typed;
        if !ctx.allow_range_bind && self.lookahead_is_range_pattern() {
            let kind = if matches!(self.text(), ".." | "..=") {
                let op_tok = self.bump();
                let inclusive = op_tok.text(self.file) == "..=";
                self.skip_lines();
                let end = self.range_bound_expr()?;
                Pattern::Range {
                    start: None,
                    end: Some(end),
                    inclusive,
                }
            } else {
                let lo = self.range_bound_expr()?;
                let op_tok = self.bump();
                let inclusive = op_tok.text(self.file) == "..=";
                let at_end = matches!(
                    self.text(),
                    "|" | "->" | "if" | "=" | "," | ";" | ")" | "]" | "}" | "|>" | ":" | ""
                ) || self.current().kind == Kind::Newline
                    || self.current().kind == Kind::Eof;
                let end = if at_end {
                    if inclusive {
                        return Err(self.error(
                            Code::E0120,
                            op_tok.span,
                            "inclusive range pattern '..=' requires an upper bound",
                        ));
                    }
                    None
                } else {
                    self.skip_lines();
                    Some(self.range_bound_expr()?)
                };
                Pattern::Range {
                    start: Some(lo),
                    end,
                    inclusive,
                }
            };
            let base = self.ast.add_pattern(start.join(self.last), kind);
            if allow_typed && self.eat(":") {
                self.skip_lines();
                let ty = self.ty()?;
                return Ok(self
                    .ast
                    .add_pattern(start.join(self.last), Pattern::Typed { pattern: base, ty }));
            }
            if allow_typed && self.is("|>") {
                let ty = self.guard_only_type()?;
                return Ok(self
                    .ast
                    .add_pattern(start.join(self.last), Pattern::Typed { pattern: base, ty }));
            }
            return Ok(base);
        }
        let kind = match self.text() {
            "macro" if matches!(self.next_text(), "(" | "{") => {
                Pattern::Macro(self.macro_expression()?)
            }
            "quote" if self.template_patterns && matches!(self.next_text(), "{" | "(") => {
                Pattern::Macro(self.macro_expression()?)
            }
            "_" => {
                self.bump();
                Pattern::Wildcard
            }
            "<" => {
                self.open("<", ">", Layout::List)?;
                let ty = self.type_set(true)?;
                self.skip_lines();
                self.close(">")?;
                Pattern::Type(ty)
            }
            "(" => {
                self.open("(", ")", Layout::List)?;
                let mut children = self.list(")", Self::positional_pattern_item)?;
                match children.len() {
                    0 => Pattern::Unit,
                    1 if children.first().is_some_and(|&id| {
                        !matches!(self.ast.pattern(id).value, Pattern::Rest(_))
                    }) =>
                    {
                        let id = children
                            .pop()
                            .unwrap_or_else(|| lang_source::ice!("missing grouped pattern"));
                        self.ast.pattern(id).value.clone()
                    }
                    _ => Pattern::Tuple(children),
                }
            }
            "[" | "str"
                if self.is("[")
                    || self
                        .tokens
                        .get(self.pos + 1)
                        .is_some_and(|tok| tok.tight_left && tok.text(self.file) == "[") =>
            {
                let text = self.eat("str");
                self.open("[", "]", Layout::List)?;
                let elements = self.list("]", |p| {
                    if p.eat("..") {
                        let start = p.last;
                        let name = (p.current().kind == Kind::Ident(IdentKind::Value))
                            .then(|| p.name(Some(Word::Value), false))
                            .transpose()?;
                        Ok(p.ast.add_pattern(start.join(p.last), Pattern::Rest(name)))
                    } else {
                        p.pattern(true)
                    }
                })?;
                Pattern::Slice { text, elements }
            }
            ".{" => self.record_pattern()?,
            _ if modified
                && (matches!(
                    self.current().kind,
                    Kind::Keyword(Kw::Var | Kw::Mut | Kw::Ref | Kw::Via)
                ) || self.at_shared_mut()) =>
            {
                let storage = self.storage(false)?;
                Pattern::Binding(storage, self.name(Some(Word::Value), false)?)
            }
            _ => match self.current().kind {
                Kind::Ident(IdentKind::Pascal) => {
                    let path = self.path(Angle::Type, false)?;
                    if self.is("::") && self.next_text() == "(" {
                        if !self.tight("::") {
                            return Err(self.error(
                                Code::E0120,
                                self.current().span,
                                "nominal wrap pattern requires tightly attached '::('",
                            ));
                        }
                        self.bump();
                        if !self.tight("(") {
                            return Err(self.error(
                                Code::E0120,
                                self.current().span,
                                "nominal wrap pattern requires tightly attached '::('",
                            ));
                        }
                        self.open("(", ")", Layout::List)?;
                        Pattern::Wrap(path, self.list(")", Self::positional_pattern_item)?)
                    } else if self.is("::") && self.next_text() == "[" {
                        if !self.tight("::") {
                            return Err(self.error(
                                Code::E0120,
                                self.current().span,
                                "dynamic variant pattern requires tightly attached '::['",
                            ));
                        }
                        self.bump();
                        if !self.tight("[") {
                            return Err(self.error(
                                Code::E0120,
                                self.current().span,
                                "dynamic variant pattern requires tightly attached '::['",
                            ));
                        }
                        self.open("[", "]", Layout::List)?;
                        let tag = self.expr()?;
                        self.skip_lines();
                        self.close("]")?;
                        let payload = if self.tight("(") {
                            let lp_span = self.open("(", ")", Layout::List)?;
                            let mut items = self.list(")", Self::positional_pattern_item)?;
                            if items.len() > 1 {
                                return Err(self.error(
                                    Code::E0120,
                                    lp_span.join(self.last),
                                    "dynamic variant pattern takes a single canonical payload pattern matching 'T.[tag]'",
                                ));
                            }
                            Some(items.pop().unwrap_or_else(|| {
                                self.ast.add_pattern(lp_span.join(self.last), Pattern::Unit)
                            }))
                        } else {
                            None
                        };
                        Pattern::DynamicConstructor { path, tag, payload }
                    } else if self.tight("(") {
                        self.open("(", ")", Layout::List)?;
                        Pattern::Constructor(
                            path,
                            Some(self.list(")", Self::positional_pattern_item)?),
                        )
                    } else if self.tight(".{") {
                        return Err(self.error(
                            Code::E0120,
                            self.current().span,
                            "record patterns do not use 'Type.{ ... }'; write 'Type::(.{ ... })' for nominal types or '.{ ... }' for records",
                        ));
                    } else if self.eat("as") {
                        let ty = self.ast.add_ty(path.span, crate::syntax::Type::Named(path));
                        let binding = self.nested(|p| p.pattern_atom(true))?;
                        Pattern::Subset { ty, binding }
                    } else {
                        Pattern::Constructor(path, None)
                    }
                }
                Kind::Ident(IdentKind::Value) => {
                    let first = self.name(Some(Word::Value), false)?;
                    if ctx.allow_range_bind && matches!(self.text(), ".." | "..=") {
                        let inclusive = self.bump().text(self.file) == "..=";
                        let hi = self.name(Some(Word::Value), false)?;
                        Pattern::RangeBind {
                            lo: first,
                            hi,
                            inclusive,
                        }
                    } else {
                        Pattern::Binding(Storage::default(), first)
                    }
                }
                Kind::StringStart => {
                    let expression = self.string()?;
                    match &self.ast.expr(expression).value {
                        Expr::Literal(text) => Pattern::Literal(text.clone()),
                        _ => {
                            return Err(self.error(
                                Code::E0349,
                                start,
                                "interpolation is not a literal pattern",
                            ));
                        }
                    }
                }
                _ if self.is("-")
                    || matches!(
                        self.current().kind,
                        Kind::Int
                            | Kind::Char
                            | Kind::Float
                            | Kind::Bool
                            | Kind::RawString
                            | Kind::Bytes
                            | Kind::RawBytes
                    ) =>
                {
                    Pattern::Literal(self.pattern_literal()?)
                }
                Kind::Keyword(_) | Kind::Primitive(_) => {
                    self.name(Some(Word::Value), false)?;
                    lang_source::ice!("accepted a reserved binding name");
                }
                _ => return Err(self.unexpected("expected pattern")),
            },
        };
        let base = self.ast.add_pattern(start.join(self.last), kind);
        if allow_typed && self.eat(":") {
            self.skip_lines();
            let ty = self.ty()?;
            return Ok(self
                .ast
                .add_pattern(start.join(self.last), Pattern::Typed { pattern: base, ty }));
        }
        if allow_typed && self.is("|>") {
            let ty = self.guard_only_type()?;
            return Ok(self
                .ast
                .add_pattern(start.join(self.last), Pattern::Typed { pattern: base, ty }));
        }
        Ok(base)
    }

    fn pattern_literal(&mut self) -> Result<Literal> {
        let minus = self.eat("-");
        let mut value = self.literal()?;
        if minus {
            if !matches!(value.kind, LiteralKind::Int | LiteralKind::F64) {
                return Err(self.unexpected("minus in pattern must precede a number"));
            }
            value.text.insert(0, '-');
        }
        Ok(value)
    }

    fn record_pattern(&mut self) -> Result<Pattern> {
        self.open(".{", "}", Layout::List)?;
        self.skip_lines();
        let mut fields = Vec::new();
        let mut rest = RecordRest::None;
        while !self.is("}") {
            if self.eat("..") {
                rest = if self.current().kind == Kind::Ident(IdentKind::Value) {
                    RecordRest::Bind(self.name(Some(Word::Value), false)?)
                } else {
                    RecordRest::Ignore
                };
                self.skip_lines();
                self.eat(",");
                self.skip_lines();
                break;
            }
            let storage = self.storage(false)?;
            let name = self.name(Some(Word::Value), false)?;
            self.skip_lines();
            let pattern = if self.eat(":") {
                Some(self.pattern(true)?)
            } else {
                None
            };
            fields.push(PatternField {
                name,
                storage,
                pattern,
            });
            self.skip_lines();
            if !self.eat(",") {
                break;
            }
            self.skip_lines();
        }
        self.close("}")?;
        Ok(Pattern::Record { fields, rest })
    }
}
