use lang_source::diag::Code;

use crate::{
    lexer::{Kind, Word},
    syntax::{Expr, Literal, LiteralKind, Pattern, PatternField, PatternId, Storage},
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
            allow_typed: modified,
            allow_range_bind: false,
        })
    }

    pub(super) fn pattern_typed(&mut self, modified: bool) -> Result<PatternId> {
        self.pattern_ctx(PatternContext {
            modified,
            allow_typed: true,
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

    pub(super) fn lookahead_is_range_pattern(&self) -> bool {
        let mut idx = self.pos;
        while let Some(tok) = self.tokens.get(idx) {
            if tok.kind == Kind::Newline {
                idx += 1;
            } else {
                break;
            }
        }
        let Some(first) = self.tokens.get(idx) else {
            return false;
        };
        let first_text = first.text(self.file);
        if matches!(first_text, ".." | "..=") {
            // Prefix half-open range pattern (`..hi`, `..=hi`), disallowing bare `..`
            let mut next = idx + 1;
            while let Some(t) = self.tokens.get(next) {
                if t.kind == Kind::Newline {
                    next += 1;
                } else {
                    break;
                }
            }
            return self.tokens.get(next).is_some_and(|t| {
                if first_text == ".."
                    && t.kind == Kind::Word(Word::Pascal)
                    && !self
                        .tokens
                        .get(next + 1)
                        .is_some_and(|n| n.text(self.file) == "::")
                {
                    return false;
                }
                !matches!(
                    t.text(self.file),
                    "|" | "->" | "if" | "=" | "," | ";" | ")" | "]" | "}" | "|>" | ":" | ""
                )
            });
        }
        if matches!(
            first_text,
            "_" | "<" | "[" | ".{" | "var" | "mut" | "^mut" | "ref" | "via" | "let"
        ) {
            return false;
        }
        let mut depth: usize = 0;
        let mut cur = idx;
        while let Some(tok) = self.tokens.get(cur) {
            let text = tok.text(self.file);
            match tok.kind {
                Kind::Eof => return false,
                Kind::Newline if depth == 0 => return false,
                _ => {}
            }
            match text {
                "(" | "[" | ".{" => depth += 1,
                ")" | "]" | "}" => {
                    if depth == 0 {
                        return false;
                    }
                    depth -= 1;
                }
                ".." | "..=" if depth == 0 => return true,
                "|" | "->" | "if" | "=" | "," | ";" | "|>" | ":" | "as" | "{" if depth == 0 => {
                    return false;
                }
                _ => {}
            }
            cur += 1;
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
            while p.eat("|") {
                p.skip_lines();
                alternatives.push(p.pattern_atom_ctx(alt_ctx)?);
            }
            if alternatives.is_empty() {
                return Ok(first);
            }
            alternatives.insert(0, first);
            let span = p.ast.pattern(first).span.join(p.last);
            Ok(p.ast.add_pattern(span, Pattern::Or(alternatives)))
        })
    }

    fn pattern_atom(&mut self, modified: bool) -> Result<PatternId> {
        self.pattern_atom_ctx(PatternContext {
            modified,
            allow_typed: modified,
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
                let mut children = self.list(")", |p| p.pattern(true))?;
                match children.len() {
                    0 => Pattern::Unit,
                    1 => {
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
                        let name = (p.current().kind == Kind::Word(Word::Value))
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
            "var" | "mut" | "^mut" | "ref" | "via" if modified => {
                let storage = self.storage(false)?;
                Pattern::Binding(storage, self.name(Some(Word::Value), false)?)
            }
            _ => match self.current().kind {
                Kind::Word(Word::Pascal) => {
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
                        Pattern::Wrap(path, self.list(")", |p| p.pattern(true))?)
                    } else if self.tight("(") {
                        self.open("(", ")", Layout::List)?;
                        Pattern::Constructor(path, Some(self.list(")", |p| p.pattern(true))?))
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
                Kind::Word(Word::Constant) => {
                    return Err(self.error(
                        Code::E0103,
                        start,
                        "uppercase constant cannot bind in a pattern",
                    ));
                }
                Kind::Word(Word::Value) => {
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
                            | Kind::Float
                            | Kind::Bool
                            | Kind::RawString
                            | Kind::Bytes
                            | Kind::RawBytes
                    ) =>
                {
                    Pattern::Literal(self.pattern_literal()?)
                }
                Kind::Word(Word::Keyword | Word::Primitive) => {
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
        let mut rest = false;
        while !self.is("}") {
            if self.eat("..") {
                rest = true;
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
