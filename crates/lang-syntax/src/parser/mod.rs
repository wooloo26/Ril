const MAX_DEPTH: usize = 96;

mod decl;
mod expr;
mod macros;
mod pattern;
mod types;

use lang_source::{
    diag::{Code, Diagnostic},
    span::{SourceFile, Span},
};

use crate::{
    lexer::{IdentKind, Kind, Kw, Token, Word},
    syntax::{Ast, AstLen, Mode, Name, Path, Segment, Spanned, Storage},
};

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum FileKind {
    Module,
    Interface,
    Executable,
    Snippet,
}

/// Token-level detection of whether a source file defines a top-level ordinary `fn main`.
///
/// Uses strongly-typed [`Kind`] so comments, string literals, nested blocks, callable types
/// (`fn(...) -> ...`), and `meta fn main` (including inside signature `where`) are never
/// confused with a top-level `fn main`.
pub fn infer_file_kind(source: &SourceFile, tokens: &[Token]) -> FileKind {
    let mut brace_depth = 0usize;
    let mut paren_depth = 0usize;
    let mut prev_was_meta = false;
    for (i, &tok) in tokens.iter().enumerate() {
        let at_top = brace_depth == 0 && paren_depth == 0;
        match tok.kind {
            Kind::LParen | Kind::LBracket => {
                paren_depth += 1;
                prev_was_meta = false;
            }
            Kind::RParen | Kind::RBracket => {
                paren_depth = paren_depth.saturating_sub(1);
                prev_was_meta = false;
            }
            Kind::LBrace | Kind::DotLBrace => {
                brace_depth += 1;
                prev_was_meta = false;
            }
            Kind::RBrace => {
                brace_depth = brace_depth.saturating_sub(1);
                prev_was_meta = false;
            }
            Kind::Keyword(
                Kw::Macro | Kw::Quote | Kw::Meta | Kw::With | Kw::Mut | Kw::Ref | Kw::Type,
            )
            | Kind::Caret
                if at_top =>
            {
                prev_was_meta = true;
            }
            Kind::Keyword(Kw::Fn) if at_top && !prev_was_meta => {
                if tokens.get(i + 1).is_some_and(|next| {
                    next.kind == Kind::Ident(IdentKind::Value) && next.text(source) == "main"
                }) {
                    return FileKind::Executable;
                }
                prev_was_meta = false;
            }
            _ => {
                prev_was_meta = false;
            }
        }
    }
    FileKind::Module
}

#[derive(Clone, Debug)]
pub struct ParseOutput {
    pub ast: Ast,
    pub diagnostics: Vec<Diagnostic>,
}

pub use macros::{parse_template_pattern, parse_template_slot};

fn new_parser<'a>(file: &'a SourceFile, tokens: &'a [Token], kind: FileKind) -> Parser<'a> {
    Parser {
        file,
        tokens,
        pos: 0,
        ast: Ast::default(),
        delimiters: Vec::new(),
        last: file.span(0, 0),
        kind,
        depth: 0,
        recover: false,
        template_patterns: false,
        fragment_scopes: Default::default(),
        allow_record_field_vis: false,
        angles: AngleState::default(),
        diagnostics: Vec::new(),
    }
}

pub fn parse(file: &SourceFile, tokens: &[Token], kind: FileKind) -> Result<Ast> {
    parse_expanded(file, tokens, kind, Default::default())
}

/// Copied declarations retain the structural namespace of their source
/// module, even if the consumer has its own module named Macro.
pub fn parse_expanded(
    file: &SourceFile,
    tokens: &[Token],
    kind: FileKind,
    fragment_modules: std::collections::BTreeMap<usize, bool>,
) -> Result<Ast> {
    let mut parser = new_parser(file, tokens, kind);
    parser.ast.fragment_modules = fragment_modules;
    parser.ast.items = parser.sequence(
        None,
        if kind == FileKind::Snippet {
            decl::Context::Snippet
        } else {
            decl::Context::Module
        },
    )?;
    Ok(parser.ast)
}

/// Parse the static computation of a macro. Its match patterns admit
/// balanced domain templates. Ordinary match expressions accept only
/// pattern-producing invocations at those positions.
pub fn parse_macro_computation(file: &SourceFile, tokens: &[Token]) -> Result<Ast> {
    let mut parser = new_parser(file, tokens, FileKind::Snippet);
    parser.template_patterns = true;
    parser.ast.items = parser.sequence(None, decl::Context::Snippet)?;
    Ok(parser.ast)
}

/// Inspect the host grammar of a retained definition or template without
/// interpreting the token groups supplied to other domain macros.
pub fn parse_macro_group(
    file: &SourceFile,
    group: &crate::macro_syntax::TokenGroup,
) -> Result<Ast> {
    // An insertion's brackets delimit its computation. Treating them as
    // a list literal changes how the contained expression is parsed.
    let insertion = group.open.kind == Kind::LBracket;
    let mut tokens = Vec::new();
    if !insertion {
        tokens.push(group.open);
    }
    for child in &group.content {
        child.flatten_into(&mut tokens);
    }
    if !insertion {
        tokens.push(group.close);
    }
    tokens.push(Token {
        kind: Kind::Eof,
        span: Span::new(file.id(), group.close.span.end, group.close.span.end),
        tight_left: false,
    });
    parse_macro_computation(file, &tokens)
}

/// Visit host syntax from the outside in. Package scanning, interface
/// publication and source tools must agree about retained template groups.
pub fn visit_macro_syntax(source: &SourceFile, root: &Ast, mut visit: impl FnMut(&Ast, &[Span])) {
    use crate::{
        macro_syntax::MacroExpression,
        syntax::{Expr, StmtKind},
    };
    let mut inspect = |tree: &Ast, pending: &mut Vec<Ast>| {
        let opaque = opaque_macro_inputs(tree);
        visit(tree, &opaque);
        let visible = |span: Span| {
            !opaque
                .iter()
                .any(|range| range.start <= span.start && span.end <= range.end)
        };
        let definitions = tree.statements().filter_map(|node| {
            let StmtKind::Macro(definition) = &node.value.kind else {
                return None;
            };
            visible(node.span).then_some(&definition.body)
        });
        let groups = tree.expressions().filter_map(|node| {
            let Expr::Macro(expression) = &node.value else {
                return None;
            };
            let (MacroExpression::Template(group) | MacroExpression::Splice(group)) =
                expression.as_ref()
            else {
                return None;
            };
            visible(node.span).then_some(group)
        });
        for group in definitions.chain(groups) {
            if let Ok(nested) = parse_macro_group(source, group) {
                pending.push(nested);
            }
        }
    };
    let mut pending = Vec::new();
    inspect(root, &mut pending);
    while let Some(tree) = pending.pop() {
        inspect(&tree, &mut pending);
    }
}

/// Ranges that are syntax data until the receiving macro classifies them.
/// They are never host reads merely because they contain familiar tokens.
pub fn opaque_macro_inputs(tree: &Ast) -> Vec<Span> {
    use crate::{
        macro_syntax::MacroExpression,
        syntax::{Expr, Pattern},
    };
    let mut spans = Vec::new();
    for pattern in tree.patterns() {
        if let Pattern::Macro(expression) = pattern.value {
            spans.push(tree.expr(expression).span);
        }
    }
    for node in tree.expressions() {
        let Expr::Macro(expression) = &node.value else {
            continue;
        };
        match expression.as_ref() {
            MacroExpression::Call(call) => {
                spans.extend(call.body.iter().map(|body| body.span()));
                for argument in &call.arguments {
                    if argument.quote.is_some() {
                        spans.push(tree.expr(argument.argument.value).span);
                    }
                }
            }
            MacroExpression::FunctionBody { body, .. } => spans.push(body.span()),
            MacroExpression::Template(_)
            | MacroExpression::Splice(_)
            | MacroExpression::Block(_) => {}
        }
    }
    spans
}

pub fn parse_with_recovery(file: &SourceFile, tokens: &[Token], kind: FileKind) -> ParseOutput {
    let mut parser = new_parser(file, tokens, kind);
    parser.recover = true;
    let context = if kind == FileKind::Snippet {
        decl::Context::Snippet
    } else {
        decl::Context::Module
    };
    match parser.sequence(None, context) {
        Ok(items) => parser.ast.items = items,
        Err(diag) => parser.diagnostics.push(diag),
    }
    ParseOutput {
        ast: parser.ast,
        diagnostics: parser.diagnostics,
    }
}

type Result<T> = std::result::Result<T, Diagnostic>;

pub(super) fn is_glue(tokens: &[Token], a: Kind, b: Kind) -> bool {
    tokens.first().is_some_and(|t| t.kind == a)
        && tokens.get(1).is_some_and(|t| t.kind == b && t.tight_left)
}

#[derive(Clone, Copy)]
pub(super) struct Lookahead<'a> {
    tokens: &'a [Token],
    pos: usize,
}

impl<'a> Lookahead<'a> {
    pub(super) fn new(tokens: &'a [Token], pos: usize) -> Self {
        Self { tokens, pos }
    }

    pub(super) fn current(&self) -> Option<Token> {
        self.tokens.get(self.pos).copied()
    }

    pub(super) fn kind(&self) -> Option<Kind> {
        self.current().map(|t| t.kind)
    }

    pub(super) fn peek(&self, offset: usize) -> Option<Token> {
        self.tokens.get(self.pos + offset).copied()
    }

    pub(super) fn peek_kind(&self, offset: usize) -> Option<Kind> {
        self.peek(offset).map(|t| t.kind)
    }

    pub(super) fn at_glue(&self, a: Kind, b: Kind) -> bool {
        self.tokens
            .get(self.pos..)
            .is_some_and(|rest| is_glue(rest, a, b))
    }

    pub(super) fn advance(&mut self) {
        if self.pos < self.tokens.len() {
            self.pos += 1;
        }
    }

    pub(super) fn skip_newlines(&mut self) {
        while self.kind() == Some(Kind::Newline) {
            self.advance();
        }
    }

    pub(super) fn pos(&self) -> usize {
        self.pos
    }
}

#[derive(Clone, Copy)]
pub(super) struct AstCheckpoint {
    pos: usize,
    last: Span,
    delimiters: usize,
    ast: AstLen,
    diagnostics: usize,
    choices: usize,
    allow_record_field_vis: bool,
    recover: bool,
}

#[derive(Clone, Copy)]
enum Layout {
    List,
    Block,
}

#[derive(Clone, Copy)]
struct Delimiter {
    close: &'static str,
    opening: Span,
    layout: Layout,
}

#[derive(Clone, Copy)]
struct AngleChoice {
    opening: usize,
    closing: usize,
    depth: usize,
}

#[derive(Default)]
struct AngleState {
    choices: Vec<AngleChoice>,
    trial: Option<AngleChoice>,
}

struct Parser<'a> {
    file: &'a SourceFile,
    tokens: &'a [Token],
    pos: usize,
    ast: Ast,
    delimiters: Vec<Delimiter>,
    last: Span,
    kind: FileKind,
    depth: usize,
    recover: bool,
    template_patterns: bool,
    fragment_scopes: std::collections::BTreeMap<usize, std::collections::BTreeMap<String, bool>>,
    allow_record_field_vis: bool,
    angles: AngleState,
    diagnostics: Vec<Diagnostic>,
}

impl<'a> Parser<'a> {
    fn lookahead(&self) -> Lookahead<'a> {
        Lookahead::new(self.tokens, self.pos)
    }

    /// Parses data-first `per <source> [as [ref | via] pat]`.
    /// Omitting `as pat` synthesizes a zero-width `Pattern::Wildcard` at the end of `<source>`.
    /// When `allow_mode` is `true`, permits optional `ref` or `via` (rejecting `mut`/`^mut` under
    /// read-only iteration); when `false`, forbids mode modifiers before `pat`.
    pub(in crate::parser) fn parse_per_clause(
        &mut self,
        allow_mode: bool,
    ) -> Result<(
        crate::syntax::Mode,
        Option<Span>,
        crate::syntax::PatternId,
        crate::syntax::ExprId,
    )> {
        self.require("per")?;
        self.skip_lines();
        let source = self.expression(
            1,
            expr::ExprContext {
                stop_at_as: true,
                allow_range: true,
                ..expr::ExprContext::default()
            },
        )?;
        let src_span = self.ast.expr(source).span;
        self.skip_lines();
        if !self.eat("as") {
            let wild_span = Span::new(src_span.file, src_span.end, src_span.end);
            let pattern = self
                .ast
                .add_pattern(wild_span, crate::syntax::Pattern::Wildcard);
            return Ok((crate::syntax::Mode::Plain, None, pattern, source));
        }
        self.skip_lines();
        let (mode, mode_span) = if allow_mode {
            let (m, ms) = self.mode_spanned(&[
                crate::syntax::Mode::Ref,
                crate::syntax::Mode::Mut,
                crate::syntax::Mode::Shared,
                crate::syntax::Mode::Via,
            ]);
            if matches!(m, crate::syntax::Mode::Mut | crate::syntax::Mode::Shared) {
                return Err(self.error(
                    Code::E0120,
                    ms.unwrap_or(self.current().span),
                    "'per ... as ...' iteration is read-only; only plain, 'ref', or 'via' is allowed",
                ));
            }
            (m, ms)
        } else {
            let (m, ms) = self.mode_spanned(&[
                crate::syntax::Mode::Ref,
                crate::syntax::Mode::Mut,
                crate::syntax::Mode::Shared,
                crate::syntax::Mode::Via,
            ]);
            if m != crate::syntax::Mode::Plain {
                return Err(self.error(
                    Code::E0120,
                    ms.unwrap_or(self.current().span),
                    "access modes are not allowed in mapped 'per ... as ...' pattern",
                ));
            }
            (crate::syntax::Mode::Plain, None)
        };
        let pattern = self.pattern_for_in_let(allow_mode)?;
        if let Some(var_span) = Self::pattern_var_span(&self.ast, pattern) {
            return Err(self.error(
                Code::E0120,
                var_span,
                "'var' is not allowed in 'per ... as ...' pattern",
            ));
        }
        if let Some(bad_mode_span) =
            Self::pattern_forbidden_mode_span(&self.ast, pattern, allow_mode)
        {
            return Err(self.error(
                Code::E0120,
                bad_mode_span,
                if allow_mode {
                    "'per ... as ...' iteration is read-only; only plain, 'ref', or 'via' is allowed"
                } else {
                    "access modes are not allowed in mapped 'per ... as ...' pattern"
                },
            ));
        }
        Ok((mode, mode_span, pattern, source))
    }

    fn checkpoint(&mut self) -> AstCheckpoint {
        let cp = AstCheckpoint {
            pos: self.pos,
            last: self.last,
            delimiters: self.delimiters.len(),
            ast: self.ast.snapshot_len(),
            diagnostics: self.diagnostics.len(),
            choices: self.angles.choices.len(),
            allow_record_field_vis: self.allow_record_field_vis,
            recover: self.recover,
        };
        self.recover = false;
        cp
    }

    fn commit(&mut self, cp: AstCheckpoint) {
        self.recover = cp.recover;
    }

    fn rollback(&mut self, cp: AstCheckpoint) {
        self.pos = cp.pos;
        self.last = cp.last;
        self.delimiters.truncate(cp.delimiters);
        self.ast.truncate(cp.ast);
        self.diagnostics.truncate(cp.diagnostics);
        self.angles.choices.truncate(cp.choices);
        self.allow_record_field_vis = cp.allow_record_field_vis;
        self.recover = cp.recover;
    }

    fn current(&self) -> Token {
        self.tokens.get(self.pos).copied().unwrap_or(Token {
            kind: Kind::Eof,
            span: self
                .file
                .span(self.file.text().len(), self.file.text().len()),
            tight_left: false,
        })
    }

    fn peek_token(&self, offset: usize) -> Option<Token> {
        self.tokens.get(self.pos + offset).copied()
    }

    fn text(&self) -> &str {
        self.current().text(self.file)
    }

    fn next_text(&self) -> &str {
        self.tokens
            .get(self.pos + 1)
            .map(|token| token.text(self.file))
            .unwrap_or_default()
    }

    fn at_kind(&self, kind: Kind) -> bool {
        self.current().kind == kind
    }

    fn tight_kind(&self, kind: Kind) -> bool {
        self.current().kind == kind && self.current().tight_left
    }

    fn at_glue(&self, a: Kind, b: Kind) -> bool {
        self.current().kind == a
            && self
                .peek_token(1)
                .is_some_and(|t| t.kind == b && t.tight_left)
    }

    fn at_shared_mut(&self) -> bool {
        self.at_glue(Kind::Caret, Kind::Keyword(Kw::Mut))
    }

    fn eat_kind(&mut self, kind: Kind) -> bool {
        if self.at_kind(kind) {
            self.bump();
            true
        } else {
            false
        }
    }

    fn eat_glue(&mut self, a: Kind, b: Kind) -> Option<Span> {
        if self.at_glue(a, b) {
            Some(self.bump_tokens(2))
        } else {
            None
        }
    }

    fn eat_shared_mut(&mut self) -> Option<Span> {
        self.eat_glue(Kind::Caret, Kind::Keyword(Kw::Mut))
    }

    fn bump_tokens(&mut self, count: usize) -> Span {
        let first = self.bump().span;
        let mut last = first;
        for _ in 1..count {
            last = self.bump().span;
        }
        first.join(last)
    }

    fn peek_binary_op(&self) -> Option<(&'static str, usize)> {
        if self.at_glue(Kind::Lt, Kind::Eq) {
            return Some(("<=", 2));
        }
        if self.at_glue(Kind::Gt, Kind::Eq) {
            return Some((">=", 2));
        }
        if self.at_glue(Kind::Question, Kind::Question) {
            return Some(("??", 2));
        }
        let op = match self.current().kind {
            Kind::PipePipe => "||",
            Kind::AmpAmp => "&&",
            Kind::BitOperation(operation) => operation.spelling(),
            Kind::EqEq => "==",
            Kind::BangEq => "!=",
            Kind::Lt => "<",
            Kind::Gt => ">",
            Kind::Plus => "+",
            Kind::Minus => "-",
            Kind::Star => "*",
            Kind::Slash => "/",
            Kind::Percent => "%",
            Kind::Eq => "=",
            Kind::PlusEq => "+=",
            Kind::MinusEq => "-=",
            Kind::StarEq => "*=",
            Kind::SlashEq => "/=",
            Kind::PercentEq => "%=",
            Kind::DotDot => "..",
            Kind::DotDotEq => "..=",
            Kind::PipeGt => "|>",
            Kind::Keyword(Kw::As) => "as",
            _ => return None,
        };
        Some((op, 1))
    }

    fn is(&self, text: &str) -> bool {
        self.text() == text
            && !matches!(
                self.current().kind,
                Kind::StringChunk | Kind::InterpolationEnd
            )
    }

    fn tight(&self, text: &str) -> bool {
        self.is(text) && self.current().tight_left
    }

    fn bump(&mut self) -> Token {
        let token = self.current();
        if token.kind != Kind::Eof {
            self.last = token.span;
            self.pos += 1;
        }
        token
    }

    fn eat(&mut self, text: &str) -> bool {
        if self.is(text) {
            self.bump();
            true
        } else {
            false
        }
    }

    fn skip_lines(&mut self) {
        while self.current().kind == Kind::Newline {
            self.bump();
        }
    }

    fn layout(&mut self) {
        if self
            .delimiters
            .last()
            .is_some_and(|d| matches!(d.layout, Layout::List))
        {
            self.skip_lines();
        }
    }

    fn continue_lines(&mut self, accepts: impl Fn(&[Token]) -> bool) {
        if self.current().kind != Kind::Newline {
            return;
        }
        let mut idx = self.pos;
        while self
            .tokens
            .get(idx)
            .is_some_and(|tok| tok.kind == Kind::Newline)
        {
            idx += 1;
        }
        if let Some(rest) = self.tokens.get(idx..)
            && accepts(rest)
        {
            self.skip_lines();
        }
    }

    fn separators(&mut self) -> bool {
        let initial = self.pos;
        while self.eat_kind(Kind::Semi) || self.current().kind == Kind::Newline {
            if self.current().kind == Kind::Newline {
                self.bump();
            }
        }
        self.pos != initial
    }

    fn error(&self, code: Code, span: Span, message: impl Into<String>) -> Diagnostic {
        Diagnostic::error(code, span, message)
    }

    fn unexpected(&self, message: impl Into<String>) -> Diagnostic {
        let tok = self.current();
        if tok.kind == Kind::Eof {
            if let Some(delimiter) = self.delimiters.last() {
                return self.error(
                    Code::E0122,
                    delimiter.opening,
                    format!("unclosed delimiter, expected {}", delimiter.close),
                );
            }
            return self.error(Code::E0121, tok.span, message);
        }
        if matches!(tok.kind, Kind::RParen | Kind::RBracket | Kind::RBrace)
            && self
                .delimiters
                .last()
                .is_none_or(|d| d.close != self.text())
        {
            let mut diag = self.error(
                Code::E0123,
                tok.span,
                format!("mismatched closing delimiter {}", self.text()),
            );
            if let Some(delimiter) = self.delimiters.last() {
                diag = diag.with_label(
                    delimiter.opening,
                    format!(
                        "unclosed delimiter opened here, expected '{}'",
                        delimiter.close
                    ),
                );
            }
            return diag;
        }
        let raw_msg = message.into();
        let fat_arrow_span = if tok.kind == Kind::Eq
            && let Some(next) = self.peek_token(1)
            && next.kind == Kind::Gt
            && next.tight_left
        {
            Some(tok.span.join(next.span))
        } else {
            None
        };
        let found = if fat_arrow_span.is_some() {
            "'=>'".to_owned()
        } else {
            match tok.kind {
                Kind::Newline => "end of line".to_owned(),
                _ => format!("'{}'", self.text()),
            }
        };
        let enriched = if raw_msg.contains("found") {
            raw_msg
        } else {
            format!("{raw_msg}, found {found}")
        };
        let mut diag = self.error(Code::E0120, fat_arrow_span.unwrap_or(tok.span), enriched);
        let help = if fat_arrow_span.is_some() {
            Some("Ril uses '->' for match arms and closures")
        } else {
            match self.text() {
                "struct" => Some(
                    "Ril uses structural records `type Name = .{ ... }` or nominal types `type nom Name(.{ ... })`",
                ),
                "enum" => Some("Ril uses `type sum Name { ... }` for sum types"),
                "const" => Some("Ril uses `meta let NAME = ...` for compile-time constants"),
                "while" => Some(
                    "Ril uses `loop` with `leave`/`recur(...)` or `per` over ranges/collections",
                ),
                "|" => Some("Ril closures use `\\x -> ...` and match arms use `->`"),
                _ => None,
            }
        };
        if let Some(help) = help {
            diag = diag.with_help(help);
        }
        diag
    }

    fn require(&mut self, text: &str) -> Result<Token> {
        if self.is(text) {
            return Ok(self.bump());
        }
        let message = format!("expected {text:?}");
        let mut unexpected = self.unexpected(&message);
        if unexpected.code == Some(Code::E0120) && matches!(text, "->" | "=" | ":") {
            unexpected.code = Some(Code::E0124);
        }
        Err(unexpected)
    }

    fn open(&mut self, text: &str, close: &'static str, layout: Layout) -> Result<Span> {
        let opening = self.require(text)?.span;
        self.delimiters.push(Delimiter {
            close,
            opening,
            layout,
        });
        Ok(opening)
    }

    fn open_result_angle(&mut self) -> Result<Span> {
        let Some(opening) = self.eat_glue(Kind::Bang, Kind::Lt) else {
            return Err(self.unexpected("expected \"!<\""));
        };
        self.delimiters.push(Delimiter {
            close: ">",
            opening,
            layout: Layout::List,
        });
        Ok(opening)
    }

    fn at_end(&self, close: &str) -> bool {
        if close == ">" {
            self.at_kind(Kind::Gt)
        } else {
            self.is(close)
        }
    }

    fn close(&mut self, close: &str) -> Result<()> {
        self.require(close)?;
        self.delimiters.pop();
        Ok(())
    }

    fn list<T>(
        &mut self,
        close: &str,
        mut item: impl FnMut(&mut Self) -> Result<T>,
    ) -> Result<Vec<T>> {
        let mut out = Vec::new();
        self.skip_lines();
        while !self.at_end(close) {
            let start_pos = self.pos;
            match item(self) {
                Ok(value) => out.push(value),
                Err(diag) if self.recover => {
                    self.diagnostics.push(diag);
                    let mut depth = 0usize;
                    while !self.at_kind(Kind::Eof) {
                        if depth == 0 && (self.at_kind(Kind::Comma) || self.at_end(close)) {
                            break;
                        }
                        match self.current().kind {
                            Kind::LParen | Kind::LBracket | Kind::LBrace | Kind::DotLBrace => {
                                depth += 1;
                            }
                            Kind::RParen | Kind::RBracket | Kind::RBrace => {
                                if depth == 0 {
                                    break;
                                }
                                depth -= 1;
                            }
                            _ => {}
                        }
                        self.bump();
                    }
                    if self.pos == start_pos && !self.at_kind(Kind::Eof) && !self.at_end(close) {
                        self.bump();
                    }
                    if self.eat_kind(Kind::Comma) {
                        self.skip_lines();
                        continue;
                    }
                    break;
                }
                Err(diag) => return Err(diag),
            }
            self.skip_lines();
            if !self.eat_kind(Kind::Comma) {
                break;
            }
            self.skip_lines();
        }
        self.close(close)?;
        Ok(out)
    }

    fn nested<T>(&mut self, parse: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        if self.depth == MAX_DEPTH {
            return Err(self.unexpected("source nesting exceeds the parser limit"));
        }
        self.depth += 1;
        let result = parse(self);
        self.depth -= 1;
        result
    }

    fn name(&mut self, role: Option<Word>, wildcard: bool) -> Result<Name> {
        let token = self.current();
        if token.kind == Kind::Bool {
            return Err(self.error(Code::E0113, token.span, "reserved identifier"));
        }
        let Some(kind) = token.kind.word() else {
            return Err(self.unexpected("expected identifier"));
        };
        if matches!(kind, Word::Keyword | Word::Primitive) {
            return Err(self.error(Code::E0113, token.span, "reserved identifier"));
        }
        if !(role.is_none_or(|role| role == kind) && kind != Word::Wildcard
            || wildcard && kind == Word::Wildcard)
        {
            let help = match role {
                Some(Word::Value) => {
                    "values, functions, parameters, and fields use `snake_case` (leading lowercase)"
                }
                Some(Word::Pascal) => {
                    "types, modules, effects, variants, and constants start with an uppercase letter (`PascalCase` or `SCREAMING_SNAKE_CASE`)"
                }
                _ => {
                    "use `snake_case` for values and `PascalCase` / `SCREAMING_SNAKE_CASE` for types, modules, effects, variants, and constants"
                }
            };
            return Err(self
                .error(
                    Code::E0101,
                    token.span,
                    "identifier casing does not match its declaration",
                )
                .with_help(help));
        }
        self.bump();
        Ok(self.owned(token))
    }

    fn owned(&self, token: Token) -> Name {
        Spanned::new(token.text(self.file).into(), token.span)
    }

    fn path(&mut self, angle: Angle, primitive: bool) -> Result<Path> {
        let start = self.current().span;
        let mut segments = Vec::new();
        loop {
            let name = if primitive && matches!(self.current().kind, Kind::Primitive(_)) {
                let token = self.bump();
                self.owned(token)
            } else {
                self.name(None, false)?
            };
            let arguments = if self.at_kind(Kind::Lt) {
                match angle {
                    Angle::Type => self.generic_args()?,
                    Angle::Expression => self.expression_generics(),
                    Angle::None => Vec::new(),
                }
            } else {
                Vec::new()
            };
            let is_value_name = matches!(crate::lexer::word_kind(&name.value), Some(Word::Value));
            segments.push(Segment { name, arguments });
            if is_value_name {
                break;
            }
            if self.at_kind(Kind::ColonColon)
                && matches!(
                    self.peek_token(1).map(|t| t.kind),
                    Some(Kind::LParen | Kind::LBracket)
                )
            {
                break;
            }
            if self.at_kind(Kind::Newline) {
                let mut look = self.lookahead();
                look.skip_newlines();
                if look.kind() == Some(Kind::ColonColon)
                    && matches!(look.peek_kind(1), Some(Kind::LParen | Kind::LBracket))
                {
                    break;
                }
            }
            self.continue_lines(|rest| rest.first().is_some_and(|t| t.kind == Kind::ColonColon));
            if self.at_kind(Kind::ColonColon)
                && matches!(
                    self.peek_token(1).map(|t| t.kind),
                    Some(Kind::LParen | Kind::LBracket)
                )
            {
                break;
            }
            if !self.eat_kind(Kind::ColonColon) {
                break;
            }
            self.skip_lines();
        }
        Ok(Path {
            segments,
            span: start.join(self.last),
        })
    }

    fn expression_generics(&mut self) -> Vec<crate::syntax::GenericArg> {
        use crate::syntax::{GenericArg, Type};
        if self
            .angles
            .trial
            .is_some_and(|choice| choice.opening == self.pos)
            || !self.matching_angle()
        {
            return Vec::new();
        }
        // An angle scan only identifies a candidate. A boolean expression
        // such as `a < b && c > -d` does not contain a valid argument list.
        let opening = self.pos;
        let cp = self.checkpoint();
        let Ok(args) = self.generic_args() else {
            self.rollback(cp);
            return Vec::new();
        };
        self.commit(cp);
        if self.angles.trial.is_none()
            && args.len() > 1
            && !self.delimiters.last().is_some_and(|d| d.close == ">")
            && !args.iter().any(|arg| match arg {
                GenericArg::Type(id) => matches!(&self.ast.ty(*id).value, Type::Named(path)
                    if matches!(path.segments.as_slice(), [s] if crate::lexer::Prim::parse(&s.name.value).is_some())),
                GenericArg::Effect(..) | GenericArg::Mode(_) => true,
                _ => false,
            })
        {
            self.angles.choices.push(AngleChoice {
                opening,
                closing: self.pos - 1,
                depth: self.delimiters.len(),
            });
        }
        args
    }

    fn matching_angle(&self) -> bool {
        let Some(tokens) = self.tokens.get(self.pos..) else {
            return false;
        };
        // A comparison at the end of a quotation must leave the closing
        // token(s) of the enclosing type for their owner.
        let enclosing = self
            .delimiters
            .iter()
            .rev()
            .take_while(|d| d.close == ">")
            .count();
        let mut depth = enclosing;
        let mut candidate_closed = false;
        let mut groups: Vec<Kind> = Vec::new();
        for (idx, &token) in tokens.iter().enumerate() {
            match token.kind {
                Kind::LParen => groups.push(Kind::RParen),
                Kind::LBracket => groups.push(Kind::RBracket),
                Kind::DotLBrace | Kind::LBrace => groups.push(Kind::RBrace),
                close @ (Kind::RParen | Kind::RBracket | Kind::RBrace) => {
                    if groups.pop() != Some(close) {
                        break;
                    }
                }
                _ if !groups.is_empty() => {}
                Kind::Lt => depth += 1,
                Kind::Gt if depth > 0 => {
                    depth -= 1;
                    if depth == enclosing && !candidate_closed {
                        if !self.valid_after_expr_generic(self.pos + idx + 1) {
                            return false;
                        }
                        candidate_closed = true;
                    }
                    if depth == 0 {
                        return true;
                    }
                }
                Kind::Semi | Kind::Eof => break,
                _ => {}
            }
        }
        false
    }

    /// Post-`>` disambiguation for `Angle::Expression`: rejects `<...>` as generic arguments when
    /// the closing `>` is immediately followed by an operand start, a non-tight delimiter, or a
    /// glued `=` (`>=`), fixing `a<b && c>d`, `a<b\nc>d`, `a<b && c>=d`, `a<b && c> (d)` while
    /// keeping `Len<xs> == n`, `!p<x>`, `p<x> && q<x>`, `let g = id<int>`, and `None<int>` valid.
    fn valid_after_expr_generic(&self, after_idx: usize) -> bool {
        let Some(&next) = self.tokens.get(after_idx) else {
            return true;
        };
        match next.kind {
            Kind::Newline | Kind::Eof => true,
            Kind::Eq if next.tight_left => false,
            Kind::Ident(_)
            | Kind::Primitive(_)
            | Kind::Int
            | Kind::Char
            | Kind::Float
            | Kind::Bool
            | Kind::StringStart
            | Kind::RawString
            | Kind::Bytes
            | Kind::RawBytes
            | Kind::Bang
            | Kind::BitComplement
            | Kind::DotDotDot => false,
            Kind::Keyword(kw) if !matches!(kw, Kw::As | Kw::Else | Kw::Where) => false,
            Kind::LParen | Kind::LBracket | Kind::DotLBrace if !next.tight_left => false,
            _ => true,
        }
    }

    fn mode(&mut self, allowed: &[Mode]) -> Mode {
        self.mode_spanned(allowed).0
    }

    fn mode_spanned(&mut self, allowed: &[Mode]) -> (Mode, Option<Span>) {
        if self.at_shared_mut() {
            return if allowed.contains(&Mode::Shared) {
                (Mode::Shared, self.eat_shared_mut())
            } else {
                (Mode::Plain, None)
            };
        }
        let mode = match self.current().kind {
            Kind::Keyword(Kw::Mut) => Mode::Mut,
            Kind::Keyword(Kw::Ref) => Mode::Ref,
            Kind::Keyword(Kw::New) => Mode::New,
            Kind::Keyword(Kw::Via) => Mode::Via,
            _ => Mode::Plain,
        };
        if mode != Mode::Plain && allowed.contains(&mode) {
            let span = self.bump().span;
            (mode, Some(span))
        } else {
            (Mode::Plain, None)
        }
    }

    fn storage(&mut self, paths: bool) -> Result<Storage> {
        let keyword_span = if self.eat_kind(Kind::Keyword(Kw::Let)) {
            Some(self.last)
        } else {
            None
        };
        let variable = self.eat_kind(Kind::Keyword(Kw::Var));
        let keyword_span = if variable {
            Some(self.last)
        } else {
            keyword_span
        };
        let (mut mode, mut mode_span) =
            self.mode_spanned(&[Mode::Mut, Mode::Shared, Mode::Ref, Mode::Via]);
        let is_mode_ident = |p: &Self| {
            matches!(p.current().kind, Kind::Ident(IdentKind::Pascal))
                && !matches!(
                    p.peek_token(1).map(|t| t.kind),
                    Some(Kind::Colon | Kind::RBrace)
                )
        };
        let mut slot_path = None;
        let mut mode_path = None;
        if paths && mode == Mode::Plain && is_mode_ident(self) {
            let first = self.path(Angle::None, false)?;
            if !variable {
                let (second_mode, second_span) =
                    self.mode_spanned(&[Mode::Mut, Mode::Shared, Mode::Ref, Mode::Via]);
                if second_mode != Mode::Plain {
                    slot_path = Some(first);
                    mode = second_mode;
                    mode_span = second_span;
                } else if is_mode_ident(self) {
                    slot_path = Some(first);
                    mode_path = Some(self.path(Angle::None, false)?);
                } else {
                    mode_path = Some(first);
                }
            } else {
                mode_path = Some(first);
            }
        }
        Ok(Storage {
            variable,
            mode,
            slot_path,
            mode_path,
            keyword_span,
            mode_span,
            ..Storage::default()
        })
    }
}

#[derive(Clone, Copy)]
enum Angle {
    Type,
    Expression,
    None,
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use lang_source::span::FileId;

    use super::*;
    use crate::lexer;

    #[test]
    fn parse_with_recovery_collects_multiple_statement_errors() {
        let src = SourceFile::from_bytes(
            FileId(1),
            PathBuf::from("pkg/bad.ril"),
            b"fn a() int { 1 }\nfn ok() -> int { 2 }\nfn b() int { 3 }\n",
        )
        .unwrap_or_else(|e| lang_source::ice!("{e:?}"));
        let lexed = lexer::lex_with_recovery(&src);
        assert!(lexed.diagnostics.is_empty());
        let parsed = parse_with_recovery(&src, &lexed.tokens, FileKind::Module);
        assert_eq!(parsed.diagnostics.len(), 2);
        assert!(parsed.ast.items.len() >= 3);
    }

    #[test]
    fn parse_with_recovery_preserves_e0122_unclosed_delimiter_priority() {
        let src = SourceFile::from_bytes(
            FileId(2),
            PathBuf::from("pkg/unclosed.ril"),
            b"fn a() -> int {\n    let x = (1 + 2\n}\n",
        )
        .unwrap_or_else(|e| lang_source::ice!("{e:?}"));
        let lexed = lexer::lex_with_recovery(&src);
        let parsed = parse_with_recovery(&src, &lexed.tokens, FileKind::Module);
        assert!(matches!(
            parsed.diagnostics.first().and_then(|d| d.code),
            Some(Code::E0122 | Code::E0123)
        ));
    }

    fn must_parse(text: &str, kind: FileKind) -> Ast {
        let src = SourceFile::from_bytes(FileId(10), PathBuf::from("pkg/reg.ril"), text.as_bytes())
            .unwrap_or_else(|e| lang_source::ice!("{e:?}"));
        let tokens = lexer::lex(&src).unwrap_or_else(|e| panic!("lex failed on `{text}`: {e}"));
        parse(&src, &tokens, kind).unwrap_or_else(|e| panic!("parse failed on `{text}`: {e}"))
    }

    #[test]
    fn shorthand_fields_have_a_path_initializer_at_the_binding_use() {
        use crate::syntax::Expr;
        let ast = must_parse(
            "fn run() -> () { let _ = .{ read, write: write } }\n",
            FileKind::Module,
        );
        let Some(fields) = ast.expressions().find_map(|node| match &node.value {
            Expr::Record { fields, .. } => Some(fields),
            _ => None,
        }) else {
            panic!("expected a record")
        };
        let [short, explicit] = fields.as_slice() else {
            panic!("expected two fields")
        };
        assert!(short.explicit_value().is_none());
        let init = ast.expr(short.expression);
        assert_eq!(init.span, short.name.span);
        assert!(matches!(&init.value, Expr::Path(path) if path.span == init.span));
        assert_eq!(explicit.explicit_value(), Some(explicit.expression));
        assert_ne!(ast.expr(explicit.expression).span, explicit.name.span);
    }

    fn must_fail_parse(text: &str, kind: FileKind) {
        let src =
            SourceFile::from_bytes(FileId(11), PathBuf::from("pkg/fail.ril"), text.as_bytes())
                .unwrap_or_else(|e| lang_source::ice!("{e:?}"));
        let Ok(tokens) = lexer::lex(&src) else {
            return;
        };
        assert!(
            parse(&src, &tokens, kind).is_err(),
            "expected parse failure on `{text}`"
        );
    }

    #[test]
    fn angle_trials_are_local_and_do_not_retain_failed_nodes() {
        let source = "fn f() -> () { outer(f<T, U>(x: 1)); let r = a<b && c> -d }";
        let ast = must_parse(source, FileKind::Module);
        let file = SourceFile::from_bytes(FileId(10), "pkg/reg.ril".into(), source.as_bytes())
            .expect("source");
        let lexed = lexer::lex_with_recovery(&file);
        let recovered = parse_with_recovery(&file, &lexed.tokens, FileKind::Module);
        assert!(recovered.diagnostics.is_empty());
        assert_eq!(
            ast.expressions().count(),
            recovered.ast.expressions().count()
        );
        let bad = "fn f() -> () { outer(f<T, U>(x)) }\nfn g() -> bool { a < macro(bits { integer shift_right {b} 1 }) }";
        let file = SourceFile::from_bytes(FileId(10), "pkg/reg.ril".into(), bad.as_bytes())
            .expect("source");
        let lexed = lexer::lex_with_recovery(&file);
        let output = parse_with_recovery(&file, &lexed.tokens, FileKind::Module);
        assert_eq!(output.diagnostics.len(), 1);
        assert!(
            output
                .diagnostics
                .first()
                .is_some_and(|diag| diag.message.contains("ambiguous angle"))
        );
        assert_eq!(output.ast.items.len(), 2);
    }

    #[test]
    fn failed_nested_generic_lists_do_not_repeat_the_same_type_parse() {
        for prefix in ["f<", "F<"] {
            let input = format!(
                "fn f() -> () {{ {}n+1{}(v) }}",
                prefix.repeat(48),
                ">".repeat(48)
            );
            must_fail_parse(&input, FileKind::Module);
            let open = format!("fn f() -> () {{ {}x }}", prefix.repeat(96));
            must_fail_parse(&open, FileKind::Module);
        }
    }

    #[test]
    fn empty_row_is_a_complete_generic_argument() {
        for src in [
            "type Job<@E = @> = fn() @E -> int",
            "type T = Pair<@, Item<int, @>>",
            "type T = Pair<@\n, @Clock @Log>",
            "type T = Item<int, @\n>",
            "fn f() -> int { run<@>(\\-> 42) }",
        ] {
            must_parse(src, FileKind::Module);
        }
        for src in [
            "type Job<@E = @()> = fn() @E -> int",
            "type T = Item<int, @()>",
            "type T = Item<int, @Clock @>",
            "type T = Item<int, @ @Clock>",
            "fn f() @ -> int { 0 }",
            "fn f() @no() -> int { 0 }",
        ] {
            must_fail_parse(src, FileKind::Module);
        }
    }

    #[test]
    fn bodyless_where_stops_before_a_private_runtime_function() {
        let header = "pub ref fn read(ref xs: []U8, n: U62) -> bytes where n <= Len<xs>";
        for prefix in [
            "",
            "ref ",
            "mut ",
            "^mut ",
            "with ",
            "meta[Test::Case]\nmut ",
        ] {
            let text = format!("{header}\n\n-- Next item.\n{prefix}fn next() -> ()\n");
            let ast = must_parse(&text, FileKind::Module);
            let [first, _] = ast.items.as_slice() else {
                panic!("expected two declarations for {prefix:?}");
            };
            assert_eq!(ast.stmt(*first).span.end, header.len());
        }
        let ast = must_parse(
            "fn f(n: int) -> int where n >= 0\ntype N = int\nmeta fn one() -> int { 1 }\n{ n }",
            FileKind::Module,
        );
        assert_eq!(ast.items.len(), 1);
    }

    #[test]
    fn infer_file_kind_handles_meta_import_string_braces_and_where_callable() {
        for exec in [
            "use std/meta\nfn main() -> () {}\n",
            "meta let OPEN = #\"{\"#\nfn main() -> () {}\n",
            "meta let OPEN2 = \"{{\"\nfn main() -> () {}\n",
            "fn helper() -> int where type Cb = fn() -> int { 1 }\nfn main() -> () {}\n",
            "fn helper() -> int where type sum S { A; B } { 1 }\nfn main() -> () {}\n",
            "meta let W = \"where\"\nfn main() -> () {}\n",
        ] {
            let src =
                SourceFile::from_bytes(FileId(12), PathBuf::from("pkg/m.ril"), exec.as_bytes())
                    .unwrap_or_else(|e| lang_source::ice!("{e:?}"));
            let tokens = lexer::lex(&src).unwrap_or_else(|e| panic!("lex failed: {e}"));
            assert_eq!(
                infer_file_kind(&src, &tokens),
                FileKind::Executable,
                "{exec}"
            );
        }
        for module in [
            "meta fn main() -> () {}\n",
            "fn f() -> int where meta fn main() -> int { 1 } { 1 }\n",
            "fn f() -> int { main() where fn main() -> int { 1 } }\n",
            "sub Inner { fn main() -> () {} }\n",
        ] {
            let src =
                SourceFile::from_bytes(FileId(13), PathBuf::from("pkg/m.ril"), module.as_bytes())
                    .unwrap_or_else(|e| lang_source::ice!("{e:?}"));
            let tokens = lexer::lex(&src).unwrap_or_else(|e| panic!("lex failed: {e}"));
            assert_eq!(infer_file_kind(&src, &tokens), FileKind::Module, "{module}");
        }
    }

    #[test]
    fn parser_regression_fixes_all_unified_syntax_edge_cases() {
        // String pattern containing `..` must not be misparsed as a range pattern.
        let ast = must_parse(
            "fn f(s: str) -> int { match s { \"..\" -> 1\n _ -> 0 } }\n",
            FileKind::Module,
        );
        assert_eq!(ast.items.len(), 1);

        // String chunks containing delimiters inside generic args & meta attrs.
        must_parse(
            "fn f() -> () { id<\"(\">(); id<\")\">(); id<\";\">() }\n",
            FileKind::Module,
        );

        // Expression `<...>` disambiguation: tight comparisons & cross-line comparisons.
        must_parse(
            "fn f(a: int, b: int, c: int, d: int) -> bool { a<b && c>d }\n",
            FileKind::Module,
        );
        must_parse(
            "fn f(a: int, b: int, c: int, d: int) -> bool { a<b && c>=d }\n",
            FileKind::Module,
        );
        must_parse(
            "fn f(a: int, b: int, c: int, d: int) -> () { let _ = a<b\n let _ = c>d }\n",
            FileKind::Module,
        );
        must_parse(
            "fn f(a: int, b: int, c: int, d: int) -> bool { a<b && c> (d) }\n",
            FileKind::Module,
        );
        // Valid generic expressions remain valid.
        must_parse(
            "fn f() -> () { let g = id<int>; let _ = !p<x>; let _ = p<x> && q<x> }\n",
            FileKind::Module,
        );

        // Nested generic static call in return type (`types.rs` `<` depth fix).
        must_parse(
            "fn f() -> (foo<Bar<int>, str>(x)) { 1 }\n",
            FileKind::Module,
        );

        // Tuple indexing without contextual TupleIndex + multiline + nested safe access.
        must_parse(
            "fn f(p: ((int, int), int)) -> int { let a = p.\n0.1; a }\n",
            FileKind::Module,
        );
        must_parse(
            "fn f(p: ?((int, int), int)) -> ?int { p?.0.1 }\n",
            FileKind::Module,
        );
        must_fail_parse("fn f(p: (int, int)) -> int { p.0_1 }\n", FileKind::Module);
        must_fail_parse("fn f(p: (int, int)) -> int { p.0x1 }\n", FileKind::Module);
        must_fail_parse(
            "fn f(p: ((int, int), int)) -> int { p.0.1e2 }\n",
            FileKind::Module,
        );

        // `with\n{ ... }`, `type Token(pkg int)`, `T1`/`V2` PascalCase, `a??b`, `<!<int, str>>==<!<int, str>>`.
        must_parse(
            "fn f() -> int { with\n{ E::op = \\-> 1 }\n E::op() }\n",
            FileKind::Module,
        );
        must_fail_parse(
            "fn f() -> int { let x = with { E::op = \\-> 1 }; x }\n",
            FileKind::Module,
        );
        must_fail_parse(
            "fn f() -> int { with { E::op = \\-> 1\n E::op() } }\n",
            FileKind::Module,
        );
        must_parse("type(pkg) nom Token(int)\n", FileKind::Module);
        must_parse("type(sub) nom Opaque<T>\n", FileKind::Interface);
        must_fail_parse("type(sub) nom Opaque<T>\n", FileKind::Module);
        must_fail_parse("type nom Bad(sub int)\n", FileKind::Module);
        must_fail_parse("type nom(sub) Bad(int)\n", FileKind::Module);
        must_fail_parse("type sum(sub) Bad { A }\n", FileKind::Module);
        must_fail_parse("linear type Alias = int\n", FileKind::Module);
        must_fail_parse("type(sub) Alias = int\n", FileKind::Module);
        must_parse("linear type(sub) nom Handle(int)\n", FileKind::Module);
        must_parse(
            "meta[Tag] pub type(sub) nom Tagged(int)\n",
            FileKind::Module,
        );
        must_parse(
            "meta[A, B] pub type sum TaggedSum { A; B(int) }\n",
            FileKind::Module,
        );
        must_fail_parse("fn f() -> () { meta[1, 2] }\n", FileKind::Module);
        must_parse("fn f() -> []int { meta([1, 2]) }\n", FileKind::Module);
        must_parse(
            "ffi(c) Libc { fn c_abs(x: int) @no(io) -> int }\n",
            FileKind::Module,
        );
        must_parse(
            "pub ffi(js: \"./host.mjs\") Host { fn ping() @io -> () }\n",
            FileKind::Module,
        );
        must_parse(
            "pub ffi(js/node) NodeHost { fn pid() @io -> int }\n",
            FileKind::Module,
        );
        must_fail_parse("ffi (c) Libc {}\n", FileKind::Module);
        must_fail_parse("ffi(c) as Libc {}\n", FileKind::Module);
        must_fail_parse("ffi(js \"./host.mjs\") Host {}\n", FileKind::Module);
        must_fail_parse("ffi(js: ) Host {}\n", FileKind::Module);
        must_fail_parse("ffi(c: \"libm\") BadC {}\n", FileKind::Module);
        must_fail_parse("fn f() @() -> () {}\n", FileKind::Module);
        must_parse(
            "ref fn f(ref x: Box) -> ref(x) Box { x }\n",
            FileKind::Module,
        );
        must_fail_parse(
            "ref fn f(ref x: Box) -> ref (x) Box { x }\n",
            FileKind::Module,
        );
        must_fail_parse(
            "^mut fn f(^mut x: Box) -> ^mut (x) Box { x }\n",
            FileKind::Module,
        );
        must_parse(
            "with ref fn f() @with(E) -> ref Box { x }\n",
            FileKind::Module,
        );
        must_parse("meta(1 + 2 == 3)\n", FileKind::Module);
        must_parse(
            "fn f(u: User) -> User { derive u { u.x = 1 } }\n",
            FileKind::Module,
        );
        must_parse(
            "fn f(s: S) -> User { derive(s.u, u) { u.x = 1 } }\n",
            FileKind::Module,
        );
        must_parse(
            "fn f(s: S) -> User { s.u |> derive(u) { u.x = 1 } }\n",
            FileKind::Module,
        );
        must_parse(
            "fn f(s: S) -> User { derive(s.u, _) {} }\n",
            FileKind::Module,
        );
        must_parse(
            "fn f(s: S) -> User { s.u |> derive(_) {} }\n",
            FileKind::Module,
        );
        must_fail_parse(
            "fn f(s: S) -> User { derive s.u { u.x = 1 } }\n",
            FileKind::Module,
        );
        must_fail_parse(
            "fn f(u: User) -> User { derive(u) { u.x = 1 } }\n",
            FileKind::Module,
        );
        must_fail_parse(
            "fn f(u: User) -> User { derive (u, d) { d.x = 1 } }\n",
            FileKind::Module,
        );
        must_fail_parse(
            "fn f(u: User) -> User { u |> derive d { d.x = 1 } }\n",
            FileKind::Module,
        );
        must_fail_parse(
            "fn f(u: User) -> User { u |> mut derive(d) { d.x = 1 } }\n",
            FileKind::Module,
        );
        must_fail_parse(
            "fn f(u: User) -> User { u |> derive(a, b) { a.x = 1 } }\n",
            FileKind::Module,
        );
        must_fail_parse("fn f() -> User { derive _ {} }\n", FileKind::Module);
        must_parse("type(sub) sum Secret { A; B(int) }\n", FileKind::Module);
        must_parse(
            "type nom Marker\nsub Helpers { fn f() -> int { 1 } }\n",
            FileKind::Module,
        );
        must_parse(
            "type nom Cursor(.{ data: bytes, sub var pos: int = 0 })\n",
            FileKind::Module,
        );
        must_fail_parse("type(sub) nom Bad(.{ sub x: int })\n", FileKind::Module);
        must_fail_parse("type Bad = .{ sub x: int }\n", FileKind::Module);
        must_fail_parse("type(pkg) nom Bad\n", FileKind::Module);
        must_parse("type V2<T1> = T1\n", FileKind::Module);
        must_parse("fn f(a: ?int, b: int) -> int { a??b }\n", FileKind::Module);
        must_parse(
            "fn f() -> bool { <!<int, str>>==<!<int, str>> }\n",
            FileKind::Module,
        );

        // Nominal unwrap `._`, optional `?._`, accessor `\._`/`\?._`, and propagation.
        must_parse("fn f(x: Id) -> int { x._ }\n", FileKind::Module);
        must_parse("fn f(x: ?Id) -> ?int { x?._ }\n", FileKind::Module);
        must_parse(
            "fn f(xs: []Id) -> []int { xs |> map(\\._) }\n",
            FileKind::Module,
        );
        must_parse(
            "fn f(xs: []?Id) -> []?int { xs |> map(\\?._) }\n",
            FileKind::Module,
        );
        must_parse("type Raw = Id._\n", FileKind::Module);
        must_parse(
            "fn f(n: LenWrap, xs: [n._]int) -> int { len(xs) }\n",
            FileKind::Module,
        );
        must_fail_parse("fn f(x: Id) -> int { x::_ }\n", FileKind::Module);
        must_fail_parse("type Bad = Id::_\n", FileKind::Module);
        must_fail_parse("fn f(x: ?int) -> ?int { x ? }\n", FileKind::Module);
        // Leading `&&` rejected uniformly in `if` condition and expressions (SPEC.md:322).
        must_fail_parse(
            "fn f(a: bool, b: bool) -> int { if a\n && b { 1 } else { 0 } }\n",
            FileKind::Module,
        );
    }
}
