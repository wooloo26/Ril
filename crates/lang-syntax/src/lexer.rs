use lang_source::{
    diag::{Code, Diagnostic},
    span::{SourceFile, Span},
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Word {
    Value,
    Pascal,
    Constant,
    Wildcard,
    Keyword,
    Primitive,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u8)]
pub enum IdentKind {
    Value,
    Pascal,
    Constant,
    Wildcard,
}

impl IdentKind {
    pub const fn as_word(self) -> Word {
        match self {
            Self::Value => Word::Value,
            Self::Pascal => Word::Pascal,
            Self::Constant => Word::Constant,
            Self::Wildcard => Word::Wildcard,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u8)]
pub enum Kw {
    As,
    Ctl,
    Defer,
    Eff,
    Else,
    Fn,
    If,
    In,
    Infer,
    Let,
    Match,
    Meta,
    Mut,
    New,
    Pkg,
    Pub,
    Recur,
    Ref,
    Return,
    Sub,
    Type,
    Use,
    Var,
    Via,
    Where,
    With,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum KwSemanticRole {
    Declaration,
    Modifier,
    Keyword,
}

impl Kw {
    pub fn parse(word: &str) -> Option<Self> {
        match word {
            "as" => Some(Self::As),
            "ctl" => Some(Self::Ctl),
            "defer" => Some(Self::Defer),
            "eff" => Some(Self::Eff),
            "else" => Some(Self::Else),
            "fn" => Some(Self::Fn),
            "if" => Some(Self::If),
            "in" => Some(Self::In),
            "infer" => Some(Self::Infer),
            "let" => Some(Self::Let),
            "match" => Some(Self::Match),
            "meta" => Some(Self::Meta),
            "mut" => Some(Self::Mut),
            "new" => Some(Self::New),
            "pkg" => Some(Self::Pkg),
            "pub" => Some(Self::Pub),
            "recur" => Some(Self::Recur),
            "ref" => Some(Self::Ref),
            "return" => Some(Self::Return),
            "sub" => Some(Self::Sub),
            "type" => Some(Self::Type),
            "use" => Some(Self::Use),
            "var" => Some(Self::Var),
            "via" => Some(Self::Via),
            "where" => Some(Self::Where),
            "with" => Some(Self::With),
            _ => None,
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::As => "as",
            Self::Ctl => "ctl",
            Self::Defer => "defer",
            Self::Eff => "eff",
            Self::Else => "else",
            Self::Fn => "fn",
            Self::If => "if",
            Self::In => "in",
            Self::Infer => "infer",
            Self::Let => "let",
            Self::Match => "match",
            Self::Meta => "meta",
            Self::Mut => "mut",
            Self::New => "new",
            Self::Pkg => "pkg",
            Self::Pub => "pub",
            Self::Recur => "recur",
            Self::Ref => "ref",
            Self::Return => "return",
            Self::Sub => "sub",
            Self::Type => "type",
            Self::Use => "use",
            Self::Var => "var",
            Self::Via => "via",
            Self::Where => "where",
            Self::With => "with",
        }
    }

    pub const fn semantic_role(self) -> KwSemanticRole {
        match self {
            Self::Let | Self::Var | Self::Fn | Self::Ctl | Self::Type | Self::Eff | Self::Sub => {
                KwSemanticRole::Declaration
            }
            Self::Pub
            | Self::Pkg
            | Self::Meta
            | Self::Mut
            | Self::Ref
            | Self::New
            | Self::Via
            | Self::Infer => KwSemanticRole::Modifier,
            Self::As
            | Self::Defer
            | Self::Else
            | Self::If
            | Self::In
            | Self::Match
            | Self::Recur
            | Self::Return
            | Self::Use
            | Self::Where
            | Self::With => KwSemanticRole::Keyword,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u8)]
pub enum Prim {
    Bool,
    Int,
    F64,
    Str,
    Bytes,
    Never,
}

impl Prim {
    pub fn parse(word: &str) -> Option<Self> {
        match word {
            "bool" => Some(Self::Bool),
            "int" => Some(Self::Int),
            "f64" => Some(Self::F64),
            "str" => Some(Self::Str),
            "bytes" => Some(Self::Bytes),
            "never" => Some(Self::Never),
            _ => None,
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Bool => "bool",
            Self::Int => "int",
            Self::F64 => "f64",
            Self::Str => "str",
            Self::Bytes => "bytes",
            Self::Never => "never",
        }
    }
}

pub const KEYWORDS: &[&str] = &[
    "as", "ctl", "defer", "eff", "else", "fn", "if", "in", "infer", "let", "match", "meta", "mut",
    "new", "pkg", "pub", "recur", "ref", "return", "sub", "type", "use", "var", "via", "where",
    "with",
];

pub const PRIMITIVES: &[&str] = &["bool", "int", "f64", "str", "bytes", "never"];

pub fn word_kind(word: &str) -> Option<Word> {
    if matches!(word, "true" | "false") {
        return None;
    }
    if Kw::parse(word).is_some() {
        return Some(Word::Keyword);
    }
    if Prim::parse(word).is_some() {
        return Some(Word::Primitive);
    }
    if word == "_" {
        return Some(Word::Wildcard);
    }
    let first = *word.as_bytes().first()?;
    if !word.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
        return None;
    }
    if first.is_ascii_lowercase() || first == b'_' {
        return Some(Word::Value);
    }
    if !first.is_ascii_uppercase() {
        return None;
    }
    if word.len() == 1 || word.bytes().any(|b| b.is_ascii_lowercase()) {
        return Some(Word::Pascal);
    }
    let has_underscore = word.contains('_');
    let upper_count = word.bytes().filter(u8::is_ascii_uppercase).count();
    if has_underscore || upper_count >= 2 {
        Some(Word::Constant)
    } else {
        Some(Word::Pascal)
    }
}

/// Checks whether an identifier follows Ril's canonical casing convention for its lexical word
/// category (`snake_case` for `Word::Value`, `SCREAMING_SNAKE_CASE` for `Word::Constant`, strict
/// `PascalCase` without consecutive uppercase letters or underscores for `Word::Pascal`).
pub fn is_canonical_word(word: &str, kind: Word) -> bool {
    match kind {
        Word::Value => {
            let content = word.strip_prefix('_').unwrap_or(word);
            let Some(first) = content.as_bytes().first() else {
                return false;
            };
            first.is_ascii_lowercase()
                && content.split('_').all(|part| {
                    !part.is_empty()
                        && part
                            .bytes()
                            .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit())
                })
        }
        Word::Constant => {
            let has_underscore = word.contains('_');
            let upper_count = word.bytes().filter(u8::is_ascii_uppercase).count();
            word.len() > 1
                && word.as_bytes().first().is_some_and(u8::is_ascii_uppercase)
                && (has_underscore || upper_count >= 2)
                && word.split('_').all(|part| {
                    !part.is_empty()
                        && part
                            .bytes()
                            .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit())
                })
        }
        Word::Pascal => {
            if !word.as_bytes().first().is_some_and(u8::is_ascii_uppercase) {
                return false;
            }
            if word.len() == 1 {
                return true;
            }
            let mut previous_upper = false;
            let mut seen_lower = false;
            let mut upper_count = 0usize;
            for byte in word.bytes() {
                if byte.is_ascii_uppercase() {
                    if previous_upper {
                        return false;
                    }
                    previous_upper = true;
                    upper_count += 1;
                } else if byte.is_ascii_lowercase() || byte.is_ascii_digit() {
                    seen_lower |= byte.is_ascii_lowercase();
                    previous_upper = false;
                } else {
                    return false;
                }
            }
            seen_lower || upper_count == 1
        }
        Word::Wildcard | Word::Keyword | Word::Primitive => true,
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u8)]
pub enum Kind {
    Keyword(Kw),
    Primitive(Prim),
    Ident(IdentKind),
    Bool,
    Int,
    Char,
    Float,
    StringStart,
    StringChunk,
    StringEnd,
    InterpolationStart,
    InterpolationEnd,
    RawString,
    Bytes,
    RawBytes,
    // Structural delimiters & separators
    LParen,
    RParen,
    LBracket,
    RBracket,
    LBrace,
    RBrace,
    DotLBrace,
    Comma,
    Colon,
    Semi,
    // Atomic conflict / sigil punctuation
    Lt,
    Gt,
    Bang,
    Question,
    Caret,
    // Single-char operators & punctuation
    Dot,
    Eq,
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Tilde,
    Amp,
    Pipe,
    At,
    Backslash,
    // Unambiguous multi-char punctuation / operators
    ColonColon,
    Arrow,
    PipeGt,
    DotDot,
    DotDotEq,
    DotDotDot,
    EqEq,
    BangEq,
    AmpAmp,
    PipePipe,
    PlusEq,
    MinusEq,
    StarEq,
    SlashEq,
    PercentEq,
    AmpEq,
    PipeEq,
    CaretEq,
    // Line break, error recovery, EOF
    Newline,
    Unknown,
    Eof,
}

const _: () = assert!(std::mem::size_of::<Kind>() <= 2);

impl Kind {
    pub const fn word(self) -> Option<Word> {
        match self {
            Self::Keyword(_) => Some(Word::Keyword),
            Self::Primitive(_) => Some(Word::Primitive),
            Self::Ident(ident) => Some(ident.as_word()),
            _ => None,
        }
    }

    pub const fn is_punctuation(self) -> bool {
        matches!(
            self,
            Self::LParen
                | Self::RParen
                | Self::LBracket
                | Self::RBracket
                | Self::LBrace
                | Self::RBrace
                | Self::DotLBrace
                | Self::Comma
                | Self::Colon
                | Self::Semi
                | Self::Lt
                | Self::Gt
                | Self::Bang
                | Self::Question
                | Self::Caret
                | Self::Dot
                | Self::Eq
                | Self::Plus
                | Self::Minus
                | Self::Star
                | Self::Slash
                | Self::Percent
                | Self::Tilde
                | Self::Amp
                | Self::Pipe
                | Self::At
                | Self::Backslash
                | Self::ColonColon
                | Self::Arrow
                | Self::PipeGt
                | Self::DotDot
                | Self::DotDotEq
                | Self::DotDotDot
                | Self::EqEq
                | Self::BangEq
                | Self::AmpAmp
                | Self::PipePipe
                | Self::PlusEq
                | Self::MinusEq
                | Self::StarEq
                | Self::SlashEq
                | Self::PercentEq
                | Self::AmpEq
                | Self::PipeEq
                | Self::CaretEq
        )
    }

    /// True for structural brackets/separators excluded from LSP operator highlighting so
    /// editor bracket-pair colorization works cleanly.
    pub const fn is_structural_delimiter(self) -> bool {
        matches!(
            self,
            Self::LParen
                | Self::RParen
                | Self::LBracket
                | Self::RBracket
                | Self::LBrace
                | Self::RBrace
                | Self::DotLBrace
                | Self::Comma
                | Self::Semi
        )
    }

    pub const fn is_operator_highlight(self) -> bool {
        self.is_punctuation() && !self.is_structural_delimiter()
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ContextualTypeModifier {
    /// `opaque type`, `opaque(pkg) type`, `opaque linear type`, `opaque(pkg) linear type`.
    Opaque,
    /// `linear type` (including the `linear` token inside `opaque [ (pkg) ] linear type`).
    Linear,
    /// Invalid order `linear opaque [ (pkg) ] type`, recognized for parser error diagnostics.
    InvalidLinearOpaque,
}

fn tok_slice<'a>(tokens: &[Token], text: &'a str, idx: usize) -> Option<&'a str> {
    let tok = tokens.get(idx)?;
    text.get(tok.span.start..tok.span.end)
}

fn skip_opaque_scope(tokens: &[Token], idx: usize) -> usize {
    if tokens.get(idx).is_some_and(|t| t.kind == Kind::LParen) {
        let mut cursor = idx + 1;
        while tokens.get(cursor).is_some_and(|t| t.kind == Kind::Newline) {
            cursor += 1;
        }
        // Expect one scope token (e.g. `pkg`, or an invalid scope token for diagnostic reporting).
        if tokens
            .get(cursor)
            .is_some_and(|t| !matches!(t.kind, Kind::RParen | Kind::Eof))
        {
            cursor += 1;
        }
        while tokens.get(cursor).is_some_and(|t| t.kind == Kind::Newline) {
            cursor += 1;
        }
        if tokens.get(cursor).is_some_and(|t| t.kind == Kind::RParen) {
            return cursor + 1;
        }
    }
    idx
}

/// Classifies contextual `opaque` / `linear` modifiers introducing a `type` declaration.
/// Shared by the parser and LSP semantic tokens so contextual modifier recognition never drifts.
pub fn contextual_type_modifier_at(
    tokens: &[Token],
    text: &str,
    idx: usize,
) -> Option<ContextualTypeModifier> {
    let tok = tokens.get(idx)?;
    if tok.kind != Kind::Ident(IdentKind::Value) {
        return None;
    }
    match tok_slice(tokens, text, idx)? {
        "opaque" => {
            let after = skip_opaque_scope(tokens, idx + 1);
            if tokens
                .get(after)
                .is_some_and(|t| t.kind == Kind::Keyword(Kw::Type))
            {
                return Some(ContextualTypeModifier::Opaque);
            }
            if tokens
                .get(after)
                .is_some_and(|t| t.kind == Kind::Ident(IdentKind::Value))
                && tok_slice(tokens, text, after) == Some("linear")
                && tokens
                    .get(after + 1)
                    .is_some_and(|t| t.kind == Kind::Keyword(Kw::Type))
            {
                return Some(ContextualTypeModifier::Opaque);
            }
            None
        }
        "linear" => {
            if tokens
                .get(idx + 1)
                .is_some_and(|t| t.kind == Kind::Keyword(Kw::Type))
            {
                return Some(ContextualTypeModifier::Linear);
            }
            if tokens
                .get(idx + 1)
                .is_some_and(|t| t.kind == Kind::Ident(IdentKind::Value))
                && tok_slice(tokens, text, idx + 1) == Some("opaque")
            {
                let after = skip_opaque_scope(tokens, idx + 2);
                if tokens
                    .get(after)
                    .is_some_and(|t| t.kind == Kind::Keyword(Kw::Type))
                {
                    return Some(ContextualTypeModifier::InvalidLinearOpaque);
                }
            }
            None
        }
        _ => None,
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SigilModifier {
    /// `^mut` (2 tokens)
    SharedMut,
    /// `&^mut` (3 tokens)
    StateSharedMut,
    /// `&capture` (2 tokens)
    StateCapture,
    /// `&up` (2 tokens)
    StateUp,
    /// `&return` (2 tokens)
    StateReturn,
    /// `@io` (2 tokens)
    EffectIo,
    /// `@fn` (2 tokens)
    EffectFn,
    /// `@&` open effect + open state (2 tokens, only when `&` does not start a named `&...` clause)
    EffectAndState,
}

/// Classifies multi-token sigil-prefixed modifiers (`^mut`, `&^mut`, `&capture`, `&up`, `&return`,
/// `@io`, `@fn`, `@&`) starting at `idx`, returning `(modifier, token_count)`.
/// Shared by parser and LSP semantic tokens.
pub fn sigil_modifier_at(
    tokens: &[Token],
    text: &str,
    idx: usize,
) -> Option<(SigilModifier, usize)> {
    let tok = tokens.get(idx)?;
    let next = tokens.get(idx + 1)?;
    if !next.tight_left {
        return None;
    }
    match tok.kind {
        Kind::Caret if next.kind == Kind::Keyword(Kw::Mut) => Some((SigilModifier::SharedMut, 2)),
        Kind::Amp => match next.kind {
            Kind::Caret => {
                let third = tokens.get(idx + 2)?;
                if third.tight_left && third.kind == Kind::Keyword(Kw::Mut) {
                    Some((SigilModifier::StateSharedMut, 3))
                } else {
                    None
                }
            }
            Kind::Keyword(Kw::Return) => Some((SigilModifier::StateReturn, 2)),
            Kind::Ident(IdentKind::Value) => match tok_slice(tokens, text, idx + 1)? {
                "capture" => Some((SigilModifier::StateCapture, 2)),
                "up" => Some((SigilModifier::StateUp, 2)),
                _ => None,
            },
            _ => None,
        },
        Kind::At => match next.kind {
            Kind::Keyword(Kw::Fn) => Some((SigilModifier::EffectFn, 2)),
            Kind::Ident(IdentKind::Value) if tok_slice(tokens, text, idx + 1) == Some("io") => {
                Some((SigilModifier::EffectIo, 2))
            }
            Kind::Amp => {
                // If `&` begins a named state clause (e.g. `@&^mut`, `@&up`), leave `@` standalone
                // so the following `&...` is matched as its full multi-token state clause.
                if sigil_modifier_at(tokens, text, idx + 1).is_some() {
                    None
                } else {
                    Some((SigilModifier::EffectAndState, 2))
                }
            }
            _ => None,
        },
        _ => None,
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Token {
    pub kind: Kind,
    pub span: Span,
    pub tight_left: bool,
}

impl Token {
    pub fn text(self, source: &SourceFile) -> &str {
        source
            .text()
            .get(self.span.start..self.span.end)
            .unwrap_or_default()
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TriviaKind {
    Whitespace,
    LineComment,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Trivia {
    pub kind: TriviaKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct LexOutput {
    pub tokens: Vec<Token>,
    pub trivia: Vec<Trivia>,
    pub diagnostics: Vec<Diagnostic>,
}

pub fn lex(source: &SourceFile) -> Result<Vec<Token>, Diagnostic> {
    let output = lex_with_recovery(source);
    if let Some(first) = output.diagnostics.into_iter().next() {
        Err(first)
    } else {
        Ok(output.tokens)
    }
}

pub fn lex_with_recovery(source: &SourceFile) -> LexOutput {
    let mut lexer = Lexer {
        source,
        pos: 0,
        tokens: Vec::new(),
        trivia: Vec::new(),
        modes: Vec::new(),
    };
    let mut diagnostics = Vec::new();
    while !lexer.rest().is_empty() {
        let before = lexer.pos;
        let step = if matches!(lexer.modes.last(), Some(Mode::String { .. })) {
            lexer.string()
        } else {
            lexer.code()
        };
        if let Err(diag) = step {
            diagnostics.push(diag);
            // Recover safely while guaranteeing strict forward progress.
            if matches!(lexer.modes.last(), Some(Mode::String { .. })) {
                if lexer.first().is_none_or(|c| matches!(c, '\n' | '\r')) {
                    lexer.modes.pop();
                } else if lexer.pos == before {
                    lexer.bump();
                }
            } else if matches!(lexer.modes.last(), Some(Mode::Interpolation { .. })) {
                if lexer.first().is_none_or(|c| matches!(c, '\n' | '\r')) {
                    lexer.modes.pop();
                    if matches!(lexer.modes.last(), Some(Mode::String { .. })) {
                        lexer.modes.pop();
                    }
                    lexer.bump();
                } else if lexer.pos == before {
                    lexer.bump();
                }
            } else {
                if lexer.pos == before {
                    lexer.bump();
                }
                lexer.emit(Kind::Unknown, before);
            }
        }
    }
    while let Some(mode) = lexer.modes.pop() {
        let (code, start, message) = match mode {
            Mode::String { start } => (Code::E0107, start, "unterminated string"),
            Mode::Interpolation { start, .. } => (Code::E0112, start, "unclosed interpolation"),
        };
        diagnostics.push(lexer.error(code, start, message));
    }
    lexer.emit(Kind::Eof, lexer.pos);
    LexOutput {
        tokens: lexer.tokens,
        trivia: lexer.trivia,
        diagnostics,
    }
}

enum Mode {
    String {
        start: usize,
    },
    Interpolation {
        start: usize,
        braces: usize,
        nonempty: bool,
    },
}

struct Lexer<'a> {
    source: &'a SourceFile,
    pos: usize,
    tokens: Vec<Token>,
    trivia: Vec<Trivia>,
    modes: Vec<Mode>,
}

impl Lexer<'_> {
    fn rest(&self) -> &str {
        self.source.text().get(self.pos..).unwrap_or_default()
    }

    fn first(&self) -> Option<char> {
        self.rest().chars().next()
    }

    fn bump(&mut self) -> Option<char> {
        let ch = self.first()?;
        self.pos += ch.len_utf8();
        Some(ch)
    }

    fn take(&mut self, text: &str) -> bool {
        if self.rest().starts_with(text) {
            self.pos += text.len();
            true
        } else {
            false
        }
    }

    fn emit(&mut self, kind: Kind, start: usize) {
        let tight_left = self
            .tokens
            .last()
            .is_some_and(|prev| prev.span.end == start && prev.kind != Kind::Newline);
        self.tokens.push(Token {
            kind,
            span: self.source.span(start, self.pos),
            tight_left,
        });
    }

    fn error(&self, code: Code, start: usize, message: &str) -> Diagnostic {
        Diagnostic::error(code, self.source.span(start, self.pos), message)
    }

    fn code(&mut self) -> Result<(), Diagnostic> {
        let start = self.pos;
        let Some(ch) = self.first() else {
            return Ok(());
        };
        match ch {
            ' ' | '\t' => {
                while self.first().is_some_and(|c| matches!(c, ' ' | '\t')) {
                    self.bump();
                }
                self.trivia.push(Trivia {
                    kind: TriviaKind::Whitespace,
                    span: self.source.span(start, self.pos),
                });
                return Ok(());
            }
            '\n' => {
                self.check_literal_newline()?;
                self.pos += 1;
                self.emit(Kind::Newline, start);
                return Ok(());
            }
            _ => {}
        }
        if self.take("--") {
            self.pos += self.rest().find('\n').unwrap_or(self.rest().len());
            self.trivia.push(Trivia {
                kind: TriviaKind::LineComment,
                span: self.source.span(start, self.pos),
            });
            return Ok(());
        }
        if matches!(ch, '\0'..='\u{1f}' | '\u{7f}' | '\u{202a}'..='\u{202e}' | '\u{2066}'..='\u{2069}')
        {
            self.bump();
            return Err(self.error(Code::E0105, start, "disallowed source character"));
        }
        if let Some(Mode::Interpolation {
            start: opening,
            braces,
            nonempty,
        }) = self.modes.last_mut()
        {
            if ch == '}' && *braces == 0 {
                let (opening, nonempty) = (*opening, *nonempty);
                self.pos += 1;
                if !nonempty {
                    return Err(self.error(Code::E0112, opening, "empty interpolation"));
                }
                self.modes.pop();
                self.emit(Kind::InterpolationEnd, start);
                return Ok(());
            }
            *nonempty = true;
            match ch {
                '}' => *braces -= 1,
                '{' => *braces += 1,
                _ if self
                    .source
                    .text()
                    .get(start..)
                    .is_some_and(|text| text.starts_with(".{")) =>
                {
                    *braces += 1;
                }
                _ => {}
            }
        }
        if ch.is_ascii_digit() {
            return self.number(start);
        }
        if ch.is_ascii_alphabetic() || ch == '_' {
            if let Some(rest) = self.rest().strip_prefix("bytes") {
                let hashes = leading_hashes(rest);
                if rest.get(hashes..).is_some_and(|s| s.starts_with('"')) {
                    self.pos += 6 + hashes;
                    return if hashes == 0 {
                        self.bytes(start)
                    } else {
                        self.raw(start, hashes, true)
                    };
                }
            }
            self.bump();
            while self
                .first()
                .is_some_and(|c| c.is_ascii_alphanumeric() || c == '_')
            {
                self.bump();
            }
            let word = self.source.text().get(start..self.pos).unwrap_or_default();
            if matches!(word, "true" | "false") {
                self.emit(Kind::Bool, start);
                return Ok(());
            }
            let kind = if let Some(kw) = Kw::parse(word) {
                Kind::Keyword(kw)
            } else if let Some(prim) = Prim::parse(word) {
                Kind::Primitive(prim)
            } else {
                match word_kind(word) {
                    Some(Word::Value) => Kind::Ident(IdentKind::Value),
                    Some(Word::Pascal) => Kind::Ident(IdentKind::Pascal),
                    Some(Word::Constant) => Kind::Ident(IdentKind::Constant),
                    Some(Word::Wildcard) => Kind::Ident(IdentKind::Wildcard),
                    _ => return Err(self.error(Code::E0102, start, "malformed identifier")),
                }
            };
            self.emit(kind, start);
            return Ok(());
        }
        let hashes = leading_hashes(self.rest());
        if hashes > 0
            && self
                .rest()
                .get(hashes..)
                .is_some_and(|s| s.starts_with('"'))
        {
            self.pos += hashes + 1;
            return self.raw(start, hashes, false);
        }
        if self.take("\"") {
            self.emit(Kind::StringStart, start);
            self.modes.push(Mode::String { start });
            return Ok(());
        }
        if self.take("'") {
            return self.char_lit(start);
        }
        // Hybrid atomic punctuation:
        // - Keep unambiguous multi-char tokens (`.{`, `::`, `->`, `|>`, `..`, `..=`, `...`,
        //   `==`, `!=`, `&&`, `||`, `+=`..`^=`).
        // - Keep `<`, `>`, `!`, `?`, `^` atomic so generic angles, `!<`, `?.`, `??`, `^mut`,
        //   `<<`, `>>`, `<=`, `>=`, `<<=`, `>>=` compose cleanly in the parser cursor with zero
        //   token splitting.
        const MULTI_CHAR: &[(&str, Kind)] = &[
            ("...", Kind::DotDotDot),
            ("..=", Kind::DotDotEq),
            ("..", Kind::DotDot),
            (".{", Kind::DotLBrace),
            ("::", Kind::ColonColon),
            ("->", Kind::Arrow),
            ("|>", Kind::PipeGt),
            ("==", Kind::EqEq),
            ("!=", Kind::BangEq),
            ("&&", Kind::AmpAmp),
            ("||", Kind::PipePipe),
            ("+=", Kind::PlusEq),
            ("-=", Kind::MinusEq),
            ("*=", Kind::StarEq),
            ("/=", Kind::SlashEq),
            ("%=", Kind::PercentEq),
            ("&=", Kind::AmpEq),
            ("|=", Kind::PipeEq),
            ("^=", Kind::CaretEq),
        ];
        for &(text, kind) in MULTI_CHAR {
            if self.take(text) {
                self.emit(kind, start);
                return Ok(());
            }
        }
        self.bump();
        let kind = match ch {
            '(' => Kind::LParen,
            ')' => Kind::RParen,
            '[' => Kind::LBracket,
            ']' => Kind::RBracket,
            '{' => Kind::LBrace,
            '}' => Kind::RBrace,
            ',' => Kind::Comma,
            ':' => Kind::Colon,
            ';' => Kind::Semi,
            '<' => Kind::Lt,
            '>' => Kind::Gt,
            '!' => Kind::Bang,
            '?' => Kind::Question,
            '^' => Kind::Caret,
            '.' => Kind::Dot,
            '=' => Kind::Eq,
            '+' => Kind::Plus,
            '-' => Kind::Minus,
            '*' => Kind::Star,
            '/' => Kind::Slash,
            '%' => Kind::Percent,
            '~' => Kind::Tilde,
            '&' => Kind::Amp,
            '|' => Kind::Pipe,
            '@' => Kind::At,
            '\\' => Kind::Backslash,
            _ => Kind::Unknown,
        };
        self.emit(kind, start);
        Ok(())
    }

    fn check_literal_newline(&self) -> Result<(), Diagnostic> {
        if let Some(Mode::Interpolation { start, .. }) = self.modes.last() {
            return Err(self.error(Code::E0112, *start, "interpolation crosses a line boundary"));
        }
        Ok(())
    }

    fn number(&mut self, start: usize) -> Result<(), Diagnostic> {
        let base = match self.rest().get(..2) {
            Some("0x" | "0X") => 16,
            Some("0o" | "0O") => 8,
            Some("0b" | "0B") => 2,
            _ => 10,
        };
        if base != 10 {
            self.pos += 2;
        }
        let digits = self.digits(base, start)?;
        let mut float = false;
        if base == 10
            && self
                .rest()
                .strip_prefix('.')
                .is_some_and(|rest| rest.starts_with(|c: char| c.is_ascii_digit()))
        {
            self.pos += 1;
            self.digits(10, start)?;
            float = true;
        }
        if base == 10 && (self.take("e") || self.take("E")) {
            if !self.take("+") {
                self.take("-");
            }
            if !self.digits(10, start)? {
                return Err(self.error(Code::E0111, start, "missing exponent digits"));
            }
            float = true;
        }
        if !digits
            || self
                .first()
                .is_some_and(|c| c.is_ascii_alphanumeric() || c == '_')
        {
            while self
                .first()
                .is_some_and(|c| c.is_ascii_alphanumeric() || c == '_')
            {
                self.bump();
            }
            return Err(self.error(Code::E0111, start, "malformed numeric literal"));
        }
        self.emit(if float { Kind::Float } else { Kind::Int }, start);
        Ok(())
    }

    fn digits(&mut self, base: u32, start: usize) -> Result<bool, Diagnostic> {
        let mut found = false;
        while self.first().is_some_and(|c| c.is_digit(base)) {
            self.bump();
            found = true;
            if self.take("_") && !self.first().is_some_and(|c| c.is_digit(base)) {
                return Err(self.error(Code::E0111, start, "underscore must separate digits"));
            }
        }
        Ok(found)
    }

    fn raw(&mut self, start: usize, hashes: usize, bytes: bool) -> Result<(), Diagnostic> {
        let end = format!("\"{}", "#".repeat(hashes));
        while let Some(ch) = self.first() {
            if self.take(&end) {
                self.emit(
                    if bytes {
                        Kind::RawBytes
                    } else {
                        Kind::RawString
                    },
                    start,
                );
                return Ok(());
            }
            let offset = self.pos;
            self.bump();
            if ch == '\n' {
                self.check_literal_newline()?;
            }
            if bytes && !matches!(ch, '\t' | '\n' | ' '..='~') {
                return Err(self.error(Code::E0110, offset, "invalid raw byte character"));
            }
        }
        Err(self.error(Code::E0107, start, "unterminated raw literal"))
    }

    fn bytes(&mut self, start: usize) -> Result<(), Diagnostic> {
        loop {
            let offset = self.pos;
            match self.bump() {
                Some('"') => {
                    self.emit(Kind::Bytes, start);
                    return Ok(());
                }
                Some('\n' | '\r') | None => {
                    return Err(self.error(Code::E0107, start, "unterminated byte literal"));
                }
                Some('\\') => self.escape(offset, EscapeKind::Bytes)?,
                Some(' '..='~') => {}
                _ => return Err(self.error(Code::E0110, offset, "invalid byte character")),
            }
        }
    }

    fn string(&mut self) -> Result<(), Diagnostic> {
        let chunk = self.pos;
        while let Some(ch) = self.first() {
            let offset = self.pos;
            match ch {
                '\n' | '\r' => break,
                '"' => {
                    self.emit_chunk(chunk);
                    self.pos += 1;
                    self.emit(Kind::StringEnd, offset);
                    self.modes.pop();
                    return Ok(());
                }
                '\\' => {
                    self.pos += 1;
                    self.escape(offset, EscapeKind::String)?;
                }
                '{' if !self.take("{{") => {
                    self.emit_chunk(chunk);
                    self.pos += 1;
                    self.emit(Kind::InterpolationStart, offset);
                    self.modes.push(Mode::Interpolation {
                        start: offset,
                        braces: 0,
                        nonempty: false,
                    });
                    return Ok(());
                }
                '}' if !self.take("}}") => {
                    self.pos += 1;
                    return Err(self.error(Code::E0112, offset, "unmatched interpolation brace"));
                }
                '{' | '}' => {}
                _ => {
                    self.bump();
                }
            }
        }
        let start = match self.modes.last() {
            Some(Mode::String { start }) => *start,
            _ => chunk,
        };
        Err(self.error(Code::E0107, start, "unterminated string"))
    }

    fn emit_chunk(&mut self, start: usize) {
        if start < self.pos {
            self.emit(Kind::StringChunk, start);
        }
    }

    fn char_lit(&mut self, start: usize) -> Result<(), Diagnostic> {
        let Some(ch) = self.first() else {
            return Err(self.error(Code::E0107, start, "unterminated character literal"));
        };
        if matches!(ch, '\n' | '\r') {
            return Err(self.error(Code::E0107, start, "unterminated character literal"));
        }
        if ch == '\'' {
            self.pos += 1;
            return Err(self.error(Code::E0107, start, "empty character literal"));
        }
        if ch == '\\' {
            let offset = self.pos;
            self.pos += 1;
            self.escape(offset, EscapeKind::Char)?;
        } else if matches!(
            ch,
            '\0'..='\u{1f}' | '\u{7f}' | '\u{202a}'..='\u{202e}' | '\u{2066}'..='\u{2069}'
        ) {
            let offset = self.pos;
            self.bump();
            return Err(self.error(Code::E0105, offset, "disallowed source character"));
        } else {
            self.bump();
        }
        if self.take("'") {
            self.emit(Kind::Char, start);
            return Ok(());
        }
        if self.first().is_none_or(|c| matches!(c, '\n' | '\r')) {
            return Err(self.error(Code::E0107, start, "unterminated character literal"));
        }
        while let Some(c) = self.first() {
            if matches!(c, '\n' | '\r') {
                break;
            }
            self.bump();
            if c == '\'' {
                break;
            }
        }
        Err(self.error(
            Code::E0107,
            start,
            "character literal must contain a single Unicode scalar",
        ))
    }

    fn escape(&mut self, start: usize, kind: EscapeKind) -> Result<(), Diagnostic> {
        let code = if kind == EscapeKind::Bytes {
            Code::E0110
        } else {
            Code::E0108
        };
        match self.bump() {
            Some('\\' | '"' | 'n' | 'r' | 't' | '0') => Ok(()),
            Some('\'') if kind == EscapeKind::Char => Ok(()),
            Some('x') if kind == EscapeKind::Bytes => {
                for _ in 0..2 {
                    if !self.first().is_some_and(|c| c.is_ascii_hexdigit()) {
                        return Err(self.error(code, start, "byte escape needs two hex digits"));
                    }
                    self.pos += 1;
                }
                Ok(())
            }
            Some('u') if kind != EscapeKind::Bytes && self.take("{") => {
                let digits = self
                    .rest()
                    .bytes()
                    .take_while(u8::is_ascii_hexdigit)
                    .count();
                let hex = self.rest().get(..digits).unwrap_or_default();
                let value = (1..=6)
                    .contains(&digits)
                    .then(|| u32::from_str_radix(hex, 16).ok())
                    .flatten();
                self.pos += digits;
                if !self.take("}") || value.and_then(char::from_u32).is_none() {
                    return Err(self.error(Code::E0109, start, "invalid Unicode scalar escape"));
                }
                Ok(())
            }
            _ => Err(self.error(code, start, "invalid escape")),
        }
    }
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum EscapeKind {
    String,
    Bytes,
    Char,
}

fn leading_hashes(text: &str) -> usize {
    text.bytes().take_while(|&byte| byte == b'#').count()
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use lang_source::span::FileId;

    use super::*;

    #[test]
    fn lex_with_recovery_collects_multiple_errors_and_preserves_trivia() {
        let src = SourceFile::from_bytes(
            FileId(1),
            PathBuf::from("pkg/recover.ril"),
            b"-- header comment\nlet a = 1.0e+\n-- middle comment\nlet b = 2.0e+\n",
        )
        .unwrap_or_else(|e| lang_source::ice!("{e:?}"));
        let output = lex_with_recovery(&src);
        assert_eq!(output.diagnostics.len(), 2);
        assert!(
            output
                .diagnostics
                .iter()
                .all(|d| d.code == Some(Code::E0111))
        );
        assert!(
            output
                .trivia
                .iter()
                .filter(|t| t.kind == TriviaKind::LineComment)
                .count()
                == 2
        );
        assert!(
            output
                .trivia
                .iter()
                .any(|t| t.kind == TriviaKind::Whitespace)
        );
    }

    #[test]
    fn tight_brace_unary_minus_lexes_as_brace_and_minus() {
        let src = SourceFile::from_bytes(
            FileId(2),
            PathBuf::from("pkg/neg.ril"),
            b"fn neg() -> int {-1}\n",
        )
        .unwrap_or_else(|e| lang_source::ice!("{e:?}"));
        let tokens = lex(&src).unwrap_or_else(|e| lang_source::ice!("{e:?}"));
        let texts: Vec<_> = tokens
            .iter()
            .filter(|t| t.kind != Kind::Newline && t.kind != Kind::Eof)
            .map(|t| t.text(&src))
            .collect();
        assert_eq!(
            texts,
            ["fn", "neg", "(", ")", "->", "int", "{", "-", "1", "}"]
        );
    }

    #[test]
    fn word_kind_and_canonical_casing_classify_pascal_and_constants() {
        for pascal in ["T", "T1", "V2", "A10", "V2Beta", "Sha256", "Point"] {
            assert_eq!(word_kind(pascal), Some(Word::Pascal), "{pascal}");
            assert!(is_canonical_word(pascal, Word::Pascal), "{pascal}");
            assert!(!is_canonical_word(pascal, Word::Constant), "{pascal}");
        }
        for constant in ["PI", "IO", "A_1", "V1_0", "MAX_LEN", "A2B"] {
            assert_eq!(word_kind(constant), Some(Word::Constant), "{constant}");
            assert!(is_canonical_word(constant, Word::Constant), "{constant}");
            assert!(!is_canonical_word(constant, Word::Pascal), "{constant}");
        }
    }

    #[test]
    fn bare_cr_is_rejected_with_e0105() {
        let src = SourceFile::from_bytes(
            FileId(3),
            PathBuf::from("pkg/cr.ril"),
            b"let a = 1\rlet b = 2\n",
        )
        .unwrap_or_else(|e| lang_source::ice!("{e:?}"));
        let err = lex(&src).expect_err("bare CR should fail E0105");
        assert_eq!(err.code, Some(Code::E0105));
    }

    #[test]
    fn hybrid_atomic_splits_conflict_tokens_and_preserves_unambiguous_ops() {
        let src = SourceFile::from_bytes(
            FileId(4),
            PathBuf::from("pkg/ops.ril"),
            b"<!<int, str>>==<!<int, str>> ^mut &^mut a??b a?.b\n",
        )
        .unwrap_or_else(|e| lang_source::ice!("{e:?}"));
        let tokens = lex(&src).unwrap_or_else(|e| lang_source::ice!("{e:?}"));
        let kinds: Vec<_> = tokens
            .iter()
            .filter(|t| !matches!(t.kind, Kind::Newline | Kind::Eof))
            .map(|t| t.kind)
            .collect();
        assert_eq!(
            kinds,
            [
                Kind::Lt,
                Kind::Bang,
                Kind::Lt,
                Kind::Primitive(Prim::Int),
                Kind::Comma,
                Kind::Primitive(Prim::Str),
                Kind::Gt,
                Kind::Gt,
                Kind::EqEq,
                Kind::Lt,
                Kind::Bang,
                Kind::Lt,
                Kind::Primitive(Prim::Int),
                Kind::Comma,
                Kind::Primitive(Prim::Str),
                Kind::Gt,
                Kind::Gt,
                Kind::Caret,
                Kind::Keyword(Kw::Mut),
                Kind::Amp,
                Kind::Caret,
                Kind::Keyword(Kw::Mut),
                Kind::Ident(IdentKind::Value),
                Kind::Question,
                Kind::Question,
                Kind::Ident(IdentKind::Value),
                Kind::Ident(IdentKind::Value),
                Kind::Question,
                Kind::Dot,
                Kind::Ident(IdentKind::Value),
            ]
        );
    }

    #[test]
    fn keywords_and_primitives_tables_match_enums() {
        for &kw in KEYWORDS {
            let parsed = Kw::parse(kw).expect("keyword enum missing");
            assert_eq!(parsed.as_str(), kw);
        }
        for &prim in PRIMITIVES {
            let parsed = Prim::parse(prim).expect("primitive enum missing");
            assert_eq!(parsed.as_str(), prim);
        }
    }

    #[test]
    fn char_literals_lex_valid_and_reject_invalid_forms() {
        let valid = SourceFile::from_bytes(
            FileId(4),
            PathBuf::from("pkg/chars.ril"),
            "let xs = ['a', '\\'', '\"', '\\\"', '\\\\', '\\n', '\\u{3bb}', 'λ']\n".as_bytes(),
        )
        .unwrap_or_else(|e| lang_source::ice!("{e:?}"));
        let tokens = lex(&valid).unwrap_or_else(|e| lang_source::ice!("{e:?}"));
        let chars: Vec<&str> = tokens
            .iter()
            .filter(|t| t.kind == Kind::Char)
            .map(|t| t.text(&valid))
            .collect();
        assert_eq!(
            chars,
            vec![
                "'a'",
                "'\\''",
                "'\"'",
                "'\\\"'",
                "'\\\\'",
                "'\\n'",
                "'\\u{3bb}'",
                "'λ'"
            ]
        );

        for (src, expected) in [
            ("let x = ''\n", Code::E0107),
            ("let x = 'ab'\n", Code::E0107),
            ("let x = 'a\n", Code::E0107),
            ("let x = '\\q'\n", Code::E0108),
            ("let x = '\\u{D800}'\n", Code::E0109),
            ("let x = \"don\\'t\"\n", Code::E0108),
            ("let x = '\x07'\n", Code::E0105),
        ] {
            let file =
                SourceFile::from_bytes(FileId(5), PathBuf::from("pkg/bad.ril"), src.as_bytes())
                    .unwrap_or_else(|e| lang_source::ice!("{e:?}"));
            let out = lex_with_recovery(&file);
            assert!(
                out.diagnostics.iter().any(|d| d.code == Some(expected)),
                "expected {expected:?} for {src:?}, got {:?}",
                out.diagnostics
            );
        }
    }
}
