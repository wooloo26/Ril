//! An expansion has its own token coordinates. Never use a displayed span as
//! the key for binding resolution, access facts or integer proofs.
use super::super::{DefinitionId, File, Program, ScopeId};
use lang_source::{
    diag::Diagnostic,
    span::{SourceFile, Span},
};
use lang_syntax::lexer::{Kind, Kw, Token};
use std::sync::Arc;

#[derive(Clone, Copy, Debug)]
pub(crate) struct Origin {
    pub authored: Span,
    pub context: usize,
    pub invocation: Option<Span>,
    pub probe: bool,
    pub strict: bool,
    /// A reference to an omitted type argument in a generated annotation.
    pub inferred: bool,
}

impl File {
    pub(crate) fn origin(&self, span: Span) -> Origin {
        let direct = Origin {
            authored: span,
            context: 0,
            invocation: None,
            probe: false,
            strict: false,
            inferred: false,
        };
        if self.origins.is_empty() {
            return direct;
        }
        let start = self
            .tokens()
            .partition_point(|token| token.span.end <= span.start);
        let Some(&first) = self.origins.get(start) else {
            return direct;
        };
        let end = self
            .tokens()
            .partition_point(|token| token.span.start < span.end);
        if end <= start + 1 {
            return first;
        }
        let Some(&last) = self.origins.get(end - 1) else {
            return first;
        };
        let authored = if first.context == last.context && first.authored.file == last.authored.file
        {
            first.authored.join(last.authored)
        } else {
            let a = first.invocation.unwrap_or(first.authored);
            let b = last.invocation.unwrap_or(last.authored);
            if a.file == b.file { a.join(b) } else { a }
        };
        Origin { authored, ..first }
    }

    /// Share the inference variable across annotations of one invocation.
    /// The authored parameter identifies its binder across imported files.
    pub fn inferred_template_parameter(&self, span: Span) -> Option<(usize, Span)> {
        let origin = self.origin(span);
        origin.inferred.then_some((origin.context, origin.authored))
    }

    /// Map a semantic location to the user's program. A generated location
    /// points to the invocation, with its definition available separately.
    pub fn authored_span(&self, span: Span) -> Span {
        if let Some(source) = self.authored_source_span(span) {
            return source;
        }
        let origin = self.origin(span);
        origin.invocation.unwrap_or(origin.authored)
    }

    /// An edit needs stronger evidence than a diagnostic. Every byte of the
    /// selection must belong to one unchanged, contiguous caller range.
    pub fn authored_source_span(&self, span: Span) -> Option<Span> {
        if span.file != self.id || span.start > span.end {
            return None;
        }
        if self.origins.is_empty() {
            return Some(span);
        }
        let tokens = self.tokens();
        let from = tokens.partition_point(|token| token.span.end < span.start);
        let to = tokens.partition_point(|token| token.span.start <= span.end);
        let empty = span.start == span.end;
        // Include both neighbors for an insertion or a boundary in trivia.
        let start = if let Some(first) = tokens.get(from)
            && first.span.start > span.start
        {
            from.saturating_sub(1)
        } else {
            from
        };
        let stop = if to < tokens.len() && (to == 0 || tokens.get(to - 1)?.span.end < span.end) {
            to + 1
        } else {
            to
        };
        // For a whitespace edit between adjacent tokens both neighbors must
        // agree on the offset, just as for a zero-width insertion.
        let only_gap = !tokens
            .get(start..stop)?
            .iter()
            .any(|token| token.span.end > span.start && token.span.start < span.end);
        let mut delta = None;
        for (token, origin) in tokens
            .get(start..stop)?
            .iter()
            .zip(self.origins.get(start..stop)?)
        {
            if !empty && !only_gap && (token.span.end == span.start || token.span.start == span.end)
            {
                continue;
            }
            if origin.context != 0 || origin.authored.file != self.id {
                return None;
            }
            let shift = origin.authored.start as i128 - token.span.start as i128;
            if delta.is_some_and(|previous| previous != shift) {
                return None;
            }
            delta = Some(shift);
        }
        let delta = delta?;
        let original = Span::new(
            self.id,
            usize::try_from(span.start as i128 + delta).ok()?,
            usize::try_from(span.end as i128 + delta).ok()?,
        );
        let expected = self
            .original()
            .source_text()
            .get(original.start..original.end)?;
        (self.source_text().get(span.start..span.end)? == expected).then_some(original)
    }

    /// Outermost invocations and their extents in the checked program.
    /// A generated block may interleave its own tokens with caller inputs.
    /// Use the whole extent, never concatenate individual projected slices.
    pub fn expansion_ranges(&self) -> Vec<(Span, Span)> {
        let mut ranges = self.macro_output_ranges().into_iter().collect::<Vec<_>>();
        ranges.sort_by_key(|(site, _)| (site.start, std::cmp::Reverse(site.end)));
        let mut end = 0;
        ranges.retain(|(site, _)| {
            if site.start < end {
                return false;
            }
            end = site.end;
            true
        });
        ranges
    }

    pub fn expanded_offset(&self, offset: usize) -> Option<usize> {
        if self.origins.is_empty() {
            return Some(offset);
        }
        self.tokens()
            .iter()
            .zip(self.origins.iter())
            .find_map(|(token, origin)| {
                if origin.context == 0
                    && (origin.authored.start..=origin.authored.end).contains(&offset)
                {
                    Some(token.span.start + (offset - origin.authored.start))
                } else {
                    None
                }
            })
    }

    pub(crate) fn project_diagnostic(&self, diagnostic: &mut Diagnostic) {
        if self.origins.is_empty() {
            return;
        }
        let original = diagnostic
            .primary
            .filter(|span| span.file == self.id)
            .map(|span| self.origin(span));
        diagnostic.project_spans(|span| {
            if span.file == self.id {
                self.authored_span(span)
            } else {
                span
            }
        });
        // Keep the full parent chain in inspect, but show just the relevant
        // authored location in a normal diagnostic.
        if let Some(origin) = original
            && let Some(invocation) = origin.invocation
            && origin.authored != diagnostic.primary.unwrap_or_default()
        {
            let trace =
                self.macro_expansions().iter().rev().find(|entry| {
                    entry.invocation == invocation && entry.context == origin.context
                });
            if origin.authored.file == self.id {
                diagnostic.add_label(
                    origin.authored,
                    trace.map_or_else(
                        || "generated here".to_owned(),
                        |entry| format!("generated by '{}'", entry.path),
                    ),
                );
            } else if let Some(entry) = trace
                && let Some(definition) = entry.definition
            {
                diagnostic.add_label(definition, format!("'{}' declared here", entry.path));
            }
        }
    }

    /// The source token that owns a static resource path. A definition-site
    /// literal keeps its defining module even when diagnostics point to a call.
    pub fn token_source(&self, span: Span) -> Span {
        self.origin(span).authored
    }
}

impl Program {
    pub fn template_scope(&self, source: Span) -> Option<ScopeId> {
        let root = self.roots.get(&source.file.0)?;
        let file = self.file(source.file);
        let scope = self
            .scopes
            .iter()
            .enumerate()
            .filter(|(_, scope)| scope.file == source.file)
            .filter_map(|(index, scope)| {
                let statement = scope.sub_stmt?;
                let bounds = file.authored_span(file.ast.stmt(statement).span);
                (bounds.start <= source.start && source.end <= bounds.end)
                    .then_some((bounds.end - bounds.start, ScopeId(index)))
            })
            .min_by_key(|(length, _)| *length)
            .map_or(*root, |(_, scope)| scope);
        Some(scope)
    }

    /// Resolve a free name in an unexpanded template without importing the
    /// caller's bindings or recording the name as a runtime reference.
    pub fn resolve_template_path(&self, path: &lang_syntax::syntax::Path) -> Option<DefinitionId> {
        let source = self.file(path.span.file).token_source(path.span);
        self.resolve_static_path(self.template_scope(source)?, path)
    }

    pub fn project_diagnostics(&self, diagnostics: &mut Vec<Diagnostic>) {
        use lang_source::diag::Code;
        for diagnostic in diagnostics.iter_mut() {
            if let Some(span) = diagnostic.primary
                && let Some(file) = self.files.get(&span.file.0)
            {
                file.project_diagnostic(diagnostic);
            }
        }
        if diagnostics.len() < 2 {
            return;
        }
        // An ill-typed input can produce downstream operator and return
        // mismatches at every insertion. Only suppress errors attributed to
        // the entire invocation. Errors in other source inputs remain visible.
        let mut invalid = std::collections::BTreeSet::new();
        for issue in diagnostics.iter() {
            if issue.code != Some(Code::E0301) {
                continue;
            }
            let Some(point) = issue.primary else { continue };
            let Some(file) = self.files.get(&point.file.0) else {
                continue;
            };
            for expansion in file.macro_expansions() {
                if expansion.invocation.file == point.file
                    && expansion.invocation.start < point.start
                    && point.end < expansion.invocation.end
                    && expansion.inputs.iter().any(|input| {
                        input.span.file == point.file
                            && input.span.start <= point.start
                            && point.end <= input.span.end
                    })
                {
                    invalid.insert(expansion.invocation);
                }
            }
        }
        if !invalid.is_empty() {
            diagnostics.retain(|issue| {
                !matches!(issue.code, Some(Code::E0301 | Code::E0327 | Code::E0344))
                    || issue.primary.is_none_or(|span| !invalid.contains(&span))
            });
        }
    }
}

/// The virtual backing text is only for the parser's token spelling and
/// locations. The parser consumes these tokens directly, without re-lexing.
#[derive(Default)]
pub(super) struct Writer {
    text: String,
    tokens: Vec<Token>,
    origins: Vec<Origin>,
    fragment_modules: Vec<(usize, bool)>,
    pub(super) macro_inputs: Vec<crate::MacroInput>,
    pub(super) static_helpers: std::collections::BTreeMap<Span, lang_syntax::syntax::Path>,
}

impl Writer {
    pub(super) fn push(&mut self, kind: Kind, spelling: &str, tight: bool, origin: Origin) {
        let needs_word_sep = self
            .text
            .as_bytes()
            .last()
            .zip(spelling.as_bytes().first())
            .is_some_and(|(&prev, &next)| {
                (prev.is_ascii_alphanumeric() || prev == b'_')
                    && (next.is_ascii_alphanumeric() || next == b'_')
            });
        if (!tight || needs_word_sep)
            && !self.text.is_empty()
            && !self.text.ends_with('\n')
            && kind != Kind::Newline
        {
            self.text.push(' ');
        }
        let start = self.text.len();
        self.text.push_str(spelling);
        self.tokens.push(Token {
            kind,
            tight_left: tight && !needs_word_sep,
            span: Span::new(origin.authored.file, start, self.text.len()),
        });
        self.origins.push(origin);
    }

    pub(super) fn binding(&mut self, name: &str, origin: Origin) {
        self.push(
            Kind::Ident(lang_syntax::lexer::IdentKind::Value),
            name,
            false,
            origin,
        );
    }

    pub(super) fn punctuation(&mut self, kind: Kind, origin: Origin) {
        let spelling = match kind {
            Kind::LBrace => "{",
            Kind::RBrace => "}",
            Kind::LParen => "(",
            Kind::RParen => ")",
            Kind::Colon => ":",
            Kind::Eq => "=",
            Kind::Semi => ";",
            Kind::Comma => ",",
            Kind::Keyword(Kw::Let) => "let",
            Kind::Keyword(Kw::Meta) => "meta",
            _ => lang_source::ice!("not a template punctuation token: {kind:?}"),
        };
        self.push(kind, spelling, false, origin);
    }

    pub(super) fn copy_fragment_binding(&mut self, file: &File, token: Token) {
        if let Some(bound) = file.ast.fragment_module(token.span.start) {
            self.fragment_modules.push((self.tokens.len(), bound));
        }
    }

    pub(super) fn copy(&mut self, file: &File, token: Token) {
        self.copy_fragment_binding(file, token);
        let origin = file.origin(token.span);
        // Leave original source ranges byte-for-byte intact. A comment can
        // matter to documentation, lint directives and source reflection.
        if origin.context == 0 {
            let previous = self.origins.last().map_or(Some(0), |last| {
                (last.context == 0).then_some(last.authored.end)
            });
            if let Some(previous) = previous
                && let Some(gap) = file
                    .original()
                    .source_text()
                    .get(previous..origin.authored.start)
                && file
                    .original()
                    .tokens_in(Span::new(file.id, previous, origin.authored.start))
                    .is_empty()
            {
                self.text.push_str(gap);
                let start = self.text.len();
                self.text.push_str(token.text(file.source()));
                self.tokens.push(Token {
                    span: Span::new(file.id, start, self.text.len()),
                    ..token
                });
                self.origins.push(origin);
                return;
            }
        }
        self.push(
            token.kind,
            token.text(file.source()),
            token.tight_left,
            origin,
        );
    }

    pub(super) fn fragment(&mut self, file: &File, span: Span, context: usize, invocation: Span) {
        for &token in file.tokens_in(span) {
            let origin = Origin {
                context,
                invocation: Some(invocation),
                probe: false,
                strict: false,
                inferred: false,
                authored: file.origin(token.span).authored,
            };
            self.push(
                token.kind,
                token.text(file.source()),
                token.tight_left,
                origin,
            );
        }
    }

    /// The pattern can export only explicit binding sites. References in
    /// the same pattern retain their original lexical context.
    pub(super) fn write_pattern(
        mut self,
        writer: &mut Self,
        file: &File,
        call: Span,
        explicit: &std::collections::BTreeSet<Span>,
        generated: Origin,
    ) -> Result<(), Diagnostic> {
        use lang_source::diag::Code;
        self.push(Kind::Eof, "", false, generated);
        let source = SourceFile::from_bytes(file.id, file.path.clone(), self.text.as_bytes())?;
        for token in &mut self.tokens {
            token.span.file = file.id;
        }
        let bindings = lang_syntax::parser::parse_template_pattern(&source, &self.tokens).map_err(
            |mut diagnostic| {
                diagnostic.project_spans(|_| call);
                diagnostic
            },
        )?;
        let context = file.origin(call).context;
        writer.punctuation(Kind::LParen, generated);
        for (token, mut origin) in self.tokens.iter().zip(self.origins) {
            if bindings.contains(&token.span) {
                if !explicit.contains(&origin.authored) {
                    return Err(Diagnostic::error(
                        Code::E0810,
                        call,
                        "a generated pattern binding requires an explicit identifier",
                    ));
                }
                origin.context = context;
            }
            if token.kind != Kind::Eof {
                writer.push(token.kind, token.text(&source), token.tight_left, origin);
            }
        }
        writer.punctuation(Kind::RParen, generated);
        Ok(())
    }

    /// Parse the generated fragment on its own. Delimiters used to validate
    /// a list do not belong to the output. A type takes one grouped slot.
    pub(super) fn write_slot(
        mut self,
        writer: &mut Self,
        file: &File,
        position: lang_syntax::macro_syntax::MacroPosition,
        generated: Origin,
    ) -> Result<usize, Diagnostic> {
        let source = SourceFile::from_bytes(file.id, file.path.clone(), self.text.as_bytes())?;
        for token in &mut self.tokens {
            token.span.file = file.id;
        }
        let count = lang_syntax::parser::parse_template_slot(&source, &self.tokens, position)?;
        let list = position.comma_separated();
        let offset = usize::from(list);
        let mut end = self.tokens.len() - offset - 1;
        while end > offset
            && self
                .tokens
                .get(end - 1)
                .is_some_and(|token| token.kind == Kind::Newline)
        {
            end -= 1;
        }
        if list
            && end > offset
            && self
                .tokens
                .get(end - 1)
                .is_some_and(|token| token.kind == Kind::Comma)
        {
            end -= 1;
        }
        if !list {
            writer.punctuation(Kind::LParen, generated);
        }
        for (token, origin) in self.tokens.iter().zip(&self.origins).take(end).skip(offset) {
            writer.push(token.kind, token.text(&source), token.tight_left, *origin);
        }
        if !list {
            writer.punctuation(Kind::RParen, generated);
        }
        Ok(count)
    }

    pub(super) fn finish(mut self, file: &mut File) -> Result<(), Diagnostic> {
        let source = SourceFile::from_bytes(file.id, file.path.clone(), self.text.as_bytes())?;
        for token in &mut self.tokens {
            token.span.file = file.id;
        }
        let modules = self
            .fragment_modules
            .into_iter()
            .filter_map(|(index, bound)| {
                self.tokens
                    .get(index)
                    .map(|token| (token.span.start, bound))
            })
            .collect();
        let parsed = lang_syntax::parser::parse_expanded(&source, &self.tokens, file.kind, modules);
        if file.original.is_none() {
            file.original = Some(Arc::new(file.clone()));
        }
        file.source = source;
        file.tokens = Arc::new(self.tokens);
        file.origins = Arc::from(self.origins);
        file.trivia = None;
        file.ast = Arc::new(parsed?);
        Ok(())
    }
}
