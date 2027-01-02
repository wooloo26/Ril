//! Source-level expansion records for inspection and navigation. Store
//! identities and spans only. Rendering generated text is an explicit query.
use super::{CallSite, File, arguments, body, imports};
use crate::Program;
use lang_source::span::Span;
use lang_syntax::{
    lexer::Kind,
    macro_syntax::{InputKind, MacroParameterType},
    syntax::{Path, StmtKind},
};
use std::{collections::BTreeMap, sync::Arc};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MacroInputMode {
    Strict,
    Static,
    Quote,
    Generator,
    Inline,
    Body,
}

impl MacroInputMode {
    pub fn name(self) -> &'static str {
        match self {
            Self::Strict => "strict",
            Self::Static => "meta",
            Self::Quote => "quote",
            Self::Generator => "generator",
            Self::Inline => "inline",
            Self::Body => "body",
        }
    }
}

#[derive(Clone, Debug)]
pub struct MacroInput {
    pub name: Option<String>,
    pub span: Span,
    pub mode: MacroInputMode,
}

#[derive(Clone, Debug)]
pub struct MacroExpansion {
    pub path: String,
    pub reference: Span,
    pub invocation: Span,
    pub definition: Option<Span>,
    /// Inputs in source order. Only strict inputs have an evaluation order.
    pub inputs: Vec<MacroInput>,
    /// Index into this file's trace, never into the generated syntax tree.
    pub parent: Option<usize>,
    pub(super) context: usize,
    pub(super) static_helpers: BTreeMap<Span, Path>,
}

pub(super) fn input_span(file: &File, span: Span) -> Span {
    let source = file.origin(span);
    if source.invocation.is_none() {
        return source.authored;
    }
    // A forwarded block is surrounded by synthetic type-checking syntax.
    // Recover the caller's actual tokens, leaving the wrapper at its owner.
    file.tokens_in(span)
        .iter()
        .filter_map(|token| {
            let origin = file.origin(token.span);
            (origin.context == 0 && origin.authored.file == file.id).then_some(origin.authored)
        })
        .reduce(Span::join)
        .unwrap_or(source.authored)
}

impl MacroExpansion {
    pub(super) fn new(
        file: &File,
        path: &Path,
        span: Span,
        definition: Option<Span>,
        inputs: Vec<MacroInput>,
        context: usize,
    ) -> Self {
        let reference = path
            .segments
            .last()
            .map_or(path.span, |last| last.name.span);
        let origin = file.origin(reference);
        let invocation = file.authored_span(super::domain::invocation_span(file, span));
        // Expansion runs outside-in. A copied strict input keeps its original
        // context, whereas a call introduced by a template has its own scope.
        let parent = file.macro_expansions().iter().rposition(|previous| {
            let enclosing = previous.invocation;
            enclosing.file == invocation.file
                && enclosing.start <= invocation.start
                && invocation.end <= enclosing.end
                && (enclosing != invocation || previous.context == origin.context)
        });
        Self {
            path: path
                .segments
                .iter()
                .map(|part| part.name.value.as_str())
                .collect::<Vec<_>>()
                .join("::"),
            reference: origin.authored,
            invocation,
            definition,
            inputs,
            parent,
            context,
            static_helpers: BTreeMap::new(),
        }
    }

    pub(super) fn block(file: &File, span: Span, context: usize) -> Self {
        let keyword = file
            .tokens_in(span)
            .iter()
            .find(|t| t.kind == lang_syntax::lexer::Kind::Keyword(lang_syntax::lexer::Kw::Macro))
            .map_or(span, |t| t.span);
        let path = Path {
            segments: Vec::new(),
            span: keyword,
        };
        let mut block = Self::new(file, &path, span, None, Vec::new(), context);
        block.path = "macro".into();
        block
    }

    pub(super) fn call(file: &File, site: &CallSite<'_>, context: usize) -> Self {
        let call = site.call;
        let definition = site.definition;
        let mut inputs = Vec::new();
        if body::open_call(file, definition) {
            for input in &call.arguments {
                inputs.push(MacroInput {
                    name: body::argument_name(file, input),
                    span: file
                        .origin(file.ast.expr(input.argument.value).span)
                        .authored,
                    mode: MacroInputMode::Strict,
                });
            }
        } else if let Ok(bindings) = arguments(definition, call, call.body.is_some()) {
            for (parameter, input) in bindings {
                let mode = match &parameter.ty {
                    MacroParameterType::Generator { .. } => MacroInputMode::Generator,
                    MacroParameterType::Input(input) => match input.kind {
                        InputKind::Value => MacroInputMode::Strict,
                        InputKind::Static => MacroInputMode::Static,
                        InputKind::Quote => MacroInputMode::Quote,
                    },
                };
                inputs.push(MacroInput {
                    name: Some(parameter.name.value.clone()),
                    span: file
                        .origin(file.ast.expr(input.argument.value).span)
                        .authored,
                    mode,
                });
            }
        }
        if let (Some(group), Some(parameter)) = (&call.body, definition.parameters.last()) {
            inputs.push(MacroInput {
                name: Some(parameter.name.value.clone()),
                span: input_span(file, group.span()),
                mode: if body::view_kind(file, parameter).is_some() {
                    MacroInputMode::Body
                } else {
                    MacroInputMode::Inline
                },
            });
        }
        Self::new(
            file,
            &call.path,
            site.span,
            Some(file.origin(definition.name.span).authored),
            inputs,
            context,
        )
    }
}

impl Program {
    /// Static calls that disappeared with their expansion. Resolve them in
    /// the final HIR using the same lexical scope as the static evaluator.
    /// Provisional definition IDs are not stable across declaration expansion.
    pub fn template_helper_references(
        &self,
    ) -> impl Iterator<Item = (Span, &str, crate::DefinitionId)> {
        self.files()
            .flat_map(File::macro_expansions)
            .flat_map(|trace| &trace.static_helpers)
            .filter_map(|(&site, path)| {
                let first = path.segments.first()?;
                Some((
                    site,
                    first.name.value.as_str(),
                    self.template_function(site, path)?,
                ))
            })
    }
}

impl File {
    pub fn macro_expansions(&self) -> &[MacroExpansion] {
        &self.expansions
    }

    pub(super) fn record_expansions(&mut self, expansions: Vec<MacroExpansion>) {
        if !expansions.is_empty() {
            Arc::make_mut(&mut self.expansions).extend(expansions);
        }
    }

    /// Each rendered call owns a distinct context. A template can introduce
    /// another call whose only authored location is the outer invocation.
    pub fn macro_outputs(&self) -> Vec<Option<Span>> {
        let mut scopes = BTreeMap::<(Span, usize), Span>::new();
        for (token, origin) in self.tokens().iter().zip(self.origins.iter()) {
            if let Some(invocation) = origin.invocation {
                scopes
                    .entry((invocation, origin.context))
                    .and_modify(|extent| *extent = extent.join(token.span))
                    .or_insert(token.span);
            }
        }
        let all = self.macro_output_ranges();
        self.macro_expansions()
            .iter()
            .map(|entry| {
                if entry
                    .parent
                    .and_then(|parent| self.macro_expansions().get(parent))
                    .is_some_and(|parent| parent.invocation == entry.invocation)
                {
                    scopes.get(&(entry.invocation, entry.context)).copied()
                } else {
                    all.get(&entry.invocation).copied()
                }
            })
            .collect()
    }

    /// Renders a macro output span for inspection (`ril inspect --include expansions`),
    /// omitting compiler-internal quotation/static type-check probe statements (`origin.probe`)
    /// that `isolate_quotations` removes from the executable AST.
    pub fn render_macro_output(&self, span: Span) -> String {
        let text = self.source_text();
        let tokens = self.tokens();
        let mut out = String::new();
        let mut prev_end: Option<usize> = None;
        let mut i = tokens.partition_point(|tok| tok.span.start < span.start);
        while let Some(&token) = tokens.get(i) {
            if token.span.start >= span.end || token.span.end > span.end {
                break;
            }
            if let Some(origin) = self.origins.get(i)
                && origin.probe
            {
                let mut depth = 0usize;
                while let Some(&probe_tok) = tokens.get(i) {
                    if probe_tok.span.start >= span.end {
                        break;
                    }
                    i += 1;
                    match probe_tok.kind {
                        Kind::LParen
                        | Kind::LBracket
                        | Kind::LBrace
                        | Kind::DotLBrace
                        | Kind::StringStart
                        | Kind::InterpolationStart => depth += 1,
                        Kind::RParen
                        | Kind::RBracket
                        | Kind::RBrace
                        | Kind::StringEnd
                        | Kind::InterpolationEnd => {
                            depth = depth.saturating_sub(1);
                        }
                        Kind::Semi if depth == 0 => break,
                        _ => {}
                    }
                }
                prev_end = None;
                continue;
            }
            if let Some(prev) = prev_end
                && prev <= token.span.start
                && let Some(gap) = text.get(prev..token.span.start)
            {
                out.push_str(gap);
            } else if !out.is_empty()
                && !out.ends_with([' ', '\n', '\t', '(', '[', '{'])
                && !matches!(
                    token.kind,
                    Kind::Semi
                        | Kind::Comma
                        | Kind::RParen
                        | Kind::RBracket
                        | Kind::RBrace
                        | Kind::Colon
                        | Kind::Newline
                )
            {
                out.push(' ');
            }
            if let Some(piece) = text.get(token.span.start..token.span.end) {
                out.push_str(piece);
            }
            prev_end = Some(token.span.end);
            i += 1;
        }
        out.trim().to_owned()
    }

    /// Include nested calls and keep generated coordinates separate from
    /// authored locations. A wholly empty list insertion has no extent.
    pub(super) fn macro_output_ranges(&self) -> BTreeMap<Span, Span> {
        let mut ranges = BTreeMap::<Span, Span>::new();
        for (token, origin) in self.tokens().iter().zip(self.origins.iter()) {
            if let Some(invocation) = origin.invocation
                && invocation.file == self.id
            {
                ranges
                    .entry(invocation)
                    .and_modify(|extent| *extent = extent.join(token.span))
                    .or_insert(token.span);
            }
        }
        ranges
    }
}

impl Program {
    /// Resolve the source macro namespace, including imports, aliases and
    /// explicit re-exports. Never consult the ordinary function namespace.
    pub fn macro_definitions(&self, caller: &File) -> BTreeMap<String, Span> {
        let mut result = imports::prelude_macros().clone();
        if let Ok(bindings) = imports::macro_bindings(self, caller) {
            for (path, owner, item) in bindings {
                if let Some(file) = imports::definition_file(self, owner)
                    && let StmtKind::Macro(declaration) = &file.ast.stmt(item).value.kind
                {
                    result.insert(path, declaration.name.span);
                }
            }
        }
        result
    }
}
