//! Binding information for a domain invocation. Probes own no runtime effects
//! and their inferred widths are not proof certificates.
mod declarations;

pub use declarations::LayoutDeclaration;

use crate::File;
use lang_source::{
    diag::{Code, Diagnostic},
    span::{SourceFile, Span},
};
use lang_syntax::{
    lexer::Kind,
    macro_syntax::{TokenGroup, TokenTree},
};
use std::collections::BTreeMap;

/// Two generated layouts can share an outer invocation. Use the lexical
/// source and expansion context as well as the user-visible call position.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Invocation {
    pub(crate) caller: Span,
    pub(crate) reference: Span,
    pub(crate) context: usize,
}

#[derive(Clone, Copy, Debug)]
pub struct ProbeInput {
    pub invocation: Invocation,
    pub index: usize,
    /// Span of the original input, independent of intermediate expansion positions.
    pub expression: Span,
}

#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Width {
    pub width: Option<usize>,
    pub required_width: Option<usize>,
    pub uninitialized: bool,
}

pub(crate) type InputWidths = BTreeMap<(Invocation, usize), Width>;

impl File {
    pub fn set_input_widths(
        &mut self,
        invocation: Invocation,
        index: usize,
        width: Option<usize>,
        required_width: Option<usize>,
    ) {
        std::sync::Arc::make_mut(&mut self.input_widths).insert(
            (invocation, index),
            Width {
                width,
                required_width,
                uninitialized: false,
            },
        );
    }

    pub fn mark_uninitialized_input(&mut self, invocation: Invocation, index: usize) {
        std::sync::Arc::make_mut(&mut self.input_widths)
            .entry((invocation, index))
            .or_default()
            .uninitialized = true;
    }
}

pub fn plan_independent_inputs(
    file: &mut File,
    target: lang_source::target::CompileTarget,
    planner: Planner,
) {
    crate::expansion::domain::plan_independent_inputs(file, target, planner);
    // Each resolution gets a private table shared with its speculative clones.
    file.layout_plans = file.may_request_widths().then(Default::default);
}

impl File {
    /// The source may introduce layouts only after an ordinary template is
    /// expanded. Do not start a speculative check if no such tokens exist.
    pub fn may_request_widths(&self) -> bool {
        use lang_syntax::lexer::Kw;
        let mut tokens = self
            .tokens()
            .iter()
            .filter(|token| token.kind != Kind::Newline)
            .peekable();
        let mut block_depth = 0usize;
        while let Some(token) = tokens.next() {
            if token.kind == Kind::Keyword(Kw::Macro) {
                match tokens.peek().map(|token| token.kind) {
                    Some(Kind::LBrace) => {
                        tokens.next();
                        block_depth += 1;
                    }
                    Some(Kind::LParen) => {
                        tokens.next();
                        // A splice can supply the whole callee name. Only the ordinary
                        // expansion round can determine which declaration it selects.
                        if !self.layout_planners.is_empty()
                            || tokens.peek().is_some_and(|name| {
                                name.kind == Kind::Keyword(Kw::Quote)
                                    || matches!(name.kind, Kind::Ident(_))
                                        && crate::expansion::imports::prelude_macros()
                                            .contains_key(name.text(self.source()))
                            })
                        {
                            return true;
                        }
                    }
                    _ => {}
                }
                continue;
            }
            if block_depth == 0 {
                continue;
            }
            // The target of a block may follow bindings or a pipeline, even
            // in a template body that has no AST yet. Look for a plausible
            // final path component or callee splice in a single token pass.
            match token.kind {
                Kind::LBrace | Kind::DotLBrace => block_depth += 1,
                Kind::RBrace => block_depth -= 1,
                Kind::Ident(_) | Kind::RBracket
                    if tokens
                        .peek()
                        .is_some_and(|next| matches!(next.kind, Kind::LParen | Kind::LBrace)) =>
                {
                    let name = token.text(self.source());
                    if token.kind == Kind::RBracket
                        || crate::expansion::imports::prelude_macros().contains_key(name)
                        || self
                            .layout_planners
                            .keys()
                            .any(|path| path.rsplit("::").next() == Some(name))
                    {
                        return true;
                    }
                }
                _ => {}
            }
        }
        false
    }

    pub fn begin_layout_probe(&mut self, planner: Planner) {
        self.domain_planner = Some(planner);
        self.layout_probes = Some(Vec::new());
    }

    pub fn has_layout_probes(&self) -> bool {
        self.layout_probes
            .as_ref()
            .is_some_and(|items| !items.is_empty())
    }

    /// Probe bindings are identified by the origin of their generated
    /// keyword. No user name or temporary AST index crosses a rewrite.
    pub fn layout_probe(&self, statement: Span) -> Option<ProbeInput> {
        let probes = self.layout_probes.as_ref()?;
        let marker = self.origin(self.tokens_in(statement).first()?.span);
        let input = probes.get(marker.context)?;
        (marker.authored == input.invocation.reference
            && marker.invocation == Some(input.invocation.caller))
        .then_some(*input)
    }
}

/// A compiler client can supply a planner without making name resolution
/// depend on the type checker. Plans have no unchecked operations.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Argument {
    pub name: Option<String>,
    /// Stable declared unsigned width, independent of branch narrowing.
    pub width: Option<usize>,
    /// Minimum proven unsigned width at this use.
    pub required_width: Option<usize>,
}

pub use lang_syntax::lexer::BitOperator as Operator;

#[derive(Debug, Eq, PartialEq)]
pub enum Expression {
    /// A generated decimal constant from a checked layout plan.
    Integer(String),
    /// Preserve an authored integer token, including radix and diagnostic location.
    IntegerLiteral(Span),
    Input(usize),
    Complement(Box<Self>),
    Binary(Operator, Box<Self>, Box<Self>),
}

#[derive(Debug)]
pub struct Plan {
    pub inputs: Vec<Option<String>>,
    pub results: Vec<(Expression, Option<String>)>,
}

pub type Planner = fn(
    &lang_source::span::SourceFile,
    Span,
    lang_source::target::CompileTarget,
    u64,
    Vec<Argument>,
    &[lang_syntax::macro_syntax::TokenTree],
) -> Result<Plan, Diagnostic>;

impl File {
    pub fn set_domain_planner(&mut self, planner: Planner) {
        self.domain_planner = Some(planner);
    }
}

/// A bound planner accepts inert data and returns only the checked integer
/// operation vocabulary. Its compiler environment remains outside the HIR.
type LayoutHandler = dyn Fn(
        &lang_source::span::SourceFile,
        Span,
        Vec<Argument>,
        &[lang_syntax::macro_syntax::TokenTree],
    ) -> Result<Plan, Diagnostic>
    + Send
    + Sync;

#[derive(Clone)]
pub(crate) struct LayoutPlanner(pub std::sync::Arc<LayoutHandler>);

impl std::fmt::Debug for LayoutPlanner {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("LayoutPlanner")
    }
}

impl File {
    pub fn bind_layout(
        &mut self,
        name: String,
        planner: impl Fn(
            &lang_source::span::SourceFile,
            Span,
            Vec<Argument>,
            &[lang_syntax::macro_syntax::TokenTree],
        ) -> Result<Plan, Diagnostic>
        + Send
        + Sync
        + 'static,
    ) {
        std::sync::Arc::make_mut(&mut self.layout_planners)
            .insert(name, LayoutPlanner(std::sync::Arc::new(planner)));
    }
}

/// Bind a strict brace group without interpreting the host expression inside.
pub fn strict_input<'a>(
    source: &SourceFile,
    group: &TokenGroup,
    inputs: &'a [Argument],
    next: &mut usize,
) -> Result<(usize, &'a Argument), Diagnostic> {
    let mut contents = group
        .content
        .iter()
        .filter(|item| !matches!(item, TokenTree::Token(token) if token.kind == Kind::Newline));
    let first = contents.next().ok_or_else(|| {
        Diagnostic::error(Code::E0120, group.span(), "expected a strict bit input")
    })?;
    if matches!(first, TokenTree::Token(token) if token.text(source) == "quote") {
        return Err(Diagnostic::error(
            Code::E0120,
            group.span(),
            "bit layouts require strict inputs",
        ));
    }
    let index = *next;
    let input = inputs.get(index).ok_or_else(|| {
        Diagnostic::error(Code::E0314, group.span(), "missing strict input binding")
    })?;
    *next += 1;
    Ok((index, input))
}
