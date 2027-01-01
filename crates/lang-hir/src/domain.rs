//! Binding information for a domain invocation. Probes own no runtime effects
//! and their inferred widths are not proof certificates.
mod declarations;
mod integer;

pub use declarations::LayoutDeclaration;

pub use integer::{integer_plan, strict_input};

use crate::File;
use lang_source::{diag::Diagnostic, span::Span};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug)]
pub struct ProbeInput {
    pub invocation: Span,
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

pub(crate) type InputWidths = BTreeMap<(Span, usize), Width>;

impl File {
    pub fn set_input_widths(
        &mut self,
        invocation: Span,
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

    pub fn mark_uninitialized_input(&mut self, invocation: Span, index: usize) {
        std::sync::Arc::make_mut(&mut self.input_widths)
            .entry((invocation, index))
            .or_default()
            .uninitialized = true;
    }
}

pub fn probe(
    file: &File,
    target: lang_source::target::CompileTarget,
    planner: Planner,
) -> Result<Option<(File, Vec<ProbeInput>)>, Diagnostic> {
    crate::expansion::domain::probe(file, target, planner)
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

#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub enum Operator {
    And,
    Or,
    Xor,
    ShiftLeft,
    ShiftRight,
}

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
