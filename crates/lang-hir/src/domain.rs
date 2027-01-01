//! Binding information for a domain invocation. Probes own no runtime effects
//! and their inferred widths are not proof certificates.
use crate::File;
use lang_source::{diag::Diagnostic, span::Span};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug)]
pub struct ProbeInput {
    pub invocation: Span,
    pub index: usize,
    pub expression: Span,
}

#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Width {
    pub width: Option<usize>,
    pub required_width: Option<usize>,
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
            },
        );
    }
}

pub fn probe(file: &File) -> Result<Option<(File, Vec<ProbeInput>)>, Diagnostic> {
    crate::expansion::domain::probe(file)
}

/// A compiler client can supply a planner without making name resolution
/// depend on the type checker. Plans have no unchecked operations.
#[derive(Clone, Debug)]
pub struct Argument {
    pub name: Option<String>,
    pub width: Option<usize>,
    pub required_width: Option<usize>,
}

#[derive(Debug, Clone, Copy)]
pub enum Operator {
    And,
    Or,
    Xor,
    ShiftLeft,
    ShiftRight,
}

#[derive(Debug)]
pub enum Expression {
    Integer(String),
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
