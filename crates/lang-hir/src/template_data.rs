//! Ordinary static helpers return plain data. A quoted input may additionally
//! carry an opaque view of the caller's expression for read-only inspection.
//! No code, runtime access path or closure can cross this boundary.
use crate::{DefinitionId, File, Program};
use lang_source::{diag::Diagnostic, span::Span};
use lang_syntax::syntax::{Ast, ExprId, Path, TypeId};
use num_bigint::BigInt;
use std::{collections::BTreeMap, sync::Arc};

#[derive(Clone, Debug)]
pub enum TemplateData {
    Integer(BigInt),
    String(String),
    Boolean(bool),
    Sequence(Vec<Self>),
    Tuple(Vec<Self>),
    Record(BTreeMap<String, Self>),
}

/// A read-only cursor in the current expansion. Its expression is private to
/// HIR. The static evaluator can project it but cannot turn it into code.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExpressionView(pub(crate) ExprId);

pub enum TemplateInput {
    Data(TemplateData),
    Quoted(TypeId, ExpressionView),
    Inferred(ExpressionView, Span),
}

pub type TemplateTypeBindings<'a> = BTreeMap<&'a str, (&'a Ast, TypeId)>;

/// An explicit helper type belongs to the arena in which it was written.
/// A reference to an enclosing template parameter resolves in its caller's
/// arena instead. Neither arena is the checker's provisional program.
pub struct TemplateCall<'a> {
    pub site: Span,
    pub file: &'a File,
    pub path: &'a Path,
    pub tree: &'a Ast,
    pub types: Vec<TypeId>,
    pub bindings: Vec<TemplateTypeBindings<'a>>,
}

type Handler = dyn Fn(TemplateCall<'_>, Vec<TemplateInput>, &mut u64) -> Result<TemplateData, Diagnostic>
    + Send
    + Sync;

/// Keep ordinary type identity at the same boundary as static evaluation.
/// The caller's arena is supplied explicitly since imports are expanded into
/// it and their TypeIds are not indices in the provisional program.
pub enum TemplateArgument<'a> {
    Data(TemplateData),
    Record(BTreeMap<String, Self>),
    Tuple(Vec<Self>),
    Array(Vec<Self>),
    Named(&'a lang_syntax::macro_syntax::MacroDefinition),
    Callback(usize),
    Quoted(TypeId),
}

pub trait TemplateTypes: Send + Sync {
    fn same_input(
        &self,
        file: &File,
        actual: (&Ast, TypeId),
        expected: (&Ast, TypeId),
    ) -> Option<bool>;
    fn satisfies_guard(&self, file: &File, argument: (&Ast, TypeId), guard: &Path) -> bool;
    fn accepts_data(
        &self,
        file: &File,
        tree: &Ast,
        expected: TypeId,
        value: &TemplateArgument<'_>,
    ) -> Option<bool>;
    fn evaluate_data(
        &self,
        site: Span,
        lookup: &dyn Fn(&str) -> Option<TemplateData>,
        helpers: &mut BTreeMap<Span, Path>,
        remaining: &mut u64,
    ) -> Result<Option<TemplateData>, Diagnostic>;
    fn select_data_arm(
        &self,
        site: Span,
        subject: TemplateData,
        lookup: &dyn Fn(&str) -> Option<TemplateData>,
        helpers: &mut BTreeMap<Span, Path>,
        remaining: &mut u64,
    ) -> Result<(usize, BTreeMap<String, TemplateData>), Diagnostic>;
}

#[derive(Clone)]
pub(crate) struct StaticEvaluator(pub Arc<Handler>, pub Arc<dyn TemplateTypes>);

impl std::fmt::Debug for StaticEvaluator {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("StaticEvaluator")
    }
}

impl File {
    pub fn bind_static_evaluator(
        &mut self,
        types: impl TemplateTypes + 'static,
        evaluate: impl Fn(
            TemplateCall<'_>,
            Vec<TemplateInput>,
            &mut u64,
        ) -> Result<TemplateData, Diagnostic>
        + Send
        + Sync
        + 'static,
    ) {
        self.static_evaluator = Some(StaticEvaluator(Arc::new(evaluate), Arc::new(types)));
    }
}

impl Program {
    /// A macro helper is resolved at the site where the call was written.
    /// Its path cannot be assembled from the data being passed to it.
    pub fn template_function(&self, owner: Span, path: &Path) -> Option<DefinitionId> {
        self.resolve_static_path(self.template_scope(owner)?, path)
    }
}
