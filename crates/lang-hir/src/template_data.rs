//! The data-only boundary between structural expansion and ordinary static
//! evaluation. This type has no representation for code, input slots,
//! closures, compiler identities or access permissions.
use crate::{DefinitionId, File, Program};
use lang_source::{diag::Diagnostic, span::Span};
use lang_syntax::syntax::Path;
use num_bigint::BigInt;
use std::{collections::BTreeMap, sync::Arc};

#[derive(Clone, Debug)]
pub enum TemplateData {
    Integer(BigInt),
    String(String),
    Boolean(bool),
    Sequence(Vec<Self>),
    Record(BTreeMap<String, Self>),
}

type Handler = dyn Fn(Span, &Path, Vec<TemplateData>, &mut u64) -> Result<TemplateData, Diagnostic>
    + Send
    + Sync;

#[derive(Clone)]
pub(crate) struct StaticEvaluator(pub Arc<Handler>);

impl std::fmt::Debug for StaticEvaluator {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("StaticEvaluator")
    }
}

impl File {
    pub fn bind_static_evaluator(
        &mut self,
        evaluate: impl Fn(Span, &Path, Vec<TemplateData>, &mut u64) -> Result<TemplateData, Diagnostic>
        + Send
        + Sync
        + 'static,
    ) {
        self.static_evaluator = Some(StaticEvaluator(Arc::new(evaluate)));
    }
}

impl Program {
    /// A macro helper is resolved at the site where the call was written.
    /// Its path cannot be assembled from the data being passed to it.
    pub fn template_function(&self, owner: Span, path: &Path) -> Option<DefinitionId> {
        self.resolve_static_path(self.template_scope(owner)?, path)
    }
}
