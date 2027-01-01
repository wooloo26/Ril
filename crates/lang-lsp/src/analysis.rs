use std::{
    collections::{BTreeMap, HashMap},
    path::PathBuf,
    sync::Arc,
};

use lang_access::Analysis;
use lang_driver::{CompileOptions, Compiler, PartialAnalysis};
use lang_source::{
    diag::Diagnostic,
    span::{FileId, SourceMap, Span},
};
use lang_ty::{Ty, TypedProgram};

use crate::workspace::{
    DepGraph, LspConfig, WorkspacePackage, build_package_with_override, canonicalize_uri,
};

pub(crate) type AnalysisSnapshot = (
    Arc<WorkspacePackage>,
    Arc<TypedProgram>,
    Option<Arc<Analysis>>,
);

#[derive(Default)]
pub(crate) struct CachedDoc {
    pub(crate) latest_package: Option<Arc<WorkspacePackage>>,
    pub(crate) latest_typed: Option<Arc<TypedProgram>>,
    pub(crate) last_good_typed: Option<Arc<TypedProgram>>,
    pub(crate) latest_analysis: Option<Arc<Analysis>>,
    pub(crate) last_good_analysis: Option<Arc<Analysis>>,
    pub(crate) latest_diagnostics: Vec<Diagnostic>,
    pub(crate) latest_lints: Vec<lang_lint::LintDiagnostic>,
    pub(crate) latest_sources: Option<SourceMap>,
}

impl CachedDoc {
    /// Clears volatile `latest_*` state on edit or external file change while preserving
    /// `last_good_typed` / `last_good_analysis` for fault-tolerant fallback during broken edits.
    pub(crate) fn invalidate_latest(&mut self) {
        self.latest_package = None;
        self.latest_typed = None;
        self.latest_analysis = None;
        self.latest_diagnostics.clear();
        self.latest_lints.clear();
        self.latest_sources = None;
    }
}

pub(crate) struct LspState {
    pub(crate) compiler: Compiler,
    pub(crate) workspace_root: Option<PathBuf>,
    pub(crate) documents: BTreeMap<String, String>,
    pub(crate) cache: HashMap<String, CachedDoc>,
    pub(crate) dep_graph: DepGraph,
    pub(crate) config: LspConfig,
    pub(crate) shutdown: bool,
}

impl LspState {
    pub(crate) fn new() -> Self {
        Self {
            compiler: Compiler::incremental(CompileOptions::default()),
            workspace_root: None,
            documents: BTreeMap::new(),
            cache: HashMap::new(),
            dep_graph: DepGraph::default(),
            config: LspConfig::default(),
            shutdown: false,
        }
    }

    pub(crate) fn invalidate_uri_and_dependents(&mut self, uri: &str) -> Vec<String> {
        if let Some(doc) = self.cache.get_mut(uri) {
            doc.invalidate_latest();
        }
        let canon = canonicalize_uri(uri);
        if canon != uri
            && let Some(doc) = self.cache.get_mut(&canon)
        {
            doc.invalidate_latest();
        }
        let mut open_dependents = Vec::new();
        for dep_canon in self.dep_graph.transitive_dependents(&canon) {
            let matching_open: Vec<String> = self
                .documents
                .keys()
                .filter(|open_uri| canonicalize_uri(open_uri) == dep_canon)
                .cloned()
                .collect();
            if let Some(doc) = self.cache.get_mut(&dep_canon) {
                doc.invalidate_latest();
            }
            for open_uri in matching_open {
                if let Some(doc) = self.cache.get_mut(&open_uri) {
                    doc.invalidate_latest();
                }
                if open_uri != uri && !open_dependents.contains(&open_uri) {
                    open_dependents.push(open_uri);
                }
            }
        }
        open_dependents
    }

    pub(crate) fn invalidate_all_latest(&mut self) {
        for doc in self.cache.values_mut() {
            doc.invalidate_latest();
        }
    }

    pub(crate) fn build_package(&self, uri: &str) -> Option<WorkspacePackage> {
        build_package_with_override(&self.documents, uri, None)
    }

    /// Runs best-effort partial analysis for `uri` and refreshes `latest_typed` / `last_good_typed`.
    pub(crate) fn refresh_document(
        &mut self,
        uri: &str,
    ) -> Option<(Arc<WorkspacePackage>, PartialAnalysis)> {
        let ws = Arc::new(self.build_package(uri)?);
        self.dep_graph.record_package(uri, &ws);
        let partial = self.compiler.analyze_partial(&ws.pkg);
        let entry = self.cache.entry(uri.to_owned()).or_default();
        entry.latest_package = Some(Arc::clone(&ws));
        entry.latest_diagnostics = partial.diagnostics.clone();
        entry.latest_sources = Some(partial.sources.clone());
        if let Some(ref typed) = partial.typed {
            entry.latest_typed = Some(Arc::clone(typed));
            entry.latest_analysis = partial.analysis.clone();
            if partial.diagnostics.is_empty() {
                entry.last_good_typed = Some(Arc::clone(typed));
                entry.last_good_analysis = partial.analysis.clone();
            }
        }
        Some((ws, partial))
    }

    /// Returns the best available `TypedProgram` for `uri`, preferring cached `latest_typed`
    /// and falling back to fresh partial analysis or `last_good_typed`.
    pub(crate) fn best_typed(
        &mut self,
        uri: &str,
    ) -> Option<(Arc<WorkspacePackage>, Arc<TypedProgram>)> {
        let (ws, typed, _) = self.best_analysis(uri)?;
        Some((ws, typed))
    }

    /// Returns the best available `(WorkspacePackage, TypedProgram, Option<Analysis>)` snapshot
    /// for `uri` without reloading from disk when the cache entry is warm.
    pub(crate) fn best_analysis(&mut self, uri: &str) -> Option<AnalysisSnapshot> {
        if let Some(cached) = self.cache.get(uri)
            && let Some(ref ws) = cached.latest_package
            && let Some(ref typed) = cached.latest_typed
        {
            return Some((
                Arc::clone(ws),
                Arc::clone(typed),
                cached.latest_analysis.clone(),
            ));
        }
        let ws = Arc::new(self.build_package(uri)?);
        self.dep_graph.record_package(uri, &ws);
        let partial = self.compiler.analyze_partial(&ws.pkg);
        let entry = self.cache.entry(uri.to_owned()).or_default();
        entry.latest_package = Some(Arc::clone(&ws));
        if let Some(typed) = partial.typed {
            entry.latest_typed = Some(Arc::clone(&typed));
            entry.latest_analysis = partial.analysis.clone();
            if partial.diagnostics.is_empty() {
                entry.last_good_typed = Some(Arc::clone(&typed));
                entry.last_good_analysis = partial.analysis.clone();
            }
            return Some((ws, typed, partial.analysis));
        }
        entry
            .last_good_typed
            .clone()
            .map(|typed| (ws, typed, entry.last_good_analysis.clone()))
    }

    /// Compiles a sanitized probe version of `uri` (e.g. stripping an incomplete
    /// `|> <prefix>` or `.<prefix>` tail) and extracts the static `Ty` of the expression
    /// ending near `expr_end`.
    pub(crate) fn probe_expr_type(
        &self,
        uri: &str,
        probe_text: &str,
        expr_start: usize,
        expr_end: usize,
    ) -> Option<(Arc<TypedProgram>, FileId, Ty)> {
        let ws = build_package_with_override(&self.documents, uri, Some(probe_text))?;
        let partial = self.compiler.analyze_partial_ephemeral(&ws.pkg);
        let typed = partial.typed?;
        let file = typed.hir.files().find(|f| f.path == ws.entry_logical)?;
        let file_id = file.id;

        if let Some(ty) = lookup_expr_type_near(&typed, file_id, expr_start, expr_end) {
            return Some((typed, file_id, ty));
        }
        None
    }
}

pub(crate) fn lookup_expr_type_near(
    typed: &TypedProgram,
    file_id: FileId,
    expr_start: usize,
    expr_end: usize,
) -> Option<Ty> {
    let file = typed.hir.file(file_id);
    let exact = Span::new(file_id, expr_start, expr_end);
    let exact = if std::ptr::eq(file, file.original()) {
        exact
    } else if let Some((_, output)) = file
        .expansion_ranges()
        .into_iter()
        .find(|(site, _)| *site == exact)
    {
        output
    } else {
        Span::new(
            file_id,
            file.expanded_offset(expr_start)?,
            file.expanded_offset(expr_end)?,
        )
    };
    let (expr_start, expr_end) = (exact.start, exact.end);
    // 1. Exact span match.
    if let Some(ty) = typed.types.get(&exact)
        && !matches!(ty, Ty::Unknown | Ty::Infer(_))
    {
        return Some(ty.clone());
    }

    // 2. Best expression span bounded inside `[expr_start, expr_end]` and ending at `expr_end`.
    let by_end = typed
        .types
        .iter()
        .filter(|(span, ty)| {
            span.file == file_id
                && !matches!(ty, Ty::Unknown | Ty::Infer(_))
                && span.start >= expr_start
                && span.end <= expr_end
                && span.end + 1 >= expr_end
        })
        .max_by_key(|(span, _)| span.end.saturating_sub(span.start));
    if let Some((_, ty)) = by_end {
        return Some(ty.clone());
    }

    // 3. Fallback: resolved identifier at the end of the expression (only if simple identifier).
    let expr_text = file.source_text().get(expr_start..expr_end).map(str::trim);
    let is_simple_ident = expr_text.is_some_and(|s| {
        !s.is_empty() && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
    });
    if is_simple_ident {
        let probe_pos = expr_end.saturating_sub(1).max(expr_start);
        if let Some(def_id) = typed
            .hir
            .resolutions()
            .filter(|(span, _)| {
                span.file == file_id
                    && span.start >= expr_start
                    && span.end <= expr_end
                    && probe_pos >= span.start
                    && probe_pos <= span.end
            })
            .min_by_key(|(span, _)| span.end.saturating_sub(span.start))
            .and_then(|(_, res)| res.definition())
            && let Some(ty) = typed.bindings.get(&def_id)
            && !matches!(ty, Ty::Unknown | Ty::Infer(_))
        {
            return Some(ty.clone());
        }
        // Fault-tolerant lexical binding lookup: if parse recovery skipped this statement due to
        // a syntax error on an adjacent line, look up the closest preceding binding with this name.
        if let Some(ident) = expr_text
            && let Some((_, ty)) = typed
                .hir
                .definitions()
                .filter(|(_, def)| {
                    def.name.span.file == file_id
                        && def.name.value == ident
                        && def.name.span.end <= expr_start
                })
                .filter_map(|(id, def)| {
                    let ty = typed.bindings.get(&id)?;
                    (!matches!(ty, Ty::Unknown | Ty::Infer(_)))
                        .then_some((def.name.span.start, ty.clone()))
                })
                .max_by_key(|(start, _)| *start)
        {
            return Some(ty);
        }
    }

    // 4. Tightest expression span strictly contained within `[expr_start, expr_end]` (never an enclosing Block).
    let probe_pos = expr_end.saturating_sub(1).max(expr_start);
    typed
        .types
        .iter()
        .filter(|(span, ty)| {
            span.file == file_id
                && !matches!(ty, Ty::Unknown | Ty::Infer(_))
                && span.start >= expr_start
                && span.end <= expr_end
                && probe_pos >= span.start
                && probe_pos <= span.end
        })
        .min_by_key(|(span, _)| span.end.saturating_sub(span.start))
        .map(|(_, ty)| ty.clone())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn invalidate_preserves_last_good_and_best_analysis_reuses_cached_package() {
        let mut state = LspState::new();
        let uri = "file:///workspace/cache_check.ril";
        state
            .documents
            .insert(uri.to_owned(), "fn answer() -> int { 42 }\n".to_owned());

        let (ws1, typed1, _) = state.best_analysis(uri).expect("initial analysis");
        let (ws2, typed2, _) = state.best_analysis(uri).expect("warm cached analysis");
        assert!(
            Arc::ptr_eq(&ws1, &ws2),
            "warm best_analysis must reuse cached Arc<WorkspacePackage> without reloading"
        );
        assert!(Arc::ptr_eq(&typed1, &typed2));

        // Invalidating on edit clears volatile latest_* while preserving last_good_*.
        state.invalidate_uri_and_dependents(uri);
        let cached = state.cache.get(uri).expect("cache slot preserved");
        assert!(cached.latest_package.is_none());
        assert!(cached.latest_typed.is_none());
        assert!(
            cached
                .last_good_typed
                .as_ref()
                .is_some_and(|lg| Arc::ptr_eq(lg, &typed1)),
            "last_good_typed must survive didChange invalidation"
        );
        assert!(
            cached.last_good_analysis.is_some(),
            "last_good_analysis must survive didChange invalidation"
        );

        // External file-watcher invalidation also preserves last_good_*.
        state.invalidate_all_latest();
        let cached_after_watch = state.cache.get(uri).expect("cache slot still preserved");
        assert!(cached_after_watch.last_good_typed.is_some());
    }
}
