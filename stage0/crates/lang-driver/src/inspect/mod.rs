//! Unified static inspection & provenance projection shared by `ril inspect` (AI-first JSON CLI)
//! and `lang-lsp` (Hover and Inlay Hints).

use std::collections::{BTreeMap, BTreeSet};

use lang_access::{
    Summary,
    behavior::{BehaviorCondition, BehaviorInput, ReturnedBehavior, is_pure},
};
use lang_hir::Program;
use lang_source::span::{FileId, SourceFile, SourceMap, Span};
use lang_ty::Ty;
use serde::Serialize;

use crate::PartialAnalysis;

mod format;
mod macros;
pub use macros::{MacroFact, MacroFrame, MacroInputFact};
mod stdlib;
use format::{
    build_symbol_fact, convert_diagnostic, diag_matches_file, display_symbol_name,
    find_enclosing_fn, input_mode_str, symbol_matches_filter,
};
pub use format::{expanded_mut_params, format_expanded_signature, function_param_names};
pub(crate) use stdlib::classify_function;
pub use stdlib::{StdlibFnFact, StdlibInspectReport, build_stdlib_report};
pub const SCHEMA_VERSION: u32 = 1;

/// Reserved `--include` section names for future AI-first deep queries.
const RESERVED_INCLUDES: &[&str] = &[
    "types",
    "locals",
    "stdlib",
    "via_domains",
    "call_graph",
    "provenance",
    "effect_flow",
    "access_modes",
    "horn",
    "mir_summary",
];

const SUPPORTED_INCLUDES: &[&str] = &["fix_hints", "proofs", "effect_tiers", "expansions"];

#[derive(Clone, Debug, Default)]
pub struct AtQuery {
    pub file: Option<String>,
    pub start_line: usize,
    pub end_line: usize,
    pub col: Option<usize>,
}

impl AtQuery {
    /// Parses `<file>:<line>`, `<file>:<line>:<col>`, `<file>:<start>-<end>`, or without `<file>:`.
    pub fn parse(raw: &str) -> Result<Self, String> {
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            return Err("empty --at location".into());
        }
        // Split optional `<file>:` prefix (note: Windows paths could contain `C:\`, so scan right).
        let parts: Vec<&str> = trimmed.split(':').collect();
        let (file, loc_part, col_part) = match parts.as_slice() {
            [line_or_range] => (None, *line_or_range, None),
            [first, second] => {
                if first.chars().all(|c| c.is_ascii_digit()) {
                    (None, *first, Some(*second))
                } else {
                    (Some((*first).to_owned()), *second, None)
                }
            }
            [first @ .., line_or_range, col]
                if line_or_range
                    .chars()
                    .all(|c| c.is_ascii_digit() || c == '-')
                    && col.chars().all(|c| c.is_ascii_digit()) =>
            {
                let f = first.join(":");
                ((!f.is_empty()).then_some(f), *line_or_range, Some(*col))
            }
            [first @ .., line_or_range] => {
                let f = first.join(":");
                ((!f.is_empty()).then_some(f), *line_or_range, None)
            }
            [] => return Err(format!("invalid --at location `{raw}`")),
        };

        let (start_line, end_line) = if let Some((s, e)) = loc_part.split_once('-') {
            let start = s
                .parse::<usize>()
                .map_err(|_| format!("invalid line in --at `{raw}`"))?;
            let end = e
                .parse::<usize>()
                .map_err(|_| format!("invalid end line in --at `{raw}`"))?;
            if start == 0 || end < start {
                return Err(format!("invalid line range in --at `{raw}`"));
            }
            (start, end)
        } else {
            let line = loc_part
                .parse::<usize>()
                .map_err(|_| format!("invalid line in --at `{raw}`"))?;
            if line == 0 {
                return Err(format!("lines in --at are 1-based (`{raw}`)"));
            }
            (line, line)
        };
        let col = match col_part {
            Some(c) => {
                let parsed = c
                    .parse::<usize>()
                    .map_err(|_| format!("invalid column in --at `{raw}`"))?;
                if parsed == 0 {
                    return Err(format!("columns in --at are 1-based (`{raw}`)"));
                }
                Some(parsed)
            }
            None => None,
        };
        Ok(Self {
            file,
            start_line,
            end_line,
            col,
        })
    }
}

#[derive(Clone, Debug, Default)]
pub struct InspectQuery {
    pub no_filter: lang_source::target::NoProfile,
    pub files: Vec<String>,
    pub symbols: Vec<String>,
    pub at: Vec<AtQuery>,
    pub symbols_only: bool,
    pub includes: Vec<String>,
    pub lint_config: Option<lang_lint::LintConfig>,
}

impl InspectQuery {
    pub fn wants_fix_hints(&self) -> bool {
        self.includes
            .iter()
            .flat_map(|raw| raw.split(','))
            .map(str::trim)
            .any(|item| item == "fix_hints")
    }

    pub fn wants_proofs(&self) -> bool {
        self.includes
            .iter()
            .flat_map(|raw| raw.split(','))
            .map(str::trim)
            .any(|item| item == "proofs")
    }

    pub fn wants_effect_tiers(&self) -> bool {
        self.includes
            .iter()
            .flat_map(|raw| raw.split(','))
            .map(str::trim)
            .any(|item| item == "effect_tiers")
    }

    pub fn validate(&self) -> Result<(), String> {
        for raw in &self.includes {
            for item in raw.split(',').map(str::trim).filter(|s| !s.is_empty()) {
                if SUPPORTED_INCLUDES.contains(&item) {
                    continue;
                }
                if RESERVED_INCLUDES.contains(&item) {
                    return Err(format!(
                        "--include section `{item}` is reserved and not yet implemented"
                    ));
                }
                return Err(format!("unknown --include section `{item}`"));
            }
        }
        Ok(())
    }
}

#[derive(Clone, Debug, Serialize)]
pub struct InspectFixEdit {
    pub loc: String,
    pub start: usize,
    pub end: usize,
    pub replacement: String,
}

#[derive(Clone, Debug, Serialize)]
pub struct InspectFixHint {
    pub code: String,
    pub title: String,
    pub safety: lang_source::fix::FixSafety,
    pub kind: lang_source::fix::FixKind,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub capability_delta: Option<lang_source::fix::CapabilityDelta>,
    pub edits: Vec<InspectFixEdit>,
}

#[derive(Clone, Debug, Serialize)]
pub struct InspectProofSummary {
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub proved_ops: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub proved_terminating_loops: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub proved_terminating_fns: Vec<String>,
}

#[derive(Clone, Debug, Serialize)]
pub struct InspectEffectTier {
    pub loc: String,
    #[serde(rename = "in", default, skip_serializing_if = "Option::is_none")]
    pub enclosing: Option<String>,
    pub op: String,
    pub static_tier: &'static str,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub stackful_reason: Option<&'static str>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub mir_outcome: Option<&'static str>,
}

/// Optional post-MIR handler survival summary passed into `build_report_with_mir`.
#[derive(Clone, Debug, Default)]
pub struct MirEffectInfo {
    /// Normalized `(file, line, col)` of each surviving handler block -> `"stackful"` | `"fast"` | `"direct"`.
    pub surviving_handlers: BTreeMap<(String, u32, u32), &'static str>,
    /// Normalized `(file, line)` of every lowered user function in MIR.
    pub lowered_fn_locs: BTreeSet<(String, u32)>,
}

#[derive(Clone, Debug, Serialize)]
pub struct InspectReport {
    pub schema_version: u32,
    pub ok: bool,
    pub stage: &'static str,
    pub files: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub diagnostics: Vec<InspectDiagnostic>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub symbols: Vec<SymbolFact>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub sites: Vec<SiteFact>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub macros: Vec<MacroFact>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub fix_hints: Vec<InspectFixHint>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub proofs: Option<InspectProofSummary>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub effect_tiers: Vec<InspectEffectTier>,
}

impl InspectReport {
    pub fn to_json(&self, pretty: bool) -> String {
        if pretty {
            serde_json::to_string_pretty(self)
        } else {
            serde_json::to_string(self)
        }
        .unwrap_or_else(|err| lang_source::ice!("inspect JSON serialization failed: {err}"))
    }

    pub fn fatal_json(message: &str, pretty: bool) -> String {
        #[derive(Serialize)]
        struct Fatal<'a> {
            schema_version: u32,
            ok: bool,
            fatal: &'a str,
        }
        let payload = Fatal {
            schema_version: SCHEMA_VERSION,
            ok: false,
            fatal: message,
        };
        if pretty {
            serde_json::to_string_pretty(&payload)
        } else {
            serde_json::to_string(&payload)
        }
        .unwrap_or_else(|err| lang_source::ice!("fatal JSON serialization failed: {err}"))
    }
}

#[derive(Clone, Debug, Serialize)]
pub struct InspectDiagnostic {
    pub sev: &'static str,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub code: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub loc: Option<String>,
    pub msg: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub labels: Vec<InspectLabel>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub notes: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub help: Vec<String>,
}

#[derive(Clone, Debug, Serialize)]
pub struct InspectLabel {
    pub loc: String,
    pub msg: String,
}

#[derive(Clone, Debug, Serialize)]
pub struct WitnessStepJson {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub at: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub call: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cause: Option<&'static str>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub detail: Option<String>,
}

#[derive(Clone, Debug, Serialize)]
pub struct SymbolFact {
    pub sym: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub kind: Option<&'static str>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub loc: Option<String>,
    pub sig: String,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub partial: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub pure: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub total: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub r#mut: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub shared_mut: Vec<String>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub captures: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub effect_ops: Vec<String>,
    #[serde(flatten)]
    pub behavior: BehaviorDetails,
}

#[derive(Clone, Debug, Default, Serialize)]
pub struct BehaviorDetails {
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub may_gc: Vec<WitnessStepJson>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub may_alloc: Vec<WitnessStepJson>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub may_ctl: Vec<WitnessStepJson>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub may_block: Vec<WitnessStepJson>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub may_panic: Vec<WitnessStepJson>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub may_abort: Vec<WitnessStepJson>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub may_diverge: Vec<WitnessStepJson>,
    #[serde(flatten)]
    pub conditions: BehaviorConditions,
}

/// Shared by standard library and package reports. Witnesses describe a
/// concrete path, while these conditions describe the caller's obligations.
#[derive(Clone, Debug, Default, Serialize)]
pub struct BehaviorConditions {
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub may_io: bool,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub direct_behaviors: Vec<BehaviorCondition>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub effect_conditions: Vec<lang_access::EffectCondition>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub behavior_inputs: Vec<BehaviorInput>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub returned_behavior: Option<Vec<ReturnedBehavior>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub suspension: Option<lang_access::behavior::SuspensionSummary>,
}

impl From<&lang_access::behavior::BehaviorSummary> for BehaviorConditions {
    fn from(behavior: &lang_access::behavior::BehaviorSummary) -> Self {
        Self {
            may_io: behavior.may_io,
            direct_behaviors: behavior.direct_behaviors.clone(),
            effect_conditions: behavior.effect_conditions.clone(),
            behavior_inputs: behavior.behavior_inputs.clone(),
            returned_behavior: behavior.returned_behavior.clone(),
            suspension: behavior.suspension.clone(),
        }
    }
}

#[derive(Clone, Debug, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum SiteFact {
    Closure {
        loc: String,
        #[serde(rename = "in", default, skip_serializing_if = "Option::is_none")]
        enclosing: Option<String>,
        sig: String,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        captures: Vec<String>,
        #[serde(default, skip_serializing_if = "std::ops::Not::not")]
        pure: bool,
        #[serde(default, skip_serializing_if = "std::ops::Not::not")]
        total: bool,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        effect_ops: Vec<String>,
        #[serde(flatten)]
        behavior: Box<BehaviorDetails>,
    },
    ViaCall {
        loc: String,
        #[serde(rename = "in", default, skip_serializing_if = "Option::is_none")]
        enclosing: Option<String>,
        callee: String,
        via: BTreeMap<String, &'static str>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        ret: Option<String>,
    },
    With {
        loc: String,
        #[serde(rename = "in", default, skip_serializing_if = "Option::is_none")]
        enclosing: Option<String>,
        op: String,
        scope: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        handler: Option<String>,
    },
    EffectCall {
        loc: String,
        #[serde(rename = "in", default, skip_serializing_if = "Option::is_none")]
        enclosing: Option<String>,
        op: String,
        bound_by: String,
    },
    NarrowDrop {
        loc: String,
        #[serde(rename = "in", default, skip_serializing_if = "Option::is_none")]
        enclosing: Option<String>,
        path: String,
        cause: &'static str,
    },
}

pub(super) struct FileIndex<'a> {
    files: Vec<String>,
    id_to_idx: BTreeMap<FileId, usize>,
    sources: &'a SourceMap,
    files_by_id: BTreeMap<FileId, &'a lang_hir::File>,
}

impl<'a> FileIndex<'a> {
    fn new(sources: &'a SourceMap, hir: Option<&'a Program>, entry: Option<FileId>) -> Self {
        let mut ordered: Vec<(FileId, String)> = Vec::new();
        let mut seen = BTreeSet::new();
        if let Some(entry_id) = entry
            && let Some(sf) = sources.get(entry_id)
        {
            ordered.push((entry_id, normalize_path(sf.path())));
            seen.insert(entry_id);
        }
        let mut rest: Vec<(FileId, String)> = Vec::new();
        if let Some(hir) = hir {
            for f in hir.files() {
                if !hir.is_embedded_stdlib_file(f.id) && seen.insert(f.id) {
                    rest.push((f.id, normalize_path(&f.path)));
                }
            }
        }
        for (id, path) in sources.file_paths() {
            if seen.insert(id) {
                rest.push((id, normalize_path(&path)));
            }
        }
        rest.sort_by(|a, b| a.1.cmp(&b.1));
        ordered.extend(rest);

        let mut id_to_idx = BTreeMap::new();
        let mut files = Vec::with_capacity(ordered.len());
        for (idx, (id, path)) in ordered.into_iter().enumerate() {
            id_to_idx.insert(id, idx);
            files.push(path);
        }
        Self {
            files,
            id_to_idx,
            sources,
            files_by_id: hir
                .into_iter()
                .flat_map(Program::files)
                .map(|file| (file.id, file))
                .collect(),
        }
    }

    fn source_file(&self, id: FileId) -> Option<&SourceFile> {
        self.files_by_id
            .get(&id)
            .map(|file| file.original().source())
            .or_else(|| self.sources.get(id))
    }

    fn authored(&self, span: Span) -> Span {
        self.files_by_id
            .get(&span.file)
            .map_or(span, |file| file.authored_span(span))
    }

    fn ensure_file(&mut self, id: FileId) -> Option<usize> {
        if id == FileId::BUILTIN {
            return None;
        }
        if let Some(&idx) = self.id_to_idx.get(&id) {
            return Some(idx);
        }
        let sf = self.source_file(id)?;
        let idx = self.files.len();
        self.files.push(normalize_path(sf.path()));
        self.id_to_idx.insert(id, idx);
        Some(idx)
    }

    pub(super) fn format_point(&mut self, span: Span) -> Option<String> {
        let span = self.authored(span);
        let idx = self.ensure_file(span.file)?;
        let sf = self.source_file(span.file)?;
        let loc = sf.location(span.start)?;
        Some(format!("{idx}:{}:{}", loc.line, loc.column))
    }

    pub(super) fn format_span(&mut self, span: Span) -> Option<String> {
        self.format_authored_span(self.authored(span))
    }

    pub(super) fn format_authored_span(&mut self, span: Span) -> Option<String> {
        let idx = self.ensure_file(span.file)?;
        let sf = self.source_file(span.file)?;
        let start = sf.location(span.start)?;
        let end = sf.location(span.end.max(span.start))?;
        if start.line == end.line {
            if end.column > start.column {
                Some(format!(
                    "{idx}:{}:{}-{}",
                    start.line, start.column, end.column
                ))
            } else {
                Some(format!("{idx}:{}:{}", start.line, start.column))
            }
        } else {
            Some(format!(
                "{idx}:{}:{}-{}:{}",
                start.line, start.column, end.line, end.column
            ))
        }
    }

    fn span_coords(&self, span: Span) -> Option<(usize, usize, usize, usize, usize)> {
        self.authored_coords(self.authored(span))
    }

    fn authored_coords(&self, span: Span) -> Option<(usize, usize, usize, usize, usize)> {
        let &idx = self.id_to_idx.get(&span.file)?;
        let sf = self.source_file(span.file)?;
        let start = sf.location(span.start)?;
        let end = sf.location(span.end.max(span.start))?;
        Some((idx, start.line, start.column, end.line, end.column))
    }

    pub(super) fn file_matches_filter(&self, file_id: FileId, filters: &[String]) -> bool {
        if filters.is_empty() {
            return true;
        }
        let Some(&idx) = self.id_to_idx.get(&file_id) else {
            return false;
        };
        let Some(path) = self.files.get(idx) else {
            return false;
        };
        filters.iter().any(|f| {
            let norm = f.replace('\\', "/");
            path == &norm || path.ends_with(&format!("/{norm}")) || path.ends_with(&norm)
        })
    }

    fn span_matches_at(&self, span: Span, queries: &[AtQuery]) -> bool {
        self.authored_matches_at(self.authored(span), queries)
    }

    fn authored_matches_at(&self, span: Span, queries: &[AtQuery]) -> bool {
        if queries.is_empty() {
            return true;
        }
        let Some((idx, sl, sc, el, ec)) = self.authored_coords(span) else {
            return false;
        };
        let Some(path) = self.files.get(idx) else {
            return false;
        };
        queries.iter().any(|q| {
            if let Some(ref qf) = q.file {
                let norm = qf.replace('\\', "/");
                if path != &norm && !path.ends_with(&format!("/{norm}")) && !path.ends_with(&norm) {
                    return false;
                }
            }
            if el < q.start_line || sl > q.end_line {
                return false;
            }
            if let Some(col) = q.col
                && sl == el
                && sl == q.start_line
            {
                return col >= sc && col <= ec.max(sc);
            }
            true
        })
    }
}

fn normalize_path(path: &std::path::Path) -> String {
    path.to_string_lossy().replace('\\', "/")
}

/// Builds a complete `InspectReport` from a `PartialAnalysis` and query filters.
pub fn build_report(
    partial: &PartialAnalysis,
    entry: Option<FileId>,
    query: &InspectQuery,
) -> InspectReport {
    build_report_with_mir(partial, entry, query, None)
}

/// Builds a complete `InspectReport`, optionally enriched with post-MIR handler outcomes for `--include effect_tiers`.
pub fn build_report_with_mir(
    partial: &PartialAnalysis,
    entry: Option<FileId>,
    query: &InspectQuery,
    mir_info: Option<&MirEffectInfo>,
) -> InspectReport {
    let hir = partial.typed.as_deref().map(|t| &t.hir);
    let mut index = FileIndex::new(&partial.sources, hir, entry);

    let mut diagnostics = Vec::new();
    for diag in &partial.diagnostics {
        if !diag_matches_file(&index, diag, &query.files) {
            continue;
        }
        diagnostics.push(convert_diagnostic(&mut index, diag));
    }

    let ok = !diagnostics.iter().any(|d| d.sev == "error");

    let allowed = (!query.no_filter.is_empty()).then(|| {
        let mut set = BTreeSet::new();
        if let (Some(typed), Some(analysis)) = (&partial.typed, &partial.analysis) {
            for &id in typed.callables.keys() {
                if !typed
                    .hir
                    .is_embedded_stdlib_file(typed.hir.definition(id).name.span.file)
                    && !analysis.tainted_defs.contains(&id)
                    && stdlib::classify_function(typed, analysis, id, query.no_filter).is_some()
                {
                    set.insert(id);
                }
            }
        }
        set
    });
    let matches_profile = |id: Option<lang_hir::DefinitionId>| {
        allowed
            .as_ref()
            .is_none_or(|set| id.is_some_and(|id| set.contains(&id)))
    };

    let mut symbols: Vec<((usize, usize, usize), SymbolFact)> = Vec::new();
    let mut sites: Vec<((usize, usize, usize), SiteFact)> = Vec::new();

    if let Some(typed) = &partial.typed {
        let analysis = partial.analysis.as_deref();

        // Collect user-file functions (including local/where functions and effect ops).
        for (&def_id, callable) in &typed.callables {
            let def = typed.hir.definition(def_id);
            if typed.hir.is_embedded_stdlib_file(def.name.span.file) {
                continue;
            }
            if !index.file_matches_filter(def.name.span.file, &query.files) {
                continue;
            }
            let sym_name = display_symbol_name(typed, def_id);
            if !matches_profile(Some(def_id))
                || !symbol_matches_filter(&sym_name, &def.name.value, &query.symbols)
            {
                continue;
            }
            let full_span = def.stmt.map_or(def.name.span, |s| {
                typed.hir.file(def.name.span.file).ast.stmt(s).span
            });
            if !index.span_matches_at(full_span, &query.at) {
                continue;
            }
            let fact = build_symbol_fact(&mut index, typed, analysis, def_id, callable);
            let sort_key = index
                .span_coords(def.name.span)
                .map_or((usize::MAX, 0, 0), |(f, l, c, _, _)| (f, l, c));
            symbols.push((sort_key, fact));
        }

        if !query.symbols_only {
            // Closures, `with` handlers, and effect calls from `BehaviorAnalysis`.
            if let Some(analysis) = analysis {
                for closure in &analysis.behavior.closures {
                    if !index.file_matches_filter(closure.span.file, &query.files)
                        || !index.span_matches_at(closure.span, &query.at)
                    {
                        continue;
                    }
                    if !matches_profile(closure.enclosing) {
                        continue;
                    }
                    let enc_name = closure.enclosing.map(|id| display_symbol_name(typed, id));
                    if !query.symbols.is_empty()
                        && !enc_name.as_deref().is_some_and(|n| {
                            let bare = n.rsplit("::").next().unwrap_or(n);
                            symbol_matches_filter(n, bare, &query.symbols)
                        })
                    {
                        continue;
                    }
                    let Some(loc) = index.format_span(closure.span) else {
                        continue;
                    };
                    let sig = typed
                        .types
                        .get(&closure.span)
                        .map(|t| t.display(&typed.hir).to_string())
                        .unwrap_or_else(|| "fn(...) -> _".into());
                    let (pure, total) = match typed.types.get(&closure.span) {
                        Some(Ty::Callable(c)) => {
                            let empty = Summary::default();
                            let p = is_pure(c, &empty)
                                && closure.captures.iter().all(|cap| {
                                    !cap.starts_with("mut ") && !cap.starts_with("^mut ")
                                });
                            let t = p
                                && !closure.behavior.may_panic
                                && !closure.behavior.may_abort
                                && !closure.behavior.may_diverge;
                            (p, t)
                        }
                        _ => (false, false),
                    };
                    let sort_key = index
                        .span_coords(closure.span)
                        .map_or((usize::MAX, 0, 0), |(f, l, c, _, _)| (f, l, c));
                    sites.push((
                        sort_key,
                        SiteFact::Closure {
                            loc,
                            enclosing: enc_name,
                            sig,
                            captures: closure.captures.clone(),
                            pure,
                            total,
                            effect_ops: closure.effect_ops.clone(),
                            behavior: Box::new(format::behavior_details(
                                &mut index,
                                &closure.behavior,
                                Some(&closure.witnesses),
                            )),
                        },
                    ));
                }

                for via_call in &analysis.via_calls {
                    if !index.file_matches_filter(via_call.span.file, &query.files)
                        || !index.span_matches_at(via_call.span, &query.at)
                    {
                        continue;
                    }
                    let enclosing = find_enclosing_fn(typed, via_call.span);
                    if !matches_profile(enclosing) {
                        continue;
                    }
                    let enc_name = enclosing.map(|id| display_symbol_name(typed, id));
                    if !query.symbols.is_empty()
                        && !enc_name.as_deref().is_some_and(|n| {
                            let bare = n.rsplit("::").next().unwrap_or(n);
                            symbol_matches_filter(n, bare, &query.symbols)
                        })
                    {
                        continue;
                    }
                    let Some(loc) = index.format_span(via_call.span) else {
                        continue;
                    };
                    let callee = display_symbol_name(typed, via_call.callee);
                    let param_names = function_param_names(typed, via_call.callee);
                    let mut via_map = BTreeMap::new();
                    for &(param_idx, mode) in &via_call.choices {
                        let key = param_names
                            .get(param_idx)
                            .and_then(|n| n.clone())
                            .unwrap_or_else(|| format!("arg{param_idx}"));
                        via_map.insert(key, input_mode_str(mode));
                    }
                    let ret = typed
                        .types
                        .get(&via_call.span)
                        .map(|t| t.display(&typed.hir).to_string());
                    let sort_key = index
                        .span_coords(via_call.span)
                        .map_or((usize::MAX, 0, 0), |(f, l, c, _, _)| (f, l, c));
                    sites.push((
                        sort_key,
                        SiteFact::ViaCall {
                            loc,
                            enclosing: enc_name,
                            callee,
                            via: via_map,
                            ret,
                        },
                    ));
                }

                for w in &analysis.behavior.with_sites {
                    if !index.file_matches_filter(w.span.file, &query.files)
                        || !index.span_matches_at(w.span, &query.at)
                    {
                        continue;
                    }
                    if !matches_profile(w.enclosing) {
                        continue;
                    }
                    let enc_name = w.enclosing.map(|id| display_symbol_name(typed, id));
                    if !query.symbols.is_empty()
                        && !enc_name.as_deref().is_some_and(|n| {
                            let bare = n.rsplit("::").next().unwrap_or(n);
                            symbol_matches_filter(n, bare, &query.symbols)
                        })
                    {
                        continue;
                    }
                    let Some(loc) = index.format_span(w.span) else {
                        continue;
                    };
                    let scope = index.format_span(w.scope).unwrap_or_else(|| loc.clone());
                    let handler = typed
                        .types
                        .get(&w.handler_span)
                        .map(|t| t.display(&typed.hir).to_string());
                    let sort_key = index
                        .span_coords(w.span)
                        .map_or((usize::MAX, 0, 0), |(f, l, c, _, _)| (f, l, c));
                    sites.push((
                        sort_key,
                        SiteFact::With {
                            loc,
                            enclosing: enc_name,
                            op: w.op.clone(),
                            scope,
                            handler,
                        },
                    ));
                }

                for ec in &analysis.behavior.effect_calls {
                    if !index.file_matches_filter(ec.span.file, &query.files)
                        || !index.span_matches_at(ec.span, &query.at)
                    {
                        continue;
                    }
                    if !matches_profile(ec.enclosing) {
                        continue;
                    }
                    let enc_name = ec.enclosing.map(|id| display_symbol_name(typed, id));
                    if !query.symbols.is_empty()
                        && !enc_name.as_deref().is_some_and(|n| {
                            let bare = n.rsplit("::").next().unwrap_or(n);
                            symbol_matches_filter(n, bare, &query.symbols)
                        })
                    {
                        continue;
                    }
                    let Some(loc) = index.format_span(ec.span) else {
                        continue;
                    };
                    let bound_by = ec
                        .bound_by
                        .and_then(|s| index.format_point(s))
                        .unwrap_or_else(|| "caller".into());
                    let sort_key = index
                        .span_coords(ec.span)
                        .map_or((usize::MAX, 0, 0), |(f, l, c, _, _)| (f, l, c));
                    sites.push((
                        sort_key,
                        SiteFact::EffectCall {
                            loc,
                            enclosing: enc_name,
                            op: ec.op.clone(),
                            bound_by,
                        },
                    ));
                }
            }

            // Narrowing invalidation sites from `TypedProgram`.
            for nd in &typed.proofs.narrow_drops {
                if typed.hir.is_embedded_stdlib_file(nd.span.file)
                    || !index.file_matches_filter(nd.span.file, &query.files)
                    || !index.span_matches_at(nd.span, &query.at)
                {
                    continue;
                }
                let enclosing = find_enclosing_fn(typed, nd.span);
                if !matches_profile(enclosing) {
                    continue;
                }
                let enc_name = enclosing.map(|id| display_symbol_name(typed, id));
                if !query.symbols.is_empty()
                    && !enc_name.as_deref().is_some_and(|n| {
                        let bare = n.rsplit("::").next().unwrap_or(n);
                        symbol_matches_filter(n, bare, &query.symbols)
                    })
                {
                    continue;
                }
                let Some(loc) = index.format_span(nd.span) else {
                    continue;
                };
                let sort_key = index
                    .span_coords(nd.span)
                    .map_or((usize::MAX, 0, 0), |(f, l, c, _, _)| (f, l, c));
                sites.push((
                    sort_key,
                    SiteFact::NarrowDrop {
                        loc,
                        enclosing: enc_name,
                        path: nd.path.clone(),
                        cause: nd.cause.as_str(),
                    },
                ));
            }
        }
    }

    symbols.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.sym.cmp(&b.1.sym)));
    sites.sort_by_key(|a| a.0);

    let mut fix_hints = Vec::new();
    if query.wants_fix_hints() {
        let default_cfg = lang_lint::LintConfig::default();
        let lint_cfg = query.lint_config.as_ref().unwrap_or(&default_cfg);
        let candidates = crate::fix::collect_fix_hints(partial, lint_cfg);
        for cand in candidates {
            let matches = cand.fix.edits.iter().any(|edit| {
                index.file_matches_filter(edit.span.file, &query.files)
                    && index.authored_matches_at(edit.span, &query.at)
            });
            if !matches {
                continue;
            }
            let edits: Vec<InspectFixEdit> = cand
                .fix
                .edits
                .iter()
                .filter_map(|edit| {
                    let loc = index.format_authored_span(edit.span)?;
                    Some(InspectFixEdit {
                        loc,
                        start: edit.span.start,
                        end: edit.span.end,
                        replacement: edit.replacement.clone(),
                    })
                })
                .collect();
            if edits.is_empty() {
                continue;
            }
            fix_hints.push(InspectFixHint {
                code: cand.code,
                title: cand.fix.title,
                safety: cand.fix.safety,
                kind: cand.fix.kind,
                capability_delta: cand.fix.delta,
                edits,
            });
        }
    }

    let proofs = if query.wants_proofs()
        && let Some(typed) = &partial.typed
    {
        let mut proved_ops: Vec<((usize, usize, usize), String)> = Vec::new();
        for &span in &typed.proofs.proved_ops {
            if allowed.is_some() && !matches_profile(find_enclosing_fn(typed, span)) {
                continue;
            }
            if typed.hir.is_embedded_stdlib_file(span.file)
                || !index.file_matches_filter(span.file, &query.files)
                || !index.span_matches_at(span, &query.at)
            {
                continue;
            }
            if let Some(loc) = index.format_span(span) {
                let key = index
                    .span_coords(span)
                    .map_or((usize::MAX, 0, 0), |(f, l, c, _, _)| (f, l, c));
                proved_ops.push((key, loc));
            }
        }
        proved_ops.sort();
        proved_ops.dedup();
        let mut proved_terminating_loops: Vec<((usize, usize, usize), String)> = Vec::new();
        for &span in &typed.proofs.proved_terminating_loops {
            if allowed.is_some() && !matches_profile(find_enclosing_fn(typed, span)) {
                continue;
            }
            if typed.hir.is_embedded_stdlib_file(span.file)
                || !index.file_matches_filter(span.file, &query.files)
                || !index.span_matches_at(span, &query.at)
            {
                continue;
            }
            if let Some(loc) = index.format_span(span) {
                let key = index
                    .span_coords(span)
                    .map_or((usize::MAX, 0, 0), |(f, l, c, _, _)| (f, l, c));
                proved_terminating_loops.push((key, loc));
            }
        }
        proved_terminating_loops.sort();
        proved_terminating_loops.dedup();
        let mut proved_terminating_fns: Vec<String> = Vec::new();
        for &def_id in &typed.proofs.proved_terminating_fns {
            let def = typed.hir.definition(def_id);
            if typed.hir.is_embedded_stdlib_file(def.name.span.file)
                || !index.file_matches_filter(def.name.span.file, &query.files)
            {
                continue;
            }
            let sym_name = display_symbol_name(typed, def_id);
            if matches_profile(Some(def_id))
                && symbol_matches_filter(&sym_name, &def.name.value, &query.symbols)
            {
                proved_terminating_fns.push(sym_name);
            }
        }
        proved_terminating_fns.sort();
        proved_terminating_fns.dedup();
        Some(InspectProofSummary {
            proved_ops: proved_ops.into_iter().map(|(_, s)| s).collect(),
            proved_terminating_loops: proved_terminating_loops
                .into_iter()
                .map(|(_, s)| s)
                .collect(),
            proved_terminating_fns,
        })
    } else {
        None
    };

    let effect_tiers = if query.wants_effect_tiers()
        && let Some(typed) = &partial.typed
    {
        collect_effect_tiers(&mut index, typed, query, mir_info, &matches_profile)
    } else {
        Vec::new()
    };

    let macros = if !query.symbols_only
        && let Some(typed) = &partial.typed
    {
        macros::collect(&mut index, typed, query, &matches_profile)
    } else {
        Vec::new()
    };

    InspectReport {
        schema_version: SCHEMA_VERSION,
        macros,
        ok,
        stage: partial.stage,
        files: index.files,
        diagnostics,
        symbols: symbols.into_iter().map(|(_, s)| s).collect(),
        sites: sites.into_iter().map(|(_, s)| s).collect(),
        fix_hints,
        proofs,
        effect_tiers,
    }
}

fn collect_effect_tiers(
    index: &mut FileIndex<'_>,
    typed: &lang_ty::TypedProgram,
    query: &InspectQuery,
    mir_info: Option<&MirEffectInfo>,
    matches_profile: &impl Fn(Option<lang_hir::DefinitionId>) -> bool,
) -> Vec<InspectEffectTier> {
    use lang_hir::Resolution;
    use lang_syntax::syntax::{Ast, Expr, ExprId, GuardArm, Pattern, StmtId, StmtKind};

    struct RawHandlerSite {
        file_id: FileId,
        stmt_span: Span,
        op_span: Span,
        is_ctl: bool,
        value: ExprId,
    }

    fn walk_stmt(ast: &Ast, file_id: FileId, stmt_id: StmtId, out: &mut Vec<RawHandlerSite>) {
        let spanned = ast.stmt(stmt_id);
        match &spanned.value.kind {
            StmtKind::Function(fun) => {
                for &h in &fun.helpers {
                    walk_stmt(ast, file_id, h, out);
                }
                if let Some(body) = fun.body {
                    walk_expr(ast, file_id, body, out);
                }
            }
            StmtKind::Sub { items, .. } => {
                for &it in items {
                    walk_stmt(ast, file_id, it, out);
                }
            }
            StmtKind::With(handlers) => {
                for h in handlers {
                    out.push(RawHandlerSite {
                        file_id,
                        stmt_span: spanned.span,
                        op_span: h.operation.span,
                        is_ctl: h.is_ctl,
                        value: h.value,
                    });
                    walk_expr(ast, file_id, h.value, out);
                }
            }
            StmtKind::WithCall { call, .. } => walk_expr(ast, file_id, *call, out),
            StmtKind::Binding(b) => {
                if let Some(v) = b.value {
                    walk_expr(ast, file_id, v, out);
                }
                if let Some(f) = b.fallback {
                    walk_expr(ast, file_id, f, out);
                }
            }
            StmtKind::Defer { body: e, .. } | StmtKind::Expr(e) => walk_expr(ast, file_id, *e, out),
            _ => {}
        }
    }

    fn walk_expr(ast: &Ast, file_id: FileId, expr_id: ExprId, out: &mut Vec<RawHandlerSite>) {
        match &ast.expr(expr_id).value {
            Expr::Block {
                statements,
                helpers,
            } => {
                for &s in statements.iter().chain(helpers) {
                    walk_stmt(ast, file_id, s, out);
                }
            }
            Expr::Derive { base, body, .. } => {
                walk_expr(ast, file_id, *base, out);
                walk_expr(ast, file_id, *body, out);
            }
            Expr::If {
                condition, yes, no, ..
            } => {
                for item in &condition.items {
                    let e = match item {
                        lang_syntax::syntax::ConditionItem::Expr(e)
                        | lang_syntax::syntax::ConditionItem::Let { value: e, .. } => *e,
                    };
                    walk_expr(ast, file_id, e, out);
                }
                walk_expr(ast, file_id, *yes, out);
                if let Some(n) = no {
                    walk_expr(ast, file_id, *n, out);
                }
            }
            Expr::Match { value, arms, .. } => {
                walk_expr(ast, file_id, *value, out);
                for arm in arms {
                    arm.for_each_expr(&mut |e| walk_expr(ast, file_id, e, out));
                }
            }
            Expr::GuardMatch { arms, .. } => {
                for arm in arms {
                    match arm {
                        GuardArm::Wildcard(b) => walk_expr(ast, file_id, *b, out),
                        GuardArm::Cond { condition, body } => {
                            for item in &condition.items {
                                let e = match item {
                                    lang_syntax::syntax::ConditionItem::Expr(e)
                                    | lang_syntax::syntax::ConditionItem::Let {
                                        value: e, ..
                                    } => *e,
                                };
                                walk_expr(ast, file_id, e, out);
                            }
                            walk_expr(ast, file_id, *body, out);
                        }
                    }
                }
            }
            Expr::Per {
                source,
                state,
                body,
                exit,
                ..
            } => {
                walk_expr(ast, file_id, *source, out);
                if let Some(st) = state {
                    walk_expr(ast, file_id, st.value, out);
                }
                walk_expr(ast, file_id, *body, out);
                if let Some(e) = exit {
                    walk_expr(ast, file_id, *e, out);
                }
            }
            Expr::Loop {
                inits, body, exit, ..
            } => {
                for init in inits {
                    walk_expr(ast, file_id, init.value, out);
                }
                walk_expr(ast, file_id, *body, out);
                if let Some(e) = exit {
                    walk_expr(ast, file_id, *e, out);
                }
            }
            Expr::Closure { body, .. } => walk_expr(ast, file_id, *body, out),
            Expr::Call { callee, args } => {
                walk_expr(ast, file_id, *callee, out);
                for a in args {
                    walk_expr(ast, file_id, a.value, out);
                }
            }
            Expr::Pipeline { value, target, .. } => {
                walk_expr(ast, file_id, *value, out);
                walk_expr(ast, file_id, *target, out);
            }
            Expr::Binary { left, right, .. } => {
                walk_expr(ast, file_id, *left, out);
                walk_expr(ast, file_id, *right, out);
            }
            Expr::Unary { value, .. }
            | Expr::Cast { value, .. }
            | Expr::Meta(value)
            | Expr::Member { base: value, .. }
            | Expr::Raw { base: value, .. }
            | Expr::Transfer {
                value: Some(value), ..
            } => walk_expr(ast, file_id, *value, out),
            Expr::Index { base, index, .. } => {
                walk_expr(ast, file_id, *base, out);
                walk_expr(ast, file_id, *index, out);
            }
            Expr::Array(items) | Expr::Tuple(items) => {
                for &it in items {
                    walk_expr(ast, file_id, it, out);
                }
            }
            Expr::Record { fields, spread, .. } => {
                for f in fields {
                    if let Some(v) = f.explicit_value() {
                        walk_expr(ast, file_id, v, out);
                    }
                }
                if let Some(s) = spread {
                    walk_expr(ast, file_id, *s, out);
                }
            }
            Expr::Map(entries) => {
                for &(k, v) in entries {
                    walk_expr(ast, file_id, k, out);
                    walk_expr(ast, file_id, v, out);
                }
            }
            _ => {}
        }
    }

    let mut raw = Vec::new();
    for file in typed.hir.files() {
        if typed.hir.is_embedded_stdlib_file(file.id) {
            continue;
        }
        if !index.file_matches_filter(file.id, &query.files) {
            continue;
        }
        for &stmt_id in &file.ast.items {
            walk_stmt(&file.ast, file.id, stmt_id, &mut raw);
        }
    }

    let mut rows: Vec<((usize, usize, usize), InspectEffectTier)> = Vec::new();
    for site in raw {
        if !index.span_matches_at(site.op_span, &query.at)
            && !index.span_matches_at(site.stmt_span, &query.at)
        {
            continue;
        }
        let enclosing_id = find_enclosing_fn(typed, site.stmt_span);
        if !matches_profile(enclosing_id) {
            continue;
        }
        let enc_name = enclosing_id.map(|id| display_symbol_name(typed, id));
        if !query.symbols.is_empty()
            && !enc_name.as_deref().is_some_and(|n| {
                let bare = n.rsplit("::").next().unwrap_or(n);
                symbol_matches_filter(n, bare, &query.symbols)
            })
        {
            continue;
        }
        let Some(loc) = index.format_span(site.op_span) else {
            continue;
        };
        let file = typed.hir.file(site.file_id);
        let op_def = typed
            .hir
            .resolve(site.op_span)
            .and_then(Resolution::definition);
        let op = op_def
            .map(|id| display_symbol_name(typed, id))
            .unwrap_or_else(|| {
                file.source_text()
                    .get(site.op_span.start..site.op_span.end)
                    .unwrap_or("?")
                    .to_owned()
            });

        let (static_tier, stackful_reason) = if !site.is_ctl {
            ("direct_fn", None)
        } else {
            let is_abort_op = op_def.is_some_and(|id| typed.hir.is_abort_only_ctl_operation(id));
            let ast = &file.ast;
            let mut inner_val = site.value;
            while let Expr::Unary { op, value } = &ast.expr(inner_val).value
                && matches!(op.value.as_str(), "ref" | "mut" | "^mut" | "new")
            {
                inner_val = *value;
            }
            let ignores_k = matches!(
                &ast.expr(inner_val).value,
                Expr::Closure { params, .. }
                    if params.last().is_some_and(|p| {
                        p.name.as_ref().is_some_and(|n| n.value == "_")
                            || p.pattern.is_some_and(|pat| {
                                matches!(ast.pattern(pat).value, Pattern::Wildcard)
                            })
                    })
            );
            if is_abort_op || ignores_k {
                ("ctl_abort_only", None)
            } else if typed
                .hir
                .tail_resumptive_ctl_k(site.file_id, site.value)
                .is_some()
            {
                ("ctl_tail_resumptive", None)
            } else {
                let reasons = typed.hir.find_accidental_stackful_ctl_resumes(
                    site.file_id,
                    site.value,
                    &typed.defer_targets,
                );
                let reason = reasons
                    .first()
                    .map(|(_, r)| r.as_str())
                    .unwrap_or("continuation_captured_or_indirect");
                ("ctl_stackful", Some(reason))
            }
        };

        let mir_outcome = mir_info.and_then(|info| {
            let norm_file = normalize_path(&file.path);
            let stmt_loc = file.source().location(site.stmt_span.start)?;
            let key = (
                norm_file.clone(),
                u32::try_from(stmt_loc.line).ok()?,
                u32::try_from(stmt_loc.column).ok()?,
            );
            if let Some(&surviving) = info.surviving_handlers.get(&key) {
                return Some(match surviving {
                    "stackful" => "stackful_runtime",
                    "fast" => {
                        if static_tier == "ctl_stackful" {
                            "demoted_fast"
                        } else {
                            "fast_runtime"
                        }
                    }
                    _ => "direct_runtime",
                });
            }
            let fn_lowered = enclosing_id.is_some_and(|id| {
                let fn_span = typed.hir.definition(id).name.span;
                let fn_file = typed.hir.file(fn_span.file);
                fn_file.source().location(fn_span.start).is_some_and(|fl| {
                    u32::try_from(fl.line).is_ok_and(|line| {
                        info.lowered_fn_locs
                            .contains(&(normalize_path(&fn_file.path), line))
                    })
                })
            });
            fn_lowered.then_some("eliminated")
        });

        let sort_key = index
            .span_coords(site.op_span)
            .map_or((usize::MAX, 0, 0), |(f, l, c, _, _)| (f, l, c));
        rows.push((
            sort_key,
            InspectEffectTier {
                loc,
                enclosing: enc_name,
                op,
                static_tier,
                stackful_reason,
                mir_outcome,
            },
        ));
    }
    rows.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.op.cmp(&b.1.op)));
    rows.into_iter().map(|(_, r)| r).collect()
}
