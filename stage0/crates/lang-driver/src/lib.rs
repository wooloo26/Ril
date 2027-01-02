#![forbid(unsafe_code)]

use std::{
    collections::{BTreeMap, BTreeSet},
    path::PathBuf,
    sync::Arc,
};

use lang_access::{
    self as access, Analysis,
    behavior::BehaviorSummary,
    iface::{self, Export, Interface},
};
use lang_hir::{self as hir, Program};
#[cfg(feature = "native")]
use lang_session::ExecOutput;
use lang_session::{CheckResult, Stage, TestDriver, Unit, VirtualPackage};
use lang_source::{
    diag::{Code, Diagnostic},
    span::{FileId, SourceMap, Span},
};
use lang_syntax::{
    lexer,
    parser::{self, FileKind},
};
use lang_ty::{self as ty, TypedProgram};

#[cfg(feature = "native")]
pub mod c;
pub mod doc;
mod domain_inputs;
mod expansion_diagnostics;
#[cfg(feature = "native")]
mod ffi_c;
#[cfg(feature = "native")]
mod file_lock;
pub mod fix;
pub mod fmt_tool;
pub mod help_text;
mod incremental;
pub mod inspect;
#[cfg(feature = "native")]
pub mod js;
#[cfg(feature = "native")]
mod native;
mod package;
#[cfg(feature = "native")]
pub mod py;
#[cfg(feature = "native")]
pub mod test_runner;

#[cfg(feature = "native")]
pub use c::{CBuildArtifacts, CdylibArtifacts};
pub use incremental::{IncrementalCache, QueryStats};
#[cfg(feature = "native")]
pub use js::JsBuildArtifacts;
#[cfg(feature = "native")]
pub use lang_cgen_c::{CEmitOptions, COutput};
#[cfg(feature = "native")]
pub use lang_cgen_js::{JsEmitOptions, JsOutput};
#[cfg(feature = "native")]
pub use lang_cgen_py::{PyEmitOptions, PyOutput};
#[cfg(feature = "native")]
pub use native::{
    BuiltTargetRt, NativeLinkOptions, TargetRtStatus, build_target_rt, check_target_rt,
    host_target_triple, worker_entry,
};
pub use package::{
    CTargetConfig, JsTargetConfig, LintOptionsOverlay, LoadedTestTarget, NativeTargetConfig,
    PackageManifest, ProjectTargets, ResolvedWorkspace, TestManifestConfig, TestTarget,
    TestTargetKind, WorkspaceConfig, WorkspaceMember, collect_ril_files_checked,
    detect_stdlib_file, discover_package_only_test_targets, discover_targets,
    discover_test_targets, find_manifest_for, find_targets_manifest, find_workspace_root,
    infer_unit, is_stdlib_dir, load_package, load_package_with_paths, load_test_target,
    parse_manifest, resolve_lint_config_for, resolve_workspace, scan_embed_resources,
    validate_resource_path,
};
#[cfg(feature = "native")]
pub use py::PyBuildArtifacts;

/// Formats a `.ril` source file on disk, returning the formatted text.
pub fn format_file(path: &std::path::Path) -> Result<String, String> {
    let bytes = std::fs::read(path).map_err(|err| format!("{}: {err}", path.display()))?;
    let source =
        lang_source::span::SourceFile::from_bytes(FileId::from_path(path), path.to_owned(), &bytes)
            .map_err(|diag| diag.to_string())?;
    fmt_tool::format_source_auto(&source).map_err(|diags| {
        diags
            .into_iter()
            .map(|d| d.to_string())
            .collect::<Vec<_>>()
            .join("\n")
    })
}

#[cfg(feature = "native")]
use incremental::MirKey;
use incremental::{CheckKey, ContentDigest, FileFingerprint, LintKey, PackageKey, TypeKey, sha256};

#[derive(
    Clone, Copy, Debug, Default, Eq, Hash, PartialEq, serde::Serialize, serde::Deserialize,
)]
pub enum OptLevel {
    #[default]
    None,
    Speed,
    SpeedAndSize,
}

#[cfg(feature = "native")]
impl OptLevel {
    pub const fn to_backend(self) -> lang_cgen_native::OptLevel {
        match self {
            Self::None => lang_cgen_native::OptLevel::None,
            Self::Speed => lang_cgen_native::OptLevel::Speed,
            Self::SpeedAndSize => lang_cgen_native::OptLevel::SpeedAndSize,
        }
    }
}

#[derive(
    Clone, Copy, Debug, Default, Eq, Hash, PartialEq, serde::Serialize, serde::Deserialize,
)]
pub struct CompileOptions {
    pub opt_stack_promote: bool,
    #[serde(default)]
    pub opt_level: OptLevel,
}

#[cfg(feature = "native")]
impl CompileOptions {
    pub const fn lower_options(self) -> lang_mir::LowerOptions<'static> {
        lang_mir::LowerOptions {
            stack_promote: self.opt_stack_promote,
            no: lang_source::target::NoProfile::NONE,
            lowering_plan: None,
        }
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub struct Driver;

type CodegenHashes = Vec<(PathBuf, String)>;
pub(crate) type AnalyzedArc = (Arc<TypedProgram>, Arc<Analysis>, TypeKey, CodegenHashes);

#[derive(Clone, Debug, Default)]
pub struct Compiler {
    options: CompileOptions,
    cache: Option<Arc<IncrementalCache>>,
}

impl Compiler {
    pub const fn new(options: CompileOptions) -> Self {
        Self {
            options,
            cache: None,
        }
    }

    pub fn incremental(options: CompileOptions) -> Self {
        Self {
            options,
            cache: Some(Arc::new(IncrementalCache::new())),
        }
    }

    pub fn with_disk_cache(options: CompileOptions, dir: PathBuf) -> Self {
        Self {
            options,
            cache: Some(Arc::new(IncrementalCache::with_disk_dir(dir))),
        }
    }

    pub fn with_options(&self, options: CompileOptions) -> Self {
        Self {
            options,
            cache: self.cache.clone(),
        }
    }

    pub const fn options(&self) -> CompileOptions {
        self.options
    }

    #[cfg(feature = "native")]
    pub(crate) fn lower_options_for<'a>(
        &self,
        no: lang_source::target::NoProfile,
        analysis: &'a Analysis,
    ) -> lang_mir::LowerOptions<'a> {
        lang_mir::LowerOptions {
            stack_promote: self.options.opt_stack_promote,
            no,
            lowering_plan: Some(&analysis.lowering_plan),
        }
    }

    pub fn stats(&self) -> Option<QueryStats> {
        self.cache.as_ref().map(|cache| cache.stats())
    }

    pub fn reset_stats(&self) {
        if let Some(cache) = &self.cache {
            cache.reset_stats();
        }
    }

    pub(crate) fn cache(&self) -> Option<&IncrementalCache> {
        self.cache.as_deref()
    }

    pub fn sources_for(&self, pkg: &VirtualPackage) -> SourceMap {
        prepare_inputs(pkg, self.cache.as_deref()).sources
    }

    pub fn check(&self, pkg: &VirtualPackage, stage: Stage) -> Checked {
        if let Some(cache) = &self.cache {
            let prepared = prepare_inputs(pkg, Some(cache));
            let key = CheckKey::new(
                prepared.package_key.clone(),
                pkg.budget,
                stage,
                self.options,
            );
            if let Some((sources, result)) = cache.get_check(&key) {
                return Checked { sources, result };
            }
            if let Some(result) = cache.read_disk_check(&key) {
                cache.put_check(key, prepared.sources.clone(), result.clone());
                return Checked {
                    sources: prepared.sources,
                    result,
                };
            }
            let result = self.check_prepared(pkg, stage, prepared.clone());
            cache.write_disk_check(&key, &result);
            cache.put_check(key, prepared.sources.clone(), result.clone());
            return Checked {
                sources: prepared.sources,
                result,
            };
        }
        let prepared = prepare_inputs(pkg, None);
        let result = self.check_prepared(pkg, stage, prepared.clone());
        Checked {
            sources: prepared.sources,
            result,
        }
    }

    fn check_prepared(
        &self,
        pkg: &VirtualPackage,
        stage: Stage,
        prepared: PreparedInputs,
    ) -> CheckResult {
        let file_paths = prepared.sources.file_paths();
        let mut result = (|| {
            if stage < Stage::Type {
                let _ = run_frontend(pkg, stage, prepared, self.cache())?;
                return Ok(CheckResult::default());
            }
            let type_key = TypeKey {
                package: prepared.package_key.clone(),
                budget: pkg.budget,
            };
            #[cfg(feature = "native")]
            let codegen_hashes = prepared.codegen_hashes.clone();
            let (typed, imports) = self.typed_with(pkg, prepared, type_key.clone())?;
            if stage == Stage::Access {
                self.analyze_with(typed.clone(), &imports, type_key)?;
            } else if stage >= Stage::Mir {
                #[cfg(feature = "native")]
                {
                    let (typed, analysis) =
                        self.analyze_with(typed.clone(), &imports, type_key.clone())?;
                    let mir_key = MirKey {
                        access: type_key,
                        codegen_hashes,
                        options: self.options,
                    };
                    self.lower_with(typed, analysis, mir_key)?;
                }
                #[cfg(not(feature = "native"))]
                {
                    return Err(vec![Diagnostic::unsupported(
                        "native backend is disabled in this build",
                    )]);
                }
            }
            Ok(CheckResult {
                signatures: iface::signatures(&typed),
                ..CheckResult::default()
            })
        })()
        .unwrap_or_else(|diagnostics| CheckResult {
            diagnostics,
            ..CheckResult::default()
        });
        result.file_paths = file_paths;
        result
    }

    pub fn analyze(
        &self,
        pkg: &VirtualPackage,
    ) -> Result<(TypedProgram, Analysis), Vec<Diagnostic>> {
        let prepared = prepare_inputs(pkg, self.cache());
        let (_, program, imports, behaviors, must_consume, must_consume_params, type_meta) =
            run_frontend_full(pkg, Stage::Hir, prepared, self.cache())?;
        let program =
            program.ok_or_else(|| vec![Diagnostic::unsupported("missing frontend program")])?;
        let (typed, imported_access) = check_types(
            program,
            pkg.budget,
            imports,
            behaviors,
            &must_consume,
            &must_consume_params,
            &type_meta,
        )?;
        let analysis = access::check_with_imports_and_no(&typed, &imported_access, pkg.no)?;
        Ok((typed, analysis))
    }

    pub fn inspect_stdlib(
        &self,
        module: Option<&str>,
        no_filter: lang_source::target::NoProfile,
        symbol_filters: &[String],
    ) -> Result<inspect::StdlibInspectReport, String> {
        let all_specs: Vec<(&'static str, &'static str)> =
            lang_hir::stdlib_module_specs().collect();
        let selected: Vec<(&'static str, &'static str)> = match module {
            Some(stem) => {
                if !all_specs.iter().any(|&(s, _)| s == stem) {
                    return Err(format!("unknown standard library module `std/{stem}`"));
                }
                let child_prefix = format!("{stem}/");
                all_specs
                    .into_iter()
                    .filter(|&(s, _)| s == stem || s.starts_with(&child_prefix))
                    .collect()
            }
            None => all_specs
                .into_iter()
                .filter(|&(s, _)| s != "prelude")
                .collect(),
        };
        let mut src = String::new();
        for (idx, &(stem, _)) in selected.iter().enumerate() {
            src.push_str("use std/");
            src.push_str(stem);
            src.push_str(" as StdInspect");
            src.push_str(&idx.to_string());
            src.push('\n');
        }
        let mut pkg = VirtualPackage::new(Unit::Lib);
        pkg.insert(pkg.entry.clone(), src.into_bytes());
        if module.is_none() {
            ty::prepare_full_stdlib(pkg.target)
                .map_err(|diags| format!("stdlib expansion error: {diags:?}"))?;
        }
        let (typed, analysis) = if module.is_some() {
            let selected_keys: std::collections::HashSet<String> = selected
                .iter()
                .map(|&(stem, _)| format!("std/{stem}"))
                .collect();
            let (program, reachable) = loop {
                let prepared = prepare_inputs(&pkg, self.cache());
                let (_, program, _, _, _, _, _) =
                    run_frontend_full(&pkg, Stage::Hir, prepared, self.cache())
                        .map_err(|diags| format!("stdlib frontend error: {diags:?}"))?;
                let program =
                    program.ok_or_else(|| "missing stdlib frontend program".to_owned())?;
                let mut selected_files = std::collections::HashSet::new();
                for file in program.files() {
                    if program.is_embedded_stdlib_file(file.id) {
                        let mod_key = lang_hir::module_key(&file.path)
                            .to_string_lossy()
                            .replace('\\', "/");
                        if selected_keys.contains(&mod_key) {
                            selected_files.insert(file.id);
                        }
                    }
                }
                let mut roots = Vec::new();
                for (def_id, def) in program.definitions() {
                    if selected_files.contains(&def.name.span.file) {
                        roots.push(def_id);
                    }
                }
                for &file_id in &selected_files {
                    for &(_, def_id) in program.file_resolutions(file_id) {
                        if program
                            .is_embedded_stdlib_file(program.definition(def_id).name.span.file)
                        {
                            roots.push(def_id);
                        }
                    }
                }
                let reachable = program.reachable_stdlib_from(roots);
                let pending = program.expansion_dependencies_for(&reachable);
                if pending.is_empty() {
                    break (program, reachable);
                }
                drop(program);
                ty::prepare_stdlib_files(pkg.target, pending)
                    .map_err(|diags| format!("stdlib expansion error: {diags:?}"))?;
            };
            let typed = ty::check_stdlib_subset(program, reachable.clone(), pkg.budget)
                .map_err(|diags| format!("stdlib type error: {diags:?}"))?;
            let (analysis, _) = access::check_stdlib_subset(&typed, &reachable);
            (typed, analysis)
        } else {
            let prepared = prepare_inputs(&pkg, self.cache());
            let (_, program, _, _, _, _, _) =
                run_frontend_full(&pkg, Stage::Hir, prepared, self.cache())
                    .map_err(|diags| format!("stdlib frontend error: {diags:?}"))?;
            let program = program.ok_or_else(|| "missing stdlib frontend program".to_owned())?;
            let typed = ty::check_full_stdlib(program, pkg.budget)
                .map_err(|diags| format!("stdlib type error: {diags:?}"))?;
            let (analysis, _) = access::check_stdlib_full(&typed);
            (typed, analysis)
        };
        Ok(inspect::build_stdlib_report(
            &typed,
            &analysis,
            &selected,
            no_filter,
            symbol_filters,
        ))
    }

    pub fn inspect_package(
        &self,
        pkg: &VirtualPackage,
        query: &inspect::InspectQuery,
    ) -> inspect::InspectReport {
        let mode = if query.wants_fix_hints() {
            access::AnalysisMode::Fix
        } else {
            access::AnalysisMode::Check
        };
        let partial = self.analyze_partial_with_mode(pkg, mode);
        let entry = partial
            .typed
            .as_ref()
            .and_then(|t| t.hir.files().find(|f| f.path == pkg.entry).map(|f| f.id))
            .or_else(|| {
                partial
                    .sources
                    .file_paths()
                    .into_iter()
                    .find(|(_, p)| p == &pkg.entry)
                    .map(|(id, _)| id)
            });
        #[cfg(feature = "native")]
        let mir_info = if query.wants_effect_tiers()
            && !partial
                .diagnostics
                .iter()
                .any(|d| d.severity == lang_source::diag::Severity::Error)
            && let Some(typed) = partial.typed.as_deref()
        {
            let opts = lang_mir::LowerOptions {
                stack_promote: self.options.opt_stack_promote,
                no: pkg.no,
                lowering_plan: partial.analysis.as_deref().map(|a| &a.lowering_plan),
            };
            let lowered = match pkg.unit {
                Unit::Bin => lang_mir::lower_with_options(typed, opts),
                Unit::Lib | Unit::Cdylib => lang_mir::lower_library_with_options(typed, opts),
                Unit::Snippet => Err(Diagnostic::unsupported("snippet")),
            };
            lowered.ok().map(|prog| collect_mir_effect_info(&prog))
        } else {
            None
        };
        #[cfg(not(feature = "native"))]
        let mir_info: Option<inspect::MirEffectInfo> = None;
        inspect::build_report_with_mir(&partial, entry, query, mir_info.as_ref())
    }

    /// Runs read-only compilation analysis followed by `lang-lint` over all user source files in `pkg`.
    pub fn lint_package(&self, pkg: &VirtualPackage, config: &lang_lint::LintConfig) -> Linted {
        let prepared = prepare_inputs(pkg, self.cache());
        let lint_key = LintKey {
            type_key: TypeKey {
                package: prepared.package_key.clone(),
                budget: pkg.budget,
            },
            config_hash: sha256(&config.canonical_bytes()),
        };
        if prepared.diagnostics.is_empty()
            && let Some(cache) = &self.cache
            && let Some(cached) = cache.get_lint(&lint_key)
        {
            return Linted {
                partial: PartialAnalysis {
                    sources: prepared.sources,
                    typed: None,
                    analysis: None,
                    stage: "access",
                    diagnostics: Vec::new(),
                },
                lint: (*cached).clone(),
            };
        }
        let partial =
            self.analyze_partial_prepared(pkg, prepared.clone(), access::AnalysisMode::Check, true);
        let target_files: BTreeSet<FileId> = prepared
            .valid
            .iter()
            .filter(|f| !f.from_interface)
            .map(|f| f.id)
            .collect();
        let lint = lang_lint::run_partial(
            &partial.sources,
            &target_files,
            partial.typed.as_deref(),
            partial.analysis.as_deref(),
            config,
        );
        if partial.diagnostics.is_empty()
            && let Some(cache) = &self.cache
        {
            cache.put_lint(lint_key, Arc::new(lint.clone()));
        }
        Linted { partial, lint }
    }

    /// Runs read-only compilation analysis up to `stage` followed by `lang-lint` over all user source files in `pkg`.
    pub fn lint_package_upto(
        &self,
        pkg: &VirtualPackage,
        stage: Stage,
        config: &lang_lint::LintConfig,
    ) -> Linted {
        if stage >= Stage::Access {
            return self.lint_package(pkg, config);
        }
        let prepared = prepare_inputs(pkg, self.cache());
        let target_files: BTreeSet<FileId> = prepared
            .valid
            .iter()
            .filter(|f| !f.from_interface)
            .map(|f| f.id)
            .collect();
        let partial = self.analyze_partial_upto_prepared(pkg, prepared, stage);
        let lint = lang_lint::run_partial(
            &partial.sources,
            &target_files,
            partial.typed.as_deref(),
            partial.analysis.as_deref(),
            config,
        );
        Linted { partial, lint }
    }

    pub fn analyze_cached(
        &self,
        pkg: &VirtualPackage,
    ) -> Result<(Arc<TypedProgram>, Arc<Analysis>), Vec<Diagnostic>> {
        let (typed, analysis, _, _) = self.analyze_arc(pkg)?;
        Ok((typed, analysis))
    }

    /// Best-effort partial analysis for IDE/LSP consumers.
    ///
    /// Always attempts to produce a `TypedProgram` (even when parse recovery,
    /// HIR, type, or access diagnostics occur) while collecting full `Stage::Access`
    /// diagnostics when earlier stages succeed.
    pub fn analyze_partial(&self, pkg: &VirtualPackage) -> PartialAnalysis {
        self.analyze_partial_inner(pkg, access::AnalysisMode::Check, true)
    }

    /// Best-effort partial analysis stopping at `stage` (`Parse`, `Hir`, `Type`, or `Access+`).
    ///
    /// Useful for CLI batching so parse/HIR/type diagnostics can be surfaced together
    /// without altering `Compiler::check`'s strict stage boundaries.
    pub fn analyze_partial_upto(&self, pkg: &VirtualPackage, stage: Stage) -> PartialAnalysis {
        if stage >= Stage::Access {
            return self.analyze_partial(pkg);
        }
        let prepared = prepare_inputs(pkg, self.cache());
        self.analyze_partial_upto_prepared(pkg, prepared, stage)
    }

    fn analyze_partial_upto_prepared(
        &self,
        pkg: &VirtualPackage,
        prepared: PreparedInputs,
        stage: Stage,
    ) -> PartialAnalysis {
        let sources = prepared.sources.clone();
        let entry = prepared.entry;
        let must_consume = prepared.must_consume_types.clone();
        let must_consume_params = prepared.must_consume_params.clone();
        let type_meta = prepared.type_meta.clone();
        let resources = prepared.resources.clone();
        let package_names = prepared.package_names.clone();
        let mut diagnostics = prepared.diagnostics.clone();

        let mut parsed = Vec::new();
        for item in &prepared.valid {
            let Some(file) = sources.get(item.id) else {
                continue;
            };
            let kind = if item.from_interface {
                FileKind::Interface
            } else if Some(file.id()) != entry {
                FileKind::Module
            } else {
                match pkg.unit {
                    Unit::Bin => FileKind::Executable,
                    Unit::Lib | Unit::Cdylib => FileKind::Module,
                    Unit::Snippet => FileKind::Snippet,
                }
            };
            if let Some(cache) = self.cache() {
                let (hir_file, file_diags) =
                    cache.parse_file_partial(file, kind, item.content_hash);
                diagnostics.extend(file_diags);
                parsed.push(hir_file);
            } else {
                let lexed = lexer::lex_with_recovery(file);
                diagnostics.extend(lexed.diagnostics);
                let out = parser::parse_with_recovery(file, &lexed.tokens, kind);
                diagnostics.extend(out.diagnostics);
                parsed.push(
                    hir::File::new(file.clone(), kind, out.ast, lexed.tokens)
                        .with_trivia(lexed.trivia),
                );
            }
        }

        let Some(entry) = entry else {
            let missing_id = FileId::from_path(&pkg.entry);
            diagnostics.push(Diagnostic::error(
                Code::E0208,
                Span::new(missing_id, 0, 0),
                format!("missing entry {}", pkg.entry.display()),
            ));
            return PartialAnalysis {
                sources,
                typed: None,
                analysis: None,
                stage: "parse",
                diagnostics,
            };
        };

        if stage == Stage::Parse {
            return PartialAnalysis {
                sources,
                typed: None,
                analysis: None,
                stage: "parse",
                diagnostics,
            };
        }

        for input in &mut parsed {
            input.set_expansion_budget(pkg.budget);
        }
        let contracts = domain_inputs::resolve(pkg, entry, &mut parsed, (&prepared).into());
        let (mut hir_prog, hir_diags) = lang_ty::lower_partial_with_packages(
            parsed,
            entry,
            pkg.target,
            package_names,
            pkg.dep_mounts.clone(),
        );
        hir_prog.target_triple = pkg.triple.clone();
        expansion_diagnostics::merge_expansion_errors(&mut diagnostics, contracts, hir_diags);
        if stage == Stage::Hir {
            return PartialAnalysis {
                sources,
                typed: None,
                analysis: None,
                stage: "hir",
                diagnostics,
            };
        }

        hir_prog.set_resource_context(resources);
        let imported_tables = build_imported_tables(
            &hir_prog,
            &prepared.imports,
            &must_consume,
            &must_consume_params,
            &type_meta,
        );
        let (typed, type_diags) =
            ty::check_partial_with_imports(hir_prog, pkg.budget, imported_tables);
        expansion_diagnostics::merge_type_errors(&typed.hir, &mut diagnostics, type_diags);
        PartialAnalysis {
            sources,
            typed: Some(Arc::new(typed)),
            analysis: None,
            stage: "type",
            diagnostics,
        }
    }

    /// Ephemeral partial analysis for speculative LSP completion probes: reuses cached
    /// per-file parses for unchanged sibling files but never inserts the probed buffer
    /// into `partial_analyses`.
    pub fn analyze_partial_ephemeral(&self, pkg: &VirtualPackage) -> PartialAnalysis {
        self.analyze_partial_inner(pkg, access::AnalysisMode::Check, false)
    }

    pub fn analyze_partial_with_mode(
        &self,
        pkg: &VirtualPackage,
        mode: access::AnalysisMode,
    ) -> PartialAnalysis {
        self.analyze_partial_inner(pkg, mode, true)
    }

    fn analyze_partial_inner(
        &self,
        pkg: &VirtualPackage,
        mode: access::AnalysisMode,
        store_partial_cache: bool,
    ) -> PartialAnalysis {
        let prepared = prepare_inputs(pkg, self.cache());
        self.analyze_partial_prepared(pkg, prepared, mode, store_partial_cache)
    }

    fn analyze_partial_prepared(
        &self,
        pkg: &VirtualPackage,
        prepared: PreparedInputs,
        mode: access::AnalysisMode,
        store_partial_cache: bool,
    ) -> PartialAnalysis {
        let mode_code = match mode {
            access::AnalysisMode::Check => 0u8,
            access::AnalysisMode::Fix => 1u8,
        };
        let partial_key = (
            TypeKey {
                package: prepared.package_key.clone(),
                budget: pkg.budget,
            },
            mode_code,
        );
        if store_partial_cache
            && let Some(cache) = self.cache()
            && let Some(hit) = cache.get_partial(&partial_key)
        {
            return hit;
        }
        let sources = prepared.sources.clone();
        let entry = prepared.entry;
        let imports = prepared.imports.clone();
        let behaviors = prepared.behaviors.clone();
        let must_consume = prepared.must_consume_types.clone();
        let must_consume_params = prepared.must_consume_params.clone();
        let type_meta = prepared.type_meta.clone();
        let resources = prepared.resources.clone();
        let package_names = prepared.package_names.clone();
        let mut diagnostics = prepared.diagnostics.clone();

        let mut parsed = Vec::new();
        for item in &prepared.valid {
            let Some(file) = sources.get(item.id) else {
                continue;
            };
            let kind = if item.from_interface {
                FileKind::Interface
            } else if Some(file.id()) != entry {
                FileKind::Module
            } else {
                match pkg.unit {
                    Unit::Bin => FileKind::Executable,
                    Unit::Lib | Unit::Cdylib => FileKind::Module,
                    Unit::Snippet => FileKind::Snippet,
                }
            };
            if let Some(cache) = self.cache() {
                let (hir_file, file_diags) =
                    cache.parse_file_partial(file, kind, item.content_hash);
                diagnostics.extend(file_diags);
                parsed.push(hir_file);
            } else {
                let lexed = lexer::lex_with_recovery(file);
                diagnostics.extend(lexed.diagnostics);
                let out = parser::parse_with_recovery(file, &lexed.tokens, kind);
                diagnostics.extend(out.diagnostics);
                parsed.push(
                    hir::File::new(file.clone(), kind, out.ast, lexed.tokens)
                        .with_trivia(lexed.trivia),
                );
            }
        }

        let Some(entry) = entry else {
            let missing_id = FileId::from_path(&pkg.entry);
            diagnostics.push(Diagnostic::error(
                Code::E0208,
                Span::new(missing_id, 0, 0),
                format!("missing entry {}", pkg.entry.display()),
            ));
            return PartialAnalysis {
                sources,
                typed: None,
                analysis: None,
                stage: "parse",
                diagnostics,
            };
        };

        let had_syntax_errors = !diagnostics.is_empty();
        for input in &mut parsed {
            input.set_expansion_budget(pkg.budget);
        }
        let contracts = domain_inputs::resolve(pkg, entry, &mut parsed, (&prepared).into());
        let (mut hir_prog, hir_diags) = lang_ty::lower_partial_with_packages(
            parsed,
            entry,
            pkg.target,
            package_names,
            pkg.dep_mounts.clone(),
        );
        hir_prog.target_triple = pkg.triple.clone();
        let had_hir_errors = !hir_diags.is_empty();
        expansion_diagnostics::merge_expansion_errors(&mut diagnostics, contracts, hir_diags);
        hir_prog.set_resource_context(resources);
        let imported_tables = build_imported_tables(
            &hir_prog,
            &imports,
            &must_consume,
            &must_consume_params,
            &type_meta,
        );
        let (typed, type_diags) =
            ty::check_partial_with_imports(hir_prog, pkg.budget, imported_tables);
        let had_type_errors = !type_diags.is_empty();
        expansion_diagnostics::merge_type_errors(&typed.hir, &mut diagnostics, type_diags);
        let mut imported_access = access::ImportedAccess::default();
        if !imports.is_empty() {
            let mut imports = imports;
            imported_access.functions = typed
                .callables
                .keys()
                .filter(|&&id| typed.hir.operation_effect(id).is_none())
                .filter_map(|&id| {
                    imports
                        .remove(&typed.hir.export_name(id))
                        .map(|export| (id, export))
                })
                .collect();
        }
        if !behaviors.is_empty() {
            let mut behaviors = behaviors;
            imported_access.behaviors = typed
                .callables
                .keys()
                .filter(|&&id| typed.hir.operation_effect(id).is_none())
                .filter_map(|&id| {
                    behaviors
                        .remove(&typed.hir.export_name(id))
                        .map(|beh| (id, beh))
                })
                .collect();
        }
        let (analysis, stage) = if !had_syntax_errors && !had_hir_errors && !had_type_errors {
            let (analysis, access_diags) =
                access::check_with_mode_and_imports_and_no(&typed, &imported_access, mode, pkg.no);
            diagnostics.extend(access_diags);
            (Some(Arc::new(analysis)), "access")
        } else if had_syntax_errors {
            (None, "parse")
        } else {
            let error_spans: Vec<lang_source::span::Span> = diagnostics
                .iter()
                .filter(|d| {
                    d.severity == lang_source::diag::Severity::Error
                        && d.code != Some(lang_source::diag::Code::E0360)
                })
                .filter_map(|d| d.primary)
                .collect();
            let (analysis, access_diags) = access::check_partial_isolated(
                &typed,
                &imported_access,
                mode,
                pkg.no,
                &error_spans,
            );
            if !analysis.hole_contexts.is_empty() {
                for diag in &mut diagnostics {
                    if diag.code == Some(lang_source::diag::Code::E0360)
                        && let Some(span) = diag.primary
                        && let Some(hole_ctx) = analysis.hole_contexts.get(&span)
                    {
                        for note in hole_ctx.diagnostic_notes() {
                            *diag = diag.clone().with_note(note);
                        }
                    }
                }
            }
            diagnostics.extend(access_diags);
            let stage = if had_hir_errors { "hir" } else { "type" };
            (Some(Arc::new(analysis)), stage)
        };
        let result = PartialAnalysis {
            sources,
            typed: Some(Arc::new(typed)),
            analysis,
            stage,
            diagnostics,
        };
        if store_partial_cache && let Some(cache) = self.cache() {
            cache.put_partial(partial_key, result.clone());
        }
        result
    }

    pub(crate) fn analyze_arc(&self, pkg: &VirtualPackage) -> Result<AnalyzedArc, Vec<Diagnostic>> {
        let prepared = prepare_inputs(pkg, self.cache());
        let codegen_hashes = prepared.codegen_hashes.clone();
        let key = TypeKey {
            package: prepared.package_key.clone(),
            budget: pkg.budget,
        };
        let (typed, imports) = self.typed_with(pkg, prepared, key.clone())?;
        let (typed, analysis) = self.analyze_with(typed, &imports, key.clone())?;
        Ok((typed, analysis, key, codegen_hashes))
    }

    fn typed_with(
        &self,
        pkg: &VirtualPackage,
        prepared: PreparedInputs,
        key: TypeKey,
    ) -> Result<(Arc<TypedProgram>, Arc<access::ImportedAccess>), Vec<Diagnostic>> {
        if let Some(cache) = &self.cache
            && let Some(hit) = cache.get_typed(&key)
        {
            return hit;
        }
        let result = (|| {
            let (_, program, imports, behaviors, must_consume, must_consume_params, type_meta) =
                run_frontend_full(pkg, Stage::Hir, prepared, self.cache())?;
            let program =
                program.ok_or_else(|| vec![Diagnostic::unsupported("missing frontend program")])?;
            let (typed, imported_access) = check_types(
                program,
                pkg.budget,
                imports,
                behaviors,
                &must_consume,
                &must_consume_params,
                &type_meta,
            )?;
            Ok((Arc::new(typed), Arc::new(imported_access)))
        })();
        if let Some(cache) = &self.cache {
            cache.put_typed(key, result.clone());
        }
        result
    }

    fn analyze_with(
        &self,
        typed: Arc<TypedProgram>,
        imports: &access::ImportedAccess,
        key: TypeKey,
    ) -> Result<(Arc<TypedProgram>, Arc<Analysis>), Vec<Diagnostic>> {
        if let Some(cache) = &self.cache
            && let Some(hit) = cache.get_analysis(&key)
        {
            return hit;
        }
        let result = access::check_with_imports_and_no(&typed, imports, key.package.no)
            .map(|analysis| (typed, Arc::new(analysis)));
        if let Some(cache) = &self.cache {
            cache.put_analysis(key, result.clone());
        }
        result
    }

    #[cfg(feature = "native")]
    pub(crate) fn lower_with(
        &self,
        typed: Arc<TypedProgram>,
        analysis: Arc<Analysis>,
        key: MirKey,
    ) -> Result<Arc<lang_mir::Program>, Vec<Diagnostic>> {
        if let Some(cache) = &self.cache
            && let Some(hit) = cache.get_mir(&key)
        {
            return hit;
        }
        let lower_opts = self.lower_options_for(key.access.package.no, &analysis);
        let result = lang_mir::lower_with_options(&typed, lower_opts)
            .map(Arc::new)
            .map_err(|err| vec![err]);
        if let Some(cache) = &self.cache {
            cache.put_mir(key, result.clone());
        }
        result
    }

    pub fn horn_rules(
        &self,
        pkg: &VirtualPackage,
    ) -> Result<Vec<access::horn::Rule<usize>>, Vec<Diagnostic>> {
        let prepared = prepare_inputs(pkg, self.cache());
        let key = TypeKey {
            package: prepared.package_key.clone(),
            budget: pkg.budget,
        };
        let (typed, imports) = self.typed_with(pkg, prepared, key)?;
        Ok(access::horn_rules_with_imports(&typed, &imports))
    }

    pub fn interface(&self, pkg: &VirtualPackage) -> Result<Interface, Vec<Diagnostic>> {
        self.interface_arc(pkg).map(|iface| (*iface).clone())
    }

    pub fn interface_arc(&self, pkg: &VirtualPackage) -> Result<Arc<Interface>, Vec<Diagnostic>> {
        let prepared = prepare_inputs(pkg, self.cache());
        let key = TypeKey {
            package: prepared.package_key.clone(),
            budget: pkg.budget,
        };
        if let Some(cache) = &self.cache
            && let Some(hit) = cache.get_interface(&key)
        {
            return hit;
        }
        let result = (|| {
            let (typed, imports) = self.typed_with(pkg, prepared, key.clone())?;
            let (typed, analysis) = self.analyze_with(typed, &imports, key.clone())?;
            Ok(Arc::new(Interface::build(&typed, &analysis)))
        })();
        if let Some(cache) = &self.cache {
            cache.put_interface(key, result.clone());
        }
        result
    }
}

pub struct Checked {
    pub sources: SourceMap,
    pub result: CheckResult,
}

#[derive(Clone)]
pub struct PartialAnalysis {
    pub sources: SourceMap,
    pub typed: Option<Arc<TypedProgram>>,
    pub analysis: Option<Arc<Analysis>>,
    pub stage: &'static str,
    pub diagnostics: Vec<Diagnostic>,
}

pub struct Linted {
    pub partial: PartialAnalysis,
    pub lint: lang_lint::LintReport,
}

impl Driver {
    pub const fn with_options(self, options: CompileOptions) -> Compiler {
        Compiler::new(options)
    }

    pub fn incremental(self, options: CompileOptions) -> Compiler {
        Compiler::incremental(options)
    }

    pub fn with_disk_cache(self, options: CompileOptions, dir: PathBuf) -> Compiler {
        Compiler::with_disk_cache(options, dir)
    }

    pub fn check(&self, pkg: &VirtualPackage, stage: Stage) -> Checked {
        self.with_options(CompileOptions::default())
            .check(pkg, stage)
    }

    pub fn analyze(
        &self,
        pkg: &VirtualPackage,
    ) -> Result<(TypedProgram, Analysis), Vec<Diagnostic>> {
        self.with_options(CompileOptions::default()).analyze(pkg)
    }

    pub fn horn_rules(
        &self,
        pkg: &VirtualPackage,
    ) -> Result<Vec<access::horn::Rule<usize>>, Vec<Diagnostic>> {
        self.with_options(CompileOptions::default()).horn_rules(pkg)
    }

    pub fn interface(&self, pkg: &VirtualPackage) -> Result<Interface, Vec<Diagnostic>> {
        self.with_options(CompileOptions::default()).interface(pkg)
    }
}

fn build_imported_tables(
    program: &Program,
    imports: &BTreeMap<String, Export>,
    must_consume: &BTreeSet<String>,
    must_consume_params: &BTreeMap<String, Vec<usize>>,
    type_meta: &BTreeMap<String, ty::ImportedTypeMeta>,
) -> ty::ImportedTables {
    let mut tables = ty::ImportedTables::default();
    if !must_consume.is_empty() {
        tables.must_consume = program
            .definitions()
            .filter(|(id, _)| must_consume.contains(&program.export_name(*id)))
            .map(|(id, _)| id)
            .collect();
    }
    if !must_consume_params.is_empty() {
        tables.must_consume_params = program
            .definitions()
            .filter_map(|(id, _)| {
                must_consume_params
                    .get(&program.export_name(id))
                    .map(|params| (id, params.clone()))
            })
            .collect();
    }
    if !type_meta.is_empty() {
        tables.type_meta = program
            .definitions()
            .filter_map(|(id, _)| {
                type_meta
                    .get(&program.export_name(id))
                    .map(|meta| (id, meta.clone()))
            })
            .collect();
    }
    // Parameter names are local to the importing HIR. Match the exported
    // positions against its declarations instead of serializing definition IDs.
    if !imports.is_empty() || !type_meta.is_empty() {
        for (id, def) in program.definitions() {
            let Some(stmt) = def.stmt else { continue };
            if !program.file(def.name.span.file).is_interface() {
                continue;
            }
            let parameter_id = |param: &lang_syntax::syntax::GenericParam| {
                program
                    .resolve(param.name.span)
                    .and_then(hir::Resolution::definition)
            };
            match &program.ast_for(id).stmt(stmt).value.kind {
                lang_syntax::syntax::StmtKind::Function(f)
                    if let Some(export) = imports.get(&program.export_name(id)) =>
                {
                    for (param, generic) in f.generics.iter().zip(&export.generics) {
                        if let Some(id) = parameter_id(param) {
                            if generic.requires_key {
                                tables.key_parameters.insert(id);
                            }
                            if generic.arithmetic_result {
                                tables.arithmetic_parameters.insert(id);
                            }
                        }
                    }
                }
                lang_syntax::syntax::StmtKind::Type(decl)
                    if let Some(meta) = tables.type_meta.get(&id) =>
                {
                    for &index in &meta.key_parameters {
                        if let Some(id) = decl.type_params().get(index).and_then(parameter_id) {
                            tables.key_parameters.insert(id);
                        }
                    }
                }
                _ => {}
            }
        }
    }
    tables
}

fn check_types(
    program: Program,
    budget: Option<u64>,
    imports: BTreeMap<String, Export>,
    behaviors: BTreeMap<String, BehaviorSummary>,
    must_consume: &BTreeSet<String>,
    must_consume_params: &BTreeMap<String, Vec<usize>>,
    type_meta: &BTreeMap<String, ty::ImportedTypeMeta>,
) -> Result<(TypedProgram, access::ImportedAccess), Vec<Diagnostic>> {
    let imported_tables = build_imported_tables(
        &program,
        &imports,
        must_consume,
        must_consume_params,
        type_meta,
    );
    let typed = ty::check_with_imports(program, budget, imported_tables)?;
    let mut imported_access = access::ImportedAccess::default();
    if !imports.is_empty() {
        let mut imports = imports;
        imported_access.functions = typed
            .callables
            .keys()
            .filter(|&&id| typed.hir.operation_effect(id).is_none())
            .filter_map(|&id| {
                imports
                    .remove(&typed.hir.export_name(id))
                    .map(|export| (id, export))
            })
            .collect();
    }
    if !behaviors.is_empty() {
        let mut behaviors = behaviors;
        imported_access.behaviors = typed
            .callables
            .keys()
            .filter(|&&id| typed.hir.operation_effect(id).is_none())
            .filter_map(|&id| {
                behaviors
                    .remove(&typed.hir.export_name(id))
                    .map(|beh| (id, beh))
            })
            .collect();
    }
    Ok((typed, imported_access))
}

#[derive(Clone)]
struct PreparedFile {
    id: FileId,
    from_interface: bool,
    content_hash: ContentDigest,
}

#[derive(Clone)]
struct PreparedInputs {
    sources: SourceMap,
    valid: Vec<PreparedFile>,
    entry: Option<FileId>,
    imports: BTreeMap<String, Export>,
    behaviors: BTreeMap<String, BehaviorSummary>,
    must_consume_types: BTreeSet<String>,
    must_consume_params: BTreeMap<String, Vec<usize>>,
    type_meta: BTreeMap<String, ty::ImportedTypeMeta>,
    resources: hir::ResourceContext,
    package_names: BTreeMap<String, String>,
    diagnostics: Vec<Diagnostic>,
    package_key: PackageKey,
    codegen_hashes: Vec<(PathBuf, String)>,
}

fn prepare_inputs(pkg: &VirtualPackage, cache: Option<&IncrementalCache>) -> PreparedInputs {
    let mut sources = SourceMap::default();
    let mut diagnostics = Vec::new();
    let mut valid = Vec::new();
    let mut entry = None;
    let mut imports = BTreeMap::new();
    let mut behaviors = BTreeMap::new();
    let mut must_consume_types = BTreeSet::new();
    let mut must_consume_params = BTreeMap::new();
    let mut type_meta = BTreeMap::new();
    let mut interface_blobs: BTreeMap<(String, String), Arc<[u8]>> = BTreeMap::new();
    let mut package_names = pkg.package_names.clone();
    let mut fingerprints = Vec::new();
    let mut codegen_hashes = Vec::new();
    for (path, file) in &pkg.files {
        let mut logical = path.clone();
        let from_interface = path
            .extension()
            .is_some_and(|extension| extension == "rili");
        let declarations;
        let mut observations = Vec::new();
        let data = if from_interface {
            logical.set_extension("ril");
            if pkg.files.contains_key(&logical) {
                continue;
            }
            let decoded = match cache {
                Some(cache) => cache.decode_interface(&file.bytes),
                None => Interface::decode(&file.bytes).map(Arc::new),
            };
            match decoded.and_then(|interface| {
                let (module, source) = interface
                    .module(&logical)
                    .ok_or_else(|| format!("no declarations for {}", logical.display()))?;
                let prefix = format!("{module}::");
                if let Some(anchors) = interface.observations.get(module) {
                    observations.clone_from(anchors);
                }
                let mounted = logical.to_string_lossy();
                for (name, export) in &interface.functions {
                    let Some(local) = name.strip_prefix(&prefix) else {
                        continue;
                    };
                    let key = format!("{mounted}::{local}");
                    let mut export = export.clone();
                    let mut behavior = interface.behavior.get(name).cloned();
                    export.mount_effects(behavior.as_mut(), module, &mounted);
                    imports.insert(key.clone(), export);
                    if let Some(behavior) = behavior {
                        behaviors.insert(key, behavior);
                    }
                }
                must_consume_types.extend(interface.declarations.iter().filter_map(
                    |(name, decl)| {
                        decl.must_consume
                            .then(|| {
                                name.strip_prefix(&prefix)
                                    .map(|local| format!("{}::{local}", logical.display()))
                            })
                            .flatten()
                    },
                ));
                must_consume_params.extend(interface.declarations.iter().filter_map(
                    |(name, decl)| {
                        (!decl.must_consume_params.is_empty())
                            .then(|| {
                                name.strip_prefix(&prefix).map(|local| {
                                    (
                                        format!("{}::{local}", logical.display()),
                                        decl.must_consume_params.clone(),
                                    )
                                })
                            })
                            .flatten()
                    },
                ));
                type_meta.extend(interface.declarations.iter().filter_map(|(name, decl)| {
                    decl.type_meta.as_ref().and_then(|meta| {
                        name.strip_prefix(&prefix)
                            .map(|local| (format!("{}::{local}", logical.display()), meta.clone()))
                    })
                }));
                let cg_hash = if interface.codegen_abi_hash.is_empty() {
                    interface.abi_hash.clone()
                } else {
                    interface.codegen_abi_hash.clone()
                };
                let mount = path
                    .iter()
                    .next()
                    .and_then(std::ffi::OsStr::to_str)
                    .unwrap_or("pkg")
                    .to_owned();
                if let Some(pkg_name) = &interface.package_name {
                    package_names
                        .entry(mount.clone())
                        .or_insert_with(|| pkg_name.clone());
                }
                for (digest, bytes) in &interface.blobs {
                    interface_blobs
                        .insert((mount.clone(), digest.clone()), Arc::from(bytes.as_slice()));
                }
                // The public ABI intentionally hides implementation choices.
                // A changed behavior can invalidate a downstream exclusion
                // even when both the ABI and erased declarations are identical.
                let behavior = serde_json::to_vec(&interface.behavior)
                    .map_err(|err| format!("cannot fingerprint interface behavior: {err}"))?;
                Ok((
                    FileFingerprint::Interface {
                        path: path.clone(),
                        abi_hash: interface.abi_hash.clone(),
                        eval_hash: interface.eval_hash.clone(),
                        behavior_hash: sha256(&behavior),
                    },
                    cg_hash,
                    source.as_bytes().to_vec(),
                ))
            }) {
                Ok((fingerprint, cg_hash, data)) => {
                    fingerprints.push(fingerprint);
                    codegen_hashes.push((path.clone(), cg_hash));
                    declarations = data;
                    &declarations
                }
                Err(error) => {
                    fingerprints.push(FileFingerprint::InvalidInterface {
                        path: path.clone(),
                        hash: sha256(&file.bytes),
                    });
                    diagnostics.push(Diagnostic::unsupported(format!(
                        "{}: {error}",
                        path.display()
                    )));
                    continue;
                }
            }
        } else {
            fingerprints.push(FileFingerprint::Source {
                path: path.clone(),
                hash: sha256(&file.bytes),
            });
            &file.bytes
        };
        // A cached parse also owns its source file. A body removed before
        // a retained call can move the original site without changing the
        // bytes of the declaration-only module.
        let content_hash = if observations.is_empty() {
            sha256(data)
        } else {
            let input = serde_json::to_vec(&(sha256(data), &observations))
                .unwrap_or_else(|error| lang_source::ice!("cannot hash macro positions: {error}"));
            sha256(&input)
        };
        let stable_id = FileId::from_path(&logical);
        match sources.add_with_id(stable_id, logical, data) {
            Ok(id) => {
                sources.set_observations(id, observations);
                if path == &pkg.entry {
                    entry = Some(id);
                }
                valid.push(PreparedFile {
                    id,
                    from_interface,
                    content_hash,
                });
            }
            Err(diagnostic) => diagnostics.push(*diagnostic),
        }
    }
    for ((mount, rel_path), bytes) in &pkg.resources {
        fingerprints.push(FileFingerprint::Resource {
            path: PathBuf::from(mount).join(rel_path),
            hash: sha256(bytes),
        });
    }
    let mut package_key = PackageKey::new(
        pkg.unit,
        pkg.target,
        pkg.no,
        pkg.triple.clone(),
        pkg.entry.clone(),
        fingerprints,
        pkg.allow_resources,
        pkg.resource_roots.clone(),
        pkg.resource_errors.clone(),
        package_names.clone(),
        pkg.dep_mounts.clone(),
    );
    let mut resources = build_resource_context(pkg, interface_blobs);
    if let Some(cache) = cache
        && pkg.allow_resources
        && !pkg.package_roots.is_empty()
    {
        cache.observe_resources(&mut package_key, &mut resources, pkg.budget);
    }
    PreparedInputs {
        sources,
        valid,
        entry,
        imports,
        behaviors,
        must_consume_types,
        must_consume_params,
        type_meta,
        resources,
        package_names,
        diagnostics,
        package_key,
        codegen_hashes,
    }
}

fn run_frontend(
    pkg: &VirtualPackage,
    stage: Stage,
    prepared: PreparedInputs,
    cache: Option<&IncrementalCache>,
) -> Result<Option<Program>, Vec<Diagnostic>> {
    run_frontend_full(pkg, stage, prepared, cache).map(|(_, program, _, _, _, _, _)| program)
}

type FrontendOutput = (
    SourceMap,
    Option<Program>,
    BTreeMap<String, Export>,
    BTreeMap<String, BehaviorSummary>,
    BTreeSet<String>,
    BTreeMap<String, Vec<usize>>,
    BTreeMap<String, ty::ImportedTypeMeta>,
);

fn run_frontend_full(
    pkg: &VirtualPackage,
    stage: Stage,
    prepared: PreparedInputs,
    cache: Option<&IncrementalCache>,
) -> Result<FrontendOutput, Vec<Diagnostic>> {
    let PreparedInputs {
        sources,
        valid,
        entry,
        imports,
        behaviors,
        must_consume_types,
        must_consume_params,
        type_meta,
        resources,
        package_names,
        mut diagnostics,
        ..
    } = prepared;
    if stage == Stage::Source || !diagnostics.is_empty() {
        return if diagnostics.is_empty() {
            Ok((
                sources,
                None,
                imports,
                behaviors,
                must_consume_types,
                must_consume_params,
                type_meta,
            ))
        } else {
            Err(diagnostics)
        };
    }

    let mut parsed = Vec::new();
    if stage == Stage::Lex {
        for item in valid {
            if let Some(file) = sources.get(item.id) {
                let lexed = lexer::lex_with_recovery(file);
                diagnostics.extend(lexed.diagnostics);
            }
        }
    } else {
        for item in valid {
            let Some(file) = sources.get(item.id) else {
                continue;
            };
            let kind = if item.from_interface {
                FileKind::Interface
            } else if Some(file.id()) != entry {
                FileKind::Module
            } else {
                match pkg.unit {
                    Unit::Bin => FileKind::Executable,
                    Unit::Lib | Unit::Cdylib => FileKind::Module,
                    Unit::Snippet => FileKind::Snippet,
                }
            };
            let file_result = match cache {
                Some(cache) => cache.parse_file(file, kind, item.content_hash),
                None => {
                    let lexed = lexer::lex_with_recovery(file);
                    if !lexed.diagnostics.is_empty() {
                        Err(lexed.diagnostics)
                    } else {
                        let out = parser::parse_with_recovery(file, &lexed.tokens, kind);
                        if !out.diagnostics.is_empty() {
                            Err(out.diagnostics)
                        } else {
                            Ok(hir::File::new(file.clone(), kind, out.ast, lexed.tokens)
                                .with_trivia(lexed.trivia))
                        }
                    }
                }
            };
            match file_result {
                Ok(hir_file) => parsed.push(hir_file),
                Err(mut file_diags) => diagnostics.append(&mut file_diags),
            }
        }
    }
    if !diagnostics.is_empty() {
        return Err(diagnostics);
    }
    if stage < Stage::Hir {
        return Ok((
            sources,
            None,
            imports,
            behaviors,
            must_consume_types,
            must_consume_params,
            type_meta,
        ));
    }
    let Some(entry) = entry else {
        let missing_id = FileId::from_path(&pkg.entry);
        return Err(vec![Diagnostic::error(
            Code::E0208,
            Span::new(missing_id, 0, 0),
            format!("missing entry {}", pkg.entry.display()),
        )]);
    };
    for input in &mut parsed {
        input.set_expansion_budget(pkg.budget);
    }
    let layout_diagnostics = domain_inputs::resolve(
        pkg,
        entry,
        &mut parsed,
        domain_inputs::Context {
            package_names: &package_names,
            resources: &resources,
            imports: &imports,
            must_consume: &must_consume_types,
            must_consume_params: &must_consume_params,
            type_meta: &type_meta,
        },
    );
    if !layout_diagnostics.is_empty() {
        return Err(layout_diagnostics);
    }
    let mut program = lang_ty::lower_with_packages(
        parsed,
        entry,
        pkg.target,
        package_names,
        pkg.dep_mounts.clone(),
    )?;
    program.target_triple = pkg.triple.clone();
    program.set_resource_context(resources);
    Ok((
        sources,
        Some(program),
        imports,
        behaviors,
        must_consume_types,
        must_consume_params,
        type_meta,
    ))
}

fn build_resource_context(
    pkg: &VirtualPackage,
    interface_blobs: BTreeMap<(String, String), Arc<[u8]>>,
) -> hir::ResourceContext {
    hir::ResourceContext {
        allow_resources: pkg.allow_resources,
        resource_roots: pkg.resource_roots.clone(),
        package_roots: pkg.package_roots.clone(),
        preloaded: pkg.resources.clone(),
        resource_errors: pkg.resource_errors.clone(),
        interface_blobs,
        disk_reads: None,
    }
}

impl TestDriver for Compiler {
    fn check_stage(&self, pkg: &VirtualPackage, upto: Stage) -> CheckResult {
        self.check(pkg, upto).result
    }

    fn check_compat(&self, base: &VirtualPackage, revision: &VirtualPackage) -> CheckResult {
        let file_paths = prepare_inputs(revision, self.cache()).sources.file_paths();
        let diagnostics = match (self.interface(base), self.interface(revision)) {
            (Ok(base), Ok(revision)) => base.compare(&revision),
            (Err(diagnostics), _) | (_, Err(diagnostics)) => diagnostics,
        };
        CheckResult {
            diagnostics,
            file_paths,
            ..CheckResult::default()
        }
    }

    #[cfg(feature = "native")]
    fn run_jit(&self, package: &VirtualPackage) -> Result<ExecOutput, Vec<Diagnostic>> {
        self.execute_jit(package)
    }

    #[cfg(feature = "native")]
    fn run_jit_isolated(&self, package: &VirtualPackage) -> Result<ExecOutput, Vec<Diagnostic>> {
        self.execute_jit_isolated(package)
    }

    #[cfg(feature = "native")]
    fn build_aot(
        &self,
        package: &VirtualPackage,
        output: &std::path::Path,
    ) -> Result<(), Vec<Diagnostic>> {
        self.compile_aot(package, output)
    }
}

impl TestDriver for Driver {
    fn check_stage(&self, pkg: &VirtualPackage, upto: Stage) -> CheckResult {
        self.with_options(CompileOptions::default())
            .check_stage(pkg, upto)
    }

    fn check_compat(&self, base: &VirtualPackage, revision: &VirtualPackage) -> CheckResult {
        self.with_options(CompileOptions::default())
            .check_compat(base, revision)
    }

    #[cfg(feature = "native")]
    fn run_jit(&self, package: &VirtualPackage) -> Result<ExecOutput, Vec<Diagnostic>> {
        self.with_options(CompileOptions::default())
            .run_jit(package)
    }

    #[cfg(feature = "native")]
    fn run_jit_isolated(&self, package: &VirtualPackage) -> Result<ExecOutput, Vec<Diagnostic>> {
        self.with_options(CompileOptions::default())
            .run_jit_isolated(package)
    }

    #[cfg(feature = "native")]
    fn build_aot(
        &self,
        package: &VirtualPackage,
        output: &std::path::Path,
    ) -> Result<(), Vec<Diagnostic>> {
        self.with_options(CompileOptions::default())
            .build_aot(package, output)
    }
}

/// Verifies binary interface compatibility between a published baseline `.rili` and a candidate
/// revision `.rili` (e.g. before hot-reloading a `--unit cdylib` or `--unit lib` plugin).
///
/// Returns `Ok(())` when `revision_bytes` is drop-in compatible with `baseline_bytes`, or
/// `Err(diagnostics)` containing `E0552` incompatibilities (or decode errors).
pub fn verify_rili_compat(
    baseline_bytes: &[u8],
    revision_bytes: &[u8],
) -> Result<(), Vec<Diagnostic>> {
    let baseline = Interface::decode(baseline_bytes)
        .map_err(|err| vec![Diagnostic::unsupported(format!("baseline .rili: {err}"))])?;
    let revision = Interface::decode(revision_bytes)
        .map_err(|err| vec![Diagnostic::unsupported(format!("revision .rili: {err}"))])?;
    let mut diagnostics = Vec::new();
    if !baseline.target.is_empty()
        && !revision.target.is_empty()
        && baseline.target != revision.target
    {
        diagnostics.push(Diagnostic::error(
            Code::E0552,
            Span::default(),
            format!(
                "incompatible published target: baseline `{}` vs revision `{}`",
                baseline.target, revision.target
            ),
        ));
    }
    if !baseline.runtime.is_empty()
        && !revision.runtime.is_empty()
        && baseline.runtime != revision.runtime
    {
        diagnostics.push(Diagnostic::error(
            Code::E0552,
            Span::default(),
            format!(
                "incompatible published runtime profile: baseline `{}` vs revision `{}`",
                baseline.runtime, revision.runtime
            ),
        ));
    }
    diagnostics.extend(baseline.compare(&revision));
    if diagnostics.is_empty() {
        Ok(())
    } else {
        Err(diagnostics)
    }
}

#[cfg(feature = "native")]
fn collect_mir_effect_info(program: &lang_mir::Program) -> inspect::MirEffectInfo {
    use lang_mir::{RuntimeOp, Target, Terminator};

    let mut info = inspect::MirEffectInfo::default();
    let rank = |tag: &str| match tag {
        "stackful" => 3u8,
        "fast" => 2,
        _ => 1,
    };
    for func in &program.functions {
        if let Some(loc_id) = func.source_loc
            && let Some(entry) = program.source_locs.get(loc_id.saturating_sub(1) as usize)
        {
            info.lowered_fn_locs
                .insert((entry.file.replace('\\', "/"), entry.line));
        }
        for bid in func.rpo() {
            let Some(block) = func.blocks.get(bid.0) else {
                continue;
            };
            let Some(Terminator::Invoke {
                target: Target::Runtime(op),
                ..
            }) = &block.terminator
            else {
                continue;
            };
            let tag = match op {
                RuntimeOp::WithCtl => "stackful",
                RuntimeOp::WithCtlFast => "fast",
                RuntimeOp::HandlerPushFn | RuntimeOp::HandlerPushFnFrame => "direct",
                _ => continue,
            };
            if let Some(loc_id) = block.source_loc
                && let Some(entry) = program.source_locs.get(loc_id.saturating_sub(1) as usize)
            {
                let key = (entry.file.replace('\\', "/"), entry.line, entry.column);
                info.surviving_handlers
                    .entry(key)
                    .and_modify(|prev| {
                        if rank(tag) > rank(prev) {
                            *prev = tag;
                        }
                    })
                    .or_insert(tag);
            }
        }
    }
    info
}
