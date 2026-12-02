#![forbid(unsafe_code)]

use std::{
    collections::{BTreeMap, BTreeSet},
    path::PathBuf,
    sync::Arc,
};

use lang_hir::{self as hir, Program};
use lang_sema::{
    access::{self, Analysis},
    behavior::BehaviorSummary,
    iface::{self, Export, Interface},
    ty::{self, TypedProgram},
};
use lang_source::{
    diag::{Code, Diagnostic},
    span::{FileId, SourceMap, Span},
};
use lang_syntax::{
    lexer,
    parser::{self, FileKind},
};
use lang_test::{CheckResult, ExecOutput, Stage, TestDriver, Unit, VirtualPackage};

pub mod fix;
mod incremental;
pub mod inspect;
mod native;
mod package;
pub mod test_runner;

pub use incremental::{IncrementalCache, QueryStats};
pub use native::worker_entry;
pub use package::{
    LintOptionsOverlay, LoadedTestTarget, PackageManifest, ProjectTargets, TestManifestConfig,
    TestTarget, TestTargetKind, collect_ril_files_checked, detect_stdlib_file, discover_targets,
    discover_test_targets, find_manifest_for, find_targets_manifest, infer_unit, is_stdlib_dir,
    load_package, load_package_with_paths, load_test_target, parse_manifest,
    resolve_lint_config_for,
};

/// Formats a `.ril` source file on disk, returning the formatted text.
pub fn format_file(path: &std::path::Path) -> Result<String, String> {
    let bytes = std::fs::read(path).map_err(|err| format!("{}: {err}", path.display()))?;
    let source =
        lang_source::span::SourceFile::from_bytes(FileId::from_path(path), path.to_owned(), &bytes)
            .map_err(|diag| diag.to_string())?;
    lang_syntax::fmt::format_source_auto(&source).map_err(|diags| {
        diags
            .into_iter()
            .map(|d| d.to_string())
            .collect::<Vec<_>>()
            .join("\n")
    })
}

use incremental::{
    CheckKey, ContentDigest, FileFingerprint, LintKey, MirKey, PackageKey, TypeKey, sha256,
};

#[derive(
    Clone, Copy, Debug, Default, Eq, Hash, PartialEq, serde::Serialize, serde::Deserialize,
)]
pub enum OptLevel {
    #[default]
    None,
    Speed,
    SpeedAndSize,
}

impl OptLevel {
    pub const fn to_backend(self) -> lang_codegen::OptLevel {
        match self {
            Self::None => lang_codegen::OptLevel::None,
            Self::Speed => lang_codegen::OptLevel::Speed,
            Self::SpeedAndSize => lang_codegen::OptLevel::SpeedAndSize,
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

impl CompileOptions {
    pub const fn lower_options(self) -> lang_mir::LowerOptions {
        lang_mir::LowerOptions {
            stack_promote: self.opt_stack_promote,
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
            let codegen_hashes = prepared.codegen_hashes.clone();
            let typed = self.typed_with(pkg, prepared, type_key.clone())?;
            if stage == Stage::Access {
                self.analyze_with(typed.clone(), type_key)?;
            } else if stage >= Stage::Mir {
                let (typed, analysis) = self.analyze_with(typed.clone(), type_key.clone())?;
                let mir_key = MirKey {
                    access: type_key,
                    codegen_hashes,
                    options: self.options,
                };
                self.lower_with(typed, analysis, mir_key)?;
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
        let (_, program, imports, behaviors, must_consume, must_consume_params) =
            run_frontend_full(pkg, Stage::Hir, prepared, self.cache())?;
        let program =
            program.ok_or_else(|| vec![Diagnostic::unsupported("missing frontend program")])?;
        let typed = check_types(
            program,
            pkg.budget,
            imports,
            behaviors,
            &must_consume,
            &must_consume_params,
        )?;
        let analysis = access::check(&typed)?;
        Ok((typed, analysis))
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
        inspect::build_report(&partial, entry, query)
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
        let partial = self.analyze_partial(pkg);
        if partial.diagnostics.is_empty()
            && let Some(cache) = &self.cache
            && let Some(cached) = cache.get_lint(&lint_key)
        {
            return Linted {
                partial,
                lint: (*cached).clone(),
            };
        }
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
        self.analyze_partial_with_mode(pkg, access::AnalysisMode::Check)
    }

    pub fn analyze_partial_with_mode(
        &self,
        pkg: &VirtualPackage,
        mode: access::AnalysisMode,
    ) -> PartialAnalysis {
        let prepared = prepare_inputs(pkg, self.cache());
        let sources = prepared.sources.clone();
        let entry = prepared.entry;
        let imports = prepared.imports.clone();
        let behaviors = prepared.behaviors.clone();
        let must_consume = prepared.must_consume_types.clone();
        let must_consume_params = prepared.must_consume_params.clone();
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
                    Unit::Lib => FileKind::Module,
                    Unit::Snippet => FileKind::Snippet,
                }
            };
            let lexed = lexer::lex_with_recovery(file);
            diagnostics.extend(lexed.diagnostics);
            let out = parser::parse_with_recovery(file, &lexed.tokens, kind);
            diagnostics.extend(out.diagnostics);
            parsed.push(hir::File::new(file.clone(), kind, out.ast, lexed.tokens));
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
        let (hir_prog, hir_diags) = hir::lower_partial(parsed, entry);
        let had_hir_errors = !hir_diags.is_empty();
        diagnostics.extend(hir_diags);
        let (mut typed, type_diags) = ty::check_partial(hir_prog, pkg.budget);
        let had_type_errors = !type_diags.is_empty();
        diagnostics.extend(type_diags);
        if !imports.is_empty() {
            let mut imports = imports;
            typed.imported_functions = typed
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
            typed.imported_behaviors = typed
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
        if !must_consume.is_empty() {
            typed.imported_must_consume = typed
                .hir
                .definitions()
                .filter(|(id, _)| must_consume.contains(&typed.hir.export_name(*id)))
                .map(|(id, _)| id)
                .collect();
        }
        if !must_consume_params.is_empty() {
            typed.imported_must_consume_params = typed
                .hir
                .definitions()
                .filter_map(|(id, _)| {
                    must_consume_params
                        .get(&typed.hir.export_name(id))
                        .map(|params| (id, params.clone()))
                })
                .collect();
        }
        let (analysis, stage) = if !had_syntax_errors && !had_hir_errors && !had_type_errors {
            let (analysis, access_diags) = access::check_with_mode(&typed, mode);
            diagnostics.extend(access_diags);
            (Some(Arc::new(analysis)), "access")
        } else if had_syntax_errors {
            (None, "parse")
        } else if had_hir_errors {
            (None, "hir")
        } else {
            (None, "type")
        };
        PartialAnalysis {
            sources,
            typed: Some(Arc::new(typed)),
            analysis,
            stage,
            diagnostics,
        }
    }

    pub(crate) fn analyze_arc(&self, pkg: &VirtualPackage) -> Result<AnalyzedArc, Vec<Diagnostic>> {
        let prepared = prepare_inputs(pkg, self.cache());
        let codegen_hashes = prepared.codegen_hashes.clone();
        let key = TypeKey {
            package: prepared.package_key.clone(),
            budget: pkg.budget,
        };
        let typed = self.typed_with(pkg, prepared, key.clone())?;
        let (typed, analysis) = self.analyze_with(typed, key.clone())?;
        Ok((typed, analysis, key, codegen_hashes))
    }

    fn typed_with(
        &self,
        pkg: &VirtualPackage,
        prepared: PreparedInputs,
        key: TypeKey,
    ) -> Result<Arc<TypedProgram>, Vec<Diagnostic>> {
        if let Some(cache) = &self.cache
            && let Some(hit) = cache.get_typed(&key)
        {
            return hit;
        }
        let result = (|| {
            let (_, program, imports, behaviors, must_consume, must_consume_params) =
                run_frontend_full(pkg, Stage::Hir, prepared, self.cache())?;
            let program =
                program.ok_or_else(|| vec![Diagnostic::unsupported("missing frontend program")])?;
            check_types(
                program,
                pkg.budget,
                imports,
                behaviors,
                &must_consume,
                &must_consume_params,
            )
            .map(Arc::new)
        })();
        if let Some(cache) = &self.cache {
            cache.put_typed(key, result.clone());
        }
        result
    }

    fn analyze_with(
        &self,
        typed: Arc<TypedProgram>,
        key: TypeKey,
    ) -> Result<(Arc<TypedProgram>, Arc<Analysis>), Vec<Diagnostic>> {
        if let Some(cache) = &self.cache
            && let Some(hit) = cache.get_analysis(&key)
        {
            return hit;
        }
        let result = access::check(&typed).map(|analysis| (typed, Arc::new(analysis)));
        if let Some(cache) = &self.cache {
            cache.put_analysis(key, result.clone());
        }
        result
    }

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
        let result = lang_mir::lower_with_options(&typed, &analysis, self.options.lower_options())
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
        let typed = self.typed_with(pkg, prepared, key)?;
        Ok(access::horn_rules(&typed))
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
            let typed = self.typed_with(pkg, prepared, key.clone())?;
            let (typed, analysis) = self.analyze_with(typed, key.clone())?;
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

fn check_types(
    program: Program,
    budget: Option<u64>,
    imports: BTreeMap<String, Export>,
    behaviors: BTreeMap<String, BehaviorSummary>,
    must_consume: &BTreeSet<String>,
    must_consume_params: &BTreeMap<String, Vec<usize>>,
) -> Result<TypedProgram, Vec<Diagnostic>> {
    let mut typed = ty::check(program, budget)?;
    if !imports.is_empty() {
        let mut imports = imports;
        typed.imported_functions = typed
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
        typed.imported_behaviors = typed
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
    if !must_consume.is_empty() {
        typed.imported_must_consume = typed
            .hir
            .definitions()
            .filter(|(id, _)| must_consume.contains(&typed.hir.export_name(*id)))
            .map(|(id, _)| id)
            .collect();
    }
    if !must_consume_params.is_empty() {
        typed.imported_must_consume_params = typed
            .hir
            .definitions()
            .filter_map(|(id, _)| {
                must_consume_params
                    .get(&typed.hir.export_name(id))
                    .map(|params| (id, params.clone()))
            })
            .collect();
    }
    Ok(typed)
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
    let mut fingerprints = Vec::new();
    let mut codegen_hashes = Vec::new();
    for (path, file) in &pkg.files {
        let mut logical = path.clone();
        let from_interface = path
            .extension()
            .is_some_and(|extension| extension == "rili");
        let declarations;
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
                imports.extend(interface.functions.iter().filter_map(|(name, export)| {
                    name.strip_prefix(&prefix)
                        .map(|local| (format!("{}::{local}", logical.display()), export.clone()))
                }));
                behaviors.extend(interface.behavior.iter().filter_map(|(name, beh)| {
                    name.strip_prefix(&prefix)
                        .map(|local| (format!("{}::{local}", logical.display()), beh.clone()))
                }));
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
                let cg_hash = if interface.codegen_abi_hash.is_empty() {
                    interface.abi_hash.clone()
                } else {
                    interface.codegen_abi_hash.clone()
                };
                Ok((
                    interface.abi_hash.clone(),
                    cg_hash,
                    source.as_bytes().to_vec(),
                ))
            }) {
                Ok((abi_hash, cg_hash, data)) => {
                    fingerprints.push(FileFingerprint::Interface {
                        path: path.clone(),
                        abi_hash,
                    });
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
        let content_hash = sha256(data);
        let stable_id = FileId::from_path(&logical);
        match sources.add_with_id(stable_id, logical, data) {
            Ok(id) => {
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
    PreparedInputs {
        sources,
        valid,
        entry,
        imports,
        behaviors,
        must_consume_types,
        must_consume_params,
        diagnostics,
        package_key: PackageKey::new(pkg.unit, pkg.entry.clone(), fingerprints),
        codegen_hashes,
    }
}

fn run_frontend(
    pkg: &VirtualPackage,
    stage: Stage,
    prepared: PreparedInputs,
    cache: Option<&IncrementalCache>,
) -> Result<Option<Program>, Vec<Diagnostic>> {
    run_frontend_full(pkg, stage, prepared, cache).map(|(_, program, _, _, _, _)| program)
}

type FrontendOutput = (
    SourceMap,
    Option<Program>,
    BTreeMap<String, Export>,
    BTreeMap<String, BehaviorSummary>,
    BTreeSet<String>,
    BTreeMap<String, Vec<usize>>,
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
                    Unit::Lib => FileKind::Module,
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
                            Ok(hir::File::new(file.clone(), kind, out.ast, lexed.tokens))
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
    let program = hir::lower(parsed, entry)?;
    Ok((
        sources,
        Some(program),
        imports,
        behaviors,
        must_consume_types,
        must_consume_params,
    ))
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

    fn run_jit(&self, package: &VirtualPackage) -> Result<ExecOutput, Vec<Diagnostic>> {
        self.execute_jit(package)
    }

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

    fn run_jit(&self, package: &VirtualPackage) -> Result<ExecOutput, Vec<Diagnostic>> {
        self.with_options(CompileOptions::default())
            .run_jit(package)
    }

    fn build_aot(
        &self,
        package: &VirtualPackage,
        output: &std::path::Path,
    ) -> Result<(), Vec<Diagnostic>> {
        self.with_options(CompileOptions::default())
            .build_aot(package, output)
    }
}
