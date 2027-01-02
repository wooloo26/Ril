//! Multi-pass semantic auto-fix engine (`ril fix`) and fix-hint projection (`ril inspect --include fix_hints`).

mod apply;
mod imports;
mod signatures;

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

use lang_access::AnalysisMode;
use lang_session::{Unit, VirtualPackage};
use lang_source::{
    diag::{Code, Diagnostic, Severity},
    fix::{CapabilityDelta, Fix, FixKind, FixSafety, TextEdit},
    span::{FileId, SourceFile, SourceMap, Span},
};
use lang_syntax::parser::FileKind;
use serde::Serialize;

pub use self::{
    apply::filter_non_overlapping_edits,
    imports::{import_insert_offset, stdlib_module_for_symbol},
};
use self::{
    apply::{apply_with_guardrails, error_codes_of, select_non_overlapping},
    imports::file_has_import,
    signatures::synthesize_signature_fixes,
};
use crate::{Compiler, PartialAnalysis, incremental::sha256, load_package_with_paths};

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum FixFilter {
    #[default]
    All,
    Errors,
    Lints,
    Sigs,
}

#[derive(Clone, Debug)]
pub struct FixOptions {
    pub filter: FixFilter,
    pub codes: BTreeSet<String>,
    pub no_sigs: bool,
    pub allow_api_change: bool,
    pub allow_unsafe: bool,
    pub dry_run: bool,
    pub fmt_after: bool,
    pub max_passes: usize,
}

impl Default for FixOptions {
    fn default() -> Self {
        Self {
            filter: FixFilter::All,
            codes: BTreeSet::new(),
            no_sigs: false,
            allow_api_change: false,
            allow_unsafe: false,
            dry_run: false,
            fmt_after: false,
            max_passes: 12,
        }
    }
}

#[derive(Clone, Debug, Serialize)]
pub struct AppliedFix {
    pub file: String,
    pub code: String,
    pub title: String,
    pub safety: FixSafety,
    pub kind: FixKind,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub capability_delta: Option<CapabilityDelta>,
    pub pass: usize,
}

#[derive(Clone, Debug, Serialize)]
pub struct SkippedFix {
    pub file: String,
    pub code: String,
    pub title: String,
    pub safety: FixSafety,
    pub reason: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub capability_delta: Option<CapabilityDelta>,
}

#[derive(Clone, Debug, Serialize)]
pub struct FileDiff {
    pub path: String,
    pub original: String,
    pub updated: String,
}

#[derive(Clone, Debug, Default, Serialize)]
pub struct FixReport {
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub syntax_errors: Vec<String>,
    pub passes: usize,
    pub converged: bool,
    pub oscillated: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub applied: Vec<AppliedFix>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub skipped: Vec<SkippedFix>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub remaining_errors: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub remaining_warnings: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub modified_files: Vec<FileDiff>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub capability_deltas: Vec<CapabilityDelta>,
}

impl FixReport {
    pub fn has_capability_widening(&self) -> bool {
        self.capability_deltas.iter().any(|d| !d.added.is_empty())
    }

    pub fn format_capability_banner(&self) -> Option<String> {
        if self.capability_deltas.is_empty() {
            return None;
        }
        let mut out = String::new();
        out.push_str("Capability changes applied:\n");
        for delta in &self.capability_deltas {
            let mut parts = Vec::new();
            for item in &delta.added {
                parts.push(format!("+{item}"));
            }
            for item in &delta.removed {
                parts.push(format!("-{item}"));
            }
            let vis = if delta.visibility == "private" {
                String::new()
            } else {
                format!("{} ", delta.visibility)
            };
            let cause = if delta.causal_chain.len() > 1 {
                format!(" (via {})", delta.causal_chain.join(" -> "))
            } else {
                String::new()
            };
            out.push_str(&format!(
                "  {vis}fn {}: {}{cause}\n",
                delta.symbol,
                parts.join(", ")
            ));
        }
        Some(out)
    }
}

/// Candidate fix with source provenance for sorting, filtering, and reporting.
#[derive(Clone, Debug)]
pub struct CandidateFix {
    pub code: String,
    pub priority: u8,
    pub fix: Fix,
}

/// Collects all fix hints (compiler fixes + signature sync + lint fixes) for read-only consumers
/// such as `ril inspect --include fix_hints`.
pub fn collect_fix_hints(
    partial: &PartialAnalysis,
    lint_config: &lang_lint::LintConfig,
) -> Vec<CandidateFix> {
    let mut out = Vec::new();
    let all_opts = FixOptions {
        allow_api_change: true,
        allow_unsafe: true,
        ..FixOptions::default()
    };
    collect_compiler_fixes(partial, &mut out);
    if partial.analysis.is_some() {
        let (sig_fixes, _) = synthesize_signature_fixes(partial, &all_opts);
        out.extend(sig_fixes);
    }
    let target_files: BTreeSet<FileId> = partial
        .typed
        .as_ref()
        .map(|typed| {
            typed
                .hir
                .files()
                .filter(|f| !typed.hir.is_embedded_stdlib_file(f.id) && !f.is_interface())
                .map(|f| f.id)
                .collect()
        })
        .unwrap_or_default();
    let lint_report = lang_lint::run_partial(
        &partial.sources,
        &target_files,
        partial.typed.as_deref(),
        partial.analysis.as_deref(),
        lint_config,
    );
    for diag in &lint_report.diagnostics {
        let code = diag.rule.clone();
        for fix in &diag.fixes {
            out.push(CandidateFix {
                code: code.clone(),
                priority: 2,
                fix: fix.clone(),
            });
        }
    }
    out
}

/// Runs `ril fix` against a package on disk, atomically writing modified `pkg/` files unless `dry_run`.
pub fn fix_package_files(
    compiler: &Compiler,
    path: &Path,
    unit: Unit,
    options: &FixOptions,
    lint_config: &lang_lint::LintConfig,
) -> Result<FixReport, String> {
    let (mut pkg, disk_paths) = load_package_with_paths(path, unit)?;
    fix_loaded_package(compiler, &mut pkg, &disk_paths, options, lint_config, None)
}

/// Runs `ril fix` against a discovered native Ril test target (`src/*_test.ril` or `tests/*_test.ril`),
/// restricting edits and lint reports to the target's test files so main package sources are not
/// duplicated or rewritten a second time.
pub fn fix_test_target_files(
    compiler: &Compiler,
    target: &crate::TestTarget,
    options: &FixOptions,
    lint_config: &lang_lint::LintConfig,
) -> Result<FixReport, String> {
    let mut loaded = crate::load_test_target(target)?;
    fix_loaded_package(
        compiler,
        &mut loaded.package,
        &loaded.disk_paths,
        options,
        lint_config,
        Some(&loaded.test_logical_paths),
    )
}

/// Runs `ril fix` against a preloaded `VirtualPackage` and its virtual-to-disk path mapping,
/// atomically writing modified files unless `dry_run`, and mapping reported paths to disk paths.
pub fn fix_loaded_package(
    compiler: &Compiler,
    pkg: &mut VirtualPackage,
    disk_paths: &BTreeMap<PathBuf, PathBuf>,
    options: &FixOptions,
    lint_config: &lang_lint::LintConfig,
    editable_only: Option<&BTreeSet<PathBuf>>,
) -> Result<FixReport, String> {
    let mut report =
        fix_virtual_package_with_scope(compiler, pkg, options, lint_config, editable_only);
    if !options.dry_run && report.syntax_errors.is_empty() {
        for diff in &report.modified_files {
            let vpath = PathBuf::from(&diff.path);
            let Some(disk_path) = disk_paths.get(&vpath) else {
                continue;
            };
            write_atomic(disk_path, diff.updated.as_bytes())
                .map_err(|err| format!("{}: {err}", disk_path.display()))?;
        }
    }
    remap_report_paths(&mut report, disk_paths);
    Ok(report)
}

fn display_disk_path(disk_path: &Path, canon_cwd: Option<&Path>) -> String {
    let resolved = disk_path
        .canonicalize()
        .unwrap_or_else(|_| disk_path.to_path_buf());
    if let Some(cwd) = canon_cwd
        && let Ok(rel) = resolved.strip_prefix(cwd)
    {
        return rel.to_string_lossy().replace('\\', "/");
    }
    disk_path.to_string_lossy().replace('\\', "/")
}

fn remap_report_paths(report: &mut FixReport, disk_paths: &BTreeMap<PathBuf, PathBuf>) {
    let canon_cwd = std::env::current_dir()
        .ok()
        .and_then(|d| d.canonicalize().ok());
    let remap = |raw: &mut String| {
        let vpath = PathBuf::from(&*raw);
        if let Some(disk_path) = disk_paths.get(&vpath) {
            *raw = display_disk_path(disk_path, canon_cwd.as_deref());
        }
    };
    for diff in &mut report.modified_files {
        remap(&mut diff.path);
    }
    for applied in &mut report.applied {
        remap(&mut applied.file);
    }
    for skipped in &mut report.skipped {
        remap(&mut skipped.file);
    }
}

fn write_atomic(path: &Path, bytes: &[u8]) -> std::io::Result<()> {
    let Some(parent) = path.parent() else {
        return fs::write(path, bytes);
    };
    let file_name = path
        .file_name()
        .and_then(std::ffi::OsStr::to_str)
        .unwrap_or("ril");
    let tmp = parent.join(format!(".{file_name}.fix-tmp.{}", std::process::id()));
    fs::write(&tmp, bytes)?;
    match fs::rename(&tmp, path) {
        Ok(()) => Ok(()),
        Err(_) => {
            let _ = fs::remove_file(&tmp);
            fs::write(path, bytes)
        }
    }
}

/// Runs the multi-pass fix engine in-memory on a `VirtualPackage`.
pub fn fix_virtual_package(
    compiler: &Compiler,
    pkg: &mut VirtualPackage,
    options: &FixOptions,
    lint_config: &lang_lint::LintConfig,
) -> FixReport {
    fix_virtual_package_with_scope(compiler, pkg, options, lint_config, None)
}

fn fix_virtual_package_with_scope(
    compiler: &Compiler,
    pkg: &mut VirtualPackage,
    options: &FixOptions,
    lint_config: &lang_lint::LintConfig,
    editable_only: Option<&BTreeSet<PathBuf>>,
) -> FixReport {
    let mut report = FixReport::default();

    // Snapshot original LF-normalized text for editable `pkg/...` `.ril` files.
    let mut original_texts: BTreeMap<PathBuf, String> = BTreeMap::new();
    let mut original_raw: BTreeMap<PathBuf, Vec<u8>> = BTreeMap::new();
    for (vpath, vfile) in &pkg.files {
        if is_editable_vpath(pkg, vpath, editable_only) {
            original_raw.insert(vpath.clone(), vfile.bytes.clone());
            if let Ok(sf) =
                SourceFile::from_bytes(FileId::from_path(vpath), vpath.clone(), &vfile.bytes)
            {
                original_texts.insert(vpath.clone(), sf.text().to_owned());
            }
        }
    }

    // Hard refusal on syntax errors before any mutation.
    let initial = compiler.analyze_partial_with_mode(pkg, AnalysisMode::Fix);
    if initial.stage == "parse" {
        report.syntax_errors = initial
            .diagnostics
            .iter()
            .filter(|d| d.severity == Severity::Error)
            .map(|d| render_diag_string(d, &initial.sources))
            .collect();
        return report;
    }

    let mut seen_hashes = BTreeSet::new();
    let mut final_skipped: Vec<SkippedFix> = Vec::new();
    let max_passes = options.max_passes.max(1);

    for pass in 1..=max_passes {
        let state_hash = hash_editable_files(pkg, editable_only);
        if !seen_hashes.insert(state_hash) {
            report.oscillated = true;
            break;
        }
        report.passes = pass;

        let partial = compiler.analyze_partial_with_mode(pkg, AnalysisMode::Fix);
        if partial.stage == "parse" {
            report.syntax_errors = partial
                .diagnostics
                .iter()
                .filter(|d| d.severity == Severity::Error)
                .map(|d| render_diag_string(d, &partial.sources))
                .collect();
            break;
        }

        let mut candidates: Vec<CandidateFix> = Vec::new();
        let mut skipped_this_pass: Vec<SkippedFix> = Vec::new();

        // Phase A: Compiler diagnostics (HIR / Type / Access).
        if matches!(options.filter, FixFilter::All | FixFilter::Errors) {
            collect_compiler_fixes(&partial, &mut candidates);
        }

        // Phase B1: Signature synchronization.
        if partial.analysis.is_some()
            && !options.no_sigs
            && matches!(options.filter, FixFilter::All | FixFilter::Sigs)
        {
            let (sig_candidates, sig_skipped) = synthesize_signature_fixes(&partial, options);
            candidates.extend(sig_candidates);
            skipped_this_pass.extend(sig_skipped);
        }

        // Phase B2: Lint fixes.
        if matches!(options.filter, FixFilter::All | FixFilter::Lints) {
            let target_files = editable_file_ids(&partial, pkg, editable_only);
            let lint_report = lang_lint::run_partial(
                &partial.sources,
                &target_files,
                partial.typed.as_deref(),
                partial.analysis.as_deref(),
                lint_config,
            );
            for diag in &lint_report.diagnostics {
                let code = diag.rule.clone();
                for fix in &diag.fixes {
                    candidates.push(CandidateFix {
                        code: code.clone(),
                        priority: 2,
                        fix: fix.clone(),
                    });
                }
            }
        }

        // Filter by `--code` and safety tier.
        let mut eligible = Vec::new();
        for cand in candidates {
            if !options.codes.is_empty() && !options.codes.contains(&cand.code) {
                continue;
            }
            if cand.fix.edits.is_empty() {
                continue;
            }
            if !all_edits_editable(&cand.fix.edits, &partial, pkg, editable_only) {
                continue;
            }
            match cand.fix.safety {
                FixSafety::Safe => eligible.push(cand),
                FixSafety::Contract => {
                    if options.allow_api_change {
                        eligible.push(cand);
                    } else {
                        skipped_this_pass.push(SkippedFix {
                            file: first_edit_path(&cand.fix, &partial),
                            code: cand.code,
                            title: cand.fix.title,
                            safety: cand.fix.safety,
                            reason: "widens pkg/pub API contract (re-run with --allow-api-change)"
                                .into(),
                            capability_delta: cand.fix.delta,
                        });
                    }
                }
                FixSafety::Unsafe => {
                    if options.allow_unsafe {
                        eligible.push(cand);
                    } else {
                        skipped_this_pass.push(SkippedFix {
                            file: first_edit_path(&cand.fix, &partial),
                            code: cand.code,
                            title: cand.fix.title,
                            safety: cand.fix.safety,
                            reason: "may change behavior (re-run with --unsafe)".into(),
                            capability_delta: cand.fix.delta,
                        });
                    }
                }
                FixSafety::Assist => {
                    skipped_this_pass.push(SkippedFix {
                        file: first_edit_path(&cand.fix, &partial),
                        code: cand.code,
                        title: cand.fix.title,
                        safety: cand.fix.safety,
                        reason: "editor-only assist (not applied in batch CLI)".into(),
                        capability_delta: cand.fix.delta,
                    });
                }
            }
        }

        final_skipped = skipped_this_pass;
        if eligible.is_empty() {
            report.converged = true;
            break;
        }

        // Deterministic sort: priority, then first edit position, then code/title.
        eligible.sort_by(|a, b| {
            let a_key = a
                .fix
                .edits
                .first()
                .map_or((0, 0, 0), |e| (e.span.file.0, e.span.start, e.span.end));
            let b_key = b
                .fix
                .edits
                .first()
                .map_or((0, 0, 0), |e| (e.span.file.0, e.span.start, e.span.end));
            (a.priority, a_key, &a.code, &a.fix.title).cmp(&(
                b.priority,
                b_key,
                &b.code,
                &b.fix.title,
            ))
        });

        // Select non-overlapping batch.
        let selected = select_non_overlapping(eligible);
        if selected.is_empty() {
            report.converged = true;
            break;
        }

        // Try batch application with transactional regression check.
        let baseline_errors = error_codes_of(&partial);
        let (accepted, dropped) = apply_with_guardrails(
            compiler,
            pkg,
            &partial,
            selected,
            &baseline_errors,
            &mut final_skipped,
        );
        if accepted.is_empty() {
            let _ = dropped;
            report.converged = true;
            break;
        }
        for cand in accepted {
            let file = first_edit_path(&cand.fix, &partial);
            if let Some(delta) = &cand.fix.delta {
                report.capability_deltas.push(delta.clone());
            }
            report.applied.push(AppliedFix {
                file,
                code: cand.code,
                title: cand.fix.title,
                safety: cand.fix.safety,
                kind: cand.fix.kind,
                capability_delta: cand.fix.delta,
                pass,
            });
        }
    }

    report.skipped = final_skipped;

    // Optional canonical formatting pass on modified files.
    if options.fmt_after {
        let mut to_fmt: Vec<(PathBuf, String)> = Vec::new();
        for (vpath, orig) in &original_texts {
            if let Some(vfile) = pkg.files.get(vpath)
                && let Ok(sf) =
                    SourceFile::from_bytes(FileId::from_path(vpath), vpath.clone(), &vfile.bytes)
                && sf.text() != orig
            {
                let kind = if vpath == &pkg.entry {
                    match pkg.unit {
                        Unit::Bin => FileKind::Executable,
                        Unit::Lib | Unit::Cdylib => FileKind::Module,
                        Unit::Snippet => FileKind::Snippet,
                    }
                } else {
                    FileKind::Module
                };
                if let Ok(formatted) = crate::fmt_tool::format_source(&sf, kind) {
                    to_fmt.push((vpath.clone(), formatted));
                }
            }
        }
        for (vpath, formatted) in to_fmt {
            pkg.insert(vpath, formatted.into_bytes());
        }
    }

    // Final read-only analysis to collect remaining diagnostics & diffs.
    let final_partial = compiler.analyze_partial_with_mode(pkg, AnalysisMode::Check);
    let target_files = editable_file_ids(&final_partial, pkg, editable_only);
    let final_lint = lang_lint::run_partial(
        &final_partial.sources,
        &target_files,
        final_partial.typed.as_deref(),
        final_partial.analysis.as_deref(),
        lint_config,
    );
    for diag in &final_partial.diagnostics {
        match diag.severity {
            Severity::Error => report
                .remaining_errors
                .push(render_diag_string(diag, &final_partial.sources)),
            Severity::Warning => report
                .remaining_warnings
                .push(render_diag_string(diag, &final_partial.sources)),
        }
    }
    for diag in &final_lint.diagnostics {
        let rendered = render_lint_string(diag, &final_partial.sources);
        match diag.level {
            lang_lint::LintLevel::Deny => report.remaining_errors.push(rendered),
            lang_lint::LintLevel::Warn => report.remaining_warnings.push(rendered),
            lang_lint::LintLevel::Allow => {}
        }
    }

    for (vpath, orig) in &original_texts {
        if let Some(vfile) = pkg.files.get(vpath)
            && let Ok(sf) =
                SourceFile::from_bytes(FileId::from_path(vpath), vpath.clone(), &vfile.bytes)
            && sf.text() != orig
        {
            report.modified_files.push(FileDiff {
                path: vpath.to_string_lossy().replace('\\', "/"),
                original: orig.clone(),
                updated: sf.text().to_owned(),
            });
        }
    }

    if options.dry_run {
        for (vpath, raw) in original_raw {
            pkg.insert(vpath, raw);
        }
    }

    report
}

fn render_diag_string(diag: &Diagnostic, sources: &SourceMap) -> String {
    let mut buf = Vec::new();
    let _ = diag.render(sources, &mut buf);
    String::from_utf8_lossy(&buf).into_owned()
}

fn render_lint_string(diag: &lang_lint::LintDiagnostic, sources: &SourceMap) -> String {
    let mut buf = Vec::new();
    let _ = diag.render_with_color(sources, false, &mut buf);
    String::from_utf8_lossy(&buf).into_owned()
}

fn is_editable_vpath(
    pkg: &VirtualPackage,
    vpath: &Path,
    editable_only: Option<&BTreeSet<PathBuf>>,
) -> bool {
    if let Some(allowed) = editable_only
        && !allowed.contains(vpath)
    {
        return false;
    }
    let owned = if pkg.entry.starts_with("std/") {
        vpath.starts_with("std/")
    } else {
        vpath.starts_with("pkg")
    };
    if !owned {
        return false;
    }
    let name = vpath.to_string_lossy();
    name.ends_with(".ril") && !name.ends_with(".d.ril")
}

fn hash_editable_files(
    pkg: &VirtualPackage,
    editable_only: Option<&BTreeSet<PathBuf>>,
) -> [u8; 32] {
    let mut buf = Vec::new();
    for (vpath, vfile) in &pkg.files {
        if is_editable_vpath(pkg, vpath, editable_only) {
            buf.extend_from_slice(vpath.to_string_lossy().as_bytes());
            buf.push(0);
            buf.extend_from_slice(&vfile.bytes);
            buf.push(0);
        }
    }
    sha256(&buf)
}

fn editable_file_ids(
    partial: &PartialAnalysis,
    pkg: &VirtualPackage,
    editable_only: Option<&BTreeSet<PathBuf>>,
) -> BTreeSet<FileId> {
    pkg.files
        .keys()
        .filter(|p| is_editable_vpath(pkg, p, editable_only))
        .filter_map(|p| {
            let id = FileId::from_path(p);
            partial.sources.get(id).map(|_| id)
        })
        .collect()
}

fn all_edits_editable(
    edits: &[TextEdit],
    partial: &PartialAnalysis,
    pkg: &VirtualPackage,
    editable_only: Option<&BTreeSet<PathBuf>>,
) -> bool {
    edits.iter().all(|e| {
        partial.sources.get(e.span.file).is_some_and(|sf| {
            is_editable_vpath(pkg, sf.path(), editable_only) && pkg.files.contains_key(sf.path())
        })
    })
}

pub(super) fn first_edit_path(fix: &Fix, partial: &PartialAnalysis) -> String {
    fix.edits
        .first()
        .and_then(|e| partial.sources.get(e.span.file))
        .map(|sf| sf.path().to_string_lossy().replace('\\', "/"))
        .unwrap_or_default()
}

/// Phase A: collects compiler diagnostic fixes (`E0405`, `E0406`, `E0338`, `E0810`, missing stdlib `use std/...`).
fn collect_compiler_fixes(partial: &PartialAnalysis, out: &mut Vec<CandidateFix>) {
    let mut added_imports: BTreeSet<(FileId, String)> = BTreeSet::new();
    for diag in &partial.diagnostics {
        let code = diag.code.map_or("ERR", Code::as_str).to_owned();
        for fix in diag.fixes() {
            out.push(CandidateFix {
                code: code.clone(),
                priority: 0,
                fix: fix.clone(),
            });
        }
        // Synthesize missing stdlib `use std/...` import on E0204 for well-known stdlib modules.
        if diag.code == Some(Code::E0204)
            && let Some(primary) = diag.primary
            && let Some(sf) = partial.sources.get(primary.file)
            && let Some(token) = sf.text().get(primary.start..primary.end)
            && let Some((stem, _)) = stdlib_module_for_symbol(token)
        {
            let std_mod = format!("std/{stem}");
            if added_imports.insert((primary.file, std_mod.clone()))
                && !file_has_import(partial, primary.file, &std_mod)
            {
                let insert_at = import_insert_offset(sf, partial.typed.as_deref().map(|t| &t.hir));
                let line = format!("use {std_mod}\n");
                out.push(CandidateFix {
                    code: code.clone(),
                    priority: 0,
                    fix: Fix {
                        id: format!("import_{std_mod}"),
                        title: format!("Import `{std_mod}`"),
                        safety: FixSafety::Safe,
                        kind: FixKind::MissingImport,
                        is_preferred: true,
                        is_organize_imports: false,
                        edits: vec![TextEdit {
                            span: Span::new(primary.file, insert_at, insert_at),
                            replacement: line,
                        }],
                        delta: None,
                    },
                });
            }
        }
    }
}
