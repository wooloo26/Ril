use std::{
    collections::BTreeSet,
    io::IsTerminal as _,
    path::{Path, PathBuf},
    process::ExitCode,
    time::Instant,
};

use clap::Args;
use lang_driver::{OptLevel, infer_unit, load_package};
use lang_session::{Stage, Unit};
use lang_source::diag::Severity;

use crate::common::{
    MessageFormat, WorkspaceFlags, compiler_for, display, render_diagnostic,
    render_lint_diagnostic, resolve_incremental_dir, resolve_package_targets, run_watch_loop,
};

#[derive(Args)]
#[command(after_long_help = lang_driver::help_text::CHECK_AFTER_LONG_HELP)]
pub(crate) struct CheckArgs {
    /// Package directory, `.ril` file, or `.rili` interface (defaults to `.`)
    pub(crate) path: Option<PathBuf>,
    /// Check all workspace members defined in `ril.toml`
    #[arg(long)]
    pub(crate) workspace: bool,
    /// Check specific workspace member package(s) by name
    #[arg(short = 'p', long = "package", value_name = "PKG")]
    pub(crate) packages: Vec<String>,
    /// Stop after the given compiler stage (`parse`, `hir`, `type`, `access`, `mir`)
    #[arg(long, default_value = "access")]
    pub(crate) stage: Stage,
    /// Compilation unit kind (`bin`, `lib`, `cdylib`)
    #[arg(long)]
    pub(crate) unit: Option<Unit>,
    /// Override compilation target
    #[arg(long, value_name = super::TARGET_VALUES)]
    pub(crate) target: Option<String>,
    /// Enforce forbidden behavior/effect atoms on entry points or exports
    #[arg(long = "no", value_name = super::NO_ATOMS)]
    pub(crate) no: Vec<String>,
    /// 64-bit native target triple override (see `ril target --help`)
    #[arg(long, value_name = "TRIPLE")]
    pub(crate) triple: Option<String>,
    /// Write a binary `.rili` module interface snapshot
    #[arg(long)]
    pub(crate) emit_interface: Option<PathBuf>,
    /// Write a JSON module interface snapshot
    #[arg(long)]
    pub(crate) emit_interface_json: Option<PathBuf>,
    /// Verify backward compatibility against a baseline `.rili` interface
    #[arg(long, value_name = "BASELINE_RILI")]
    pub(crate) verify_compat: Option<PathBuf>,
    /// Enable stack-promotion optimization analysis
    #[arg(long)]
    pub(crate) opt_stack_promote: bool,
    /// Enable or override the incremental cache directory (defaults to `target/ril-cache`)
    #[arg(long, num_args = 0..=1, default_missing_value = ".ril-cache", value_name = "CACHE_DIR")]
    pub(crate) incremental: Option<PathBuf>,
    /// Bypass the incremental analysis cache
    #[arg(long, conflicts_with = "incremental")]
    pub(crate) no_incremental: bool,
    /// Diagnostic output format
    #[arg(long, value_enum, default_value = "human")]
    pub(crate) message_format: MessageFormat,
    /// Print stage timing breakdown
    #[arg(long)]
    pub(crate) timings: bool,
    /// Run static lints alongside type and access checking
    #[arg(long)]
    pub(crate) with_lint: bool,
    /// Also check package test targets (`src/*_test.ril` and `tests/*_test.ril`)
    #[arg(long)]
    pub(crate) tests: bool,
    /// Re-run automatically when source files change
    #[arg(long)]
    pub(crate) watch: bool,
}

fn discover_tests_for_target(target_path: &Path) -> Result<Vec<lang_driver::TestTarget>, String> {
    if !target_path.is_dir() {
        return Ok(Vec::new());
    }
    if target_path.join("ril.toml").is_file() {
        lang_driver::discover_package_only_test_targets(target_path)
    } else {
        lang_driver::discover_test_targets(target_path)
    }
}

#[allow(clippy::too_many_arguments)]
fn check_package_unit(
    compiler: &lang_driver::Compiler,
    package: &lang_session::VirtualPackage,
    target_path: &Path,
    lint_paths_filter: Option<&BTreeSet<PathBuf>>,
    stage: Stage,
    with_lint: bool,
    message_format: MessageFormat,
    use_color: bool,
    fix_hint_tests: bool,
) -> Result<(lang_source::span::SourceMap, bool, bool), String> {
    let mut safe_fixable = 0usize;
    let mut contract_fixable = 0usize;
    let (checked_sources, has_errors, has_lint_errors) = if with_lint {
        let lint_cfg = lang_driver::resolve_lint_config_for(target_path)?;
        let linted = compiler.lint_package_upto(package, stage, &lint_cfg);
        let mut diags = linted.partial.diagnostics;
        let mut sources = linted.partial.sources;
        let mut compiler_failed = diags.iter().any(|d| d.severity == Severity::Error);
        if !compiler_failed && stage >= Stage::Mir {
            let mir_checked = compiler.check(package, stage);
            if mir_checked
                .result
                .diagnostics
                .iter()
                .any(|d| d.severity == Severity::Error)
            {
                diags = mir_checked.result.diagnostics;
                sources = mir_checked.sources;
                compiler_failed = true;
            }
        }
        for diagnostic in &diags {
            match diagnostic.auto_fix_safety() {
                Some(lang_source::fix::FixSafety::Safe) => safe_fixable += 1,
                Some(lang_source::fix::FixSafety::Contract) => contract_fixable += 1,
                _ => {}
            }
            render_diagnostic(diagnostic, &sources, message_format, use_color)?;
        }
        let mut lint_denied = false;
        for lint_diag in &linted.lint.diagnostics {
            if let Some(allowed) = lint_paths_filter
                && sources
                    .get(lint_diag.primary.file)
                    .is_some_and(|sf| !allowed.contains(sf.path()))
            {
                continue;
            }
            if lint_diag.level == lang_lint::LintLevel::Deny {
                lint_denied = true;
            }
            if lint_diag
                .fixes
                .iter()
                .any(|f| f.safety == lang_source::fix::FixSafety::Safe)
            {
                safe_fixable += 1;
            } else if lint_diag
                .fixes
                .iter()
                .any(|f| f.safety == lang_source::fix::FixSafety::Contract)
            {
                contract_fixable += 1;
            }
            render_lint_diagnostic(lint_diag, &sources, message_format, use_color)?;
        }
        (sources, compiler_failed, lint_denied)
    } else {
        let checked = compiler.check(package, stage);
        let mut diags = checked.result.diagnostics;
        let mut sources = checked.sources;
        let compiler_failed = diags.iter().any(|d| d.severity == Severity::Error);
        if compiler_failed && stage >= Stage::Type {
            let has_hole = diags
                .iter()
                .any(|d| d.code == Some(lang_source::diag::Code::E0360));
            let partial = compiler.analyze_partial_upto(package, stage);
            if partial.diagnostics.len() > diags.len() || has_hole {
                diags = partial.diagnostics;
                sources = partial.sources;
            }
        }
        for diagnostic in &diags {
            match diagnostic.auto_fix_safety() {
                Some(lang_source::fix::FixSafety::Safe) => safe_fixable += 1,
                Some(lang_source::fix::FixSafety::Contract) => contract_fixable += 1,
                _ => {}
            }
            render_diagnostic(diagnostic, &sources, message_format, use_color)?;
        }
        let failed = diags.iter().any(|d| d.severity == Severity::Error);
        (sources, failed, false)
    };
    if matches!(message_format, MessageFormat::Human) {
        let tests_flag = if fix_hint_tests { "--tests " } else { "" };
        if safe_fixable > 0 && contract_fixable > 0 {
            eprintln!(
                "hint: {safe_fixable} safe + {contract_fixable} API-changing issue(s) are auto-fixable; run `ril fix {tests_flag}{}` (or `ril fix --allow-api-change {tests_flag}{}`)",
                target_path.display(),
                target_path.display()
            );
        } else if safe_fixable > 0 {
            eprintln!(
                "hint: {safe_fixable} issue(s) are auto-fixable; run `ril fix {tests_flag}{}`",
                target_path.display()
            );
        } else if contract_fixable > 0 {
            eprintln!(
                "hint: {contract_fixable} API-changing issue(s) are auto-fixable; run `ril fix --allow-api-change {tests_flag}{}`",
                target_path.display()
            );
        }
    }
    Ok((checked_sources, has_errors, has_lint_errors))
}

pub(crate) fn run(args: CheckArgs) -> Result<ExitCode, String> {
    let target_override = match args.target.as_deref() {
        Some(raw) => Some(raw.parse::<lang_source::target::CompileTarget>()?),
        None => None,
    };
    let mut no_override = lang_source::target::NoProfile::NONE;
    for raw in &args.no {
        no_override = no_override.union(lang_source::target::NoProfile::parse_csv(raw)?);
    }
    let targets = resolve_package_targets(
        args.path,
        WorkspaceFlags {
            workspace: args.workspace,
            packages: args.packages,
        },
    )?;
    if targets.len() > 1 {
        if args.unit.is_some() {
            return Err("`--unit` cannot be used when checking multiple workspace members".into());
        }
        if args.emit_interface.is_some() || args.emit_interface_json.is_some() {
            return Err(
                "`--emit-interface` cannot be used when checking multiple workspace members".into(),
            );
        }
        if args.verify_compat.is_some() {
            return Err(
                "`--verify-compat` cannot be used when checking multiple workspace members".into(),
            );
        }
    }
    let cache_anchor = targets
        .first()
        .map_or_else(|| Path::new("."), PathBuf::as_path);
    let cache_dir = resolve_incremental_dir(args.incremental, args.no_incremental, cache_anchor);
    let compiler = compiler_for(args.opt_stack_promote, OptLevel::None, cache_dir);
    let run_once = || -> Result<ExitCode, String> {
        let use_color = std::io::stderr().is_terminal();
        if let [single] = targets.as_slice()
            && let Some(ref baseline_path) = args.verify_compat
            && single.extension().and_then(|e| e.to_str()) == Some("rili")
        {
            let baseline_bytes = std::fs::read(baseline_path)
                .map_err(|err| format!("read {}: {err}", baseline_path.display()))?;
            let revision_bytes =
                std::fs::read(single).map_err(|err| format!("read {}: {err}", single.display()))?;
            return match lang_driver::verify_rili_compat(&baseline_bytes, &revision_bytes) {
                Ok(()) => Ok(ExitCode::SUCCESS),
                Err(diags) => {
                    let empty_sources = lang_source::span::SourceMap::default();
                    for diag in &diags {
                        render_diagnostic(diag, &empty_sources, args.message_format, use_color)?;
                    }
                    Ok(ExitCode::FAILURE)
                }
            };
        }
        let mut any_failed = false;
        let t_all = Instant::now();
        for target_path in &targets {
            let t0 = Instant::now();
            let unit = args.unit.unwrap_or_else(|| infer_unit(target_path));
            let mut package = load_package(target_path, unit)?;
            if let Some(t) = target_override {
                package.target = t;
                package.no = package.no.union(t.default_no());
            } else if unit == Unit::Cdylib {
                package.target = lang_source::target::CompileTarget::C;
                package.no = package.no.union(lang_source::target::NoProfile::NOGC);
            }
            package.no = package.no.union(no_override);
            if let Some(ref triple) = args.triple {
                lang_source::target::parse_triple_os_arch(triple)?;
                package.triple = Some(triple.clone());
            }
            package.target.validate_no(package.no)?;
            let t_load = t0.elapsed();
            let t1 = Instant::now();
            let (checked_sources, has_errors, has_lint_errors) = check_package_unit(
                &compiler,
                &package,
                target_path,
                None,
                args.stage,
                args.with_lint,
                args.message_format,
                use_color,
                false,
            )?;
            let t_check = t1.elapsed();
            if args.timings {
                if targets.len() == 1 {
                    eprintln!(
                        "timings: load={:.2}ms check={:.2}ms total={:.2}ms",
                        t_load.as_secs_f64() * 1000.0,
                        t_check.as_secs_f64() * 1000.0,
                        t0.elapsed().as_secs_f64() * 1000.0,
                    );
                } else {
                    eprintln!(
                        "timings [{}]: load={:.2}ms check={:.2}ms total={:.2}ms (target={})",
                        target_path.display(),
                        t_load.as_secs_f64() * 1000.0,
                        t_check.as_secs_f64() * 1000.0,
                        t0.elapsed().as_secs_f64() * 1000.0,
                        package.target.as_str(),
                    );
                }
            }
            if has_errors || has_lint_errors {
                any_failed = true;
            } else if args.emit_interface.is_some()
                || args.emit_interface_json.is_some()
                || args.verify_compat.is_some()
            {
                let interface = compiler.interface_arc(&package).map_err(display)?;
                if let Some(ref baseline_path) = args.verify_compat {
                    let baseline_bytes = std::fs::read(baseline_path)
                        .map_err(|err| format!("read {}: {err}", baseline_path.display()))?;
                    let revision_bytes = interface.encode().map_err(|err| err.to_string())?;
                    if let Err(diags) =
                        lang_driver::verify_rili_compat(&baseline_bytes, &revision_bytes)
                    {
                        for diag in &diags {
                            render_diagnostic(
                                diag,
                                &checked_sources,
                                args.message_format,
                                use_color,
                            )?;
                        }
                        any_failed = true;
                    }
                }
                if !any_failed {
                    if let Some(ref out_path) = args.emit_interface {
                        let bytes = interface.encode().map_err(|err| err.to_string())?;
                        std::fs::write(out_path, bytes).map_err(|err| err.to_string())?;
                    }
                    if let Some(ref out_path) = args.emit_interface_json {
                        let bytes = interface.encode_json().map_err(|err| err.to_string())?;
                        std::fs::write(out_path, bytes).map_err(|err| err.to_string())?;
                    }
                }
            }
            if args.tests {
                for test_target in discover_tests_for_target(target_path)? {
                    let mut loaded = lang_driver::load_test_target(&test_target)?;
                    if let Some(t) = target_override {
                        loaded.package.target = t;
                        loaded.package.no = loaded.package.no.union(t.default_no());
                    }
                    loaded.package.no = loaded.package.no.union(no_override);
                    if let Some(ref triple) = args.triple {
                        lang_source::target::parse_triple_os_arch(triple)?;
                        loaded.package.triple = Some(triple.clone());
                    }
                    loaded.package.target.validate_no(loaded.package.no)?;
                    let (_, test_errors, test_lint_errors) = check_package_unit(
                        &compiler,
                        &loaded.package,
                        target_path,
                        Some(&loaded.test_logical_paths),
                        args.stage,
                        args.with_lint,
                        args.message_format,
                        use_color,
                        true,
                    )?;
                    if test_errors || test_lint_errors {
                        any_failed = true;
                    }
                }
            }
        }
        if args.timings && targets.len() > 1 {
            eprintln!(
                "timings: total={:.2}ms ({} targets)",
                t_all.elapsed().as_secs_f64() * 1000.0,
                targets.len()
            );
        }
        Ok(if any_failed {
            ExitCode::FAILURE
        } else {
            ExitCode::SUCCESS
        })
    };
    if args.watch {
        let label = match targets.as_slice() {
            [single] => format!("check {}", single.display()),
            _ => format!("check ({} targets)", targets.len()),
        };
        run_watch_loop(&targets, &label, run_once)
    } else {
        run_once()
    }
}
