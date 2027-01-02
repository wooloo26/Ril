use std::{
    io::Write as _,
    path::{Path, PathBuf},
    process::ExitCode,
};

use clap::Args;
use lang_driver::{OptLevel, infer_unit};
use lang_session::Unit;

use crate::common::{
    FixFilterArg, MessageFormat, WorkspaceFlags, compiler_for, prepare_lint_targets,
    resolve_incremental_dir, resolve_target_lint_config,
};

#[derive(Args)]
#[command(after_long_help = lang_driver::help_text::FIX_AFTER_LONG_HELP)]
pub(crate) struct FixArgs {
    /// Files or package directories to fix (defaults to `[targets]` in `ril.toml` or `.`)
    pub(crate) paths: Vec<PathBuf>,
    /// Fix all workspace members defined in `ril.toml`
    #[arg(long)]
    pub(crate) workspace: bool,
    /// Fix specific workspace member package(s) by name
    #[arg(short = 'p', long = "package", value_name = "PKG")]
    pub(crate) packages: Vec<String>,
    /// Compilation unit kind (`bin`, `lib`, `cdylib`)
    #[arg(long)]
    pub(crate) unit: Option<Unit>,
    /// Restrict which fix categories are applied
    #[arg(long, value_enum, default_value = "all")]
    pub(crate) only: FixFilterArg,
    /// Restrict fixes to specific diagnostic code(s) or lint rule ID(s)
    #[arg(long = "code", value_name = "CODE|RULE")]
    pub(crate) codes: Vec<String>,
    /// Disable automatic signature synchronization (`@Eff`, `&up`, `-> new`)
    #[arg(long)]
    pub(crate) no_sigs: bool,
    /// Allow fixes that change public (`pub`/`pkg`) function signatures
    #[arg(long)]
    pub(crate) allow_api_change: bool,
    /// Also apply fixes marked `unsafe`
    #[arg(long = "unsafe")]
    pub(crate) allow_unsafe: bool,
    /// Report what would change without writing files
    #[arg(long)]
    pub(crate) dry_run: bool,
    /// Exit non-zero if any fix would be applied (implies `--dry-run`)
    #[arg(long)]
    pub(crate) check: bool,
    /// Print unified diffs of proposed edits (implies `--dry-run`)
    #[arg(long)]
    pub(crate) diff: bool,
    /// Format modified files after applying fixes
    #[arg(long)]
    pub(crate) fmt: bool,
    /// Also fix package test targets (`src/*_test.ril` and `tests/*_test.ril`)
    #[arg(long)]
    pub(crate) tests: bool,
    /// Explicit `ril.toml` lint configuration file
    #[arg(long, value_name = "TOML")]
    pub(crate) config: Option<PathBuf>,
    /// Allow a lint rule or category
    #[arg(long = "allow", value_name = "RULE|CATEGORY|pedantic|all")]
    pub(crate) allow: Vec<String>,
    /// Set a lint rule or category to warn
    #[arg(long = "warn", value_name = "RULE|CATEGORY|pedantic|all")]
    pub(crate) warn: Vec<String>,
    /// Set a lint rule or category to deny
    #[arg(long = "deny", value_name = "RULE|CATEGORY|pedantic|warnings|all")]
    pub(crate) deny: Vec<String>,
    /// Enable strict/pedantic lint defaults
    #[arg(long)]
    pub(crate) strict: bool,
    /// Enable or override the incremental cache directory
    #[arg(long, num_args = 0..=1, default_missing_value = ".ril-cache", value_name = "CACHE_DIR")]
    pub(crate) incremental: Option<PathBuf>,
    /// Bypass the incremental analysis cache
    #[arg(long, conflicts_with = "incremental")]
    pub(crate) no_incremental: bool,
    /// Output format for fix reports
    #[arg(long, value_enum, default_value = "human")]
    pub(crate) message_format: MessageFormat,
}

pub(crate) fn run(
    args: FixArgs,
    lint_cli_overrides: Vec<(lang_lint::LintLevel, String)>,
) -> Result<ExitCode, String> {
    let prepared = match prepare_lint_targets(
        args.paths,
        args.unit,
        args.config.as_deref(),
        args.strict,
        lint_cli_overrides,
        WorkspaceFlags {
            workspace: args.workspace,
            packages: args.packages,
        },
        "fix",
    ) {
        Ok(p) => p,
        Err(code) => return Ok(code),
    };

    let filter = match args.only {
        FixFilterArg::All => lang_driver::fix::FixFilter::All,
        FixFilterArg::Errors => lang_driver::fix::FixFilter::Errors,
        FixFilterArg::Lints => lang_driver::fix::FixFilter::Lints,
        FixFilterArg::Sigs => lang_driver::fix::FixFilter::Sigs,
    };
    let options = lang_driver::fix::FixOptions {
        filter,
        codes: args.codes.into_iter().collect(),
        no_sigs: args.no_sigs,
        allow_api_change: args.allow_api_change,
        allow_unsafe: args.allow_unsafe,
        dry_run: args.dry_run || args.check || args.diff,
        fmt_after: args.fmt,
        ..lang_driver::fix::FixOptions::default()
    };
    let cache_anchor = prepared
        .targets
        .first()
        .map_or_else(|| Path::new("."), PathBuf::as_path);
    let cache_dir = resolve_incremental_dir(args.incremental, args.no_incremental, cache_anchor);
    let compiler = compiler_for(false, OptLevel::None, cache_dir);
    let mut any_syntax_err = false;
    let mut any_failed = false;
    let emit_report = |report: &lang_driver::fix::FixReport,
                       any_syntax_err: &mut bool,
                       any_failed: &mut bool|
     -> Result<(), String> {
        match args.message_format {
            MessageFormat::Json => {
                let json = serde_json::to_string(report).map_err(|e| e.to_string())?;
                println!("{json}");
            }
            MessageFormat::Human | MessageFormat::Compact => {
                if !report.syntax_errors.is_empty() {
                    eprintln!("ril fix refused: fix syntax errors first");
                    for err in &report.syntax_errors {
                        eprint!("{err}");
                    }
                    *any_syntax_err = true;
                    return Ok(());
                }
                if args.diff {
                    for file in &report.modified_files {
                        print!(
                            "{}",
                            crate::common::unified_diff(&file.path, &file.original, &file.updated)
                        );
                    }
                    let _ = std::io::stdout().flush();
                }
                if let Some(banner) = report.format_capability_banner() {
                    eprint!("{banner}");
                }
                for skip in &report.skipped {
                    let cause = skip
                        .capability_delta
                        .as_ref()
                        .filter(|d| d.causal_chain.len() > 1)
                        .map(|d| format!(" (via {})", d.causal_chain.join(" -> ")))
                        .unwrap_or_default();
                    eprintln!(
                        "skipped [{}] {} ({}): {}{cause}",
                        skip.code, skip.title, skip.file, skip.reason
                    );
                }
                if report.oscillated {
                    eprintln!(
                        "warning: fix loop stopped early after {} pass(es) due to edit oscillation",
                        report.passes
                    );
                }
                let mode_label = if options.dry_run {
                    "would apply"
                } else {
                    "applied"
                };
                eprintln!(
                    "{mode_label} {} fix(es) across {} file(s) in {} pass(es); {} remaining error(s), {} warning(s)",
                    report.applied.len(),
                    report.modified_files.len(),
                    report.passes,
                    report.remaining_errors.len(),
                    report.remaining_warnings.len()
                );
                for err in &report.remaining_errors {
                    eprint!("{err}");
                    if !err.ends_with('\n') {
                        eprintln!();
                    }
                }
                for warn in &report.remaining_warnings {
                    eprint!("{warn}");
                    if !warn.ends_with('\n') {
                        eprintln!();
                    }
                }
            }
        }
        if !report.syntax_errors.is_empty() {
            *any_syntax_err = true;
        }
        if (args.check && !report.modified_files.is_empty()) || !report.remaining_errors.is_empty()
        {
            *any_failed = true;
        }
        Ok(())
    };
    for target in &prepared.targets {
        let lint_cfg = match resolve_target_lint_config(
            target,
            prepared.explicit_cfg.as_ref(),
            &prepared.parsed_overrides,
        ) {
            Ok(cfg) => cfg,
            Err(code) => return Ok(code),
        };

        let report = lang_driver::fix::fix_package_files(
            &compiler,
            target,
            args.unit.unwrap_or_else(|| infer_unit(target)),
            &options,
            &lint_cfg,
        )?;
        emit_report(&report, &mut any_syntax_err, &mut any_failed)?;

        if args.tests && target.is_dir() {
            let test_targets = if target.join("ril.toml").is_file() {
                lang_driver::discover_package_only_test_targets(target)?
            } else {
                lang_driver::discover_test_targets(target)?
            };
            for test_target in &test_targets {
                let test_report = lang_driver::fix::fix_test_target_files(
                    &compiler,
                    test_target,
                    &options,
                    &lint_cfg,
                )?;
                emit_report(&test_report, &mut any_syntax_err, &mut any_failed)?;
            }
        }
    }
    if any_syntax_err {
        return Ok(ExitCode::from(2));
    }
    Ok(if any_failed {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    })
}
