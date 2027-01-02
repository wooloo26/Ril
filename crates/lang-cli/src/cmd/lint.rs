use std::{
    io::IsTerminal as _,
    path::{Path, PathBuf},
    process::ExitCode,
    time::Instant,
};

use clap::Args;
use lang_driver::{OptLevel, infer_unit, load_package};
use lang_session::Unit;
use lang_source::diag::Severity;

use crate::common::{
    MessageFormat, WorkspaceFlags, compiler_for, prepare_lint_targets, render_diagnostic,
    render_lint_diagnostic, resolve_incremental_dir, resolve_target_lint_config, run_watch_loop,
};

const LINT_AFTER_LONG_HELP: &str = "\
Inline directives & reviewing integer bounds:
  Explain inline `-- lint: allow(rule)` or `-- lint: expect(rule)` directives with a trailing
  `-- <reason>`.

  Opt-in rules for reviewing range proofs and panic boundaries (no automatic fix):
    silent_range_fallback   Flags literal substitutions on failed range guards.
    unnamed_large_bound     Flags decimal bounds larger in magnitude than `U16_MAX` for review.
    explicit_panic          Flags runtime panic references and panicking helpers outside tests.

Run `ril lint --list-rules` for every rule ID, category, default level, and auto-fix safety.
See `ril help manifest` for `[lint]` and `[lint.options]` configuration in `ril.toml`.";

#[derive(Args)]
#[command(after_long_help = LINT_AFTER_LONG_HELP)]
pub(crate) struct LintArgs {
    /// Files or package directories to lint (defaults to `[targets]` in `ril.toml` or `.`)
    pub(crate) paths: Vec<PathBuf>,
    /// Lint all workspace members defined in `ril.toml`
    #[arg(long)]
    pub(crate) workspace: bool,
    /// Lint specific workspace member package(s) by name
    #[arg(short = 'p', long = "package", value_name = "PKG")]
    pub(crate) packages: Vec<String>,
    /// Compilation unit kind (`bin`, `lib`, `cdylib`)
    #[arg(long)]
    pub(crate) unit: Option<Unit>,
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
    /// Diagnostic output format
    #[arg(long, value_enum, default_value = "human")]
    pub(crate) message_format: MessageFormat,
    /// Enable or override the incremental cache directory
    #[arg(long, num_args = 0..=1, default_missing_value = ".ril-cache", value_name = "CACHE_DIR")]
    pub(crate) incremental: Option<PathBuf>,
    /// Bypass the incremental analysis cache
    #[arg(long, conflicts_with = "incremental")]
    pub(crate) no_incremental: bool,
    /// Print all built-in lint rules with category, default level, and fix safety
    #[arg(long)]
    pub(crate) list_rules: bool,
    /// Print lint timing breakdown
    #[arg(long)]
    pub(crate) timings: bool,
    /// Re-run automatically when source files change
    #[arg(long)]
    pub(crate) watch: bool,
}

pub(crate) fn run(
    args: LintArgs,
    lint_cli_overrides: Vec<(lang_lint::LintLevel, String)>,
) -> Result<ExitCode, String> {
    if args.list_rules {
        for desc in lang_lint::ALL_LINTS {
            let fix_tag = desc.fix_safety.map_or("none", |s| s.as_str());
            let pedantic_tag = if desc.is_pedantic { " [pedantic]" } else { "" };
            println!(
                "{:<34} {:<12} {:<6} fix={:<6} {}{}",
                desc.id,
                desc.category.as_str(),
                desc.default_level.as_str(),
                fix_tag,
                desc.summary,
                pedantic_tag
            );
        }
        return Ok(ExitCode::SUCCESS);
    }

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
        "lint",
    ) {
        Ok(p) => p,
        Err(code) => return Ok(code),
    };

    let cache_anchor = prepared
        .targets
        .first()
        .map_or_else(|| Path::new("."), PathBuf::as_path);
    let cache_dir = resolve_incremental_dir(args.incremental, args.no_incremental, cache_anchor);
    let compiler = compiler_for(false, OptLevel::None, cache_dir);
    let use_color = std::io::stderr().is_terminal();
    let cwd = std::env::current_dir().ok();
    let display_target = |p: &Path| -> String {
        if let Some(ref base) = cwd
            && let Ok(canon_base) = base.canonicalize()
            && let Ok(rel) = p.strip_prefix(&canon_base)
        {
            if rel.as_os_str().is_empty() {
                return ".".to_owned();
            }
            return rel.display().to_string();
        }
        p.display().to_string()
    };

    let run_once = || -> Result<ExitCode, String> {
        let t_all = Instant::now();
        let mut target_configs = Vec::with_capacity(prepared.targets.len());
        for target in &prepared.targets {
            let lint_cfg = match resolve_target_lint_config(
                target,
                prepared.explicit_cfg.as_ref(),
                &prepared.parsed_overrides,
            ) {
                Ok(cfg) => cfg,
                Err(code) => return Ok(code),
            };
            target_configs.push((target, lint_cfg));
        }

        let lint_one = |(target, lint_cfg): &(&PathBuf, lang_lint::LintConfig)| {
            let t0 = Instant::now();
            let package = load_package(target, args.unit.unwrap_or_else(|| infer_unit(target)))?;
            let t_load = t0.elapsed();
            let t1 = Instant::now();
            let linted = compiler.lint_package(&package, lint_cfg);
            let t_lint = t1.elapsed();
            Ok::<_, String>((linted, t_load, t_lint, t0.elapsed()))
        };

        let outcomes: Vec<Result<_, String>> = if target_configs.len() > 1 {
            let workers = std::thread::available_parallelism()
                .map(std::num::NonZeroUsize::get)
                .unwrap_or(1)
                .clamp(1, target_configs.len());
            let cursor = std::sync::atomic::AtomicUsize::new(0);
            let slots: Vec<std::sync::Mutex<Option<Result<_, String>>>> = (0..target_configs.len())
                .map(|_| std::sync::Mutex::new(None))
                .collect();
            const WORKER_STACK_BYTES: usize = 8 * 1024 * 1024;
            std::thread::scope(|scope| {
                for _ in 0..workers {
                    let _ = std::thread::Builder::new()
                        .stack_size(WORKER_STACK_BYTES)
                        .spawn_scoped(scope, || {
                            loop {
                                let idx = cursor.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                                let Some(pair) = target_configs.get(idx) else {
                                    break;
                                };
                                let res = lint_one(pair);
                                if let Some(slot) = slots.get(idx)
                                    && let Ok(mut guard) = slot.lock()
                                {
                                    *guard = Some(res);
                                }
                            }
                        });
                }
            });
            slots
                .into_iter()
                .filter_map(|s| s.into_inner().ok().flatten())
                .collect()
        } else {
            target_configs.iter().map(lint_one).collect()
        };

        let mut any_failed = false;
        for ((target, _), outcome) in target_configs.iter().zip(outcomes) {
            let (linted, t_load, t_lint, t_total) = outcome?;
            let mut safe_fixable = 0usize;
            let mut contract_fixable = 0usize;
            for diag in &linted.partial.diagnostics {
                match diag.auto_fix_safety() {
                    Some(lang_source::fix::FixSafety::Safe) => safe_fixable += 1,
                    Some(lang_source::fix::FixSafety::Contract) => contract_fixable += 1,
                    _ => {}
                }
                render_diagnostic(
                    diag,
                    &linted.partial.sources,
                    args.message_format,
                    use_color,
                )?;
            }
            for diag in &linted.lint.diagnostics {
                if diag
                    .fixes
                    .iter()
                    .any(|f| f.safety == lang_source::fix::FixSafety::Safe)
                {
                    safe_fixable += 1;
                } else if diag
                    .fixes
                    .iter()
                    .any(|f| f.safety == lang_source::fix::FixSafety::Contract)
                {
                    contract_fixable += 1;
                }
                render_lint_diagnostic(
                    diag,
                    &linted.partial.sources,
                    args.message_format,
                    use_color,
                )?;
            }
            if matches!(args.message_format, MessageFormat::Human) {
                let target_disp = display_target(target);
                if safe_fixable > 0 && contract_fixable > 0 {
                    eprintln!(
                        "hint: {safe_fixable} safe + {contract_fixable} API-changing issue(s) are auto-fixable; run `ril fix {target_disp}` (or `ril fix --allow-api-change {target_disp}`)"
                    );
                } else if safe_fixable > 0 {
                    eprintln!(
                        "hint: {safe_fixable} issue(s) are auto-fixable; run `ril fix {target_disp}`"
                    );
                } else if contract_fixable > 0 {
                    eprintln!(
                        "hint: {contract_fixable} API-changing issue(s) are auto-fixable; run `ril fix --allow-api-change {target_disp}`"
                    );
                }
            }
            if args.timings {
                if prepared.targets.len() == 1 {
                    eprintln!(
                        "timings: load={:.2}ms lint={:.2}ms total={:.2}ms",
                        t_load.as_secs_f64() * 1000.0,
                        t_lint.as_secs_f64() * 1000.0,
                        t_total.as_secs_f64() * 1000.0,
                    );
                } else {
                    eprintln!(
                        "timings [{}]: load={:.2}ms lint={:.2}ms total={:.2}ms",
                        display_target(target),
                        t_load.as_secs_f64() * 1000.0,
                        t_lint.as_secs_f64() * 1000.0,
                        t_total.as_secs_f64() * 1000.0,
                    );
                }
            }
            let has_errors = linted
                .partial
                .diagnostics
                .iter()
                .any(|d| d.severity == Severity::Error);
            if has_errors || linted.lint.has_denied() {
                any_failed = true;
            }
        }
        if args.timings && prepared.targets.len() > 1 {
            eprintln!(
                "timings: total={:.2}ms ({} targets)",
                t_all.elapsed().as_secs_f64() * 1000.0,
                prepared.targets.len()
            );
        }
        Ok(if any_failed {
            ExitCode::FAILURE
        } else {
            ExitCode::SUCCESS
        })
    };

    if args.watch {
        run_watch_loop(&prepared.targets, "lint", run_once)
    } else {
        run_once()
    }
}
