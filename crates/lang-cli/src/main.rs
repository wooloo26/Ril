#![forbid(unsafe_code)]

use std::{
    io::{IsTerminal as _, Write as _},
    path::{Path, PathBuf},
    process::{Command, ExitCode},
    time::{Duration, Instant, SystemTime},
};

use clap::{Parser, Subcommand, ValueEnum};
use lang_driver::{CompileOptions, Driver, OptLevel, infer_unit, load_package};
use lang_source::diag::{Diagnostic, Severity};
use lang_test::{Stage, Unit};

#[derive(Parser)]
#[command(version, about = "Ril compiler")]
struct Cli {
    #[command(subcommand)]
    command: Action,
}

#[derive(Clone, Copy, ValueEnum)]
enum Backend {
    Jit,
    Aot,
}

#[derive(Clone, Copy, ValueEnum)]
enum IrFormat {
    Mir,
    Clif,
    Horn,
}

#[derive(Clone, Copy, ValueEnum)]
enum MessageFormat {
    Human,
    Compact,
    Json,
}

#[derive(Clone, Copy, ValueEnum)]
enum FixFilterArg {
    All,
    Errors,
    Lints,
    Sigs,
}

#[derive(Clone, Copy, ValueEnum)]
enum TestFormatArg {
    Pretty,
    Compact,
    Json,
}

#[derive(Subcommand)]
enum Action {
    Check {
        path: PathBuf,
        #[arg(long, default_value = "access")]
        stage: Stage,
        #[arg(long)]
        unit: Option<Unit>,
        #[arg(long)]
        emit_interface: Option<PathBuf>,
        #[arg(long)]
        emit_interface_json: Option<PathBuf>,
        #[arg(long)]
        opt_stack_promote: bool,
        #[arg(long, num_args = 0..=1, default_missing_value = ".ril-cache", value_name = "CACHE_DIR")]
        incremental: Option<PathBuf>,
        #[arg(long, value_enum, default_value = "human")]
        message_format: MessageFormat,
        #[arg(long)]
        timings: bool,
        #[arg(long)]
        watch: bool,
    },
    Build {
        path: PathBuf,
        #[arg(short, long)]
        output: Option<PathBuf>,
        #[arg(long, value_name = "OBJECT_OR_LIBRARY")]
        link: Vec<PathBuf>,
        #[arg(long)]
        opt_stack_promote: bool,
        #[arg(long)]
        release: bool,
        #[arg(short = 'O', value_name = "0|1|2|s")]
        opt: Option<String>,
        #[arg(long, default_value_t = 1)]
        cgus: usize,
        #[arg(long, num_args = 0..=1, default_missing_value = ".ril-cache", value_name = "CACHE_DIR")]
        incremental: Option<PathBuf>,
        #[arg(long)]
        timings: bool,
    },
    Fmt {
        #[arg(conflicts_with = "stdin")]
        paths: Vec<PathBuf>,
        #[arg(long)]
        check: bool,
        #[arg(long)]
        diff: bool,
        #[arg(long)]
        stdin: bool,
        #[arg(long, value_enum, default_value = "human")]
        message_format: MessageFormat,
    },
    Lint {
        paths: Vec<PathBuf>,
        #[arg(long)]
        unit: Option<Unit>,
        #[arg(long, value_name = "TOML")]
        config: Option<PathBuf>,
        #[arg(long = "allow", value_name = "RULE|CATEGORY|pedantic|all")]
        allow: Vec<String>,
        #[arg(long = "warn", value_name = "RULE|CATEGORY|pedantic|all")]
        warn: Vec<String>,
        #[arg(long = "deny", value_name = "RULE|CATEGORY|pedantic|warnings|all")]
        deny: Vec<String>,
        #[arg(long)]
        strict: bool,
        #[arg(long, value_enum, default_value = "human")]
        message_format: MessageFormat,
        #[arg(long, num_args = 0..=1, default_missing_value = ".ril-cache", value_name = "CACHE_DIR")]
        incremental: Option<PathBuf>,
        #[arg(long)]
        list_rules: bool,
        #[arg(long)]
        timings: bool,
    },
    Fix {
        paths: Vec<PathBuf>,
        #[arg(long)]
        unit: Option<Unit>,
        #[arg(long, value_enum, default_value = "all")]
        only: FixFilterArg,
        #[arg(long = "code", value_name = "CODE|RULE")]
        codes: Vec<String>,
        #[arg(long)]
        no_sigs: bool,
        #[arg(long)]
        allow_api_change: bool,
        #[arg(long = "unsafe")]
        allow_unsafe: bool,
        #[arg(long)]
        dry_run: bool,
        #[arg(long)]
        check: bool,
        #[arg(long)]
        diff: bool,
        #[arg(long)]
        fmt: bool,
        #[arg(long, value_name = "TOML")]
        config: Option<PathBuf>,
        #[arg(long = "allow", value_name = "RULE|CATEGORY|pedantic|all")]
        allow: Vec<String>,
        #[arg(long = "warn", value_name = "RULE|CATEGORY|pedantic|all")]
        warn: Vec<String>,
        #[arg(long = "deny", value_name = "RULE|CATEGORY|pedantic|warnings|all")]
        deny: Vec<String>,
        #[arg(long)]
        strict: bool,
        #[arg(long, num_args = 0..=1, default_missing_value = ".ril-cache", value_name = "CACHE_DIR")]
        incremental: Option<PathBuf>,
        #[arg(long, value_enum, default_value = "human")]
        message_format: MessageFormat,
    },
    Inspect {
        path: PathBuf,
        #[arg(long)]
        unit: Option<Unit>,
        #[arg(long, value_name = "TOML")]
        config: Option<PathBuf>,
        #[arg(long = "file", value_name = "PATH")]
        files: Vec<String>,
        #[arg(long = "symbol", value_name = "NAME")]
        symbols: Vec<String>,
        #[arg(long = "at", value_name = "LOC")]
        at: Vec<String>,
        #[arg(long)]
        symbols_only: bool,
        #[arg(long = "include", value_name = "SECTION")]
        includes: Vec<String>,
        #[arg(long, num_args = 0..=1, default_missing_value = ".ril-cache", value_name = "CACHE_DIR")]
        incremental: Option<PathBuf>,
        #[arg(long)]
        pretty: bool,
        #[arg(long)]
        fail_on_error: bool,
    },
    Lsp,
    Run {
        path: PathBuf,
        #[arg(long, value_enum, default_value = "jit")]
        backend: Backend,
        #[arg(long, value_name = "OBJECT_OR_LIBRARY")]
        link: Vec<PathBuf>,
        #[arg(long)]
        opt_stack_promote: bool,
        #[arg(long)]
        release: bool,
        #[arg(short = 'O', value_name = "0|1|2|s")]
        opt: Option<String>,
        #[arg(long, num_args = 0..=1, default_missing_value = ".ril-cache", value_name = "CACHE_DIR")]
        incremental: Option<PathBuf>,
        #[arg(last = true)]
        args: Vec<String>,
    },
    EmitIr {
        path: PathBuf,
        #[arg(long)]
        unit: Option<Unit>,
        #[arg(long, value_enum, default_value = "mir")]
        format: IrFormat,
        #[arg(long)]
        opt_stack_promote: bool,
        #[arg(long)]
        release: bool,
        #[arg(short = 'O', value_name = "0|1|2|s")]
        opt: Option<String>,
        #[arg(long, num_args = 0..=1, default_missing_value = ".ril-cache", value_name = "CACHE_DIR")]
        incremental: Option<PathBuf>,
    },
    Test {
        path: Option<PathBuf>,
        filter_pos: Option<String>,
        #[arg(long, conflicts_with = "doc")]
        sync_spec_md: bool,
        #[arg(long, conflicts_with = "sync_spec_md")]
        doc: bool,
        #[arg(long, conflicts_with_all = ["doc", "sync_spec_md"])]
        suite: bool,
        #[arg(long)]
        stage: Option<Stage>,
        #[arg(short = 'f', long = "filter")]
        filters: Vec<String>,
        #[arg(long)]
        exact: bool,
        #[arg(long = "tag")]
        tags: Vec<String>,
        #[arg(long = "exclude-tag")]
        exclude_tags: Vec<String>,
        #[arg(long)]
        include_skipped: bool,
        #[arg(long)]
        pure_only: bool,
        #[arg(long)]
        list: bool,
        #[arg(long, value_enum, default_value = "jit")]
        backend: Backend,
        #[arg(long)]
        gc_stress: bool,
        #[arg(long)]
        isolate: bool,
        #[arg(short = 'j', long)]
        jobs: Option<usize>,
        #[arg(long)]
        fail_fast: bool,
        #[arg(long, default_value_t = 30000)]
        timeout: u64,
        #[arg(long, value_enum, default_value = "pretty")]
        format: TestFormatArg,
        #[arg(long)]
        opt_stack_promote: bool,
        #[arg(long)]
        release: bool,
        #[arg(short = 'O', value_name = "0|1|2|s")]
        opt: Option<String>,
    },
}

fn parse_opt_level(release: bool, opt: Option<&str>) -> Result<(OptLevel, bool), String> {
    match opt {
        Some("0") => Ok((OptLevel::None, false)),
        Some("1" | "2") => Ok((OptLevel::Speed, true)),
        Some("s" | "z") => Ok((OptLevel::SpeedAndSize, true)),
        Some(other) => Err(format!(
            "invalid optimization level `-O {other}` (expected 0, 1, 2, or s)"
        )),
        None if release => Ok((OptLevel::Speed, true)),
        None => Ok((OptLevel::None, false)),
    }
}

fn compiler_for(
    opt_stack_promote: bool,
    opt_level: OptLevel,
    incremental: Option<PathBuf>,
) -> lang_driver::Compiler {
    let options = CompileOptions {
        opt_stack_promote,
        opt_level,
    };
    match incremental {
        Some(dir) => Driver.with_disk_cache(options, dir),
        None => Driver.with_options(options),
    }
}

fn main() -> ExitCode {
    if let Some(status) = lang_driver::worker_entry() {
        std::process::exit(status);
    }
    let matches = <Cli as clap::CommandFactory>::command().get_matches();
    let cli =
        <Cli as clap::FromArgMatches>::from_arg_matches(&matches).unwrap_or_else(|e| e.exit());
    let lint_cli_overrides = matches
        .subcommand_matches("lint")
        .or_else(|| matches.subcommand_matches("fix"))
        .map(ordered_lint_overrides)
        .unwrap_or_default();
    match run(cli.command, lint_cli_overrides) {
        Ok(status) => status,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}

fn ordered_lint_overrides(sub: &clap::ArgMatches) -> Vec<(lang_lint::LintLevel, String)> {
    let mut entries: Vec<(usize, lang_lint::LintLevel, String)> = Vec::new();
    for (arg, level) in [
        ("allow", lang_lint::LintLevel::Allow),
        ("warn", lang_lint::LintLevel::Warn),
        ("deny", lang_lint::LintLevel::Deny),
    ] {
        if let (Some(indices), Some(values)) = (sub.indices_of(arg), sub.get_many::<String>(arg)) {
            for (idx, val) in indices.zip(values) {
                entries.push((idx, level, val.clone()));
            }
        }
    }
    entries.sort_by_key(|(idx, _, _)| *idx);
    entries
        .into_iter()
        .map(|(_, level, val)| (level, val))
        .collect()
}

fn run(
    action: Action,
    lint_cli_overrides: Vec<(lang_lint::LintLevel, String)>,
) -> Result<ExitCode, String> {
    match action {
        Action::Check {
            path,
            stage,
            unit,
            emit_interface,
            emit_interface_json,
            opt_stack_promote,
            incremental,
            message_format,
            timings,
            watch,
        } => {
            let compiler = compiler_for(opt_stack_promote, OptLevel::None, incremental);
            let run_once = || -> Result<ExitCode, String> {
                let t0 = Instant::now();
                let package = load_package(&path, unit.unwrap_or_else(|| infer_unit(&path)))?;
                let t_load = t0.elapsed();
                let t1 = Instant::now();
                let checked = compiler.check(&package, stage);
                let t_check = t1.elapsed();
                let use_color = std::io::stderr().is_terminal();
                for diagnostic in &checked.result.diagnostics {
                    match message_format {
                        MessageFormat::Human => {
                            diagnostic
                                .render_with_color(
                                    &checked.sources,
                                    use_color,
                                    std::io::stderr().lock(),
                                )
                                .map_err(|err| err.to_string())?;
                        }
                        MessageFormat::Compact => {
                            writeln!(
                                std::io::stderr().lock(),
                                "{}",
                                diagnostic.to_compact_line(&checked.sources)
                            )
                            .map_err(|err| err.to_string())?;
                        }
                        MessageFormat::Json => {
                            writeln!(
                                std::io::stdout().lock(),
                                "{}",
                                diagnostic.to_json_line(&checked.sources)
                            )
                            .map_err(|err| err.to_string())?;
                        }
                    }
                }
                if timings {
                    eprintln!(
                        "timings: load={:.2}ms check={:.2}ms total={:.2}ms",
                        t_load.as_secs_f64() * 1000.0,
                        t_check.as_secs_f64() * 1000.0,
                        t0.elapsed().as_secs_f64() * 1000.0,
                    );
                }
                if checked
                    .result
                    .diagnostics
                    .iter()
                    .any(|diag| diag.severity == Severity::Error)
                {
                    return Ok(ExitCode::FAILURE);
                }
                if emit_interface.is_some() || emit_interface_json.is_some() {
                    let interface = compiler.interface_arc(&package).map_err(display)?;
                    if let Some(ref out_path) = emit_interface {
                        let bytes = interface.encode().map_err(|err| err.to_string())?;
                        std::fs::write(out_path, bytes).map_err(|err| err.to_string())?;
                    }
                    if let Some(ref out_path) = emit_interface_json {
                        let bytes = interface.encode_json().map_err(|err| err.to_string())?;
                        std::fs::write(out_path, bytes).map_err(|err| err.to_string())?;
                    }
                }
                Ok(ExitCode::SUCCESS)
            };
            if watch {
                let mut last_state = watch_fingerprint(&path);
                let _ = run_once()?;
                loop {
                    std::thread::sleep(Duration::from_millis(250));
                    let current = watch_fingerprint(&path);
                    if current != last_state {
                        last_state = current;
                        eprintln!("--- change detected, re-checking {} ---", path.display());
                        let _ = run_once()?;
                    }
                }
            } else {
                return run_once();
            }
        }
        Action::Build {
            path,
            output,
            link,
            opt_stack_promote,
            release,
            opt,
            cgus,
            incremental,
            timings,
        } => {
            let t0 = Instant::now();
            let (opt_level, default_promote) = parse_opt_level(release, opt.as_deref())?;
            let compiler =
                compiler_for(opt_stack_promote || default_promote, opt_level, incremental);
            let package = load_package(&path, Unit::Bin)?;
            let t_load = t0.elapsed();
            let output =
                output.unwrap_or_else(|| path.with_extension(std::env::consts::EXE_EXTENSION));
            if same_file(&path, &output) {
                return Err("output would overwrite the source file".into());
            }
            let t1 = Instant::now();
            compiler
                .compile_aot_with_cgus(&package, &output, &link, cgus)
                .map_err(display)?;
            if timings {
                eprintln!(
                    "timings: load={:.2}ms build={:.2}ms total={:.2}ms (cgus={})",
                    t_load.as_secs_f64() * 1000.0,
                    t1.elapsed().as_secs_f64() * 1000.0,
                    t0.elapsed().as_secs_f64() * 1000.0,
                    cgus.max(1),
                );
            }
        }
        Action::Fmt {
            paths,
            check,
            diff,
            stdin,
            message_format,
        } => {
            let use_color = std::io::stderr().is_terminal();
            if stdin {
                let mut buf = Vec::new();
                std::io::Read::read_to_end(&mut std::io::stdin().lock(), &mut buf)
                    .map_err(|e| format!("<stdin>: {e}"))?;
                let original = String::from_utf8(buf).map_err(|e| format!("<stdin>: {e}"))?;
                if lang_syntax::directive::is_suite_file(&original) {
                    std::io::stdout()
                        .write_all(original.as_bytes())
                        .map_err(|e| e.to_string())?;
                    return Ok(ExitCode::SUCCESS);
                }
                let logical = PathBuf::from("<stdin>");
                let mut sources = lang_source::span::SourceMap::default();
                let file_id = match sources.add(logical, original.as_bytes()) {
                    Ok(id) => id,
                    Err(diag) => {
                        render_diagnostic(&diag, &sources, message_format, use_color)?;
                        return Ok(ExitCode::from(2));
                    }
                };
                let Some(source) = sources.get(file_id) else {
                    return Ok(ExitCode::from(2));
                };
                match lang_syntax::fmt::format_source_auto(source) {
                    Ok(formatted) => {
                        if diff {
                            print!(
                                "{}",
                                lang_syntax::fmt::unified_diff("<stdin>", &original, &formatted)
                            );
                        } else if !check {
                            std::io::stdout()
                                .write_all(formatted.as_bytes())
                                .map_err(|e| e.to_string())?;
                        }
                        if (check || diff) && formatted != original {
                            if check {
                                match message_format {
                                    MessageFormat::Human | MessageFormat::Compact => {
                                        eprintln!("would reformat <stdin>");
                                    }
                                    MessageFormat::Json => {
                                        println!(
                                            "{{\"kind\":\"unformatted\",\"path\":\"<stdin>\"}}"
                                        );
                                    }
                                }
                            }
                            return Ok(ExitCode::FAILURE);
                        }
                        return Ok(ExitCode::SUCCESS);
                    }
                    Err(diags) => {
                        for diag in &diags {
                            render_diagnostic(diag, &sources, message_format, use_color)?;
                        }
                        return Ok(ExitCode::from(2));
                    }
                }
            }

            let (raw_roots, raw_excludes) = match resolve_cli_roots(paths, None) {
                Ok(pair) => pair,
                Err(e) => {
                    eprintln!("{e}");
                    return Ok(ExitCode::from(2));
                }
            };
            let files = match lang_driver::collect_ril_files_checked(&raw_roots, &raw_excludes) {
                Ok(f) => f,
                Err(e) => {
                    eprintln!("{e}");
                    return Ok(ExitCode::from(2));
                }
            };
            let mut needs_formatting = false;
            let mut had_error = false;
            for path in files {
                let bytes = match std::fs::read(&path) {
                    Ok(b) => b,
                    Err(e) => {
                        eprintln!("{}: {e}", path.display());
                        had_error = true;
                        continue;
                    }
                };
                let original = match String::from_utf8(bytes.clone()) {
                    Ok(s) => s,
                    Err(e) => {
                        eprintln!("{}: {e}", path.display());
                        had_error = true;
                        continue;
                    }
                };
                if lang_syntax::directive::is_suite_file(&original) {
                    continue;
                }
                let mut sources = lang_source::span::SourceMap::default();
                let file_id = match sources.add(path.clone(), &bytes) {
                    Ok(id) => id,
                    Err(diag) => {
                        render_diagnostic(&diag, &sources, message_format, use_color)?;
                        had_error = true;
                        continue;
                    }
                };
                let Some(source) = sources.get(file_id) else {
                    had_error = true;
                    continue;
                };
                let formatted = match lang_syntax::fmt::format_source_auto(source) {
                    Ok(f) => f,
                    Err(diags) => {
                        for diag in &diags {
                            render_diagnostic(diag, &sources, message_format, use_color)?;
                        }
                        had_error = true;
                        continue;
                    }
                };
                if formatted != original {
                    if diff {
                        let label = path.display().to_string();
                        print!(
                            "{}",
                            lang_syntax::fmt::unified_diff(&label, &original, &formatted)
                        );
                        needs_formatting = true;
                    } else if check {
                        match message_format {
                            MessageFormat::Human | MessageFormat::Compact => {
                                eprintln!("would reformat {}", path.display());
                            }
                            MessageFormat::Json => {
                                let escaped = serde_json::to_string(&path.display().to_string())
                                    .unwrap_or_else(|_| "\"\"".to_owned());
                                println!("{{\"kind\":\"unformatted\",\"path\":{escaped}}}");
                            }
                        }
                        needs_formatting = true;
                    } else {
                        std::fs::write(&path, formatted)
                            .map_err(|e| format!("{}: {e}", path.display()))?;
                    }
                }
            }
            if had_error {
                return Ok(ExitCode::from(2));
            }
            if (check || diff) && needs_formatting {
                return Ok(ExitCode::FAILURE);
            }
        }
        Action::Lint {
            paths,
            unit,
            config,
            allow: _,
            warn: _,
            deny: _,
            strict,
            message_format,
            incremental,
            list_rules,
            timings,
        } => {
            if list_rules {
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
            let mut parsed_overrides =
                Vec::with_capacity(lint_cli_overrides.len() + usize::from(strict));
            if strict {
                parsed_overrides.push(lang_lint::CliOverride {
                    level: lang_lint::LintLevel::Warn,
                    target: lang_lint::CliTarget::Pedantic,
                });
            }
            for (level, raw) in lint_cli_overrides {
                match lang_lint::LintConfig::parse_cli_override(level, &raw) {
                    Ok(ov) => parsed_overrides.push(ov),
                    Err(e) => {
                        eprintln!("{e}");
                        return Ok(ExitCode::from(2));
                    }
                }
            }

            let explicit_cfg = match load_explicit_config(config.as_deref()) {
                Ok(c) => c,
                Err(e) => {
                    eprintln!("{e}");
                    return Ok(ExitCode::from(2));
                }
            };
            let (raw_roots, raw_excludes) = match resolve_cli_roots(paths, explicit_cfg.as_ref()) {
                Ok(pair) => pair,
                Err(e) => {
                    eprintln!("{e}");
                    return Ok(ExitCode::from(2));
                }
            };

            let targets = match lang_driver::discover_targets(&raw_roots, &raw_excludes) {
                Ok(t) => t,
                Err(e) => {
                    eprintln!("{e}");
                    return Ok(ExitCode::from(2));
                }
            };
            if targets.is_empty() {
                eprintln!("no lint targets found");
                return Ok(ExitCode::from(2));
            }
            if unit.is_some() && targets.len() > 1 {
                eprintln!("`--unit` cannot be used when linting multiple targets");
                return Ok(ExitCode::from(2));
            }

            let t_all = Instant::now();
            let compiler = compiler_for(false, OptLevel::None, incremental);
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

            let mut any_failed = false;
            for target in &targets {
                let mut lint_cfg = if let Some((_, _, manifest)) = &explicit_cfg {
                    manifest.lint.clone()
                } else {
                    match lang_driver::resolve_lint_config_for(target) {
                        Ok(cfg) => cfg,
                        Err(e) => {
                            eprintln!("{e}");
                            return Ok(ExitCode::from(2));
                        }
                    }
                };
                lint_cfg
                    .cli_overrides
                    .extend(parsed_overrides.iter().cloned());

                let t0 = Instant::now();
                let package = load_package(target, unit.unwrap_or_else(|| infer_unit(target)))?;
                let t_load = t0.elapsed();
                let t1 = Instant::now();
                let linted = compiler.lint_package(&package, &lint_cfg);
                let t_lint = t1.elapsed();

                let mut fixable_count = 0usize;
                for diag in &linted.partial.diagnostics {
                    if diag
                        .fixes()
                        .iter()
                        .any(|f| f.safety == lang_source::fix::FixSafety::Safe)
                    {
                        fixable_count += 1;
                    }
                    match message_format {
                        MessageFormat::Human => diag
                            .render_with_color(
                                &linted.partial.sources,
                                use_color,
                                std::io::stderr().lock(),
                            )
                            .map_err(|e| e.to_string())?,
                        MessageFormat::Compact => writeln!(
                            std::io::stderr().lock(),
                            "{}",
                            diag.to_compact_line(&linted.partial.sources)
                        )
                        .map_err(|e| e.to_string())?,
                        MessageFormat::Json => writeln!(
                            std::io::stdout().lock(),
                            "{}",
                            diag.to_json_line(&linted.partial.sources)
                        )
                        .map_err(|e| e.to_string())?,
                    }
                }
                for diag in &linted.lint.diagnostics {
                    if diag
                        .fixes
                        .iter()
                        .any(|f| f.safety == lang_source::fix::FixSafety::Safe)
                    {
                        fixable_count += 1;
                    }
                    match message_format {
                        MessageFormat::Human => {
                            diag.render_with_color(
                                &linted.partial.sources,
                                use_color,
                                std::io::stderr().lock(),
                            )
                            .map_err(|e| e.to_string())?;
                        }
                        MessageFormat::Compact => {
                            writeln!(
                                std::io::stderr().lock(),
                                "{}",
                                diag.to_compact_line(&linted.partial.sources)
                            )
                            .map_err(|e| e.to_string())?;
                        }
                        MessageFormat::Json => {
                            writeln!(
                                std::io::stdout().lock(),
                                "{}",
                                diag.to_json_line(&linted.partial.sources)
                            )
                            .map_err(|e| e.to_string())?;
                        }
                    }
                }
                if matches!(message_format, MessageFormat::Human) && fixable_count > 0 {
                    eprintln!(
                        "hint: {fixable_count} issue(s) are auto-fixable; run `ril fix {}`",
                        display_target(target)
                    );
                }
                if timings {
                    if targets.len() == 1 {
                        eprintln!(
                            "timings: load={:.2}ms lint={:.2}ms total={:.2}ms",
                            t_load.as_secs_f64() * 1000.0,
                            t_lint.as_secs_f64() * 1000.0,
                            t0.elapsed().as_secs_f64() * 1000.0,
                        );
                    } else {
                        eprintln!(
                            "timings [{}]: load={:.2}ms lint={:.2}ms total={:.2}ms",
                            display_target(target),
                            t_load.as_secs_f64() * 1000.0,
                            t_lint.as_secs_f64() * 1000.0,
                            t0.elapsed().as_secs_f64() * 1000.0,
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
            if timings && targets.len() > 1 {
                eprintln!(
                    "timings: total={:.2}ms ({} targets)",
                    t_all.elapsed().as_secs_f64() * 1000.0,
                    targets.len()
                );
            }
            if any_failed {
                return Ok(ExitCode::FAILURE);
            }
        }
        Action::Fix {
            paths,
            unit,
            only,
            codes,
            no_sigs,
            allow_api_change,
            allow_unsafe,
            dry_run,
            check,
            diff,
            fmt,
            config,
            allow: _,
            warn: _,
            deny: _,
            strict,
            incremental,
            message_format,
        } => {
            let mut parsed_overrides =
                Vec::with_capacity(lint_cli_overrides.len() + usize::from(strict));
            if strict {
                parsed_overrides.push(lang_lint::CliOverride {
                    level: lang_lint::LintLevel::Warn,
                    target: lang_lint::CliTarget::Pedantic,
                });
            }
            for (level, raw) in lint_cli_overrides {
                match lang_lint::LintConfig::parse_cli_override(level, &raw) {
                    Ok(ov) => parsed_overrides.push(ov),
                    Err(e) => {
                        eprintln!("{e}");
                        return Ok(ExitCode::from(2));
                    }
                }
            }
            let explicit_cfg = match load_explicit_config(config.as_deref()) {
                Ok(c) => c,
                Err(e) => {
                    eprintln!("{e}");
                    return Ok(ExitCode::from(2));
                }
            };
            let (raw_roots, raw_excludes) = match resolve_cli_roots(paths, explicit_cfg.as_ref()) {
                Ok(pair) => pair,
                Err(e) => {
                    eprintln!("{e}");
                    return Ok(ExitCode::from(2));
                }
            };
            let targets = match lang_driver::discover_targets(&raw_roots, &raw_excludes) {
                Ok(t) => t,
                Err(e) => {
                    eprintln!("{e}");
                    return Ok(ExitCode::from(2));
                }
            };
            if targets.is_empty() {
                eprintln!("no fix targets found");
                return Ok(ExitCode::from(2));
            }
            if unit.is_some() && targets.len() > 1 {
                eprintln!("`--unit` cannot be used when fixing multiple targets");
                return Ok(ExitCode::from(2));
            }
            let filter = match only {
                FixFilterArg::All => lang_driver::fix::FixFilter::All,
                FixFilterArg::Errors => lang_driver::fix::FixFilter::Errors,
                FixFilterArg::Lints => lang_driver::fix::FixFilter::Lints,
                FixFilterArg::Sigs => lang_driver::fix::FixFilter::Sigs,
            };
            let options = lang_driver::fix::FixOptions {
                filter,
                codes: codes.into_iter().collect(),
                no_sigs,
                allow_api_change,
                allow_unsafe,
                dry_run: dry_run || check || diff,
                fmt_after: fmt,
                ..lang_driver::fix::FixOptions::default()
            };
            let compiler = compiler_for(false, OptLevel::None, incremental);
            let mut any_syntax_err = false;
            let mut any_failed = false;
            for target in &targets {
                let mut lint_cfg = if let Some((_, _, manifest)) = &explicit_cfg {
                    manifest.lint.clone()
                } else {
                    match lang_driver::resolve_lint_config_for(target) {
                        Ok(cfg) => cfg,
                        Err(e) => {
                            eprintln!("{e}");
                            return Ok(ExitCode::from(2));
                        }
                    }
                };
                lint_cfg
                    .cli_overrides
                    .extend(parsed_overrides.iter().cloned());

                let report = lang_driver::fix::fix_package_files(
                    &compiler,
                    target,
                    unit.unwrap_or_else(|| infer_unit(target)),
                    &options,
                    &lint_cfg,
                )?;

                match message_format {
                    MessageFormat::Json => {
                        let json = serde_json::to_string(&report).map_err(|e| e.to_string())?;
                        println!("{json}");
                    }
                    MessageFormat::Human | MessageFormat::Compact => {
                        if !report.syntax_errors.is_empty() {
                            eprintln!("ril fix refused: fix syntax errors first");
                            for err in &report.syntax_errors {
                                eprint!("{err}");
                            }
                            any_syntax_err = true;
                            continue;
                        }
                        if diff {
                            for file in &report.modified_files {
                                print!(
                                    "{}",
                                    lang_syntax::fmt::unified_diff(
                                        &file.path,
                                        &file.original,
                                        &file.updated
                                    )
                                );
                            }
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
                    }
                }

                if !report.syntax_errors.is_empty() {
                    any_syntax_err = true;
                }
                if (check && !report.modified_files.is_empty())
                    || !report.remaining_errors.is_empty()
                {
                    any_failed = true;
                }
            }
            if any_syntax_err {
                return Ok(ExitCode::from(2));
            }
            if any_failed {
                return Ok(ExitCode::FAILURE);
            }
        }
        Action::Inspect {
            path,
            unit,
            config,
            files,
            symbols,
            at,
            symbols_only,
            includes,
            incremental,
            pretty,
            fail_on_error,
        } => {
            let mut parsed_at = Vec::with_capacity(at.len());
            for raw in &at {
                match lang_driver::inspect::AtQuery::parse(raw) {
                    Ok(loc) => parsed_at.push(loc),
                    Err(err) => {
                        println!(
                            "{}",
                            lang_driver::inspect::InspectReport::fatal_json(&err, pretty)
                        );
                        return Ok(ExitCode::from(2));
                    }
                }
            }
            let lint_config = match load_explicit_config(config.as_deref()) {
                Ok(Some((_, _, manifest))) => Some(manifest.lint),
                Ok(None) => match lang_driver::resolve_lint_config_for(&path) {
                    Ok(cfg) => Some(cfg),
                    Err(err) => {
                        println!(
                            "{}",
                            lang_driver::inspect::InspectReport::fatal_json(&err, pretty)
                        );
                        return Ok(ExitCode::from(2));
                    }
                },
                Err(err) => {
                    println!(
                        "{}",
                        lang_driver::inspect::InspectReport::fatal_json(&err, pretty)
                    );
                    return Ok(ExitCode::from(2));
                }
            };
            let query = lang_driver::inspect::InspectQuery {
                files,
                symbols,
                at: parsed_at,
                symbols_only,
                includes,
                lint_config,
            };
            if let Err(err) = query.validate() {
                println!(
                    "{}",
                    lang_driver::inspect::InspectReport::fatal_json(&err, pretty)
                );
                return Ok(ExitCode::from(2));
            }
            let package = match load_package(&path, unit.unwrap_or_else(|| infer_unit(&path))) {
                Ok(pkg) => pkg,
                Err(err) => {
                    println!(
                        "{}",
                        lang_driver::inspect::InspectReport::fatal_json(&err, pretty)
                    );
                    return Ok(ExitCode::from(2));
                }
            };
            let compiler = compiler_for(false, OptLevel::None, incremental);
            let report = compiler.inspect_package(&package, &query);
            println!("{}", report.to_json(pretty));
            if fail_on_error && !report.ok {
                return Ok(ExitCode::FAILURE);
            }
            return Ok(ExitCode::SUCCESS);
        }
        Action::Lsp => {
            lang_lsp::serve_stdio()?;
        }
        Action::Run {
            path,
            backend,
            link,
            opt_stack_promote,
            release,
            opt,
            incremental,
            args,
        } => {
            if matches!(backend, Backend::Jit) && !link.is_empty() {
                return Err("select --backend aot to use --link".into());
            }
            if matches!(backend, Backend::Jit) && !args.is_empty() {
                return Err("select --backend aot to forward program arguments".into());
            }
            let (opt_level, default_promote) = parse_opt_level(release, opt.as_deref())?;
            let compiler =
                compiler_for(opt_stack_promote || default_promote, opt_level, incremental);
            let package = load_package(&path, Unit::Bin)?;
            match backend {
                Backend::Jit => {
                    let output = compiler.execute_jit(&package).map_err(display)?;
                    std::io::stdout()
                        .write_all(&output.stdout)
                        .map_err(|err| err.to_string())?;
                    std::io::stderr()
                        .write_all(&output.stderr)
                        .map_err(|err| err.to_string())?;
                    return Ok(exit(output.status));
                }
                Backend::Aot => {
                    let dir = tempfile::tempdir().map_err(|err| err.to_string())?;
                    let output = dir
                        .path()
                        .join(format!("program{}", std::env::consts::EXE_SUFFIX));
                    compiler
                        .compile_aot_with_links(&package, &output, &link)
                        .map_err(display)?;
                    let status = Command::new(output)
                        .args(&args)
                        .status()
                        .map_err(|err| err.to_string())?;
                    return Ok(exit(status));
                }
            }
        }
        Action::EmitIr {
            path,
            unit,
            format,
            opt_stack_promote,
            release,
            opt,
            incremental,
        } => {
            let (opt_level, default_promote) = parse_opt_level(release, opt.as_deref())?;
            let compiler =
                compiler_for(opt_stack_promote || default_promote, opt_level, incremental);
            let unit = unit.unwrap_or_else(|| {
                if matches!(format, IrFormat::Horn) {
                    Unit::Lib
                } else {
                    infer_unit(&path)
                }
            });
            let package = load_package(&path, unit)?;
            let text = match format {
                IrFormat::Mir => format!("{:#?}", compiler.lower_arc(&package).map_err(display)?),
                IrFormat::Clif => compiler.clif(&package).map_err(display)?,
                IrFormat::Horn => compiler.horn_json(&package).map_err(display)?,
            };
            println!("{text}");
        }
        Action::Test {
            path,
            filter_pos,
            sync_spec_md,
            doc,
            suite,
            stage,
            mut filters,
            exact,
            tags,
            exclude_tags,
            include_skipped,
            pure_only,
            list,
            backend,
            gc_stress,
            isolate,
            jobs,
            fail_fast,
            timeout,
            format,
            opt_stack_promote,
            release,
            opt,
        } => {
            if let Some(pos) = filter_pos {
                filters.push(pos);
            }
            return test(TestCliArgs {
                path,
                sync_spec_md,
                doc,
                suite,
                stage,
                filters,
                exact,
                tags,
                exclude_tags,
                include_skipped,
                pure_only,
                list,
                backend,
                gc_stress,
                isolate,
                jobs,
                fail_fast,
                timeout,
                format,
                opt_stack_promote,
                release,
                opt,
            });
        }
    }
    Ok(ExitCode::SUCCESS)
}

fn same_file(a: &Path, b: &Path) -> bool {
    a == b
        || b.canonicalize()
            .is_ok_and(|output| a.canonicalize().is_ok_and(|input| output == input))
}

fn exit(status: std::process::ExitStatus) -> ExitCode {
    if let Some(code) = status.code().and_then(|code| u8::try_from(code).ok()) {
        return ExitCode::from(code);
    }
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt as _;
        if let Some(code) = status
            .signal()
            .and_then(|signal| u8::try_from(128 + signal).ok())
        {
            return ExitCode::from(code);
        }
    }
    ExitCode::FAILURE
}

type ExplicitConfig = (PathBuf, PathBuf, lang_driver::PackageManifest);

fn load_explicit_config(config: Option<&Path>) -> Result<Option<ExplicitConfig>, String> {
    let Some(cfg_path) = config else {
        return Ok(None);
    };
    let canon = cfg_path
        .canonicalize()
        .map_err(|e| format!("{}: {e}", cfg_path.display()))?;
    let text = std::fs::read_to_string(&canon).map_err(|e| format!("{}: {e}", canon.display()))?;
    let manifest =
        lang_driver::parse_manifest(&text).map_err(|e| format!("{}: {e}", canon.display()))?;
    let dir = canon
        .parent()
        .map_or_else(|| PathBuf::from("."), Path::to_path_buf);
    Ok(Some((canon, dir, manifest)))
}

fn resolve_cli_roots(
    paths: Vec<PathBuf>,
    explicit_cfg: Option<&ExplicitConfig>,
) -> Result<(Vec<PathBuf>, Vec<PathBuf>), String> {
    if !paths.is_empty() {
        let excludes = explicit_cfg
            .map(|(_, dir, m)| m.targets.exclude.iter().map(|p| dir.join(p)).collect())
            .unwrap_or_default();
        return Ok((paths, excludes));
    }
    if let Some((cfg_file, dir, manifest)) = explicit_cfg {
        if let Some(cfg_paths) = &manifest.targets.paths {
            if cfg_paths.is_empty() {
                return Err(format!(
                    "`[targets].paths` in `{}` is empty",
                    cfg_file.display()
                ));
            }
            return Ok((
                cfg_paths.iter().map(|p| dir.join(p)).collect(),
                manifest
                    .targets
                    .exclude
                    .iter()
                    .map(|p| dir.join(p))
                    .collect(),
            ));
        }
        if manifest.is_package() {
            return Ok((vec![dir.clone()], Vec::new()));
        }
        return Err(format!(
            "missing <PATH> argument and `{}` defines no `[targets].paths`",
            cfg_file.display()
        ));
    }
    let cwd = std::env::current_dir().map_err(|e| e.to_string())?;
    let Some((dir, manifest)) = lang_driver::find_targets_manifest(&cwd)? else {
        return Err("missing <PATH> argument (no enclosing `ril.toml` found)".to_owned());
    };
    if let Some(cfg_paths) = &manifest.targets.paths {
        if cfg_paths.is_empty() {
            return Err(format!(
                "`[targets].paths` in `{}` is empty",
                dir.join("ril.toml").display()
            ));
        }
        Ok((
            cfg_paths.iter().map(|p| dir.join(p)).collect(),
            manifest
                .targets
                .exclude
                .iter()
                .map(|p| dir.join(p))
                .collect(),
        ))
    } else {
        Ok((vec![dir], Vec::new()))
    }
}

fn file_stamp(path: &Path) -> Option<(SystemTime, u64)> {
    let meta = std::fs::metadata(path).ok()?;
    Some((meta.modified().ok()?, meta.len()))
}

fn watch_fingerprint(path: &Path) -> Vec<(PathBuf, Option<(SystemTime, u64)>)> {
    let mut watched = Vec::new();
    let root = if path.is_dir() {
        path.to_path_buf()
    } else {
        path.parent()
            .map_or_else(|| path.to_path_buf(), Path::to_path_buf)
    };
    let files = lang_driver::collect_ril_files_checked(std::slice::from_ref(&root), &[])
        .unwrap_or_default();
    let manifest_info = lang_driver::find_manifest_for(&root);
    let res_roots = manifest_info
        .as_ref()
        .and_then(|(_, m)| m.resource_roots.clone())
        .unwrap_or_else(|| vec!["assets".to_owned(), "resources".to_owned()]);
    for file in files {
        let stamp = file_stamp(&file);
        if let Some((manifest_dir, _)) = &manifest_info
            && let Ok(bytes) = std::fs::read(&file)
            && let Ok(src) = lang_source::span::SourceFile::from_bytes(
                lang_source::span::FileId::from_path(&file),
                file.clone(),
                &bytes,
            )
        {
            let lexed = lang_syntax::lexer::lex_with_recovery(&src);
            for raw_path in lang_driver::scan_use_resources(&src, &lexed.tokens) {
                if let Ok(norm) = lang_driver::validate_resource_path(&raw_path, &res_roots) {
                    let res_path = manifest_dir.join(&norm);
                    let res_stamp = file_stamp(&res_path);
                    watched.push((res_path, res_stamp));
                }
            }
        }
        watched.push((file, stamp));
    }
    for ancestor in root.ancestors() {
        let manifest = ancestor.join("ril.toml");
        if manifest.is_file() {
            let stamp = file_stamp(&manifest);
            watched.push((manifest, stamp));
        }
        if ancestor.join(".git").exists() {
            break;
        }
    }
    if watched.is_empty() {
        watched.push((path.to_path_buf(), file_stamp(path)));
    }
    watched
}

fn render_diagnostic(
    diagnostic: &Diagnostic,
    sources: &lang_source::span::SourceMap,
    message_format: MessageFormat,
    use_color: bool,
) -> Result<(), String> {
    match message_format {
        MessageFormat::Human => diagnostic
            .render_with_color(sources, use_color, std::io::stderr().lock())
            .map_err(|err| err.to_string()),
        MessageFormat::Compact => writeln!(
            std::io::stderr().lock(),
            "{}",
            diagnostic.to_compact_line(sources)
        )
        .map_err(|err| err.to_string()),
        MessageFormat::Json => writeln!(
            std::io::stdout().lock(),
            "{}",
            diagnostic.to_json_line(sources)
        )
        .map_err(|err| err.to_string()),
    }
}

fn display(diagnostics: Vec<Diagnostic>) -> String {
    diagnostics
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join("\n")
}

struct TestCliArgs {
    path: Option<PathBuf>,
    sync_spec_md: bool,
    doc: bool,
    suite: bool,
    stage: Option<Stage>,
    filters: Vec<String>,
    exact: bool,
    tags: Vec<String>,
    exclude_tags: Vec<String>,
    include_skipped: bool,
    pure_only: bool,
    list: bool,
    backend: Backend,
    gc_stress: bool,
    isolate: bool,
    jobs: Option<usize>,
    fail_fast: bool,
    timeout: u64,
    format: TestFormatArg,
    opt_stack_promote: bool,
    release: bool,
    opt: Option<String>,
}

fn path_has_suite_files(path: &Path) -> bool {
    if path.is_file() {
        return std::fs::read_to_string(path)
            .is_ok_and(|text| lang_syntax::directive::is_suite_file(&text));
    }
    if path.is_dir()
        && let Ok(entries) = std::fs::read_dir(path)
    {
        for entry in entries.flatten() {
            let p = entry.path();
            if p.extension().and_then(|e| e.to_str()) == Some("ril")
                && std::fs::read_to_string(&p)
                    .is_ok_and(|text| lang_syntax::directive::is_suite_file(&text))
            {
                return true;
            }
        }
    }
    false
}

fn test(args: TestCliArgs) -> Result<ExitCode, String> {
    if !args.sync_spec_md && !args.doc && args.stage.is_some() {
        return Err("--stage requires --sync-spec-md or --doc".into());
    }
    let (opt_level, opt_enables_promote) = parse_opt_level(args.release, args.opt.as_deref())?;
    let compiler = Driver.with_options(CompileOptions {
        opt_stack_promote: args.opt_stack_promote || opt_enables_promote,
        opt_level,
    });

    if args.sync_spec_md
        || args.doc
        || args.suite
        || args.path.as_deref().is_some_and(path_has_suite_files)
    {
        let suites = if args.sync_spec_md {
            let path = args.path.unwrap_or_else(|| PathBuf::from("doc/SPEC.md"));
            let source = std::fs::read_to_string(&path)
                .map_err(|err| format!("{}: {err}", path.display()))?;
            vec![lang_test::spec_suite(
                &path,
                &source,
                args.stage.unwrap_or(Stage::Parse),
            )?]
        } else if args.doc {
            let path = args.path.unwrap_or_else(|| PathBuf::from("std"));
            lang_test::discover_doc(&path, args.stage.unwrap_or(Stage::Run))?
        } else {
            lang_test::discover(&args.path.unwrap_or_else(|| PathBuf::from("tests")))?
        };
        let work: Vec<_> = suites
            .into_iter()
            .flat_map(|suite| {
                let path = suite.path;
                let name = suite.name;
                suite
                    .cases
                    .into_iter()
                    .map(move |case| (path.clone(), name.clone(), case))
            })
            .collect();
        let workers = args
            .jobs
            .unwrap_or_else(|| {
                std::thread::available_parallelism()
                    .map(std::num::NonZeroUsize::get)
                    .unwrap_or(1)
            })
            .clamp(1, work.len().max(1));
        let shared = lang_driver::Compiler::incremental(compiler.options());
        let cursor = std::sync::atomic::AtomicUsize::new(0);
        let failures = std::sync::Mutex::new(Vec::<(usize, String)>::new());
        let passed = std::sync::atomic::AtomicUsize::new(0);
        let failed = std::sync::atomic::AtomicUsize::new(0);
        std::thread::scope(|scope| {
            for _ in 0..workers {
                scope.spawn(|| {
                    loop {
                        let idx = cursor.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        let Some((path, suite_name, case)) = work.get(idx) else {
                            break;
                        };
                        if let Err(error) = lang_test::run_case(case, &shared) {
                            let msg = format!(
                                "{}:{} {}::{}\n{error}",
                                path.display(),
                                case.line,
                                suite_name,
                                case.id
                            );
                            if let Ok(mut guard) = failures.lock() {
                                guard.push((idx, msg));
                            }
                            failed.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        } else {
                            passed.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        }
                    }
                });
            }
        });
        if let Ok(mut guard) = failures.lock() {
            guard.sort_by_key(|(idx, _)| *idx);
            for (_, msg) in guard.iter() {
                eprintln!("{msg}");
            }
        }
        let passed = passed.load(std::sync::atomic::Ordering::Relaxed);
        let failed = failed.load(std::sync::atomic::Ordering::Relaxed);
        println!("{passed} passed, {failed} failed");
        return Ok(if failed == 0 {
            ExitCode::SUCCESS
        } else {
            ExitCode::FAILURE
        });
    }

    let target_path = args.path.unwrap_or_else(|| PathBuf::from("."));
    let targets = lang_driver::discover_test_targets(&target_path)?;
    if targets.is_empty() {
        println!("no native Ril tests found under {}", target_path.display());
        return Ok(ExitCode::SUCCESS);
    }

    let run_opts = lang_driver::test_runner::TestRunOptions {
        filters: args.filters,
        exact: args.exact,
        tags: args.tags,
        exclude_tags: args.exclude_tags,
        include_skipped: args.include_skipped,
        pure_only: args.pure_only,
        list_only: args.list,
        backend: match args.backend {
            Backend::Jit => lang_driver::test_runner::TestBackend::Jit,
            Backend::Aot => lang_driver::test_runner::TestBackend::Aot,
        },
        gc_stress: args.gc_stress,
        isolate: args.isolate,
        jobs: args.jobs.unwrap_or_else(|| {
            std::thread::available_parallelism()
                .map(|n| n.get())
                .unwrap_or(4)
        }),
        fail_fast: args.fail_fast,
        timeout_ms: args.timeout,
        format: match args.format {
            TestFormatArg::Pretty => lang_driver::test_runner::TestOutputFormat::Pretty,
            TestFormatArg::Compact => lang_driver::test_runner::TestOutputFormat::Compact,
            TestFormatArg::Json => lang_driver::test_runner::TestOutputFormat::Json,
        },
    };

    let mut stdout = std::io::stdout().lock();
    match lang_driver::test_runner::run_native_tests(&compiler, &targets, &run_opts, &mut stdout) {
        Ok(summary) => Ok(if summary.failed == 0 {
            ExitCode::SUCCESS
        } else {
            ExitCode::FAILURE
        }),
        Err(errors) => {
            drop(stdout);
            let use_color = std::io::stderr().is_terminal();
            let msg_fmt = if matches!(args.format, TestFormatArg::Json) {
                MessageFormat::Json
            } else {
                MessageFormat::Human
            };
            for err in errors {
                eprintln!("test compilation failed for `{}`:", err.target_name);
                for diag in &err.diagnostics {
                    render_diagnostic(diag, &err.sources, msg_fmt, use_color)?;
                }
            }
            Ok(ExitCode::from(2))
        }
    }
}
