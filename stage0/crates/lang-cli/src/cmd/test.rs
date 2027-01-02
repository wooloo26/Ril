use std::{
    io::IsTerminal as _,
    path::{Path, PathBuf},
    process::ExitCode,
};

use clap::{Args, ValueEnum};
use lang_driver::{CompileOptions, Driver};
use lang_test::Stage;

use crate::common::{
    MessageFormat, TestFormatArg, WorkspaceFlags, parse_opt_level, render_diagnostic,
    resolve_cli_roots, run_watch_loop,
};

#[derive(Clone, Copy, ValueEnum)]
pub(crate) enum TestBackendArg {
    Jit,
    Aot,
    C,
    Js,
    Py,
    All,
}

#[derive(Args)]
#[command(after_long_help = lang_driver::help_text::TEST_AFTER_LONG_HELP)]
pub(crate) struct TestArgs {
    /// Package directory, `.ril` file, or Markdown/suite path (defaults to `.`)
    pub(crate) path: Option<PathBuf>,
    /// Optional positional test name substring filter
    pub(crate) filter_pos: Option<String>,
    /// Test all workspace members defined in `ril.toml`
    #[arg(long, conflicts_with_all = ["doc", "sync_spec_md", "suite"])]
    pub(crate) workspace: bool,
    /// Test specific workspace member package(s) by name
    #[arg(short = 'p', long = "package", value_name = "PKG", conflicts_with_all = ["doc", "sync_spec_md", "suite"])]
    pub(crate) packages: Vec<String>,
    /// Validate fenced `ril` code snippets inside a Markdown document
    #[arg(long, conflicts_with = "doc")]
    pub(crate) sync_spec_md: bool,
    /// Run embedded doc-comment tests (defaults to `std`)
    #[arg(long, conflicts_with = "sync_spec_md")]
    pub(crate) doc: bool,
    /// Run `@suite` / `@case` compiler test suite files (defaults to `tests`)
    #[arg(long, conflicts_with_all = ["doc", "sync_spec_md"])]
    pub(crate) suite: bool,
    /// Verification stage for `--sync-spec-md` or `--doc`
    #[arg(long)]
    pub(crate) stage: Option<Stage>,
    /// Filter tests by name substring (repeatable)
    #[arg(short = 'f', long = "filter")]
    pub(crate) filters: Vec<String>,
    /// Require `--filter` patterns to match test names exactly
    #[arg(long)]
    pub(crate) exact: bool,
    /// Run only tests tagged with `meta[Test::tag(...)]` (repeatable)
    #[arg(long = "tag")]
    pub(crate) tags: Vec<String>,
    /// Exclude tests with the given `Test::tag` (repeatable)
    #[arg(long = "exclude-tag")]
    pub(crate) exclude_tags: Vec<String>,
    /// Also run tests marked with `meta[Test::skip(...)]`
    #[arg(long)]
    pub(crate) include_skipped: bool,
    /// Run only pure tests (no `@io` or other effects)
    #[arg(long)]
    pub(crate) pure_only: bool,
    /// List discovered tests without executing them
    #[arg(long)]
    pub(crate) list: bool,
    /// Execution backend for `meta[Test::Case]` tests
    #[arg(long, value_enum, default_value = "jit")]
    pub(crate) backend: TestBackendArg,
    /// Stress-test garbage collection during test runs (requires GC)
    #[arg(long)]
    pub(crate) gc_stress: bool,
    /// Run each test in an isolated worker process
    #[arg(long)]
    pub(crate) isolate: bool,
    /// Number of parallel test worker threads
    #[arg(short = 'j', long)]
    pub(crate) jobs: Option<usize>,
    /// Stop on the first failing test
    #[arg(long)]
    pub(crate) fail_fast: bool,
    /// Per-test timeout in milliseconds (default: 30000)
    #[arg(long)]
    pub(crate) timeout: Option<u64>,
    /// Test report output format
    #[arg(long, value_enum, default_value = "pretty")]
    pub(crate) format: TestFormatArg,
    /// Enable stack-promotion optimization pass
    #[arg(long)]
    pub(crate) opt_stack_promote: bool,
    /// Run tests with speed optimizations (`-O 2` + stack promotion)
    #[arg(long)]
    pub(crate) release: bool,
    /// Optimization level (`0` none, `1`/`2` speed, `s` size)
    #[arg(short = 'O', value_name = "0|1|2|s")]
    pub(crate) opt: Option<String>,
    /// Re-run tests automatically when source files change
    #[arg(long)]
    pub(crate) watch: bool,
}

fn find_inline_test_case_in_src(root: &Path) -> Option<PathBuf> {
    if !root.is_dir() {
        return None;
    }
    let src_dir = root.join("src");
    if !src_dir.is_dir() {
        return None;
    }
    let mut stack = vec![src_dir];
    while let Some(dir) = stack.pop() {
        let Ok(entries) = std::fs::read_dir(&dir) else {
            continue;
        };
        let mut paths: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
        paths.sort();
        for path in paths {
            if path.is_dir() {
                stack.push(path);
            } else if path.extension().and_then(|e| e.to_str()) == Some("ril")
                && !path
                    .file_name()
                    .and_then(|n| n.to_str())
                    .is_some_and(|n| n.ends_with("_test.ril"))
                && std::fs::read_to_string(&path).is_ok_and(|text| text.contains("Test::Case"))
            {
                return Some(path);
            }
        }
    }
    None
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

pub(crate) fn run(mut args: TestArgs) -> Result<ExitCode, String> {
    if let Some(pos) = args.filter_pos.take() {
        args.filters.push(pos);
    }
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
        const WORKER_STACK_BYTES: usize = 8 * 1024 * 1024;
        std::thread::scope(|scope| {
            for _ in 0..workers {
                let _ = std::thread::Builder::new()
                    .stack_size(WORKER_STACK_BYTES)
                    .spawn_scoped(scope, || {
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

    let ws_flags = WorkspaceFlags {
        workspace: args.workspace,
        packages: args.packages,
    };
    let explicit_ws = ws_flags.workspace || !ws_flags.packages.is_empty();
    let watch_roots: Vec<PathBuf> = if explicit_ws {
        resolve_cli_roots(
            args.path.clone().into_iter().collect(),
            None,
            ws_flags.clone(),
        )?
        .roots
    } else {
        vec![args.path.clone().unwrap_or_else(|| PathBuf::from("."))]
    };
    let run_opts = lang_driver::test_runner::TestRunOptions {
        filters: args.filters,
        exact: args.exact,
        tags: args.tags,
        exclude_tags: args.exclude_tags,
        include_skipped: args.include_skipped,
        pure_only: args.pure_only,
        list_only: args.list,
        backend: match args.backend {
            TestBackendArg::Jit => lang_driver::test_runner::TestBackend::Jit,
            TestBackendArg::Aot => lang_driver::test_runner::TestBackend::Aot,
            TestBackendArg::C => lang_driver::test_runner::TestBackend::C,
            TestBackendArg::Js => lang_driver::test_runner::TestBackend::Js,
            TestBackendArg::Py => lang_driver::test_runner::TestBackend::Py,
            TestBackendArg::All => lang_driver::test_runner::TestBackend::All,
        },
        gc_stress: args.gc_stress,
        isolate: args.isolate,
        jobs: args.jobs.unwrap_or_else(|| {
            std::thread::available_parallelism()
                .map(|n| n.get())
                .unwrap_or(4)
        }),
        fail_fast: args.fail_fast,
        timeout_ms: args.timeout.unwrap_or(30_000),
        timeout_explicit: args.timeout.is_some(),
        format: match args.format {
            TestFormatArg::Pretty => lang_driver::test_runner::TestOutputFormat::Pretty,
            TestFormatArg::Compact => lang_driver::test_runner::TestOutputFormat::Compact,
            TestFormatArg::Json => lang_driver::test_runner::TestOutputFormat::Json,
        },
    };
    let run_native_once = || -> Result<ExitCode, String> {
        let targets = if explicit_ws {
            let resolved = resolve_cli_roots(
                args.path.clone().into_iter().collect(),
                None,
                ws_flags.clone(),
            )?;
            let mut all = Vec::new();
            for dir in &resolved.roots {
                all.extend(lang_driver::discover_package_only_test_targets(dir)?);
            }
            all
        } else {
            let target_path = watch_roots
                .first()
                .map_or_else(|| Path::new("."), PathBuf::as_path);
            lang_driver::discover_test_targets(target_path)?
        };
        if targets.is_empty() {
            let root = watch_roots
                .first()
                .map_or_else(|| Path::new("."), PathBuf::as_path);
            println!("no native Ril tests found under {}", root.display());
            if let Some(hint_file) = find_inline_test_case_in_src(root) {
                eprintln!(
                    "hint: `{}` defines `meta[Test::Case]`, but package discovery only scans `src/*_test.ril` (`use pkg as ...`) and `tests/*_test.ril` (`use <package_name>`); move tests there or run `ril test {}` directly",
                    hint_file.display(),
                    hint_file.display()
                );
            }
            return Ok(ExitCode::SUCCESS);
        }
        let mut stdout = std::io::stdout().lock();
        match lang_driver::test_runner::run_native_tests(
            &compiler,
            &targets,
            &run_opts,
            &mut stdout,
        ) {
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
    };
    if args.watch {
        let label = format!("test ({} root(s))", watch_roots.len());
        run_watch_loop(&watch_roots, &label, run_native_once)
    } else {
        run_native_once()
    }
}
