//! Native Ril test runner: single-compile multi-entry discovery and two-tier execution.

use std::{
    collections::{BTreeMap, HashSet, VecDeque},
    ffi::OsStr,
    fs,
    io::{BufReader, BufWriter, Write as _},
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::{
        Arc, Mutex,
        atomic::{AtomicBool, Ordering},
    },
    thread,
    time::{Duration, Instant},
};

use lang_access::tests::TestCaseDesc;
use lang_cgen_c::CEmitOptions;
use lang_cgen_js::JsEmitOptions;
use lang_cgen_native as cranelift;
use lang_cgen_py::PyEmitOptions;
use lang_mir as mir;
use lang_session::VirtualPackage;
use lang_source::{
    diag::Diagnostic,
    span::{FileId, SourceMap},
    target::{CompileTarget, NoProfile},
};
use serde::{Deserialize, Serialize};

use crate::{
    CompileOptions, Compiler, LoadedTestTarget, TestTarget,
    c::find_c_compiler,
    js::{find_node, to_node_path},
    load_test_target,
    py::find_python,
};

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum TestBackend {
    #[default]
    Jit,
    Aot,
    C,
    Js,
    Py,
    All,
}

impl TestBackend {
    fn label(self) -> &'static str {
        match self {
            Self::Jit => "jit",
            Self::Aot => "aot",
            Self::C => "c",
            Self::Js => "js",
            Self::Py => "py",
            Self::All => "all",
        }
    }

    const fn compile_target(self) -> CompileTarget {
        match self {
            Self::Jit | Self::Aot | Self::All => CompileTarget::Native,
            Self::C => CompileTarget::C,
            Self::Js => CompileTarget::JsNode,
            Self::Py => CompileTarget::Py,
        }
    }
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum TestOutputFormat {
    #[default]
    Pretty,
    Compact,
    Json,
}

#[derive(Clone, Debug)]
pub struct TestRunOptions {
    pub filters: Vec<String>,
    pub exact: bool,
    pub tags: Vec<String>,
    pub exclude_tags: Vec<String>,
    pub include_skipped: bool,
    pub pure_only: bool,
    pub list_only: bool,
    pub backend: TestBackend,
    pub gc_stress: bool,
    pub isolate: bool,
    pub jobs: usize,
    pub fail_fast: bool,
    pub timeout_ms: u64,
    pub timeout_explicit: bool,
    pub format: TestOutputFormat,
}

impl Default for TestRunOptions {
    fn default() -> Self {
        let jobs = thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(4);
        Self {
            filters: Vec::new(),
            exact: false,
            tags: Vec::new(),
            exclude_tags: Vec::new(),
            include_skipped: false,
            pure_only: false,
            list_only: false,
            backend: TestBackend::Jit,
            gc_stress: false,
            isolate: false,
            jobs,
            fail_fast: false,
            timeout_ms: 30_000,
            timeout_explicit: false,
            format: TestOutputFormat::Pretty,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum TestStatus {
    Passed,
    Failed { reason: String },
    Skipped { reason: String },
}

#[derive(Clone, Debug, Serialize)]
pub struct TestResultRecord {
    pub target: String,
    pub full_id: String,
    pub display_name: Option<String>,
    pub file: String,
    pub line: usize,
    pub is_io: bool,
    pub tags: Vec<String>,
    pub duration_ms: u64,
    #[serde(flatten)]
    pub status: TestStatus,
    #[serde(skip_serializing_if = "String::is_empty")]
    pub stdout: String,
    #[serde(skip_serializing_if = "String::is_empty")]
    pub stderr: String,
}

#[derive(Clone, Debug, Default, Serialize)]
pub struct TestSummary {
    pub total: usize,
    pub passed: usize,
    pub failed: usize,
    pub skipped: usize,
    pub duration_ms: u64,
    pub records: Vec<TestResultRecord>,
}

/// Compilation failure on a test target (reported with rich spans by CLI).
pub struct TargetCompileError {
    pub target_name: String,
    pub sources: SourceMap,
    pub disk_paths: BTreeMap<PathBuf, PathBuf>,
    pub diagnostics: Vec<Diagnostic>,
}

#[derive(Serialize)]
struct TestWorkerWireRef<'a> {
    program: &'a mir::Program,
    test_fns: &'a [mir::FunctionId],
    opt_level: crate::OptLevel,
}

#[derive(Deserialize)]
struct TestWorkerWire {
    program: mir::Program,
    test_fns: Vec<mir::FunctionId>,
    opt_level: crate::OptLevel,
}

#[derive(Debug)]
enum RawOutcome {
    Ok,
    Err(String),
    Panic(String),
    Exit(i32),
    Abort(String),
    Timeout(u64),
}

/// Entry point invoked by `lang_driver::worker_entry` for `--__test_worker`.
pub(crate) fn test_worker_entry(mut args: impl Iterator<Item = std::ffi::OsString>) -> i32 {
    let Some(wire_path) = args.next() else {
        eprintln!("missing test worker wire path");
        return 125;
    };
    let mut single_index: Option<usize> = None;
    let mut single_gc_stress = false;
    while let Some(arg) = args.next() {
        if arg == OsStr::new("--single") {
            let Some(raw) = args.next() else {
                eprintln!("missing index after --single");
                return 125;
            };
            match raw.to_string_lossy().parse::<usize>() {
                Ok(idx) => single_index = Some(idx),
                Err(_) => {
                    eprintln!("invalid test index");
                    return 125;
                }
            }
        } else if arg == OsStr::new("--gc-stress") {
            single_gc_stress = true;
        }
    }

    let file = match fs::File::open(Path::new(&wire_path)) {
        Ok(f) => f,
        Err(err) => {
            eprintln!("failed to open test worker wire: {err}");
            return 125;
        }
    };
    let wire: TestWorkerWire = match serde_json::from_reader(BufReader::new(file)) {
        Ok(w) => w,
        Err(err) => {
            eprintln!("failed to decode test worker wire: {err}");
            return 125;
        }
    };
    let session =
        match cranelift::JitTestSession::compile(&wire.program, wire.opt_level.to_backend()) {
            Ok(s) => s,
            Err(diag) => {
                eprintln!("{diag}");
                return 125;
            }
        };

    let Some(idx) = single_index else {
        eprintln!("missing --single <index> for test worker");
        return 125;
    };
    let Some(&fn_id) = wire.test_fns.get(idx) else {
        eprintln!("test index {idx} out of range");
        return 125;
    };
    match session.run(fn_id, single_gc_stress) {
        Ok(cranelift::FinishOutcome::Ok) => 0,
        Ok(cranelift::FinishOutcome::Err(msg)) => {
            eprintln!("{msg}");
            1
        }
        Ok(cranelift::FinishOutcome::Panic(msg)) => {
            eprintln!("[RT_PANIC] {msg}");
            1
        }
        Ok(cranelift::FinishOutcome::Exit(code)) => code,
        Err(diag) => {
            eprintln!("{diag}");
            125
        }
    }
}

fn matches_filters(case: &TestCaseDesc, opts: &TestRunOptions) -> bool {
    if opts.pure_only && case.is_io {
        return false;
    }
    if !opts.tags.is_empty() && !opts.tags.iter().any(|t| case.tags.contains(t)) {
        return false;
    }
    if opts.exclude_tags.iter().any(|t| case.tags.contains(t)) {
        return false;
    }
    if opts.filters.is_empty() {
        return true;
    }
    let display = case.display_name.as_deref().unwrap_or("");
    opts.filters.iter().any(|f| {
        if opts.exact {
            case.full_id == *f || display == *f
        } else {
            case.full_id.contains(f) || (!display.is_empty() && display.contains(f))
        }
    })
}

fn evaluate_outcome(case: &TestCaseDesc, outcome: RawOutcome) -> TestStatus {
    if let Some(expected_sub) = &case.should_panic {
        match outcome {
            RawOutcome::Panic(msg) => {
                if expected_sub.is_empty() || msg.contains(expected_sub.as_str()) {
                    TestStatus::Passed
                } else {
                    TestStatus::Failed {
                        reason: format!(
                            "panic message `{msg}` did not contain expected `{expected_sub}`"
                        ),
                    }
                }
            }
            RawOutcome::Ok => TestStatus::Failed {
                reason: if expected_sub.is_empty() {
                    "expected test to panic, but it completed normally".to_owned()
                } else {
                    format!(
                        "expected test to panic containing `{expected_sub}`, but it completed normally"
                    )
                },
            },
            RawOutcome::Err(msg) => TestStatus::Failed {
                reason: format!("expected test to panic, but it returned Err({msg})"),
            },
            RawOutcome::Exit(code) => TestStatus::Failed {
                reason: format!("expected test to panic, but it exited with status {code}"),
            },
            RawOutcome::Abort(detail) => TestStatus::Failed {
                reason: format!("process aborted while expecting recoverable panic: {detail}"),
            },
            RawOutcome::Timeout(ms) => TestStatus::Failed {
                reason: format!("test timed out after {ms}ms"),
            },
        }
    } else {
        match outcome {
            RawOutcome::Ok => TestStatus::Passed,
            RawOutcome::Err(msg) => TestStatus::Failed { reason: msg },
            RawOutcome::Panic(msg) => TestStatus::Failed {
                reason: format!("panicked: {msg}"),
            },
            RawOutcome::Exit(code) => TestStatus::Failed {
                reason: format!("exited unexpectedly with status {code}"),
            },
            RawOutcome::Abort(detail) => TestStatus::Failed {
                reason: format!("aborted: {detail}"),
            },
            RawOutcome::Timeout(ms) => TestStatus::Failed {
                reason: format!("timed out after {ms}ms"),
            },
        }
    }
}

fn parse_subprocess_outcome(status: std::process::ExitStatus, stderr: &str) -> RawOutcome {
    if status.success() {
        return RawOutcome::Ok;
    }
    if let Some(idx) = stderr.find("[RT_ABORT:") {
        let rest = stderr.get(idx..).unwrap_or(stderr).trim();
        return RawOutcome::Abort(rest.to_owned());
    }
    if let Some(idx) = stderr.find("[RT_PANIC]") {
        let rest = stderr.get(idx + "[RT_PANIC]".len()..).unwrap_or("").trim();
        return RawOutcome::Panic(rest.to_owned());
    }
    if let Some(idx) = stderr.find("panic: ") {
        let rest = stderr.get(idx + "panic: ".len()..).unwrap_or("").trim();
        return RawOutcome::Panic(rest.to_owned());
    }
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt as _;
        if let Some(sig) = status.signal() {
            return RawOutcome::Abort(format!("terminated by signal {sig}"));
        }
    }
    let trimmed = stderr.trim();
    if let Some(code) = status.code() {
        if code == 1 && !trimmed.is_empty() {
            return RawOutcome::Err(trimmed.to_owned());
        }
        return RawOutcome::Exit(code);
    }
    RawOutcome::Abort(trimmed.to_owned())
}

fn run_command_with_timeout(
    mut cmd: Command,
    timeout_ms: u64,
) -> (RawOutcome, String, String, u64) {
    let start = Instant::now();
    cmd.stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut child = match cmd.spawn() {
        Ok(c) => c,
        Err(err) => {
            return (
                RawOutcome::Err(format!("failed to spawn test process: {err}")),
                String::new(),
                String::new(),
                0,
            );
        }
    };
    let out_pipe = child.stdout.take();
    let err_pipe = child.stderr.take();
    let out_handle = thread::spawn(move || {
        let mut buf = Vec::new();
        if let Some(mut r) = out_pipe {
            let _ = std::io::Read::read_to_end(&mut r, &mut buf);
        }
        String::from_utf8_lossy(&buf).into_owned()
    });
    let err_handle = thread::spawn(move || {
        let mut buf = Vec::new();
        if let Some(mut r) = err_pipe {
            let _ = std::io::Read::read_to_end(&mut r, &mut buf);
        }
        String::from_utf8_lossy(&buf).into_owned()
    });

    let deadline = Instant::now() + Duration::from_millis(timeout_ms);
    let outcome = loop {
        match child.try_wait() {
            Ok(Some(status)) => {
                let stdout = out_handle.join().unwrap_or_default();
                let stderr = err_handle.join().unwrap_or_default();
                let elapsed = u64::try_from(start.elapsed().as_millis()).unwrap_or(u64::MAX);
                return (
                    parse_subprocess_outcome(status, &stderr),
                    stdout,
                    stderr,
                    elapsed,
                );
            }
            Ok(None) => {
                if Instant::now() >= deadline {
                    let _ = child.kill();
                    let _ = child.wait();
                    break RawOutcome::Timeout(timeout_ms);
                }
                thread::sleep(Duration::from_millis(2));
            }
            Err(err) => {
                let _ = child.kill();
                let _ = child.wait();
                break RawOutcome::Err(format!("wait failed: {err}"));
            }
        }
    };
    let stdout = out_handle.join().unwrap_or_default();
    let stderr = err_handle.join().unwrap_or_default();
    let elapsed = u64::try_from(start.elapsed().as_millis()).unwrap_or(u64::MAX);
    (outcome, stdout, stderr, elapsed)
}

fn build_temp_test_binary(
    compiler: &Compiler,
    package: &VirtualPackage,
    program: &mir::Program,
    opt_level: cranelift::OptLevel,
) -> Result<(tempfile::TempDir, PathBuf), Vec<Diagnostic>> {
    let object = cranelift::object_with_opt(program, opt_level).map_err(|d| vec![d])?;
    let tmp_dir = tempfile::tempdir().map_err(|e| vec![Diagnostic::unsupported(e.to_string())])?;
    let exe_name = if cfg!(windows) {
        "test_bin.exe"
    } else {
        "test_bin"
    };
    let test_bin = tmp_dir.path().join(exe_name);
    let use_core_rt = cranelift::program_uses_core_runtime(program);
    let link_opts = crate::native::NativeLinkOptions::default();
    let mut links = Vec::new();
    let mut extra_ldflags = Vec::new();
    let _ffi_tmp = if lang_cgen_c::ffi::has_c_foreign_fns(program) {
        let (ftmp, extra_objs, lib_flags) = crate::native::compile_native_decl_c_objects(
            package,
            program,
            use_core_rt,
            None,
            &link_opts,
            false,
            compiler.cache().and_then(|c| c.disk_dir()),
        )?;
        links.extend(extra_objs);
        extra_ldflags.extend(lib_flags);
        Some(ftmp)
    } else {
        None
    };
    let effective_opts = crate::native::NativeLinkOptions {
        ldflags: &extra_ldflags,
        ..link_opts
    };
    crate::native::link_objects_with_options(
        &[object],
        &links,
        &test_bin,
        use_core_rt,
        None,
        &effective_opts,
    )?;
    Ok((tmp_dir, test_bin))
}

fn case_file_and_line(
    typed: &lang_ty::TypedProgram,
    disk_paths: &BTreeMap<PathBuf, PathBuf>,
    case: &TestCaseDesc,
) -> (String, usize) {
    let file = typed.hir.file(case.file);
    let display = disk_paths
        .get(&file.path)
        .unwrap_or(&file.path)
        .display()
        .to_string();
    let line = file
        .source()
        .text()
        .get(..case.span.start)
        .map_or(1, |prefix| {
            prefix.bytes().filter(|&b| b == b'\n').count() + 1
        });
    (display, line)
}

/// Executes all discovered native Ril test targets using the two-tier engine.
pub fn run_native_tests(
    compiler: &Compiler,
    targets: &[TestTarget],
    options: &TestRunOptions,
    writer: &mut impl std::io::Write,
) -> Result<TestSummary, Vec<TargetCompileError>> {
    let suite_start = Instant::now();
    let mut summary = TestSummary::default();
    let mut compile_errors = Vec::new();
    let mut stop_now = false;

    if options.format == TestOutputFormat::Json {
        let _ = writeln!(
            writer,
            "{{\"event\":\"suite_start\",\"targets\":{}}}",
            targets.len()
        );
    }

    type PreparedOk = (
        LoadedTestTarget,
        Arc<lang_ty::TypedProgram>,
        Arc<lang_access::Analysis>,
        Vec<TestCaseDesc>,
    );
    type PreparedRes = Result<PreparedOk, Box<TargetCompileError>>;
    type PreparedSlot = std::sync::Mutex<Option<PreparedRes>>;

    let prepare_target = |target: &TestTarget| -> PreparedRes {
        let mut loaded = load_test_target(target).map_err(|msg| {
            Box::new(TargetCompileError {
                target_name: target.name.clone(),
                sources: SourceMap::default(),
                disk_paths: BTreeMap::new(),
                diagnostics: vec![Diagnostic::unsupported(msg)],
            })
        })?;
        loaded.package.target = options.backend.compile_target();
        let (typed, analysis) = match compiler.analyze_arc(&loaded.package) {
            Ok((typed, analysis, _, _)) => (typed, analysis),
            Err(diagnostics) => {
                let prepared = crate::prepare_inputs(&loaded.package, compiler.cache());
                return Err(Box::new(TargetCompileError {
                    target_name: target.name.clone(),
                    sources: prepared.sources,
                    disk_paths: loaded.disk_paths,
                    diagnostics,
                }));
            }
        };
        let only_files: HashSet<FileId> = loaded
            .test_logical_paths
            .iter()
            .map(|p| FileId::from_path(p))
            .collect();
        let (all_tests, test_diags) =
            lang_access::tests::discover_tests(&typed, &analysis, Some(&only_files));
        if !test_diags.is_empty() {
            let prepared = crate::prepare_inputs(&loaded.package, compiler.cache());
            return Err(Box::new(TargetCompileError {
                target_name: target.name.clone(),
                sources: prepared.sources,
                disk_paths: loaded.disk_paths,
                diagnostics: test_diags,
            }));
        }
        Ok((loaded, typed, analysis, all_tests))
    };

    let prepared_targets: Vec<PreparedRes> = if targets.len() > 1 && options.jobs > 1 {
        let workers = options.jobs.clamp(1, targets.len());
        let cursor = std::sync::atomic::AtomicUsize::new(0);
        let slots: Vec<PreparedSlot> = (0..targets.len())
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
                            let Some(target) = targets.get(idx) else {
                                break;
                            };
                            let res = prepare_target(target);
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
        targets.iter().map(prepare_target).collect()
    };

    for (target, prepared_res) in targets.iter().zip(prepared_targets) {
        if stop_now {
            break;
        }
        let (loaded, typed, analysis, all_tests) = match prepared_res {
            Ok(v) => v,
            Err(err) => {
                compile_errors.push(*err);
                continue;
            }
        };

        let selected: Vec<&TestCaseDesc> = all_tests
            .iter()
            .filter(|case| matches_filters(case, options))
            .collect();

        if options.list_only {
            for case in selected {
                let (file, line) = case_file_and_line(&typed, &loaded.disk_paths, case);
                if options.format == TestOutputFormat::Json {
                    let _ = writeln!(
                        writer,
                        "{}",
                        serde_json::json!({
                            "event": "test_listed",
                            "target": target.name,
                            "full_id": case.full_id,
                            "display_name": case.display_name,
                            "file": file,
                            "line": line,
                            "is_io": case.is_io,
                            "tags": case.tags,
                            "skipped": case.skip_reason.is_some(),
                        })
                    );
                } else {
                    let suffix = if case.skip_reason.is_some() {
                        " [skipped]"
                    } else if case.is_io {
                        " [@io]"
                    } else {
                        ""
                    };
                    let _ = writeln!(writer, "{} :: {}{}", target.name, case.full_id, suffix);
                }
                summary.total += 1;
            }
            continue;
        }

        let mut runnable: Vec<&TestCaseDesc> = Vec::new();
        let mut skipped_records: Vec<TestResultRecord> = Vec::new();
        for case in selected {
            if let Some(reason) = &case.skip_reason
                && !options.include_skipped
            {
                let (file, line) = case_file_and_line(&typed, &loaded.disk_paths, case);
                skipped_records.push(TestResultRecord {
                    target: target.name.clone(),
                    full_id: case.full_id.clone(),
                    display_name: case.display_name.clone(),
                    file,
                    line,
                    is_io: case.is_io,
                    tags: case.tags.clone(),
                    duration_ms: 0,
                    status: TestStatus::Skipped {
                        reason: reason.clone(),
                    },
                    stdout: String::new(),
                    stderr: String::new(),
                });
            } else {
                runnable.push(case);
            }
        }

        if runnable.is_empty() {
            for rec in skipped_records {
                emit_record(writer, &rec, options.format);
                summary.total += 1;
                summary.skipped += 1;
                summary.records.push(rec);
            }
            continue;
        }

        let target_backend = match target.test_config.backend.as_deref() {
            Some("aot") if options.backend == TestBackend::Jit => TestBackend::Aot,
            _ => options.backend,
        };
        let target_gc_stress = options.gc_stress || target.test_config.gc_stress.unwrap_or(false);
        let default_timeout = target.test_config.timeout_ms.unwrap_or(options.timeout_ms);
        let timeout_explicit = options.timeout_explicit || target.test_config.timeout_ms.is_some();
        let backend_opt = compiler.options().opt_level.to_backend();

        let backends_to_run: Vec<TestBackend> = match target_backend {
            TestBackend::All => vec![
                TestBackend::Jit,
                TestBackend::Aot,
                TestBackend::Js,
                TestBackend::Py,
                TestBackend::C,
            ],
            other => vec![other],
        };
        let multi_backend = backends_to_run.len() > 1;

        for rec in skipped_records {
            emit_record(writer, &rec, options.format);
            summary.total += 1;
            summary.skipped += 1;
            summary.records.push(rec);
        }

        for backend in backends_to_run {
            if stop_now {
                break;
            }
            let display_target = if multi_backend {
                format!("{} [{}]", target.name, backend.label())
            } else {
                target.name.clone()
            };
            let target_records = match run_backend_for_target(
                compiler,
                &display_target,
                &loaded,
                &typed,
                &analysis,
                &runnable,
                backend,
                backend_opt,
                target_gc_stress,
                default_timeout,
                timeout_explicit,
                options.isolate,
                options.jobs,
                options.fail_fast,
            ) {
                Ok(recs) => recs,
                Err(diags) => {
                    let prepared = crate::prepare_inputs(&loaded.package, compiler.cache());
                    compile_errors.push(TargetCompileError {
                        target_name: display_target,
                        sources: prepared.sources,
                        disk_paths: loaded.disk_paths.clone(),
                        diagnostics: diags,
                    });
                    continue;
                }
            };

            for rec in target_records {
                emit_record(writer, &rec, options.format);
                summary.total += 1;
                match &rec.status {
                    TestStatus::Passed => summary.passed += 1,
                    TestStatus::Failed { .. } => {
                        summary.failed += 1;
                        if options.fail_fast {
                            stop_now = true;
                        }
                    }
                    TestStatus::Skipped { .. } => summary.skipped += 1,
                }
                summary.records.push(rec);
            }
        }
    }

    summary.duration_ms = u64::try_from(suite_start.elapsed().as_millis()).unwrap_or(u64::MAX);

    if !compile_errors.is_empty() {
        return Err(compile_errors);
    }

    if !options.list_only {
        emit_summary(writer, &summary, options.format);
    }
    Ok(summary)
}

// Python parses a main script afresh for every worker. Compile the suite
// once so isolated tests only load its bytecode. Keep it beside the source
// for relative FFI imports and remove both with the target's temporary dir.
fn compile_python_tests(bin: &str, source: &Path) -> Result<PathBuf, Vec<Diagnostic>> {
    let bytecode = source.with_extension("pyc");
    let compiled = Command::new(bin)
        .args([
            "-I",
            "-c",
            "import py_compile, sys\npy_compile.compile(sys.argv[1], sys.argv[2], doraise=True)",
        ])
        .arg(source)
        .arg(&bytecode)
        .output()
        .map_err(|e| {
            vec![Diagnostic::unsupported(format!(
                "compile Python tests: {e}"
            ))]
        })?;
    if !compiled.status.success() {
        return Err(vec![Diagnostic::unsupported(format!(
            "cannot compile Python tests ({}): {}",
            compiled.status,
            String::from_utf8_lossy(&compiled.stderr).trim(),
        ))]);
    }
    Ok(bytecode)
}

#[allow(clippy::too_many_arguments)]
fn run_backend_for_target(
    compiler: &Compiler,
    target_name: &str,
    loaded: &LoadedTestTarget,
    typed: &lang_ty::TypedProgram,
    analysis: &lang_access::Analysis,
    runnable: &[&TestCaseDesc],
    backend: TestBackend,
    backend_opt: cranelift::OptLevel,
    target_gc_stress: bool,
    default_timeout: u64,
    timeout_explicit: bool,
    force_isolate: bool,
    jobs: usize,
    fail_fast: bool,
) -> Result<Vec<TestResultRecord>, Vec<Diagnostic>> {
    let desired_target = backend.compile_target();
    let mut target_skipped_records: Vec<TestResultRecord> = Vec::new();
    let reanalyzed: Option<(
        Arc<lang_ty::TypedProgram>,
        Arc<lang_access::Analysis>,
        Vec<TestCaseDesc>,
    )> = if typed.hir.target == desired_target {
        None
    } else {
        let mut pkg = loaded.package.clone();
        pkg.target = desired_target;
        let (re_typed, re_analysis, _, _) = compiler.analyze_arc(&pkg)?;
        let only_files: HashSet<FileId> = loaded
            .test_logical_paths
            .iter()
            .map(|p| FileId::from_path(p))
            .collect();
        let (all_re_tests, test_diags) =
            lang_access::tests::discover_tests(&re_typed, &re_analysis, Some(&only_files));
        if !test_diags.is_empty() {
            return Err(test_diags);
        }
        let by_id: BTreeMap<&str, &TestCaseDesc> = all_re_tests
            .iter()
            .map(|c| (c.full_id.as_str(), c))
            .collect();
        let mut matched: Vec<TestCaseDesc> = Vec::new();
        for c in runnable {
            if let Some(found) = by_id.get(c.full_id.as_str()) {
                if let Some(reason) = &found.skip_reason {
                    let (file, line) = case_file_and_line(&re_typed, &loaded.disk_paths, found);
                    target_skipped_records.push(TestResultRecord {
                        target: target_name.to_owned(),
                        full_id: found.full_id.clone(),
                        display_name: found.display_name.clone(),
                        file,
                        line,
                        is_io: found.is_io,
                        tags: found.tags.clone(),
                        duration_ms: 0,
                        status: TestStatus::Skipped {
                            reason: reason.clone(),
                        },
                        stdout: String::new(),
                        stderr: String::new(),
                    });
                } else {
                    matched.push((*found).clone());
                }
            }
        }
        Some((re_typed, re_analysis, matched))
    };
    let (typed, analysis, runnable_owned): (
        &lang_ty::TypedProgram,
        &lang_access::Analysis,
        Option<Vec<&TestCaseDesc>>,
    ) = match &reanalyzed {
        Some((re_typed, re_analysis, matched)) => (
            re_typed.as_ref(),
            re_analysis.as_ref(),
            Some(matched.iter().collect()),
        ),
        None => (typed, analysis, None),
    };
    let runnable: &[&TestCaseDesc] = runnable_owned.as_deref().unwrap_or(runnable);
    if runnable.is_empty() {
        return Ok(target_skipped_records);
    }
    let mut records = match backend {
        TestBackend::Jit | TestBackend::Aot => {
            let runnable_defs: Vec<lang_hir::DefinitionId> =
                runnable.iter().map(|c| c.def_id).collect();
            let lowered = mir::lower_tests_for_target(
                typed,
                &runnable_defs,
                CompileTarget::Native,
                compiler.lower_options_for(loaded.package.no, analysis),
            )
            .map_err(|d| vec![d])?;
            let needs_aot_for_ffi = lang_cgen_c::ffi::has_c_foreign_fns(&lowered.program);
            if backend == TestBackend::Aot || needs_aot_for_ffi {
                let (_tmp_dir, test_bin) = build_temp_test_binary(
                    compiler,
                    &loaded.package,
                    &lowered.program,
                    backend_opt,
                )?;
                let all_indices: Vec<usize> = (0..runnable.len()).collect();
                Ok(execute_aot_indices(
                    target_name,
                    typed,
                    &loaded.disk_paths,
                    runnable,
                    &all_indices,
                    &test_bin,
                    target_gc_stress,
                    default_timeout,
                    jobs,
                    fail_fast,
                ))
            } else {
                execute_jit_two_tier(
                    compiler,
                    target_name,
                    loaded,
                    typed,
                    &lowered,
                    runnable,
                    compiler.options(),
                    backend_opt,
                    target_gc_stress,
                    default_timeout,
                    timeout_explicit,
                    force_isolate,
                    jobs,
                    fail_fast,
                )
            }
        }
        TestBackend::Js => {
            let Some((node_bin, use_wslpath)) = find_node() else {
                return Err(vec![Diagnostic::unsupported(
                    "`--backend js` requires `node` in PATH",
                )]);
            };
            let runnable_defs: Vec<lang_hir::DefinitionId> =
                runnable.iter().map(|c| c.def_id).collect();
            let lowered = mir::lower_tests_for_target(
                typed,
                &runnable_defs,
                CompileTarget::JsNode,
                compiler.lower_options_for(loaded.package.no, analysis),
            )
            .map_err(|d| vec![d])?;
            let tmp_dir =
                tempfile::tempdir().map_err(|e| vec![Diagnostic::unsupported(e.to_string())])?;
            let js_out = lang_cgen_js::emit(
                &lowered.program,
                &JsEmitOptions {
                    is_executable: true,
                    emit_source_map: false,
                    emit_dts: false,
                    inline_runtime: true,
                    output_file_name: "test_suite.mjs".to_owned(),
                    test_batch: true,
                    ..JsEmitOptions::default()
                },
            )
            .map_err(|d| vec![d])?;
            let js_path = tmp_dir.path().join("test_suite.mjs");
            fs::write(&js_path, &js_out.js)
                .map_err(|e| vec![Diagnostic::unsupported(format!("write test js: {e}"))])?;
            let node_script = to_node_path(&js_path, use_wslpath);
            let batch_out_path = tmp_dir.path().join("batch_results.tsv");
            let _ = fs::write(&batch_out_path, b"");
            let node_batch_out = to_node_path(&batch_out_path, use_wslpath);
            Ok(execute_batched_subprocess_indices(
                target_name,
                typed,
                &loaded.disk_paths,
                runnable,
                lowered.program.statics.is_empty(),
                default_timeout,
                timeout_explicit,
                force_isolate,
                jobs,
                fail_fast,
                &batch_out_path,
                |batch_csv, ff| {
                    let mut cmd = Command::new(&node_bin);
                    cmd.arg(&node_script)
                        .env("__TEST_BATCH", batch_csv)
                        .env("__TEST_BATCH_OUT", &node_batch_out)
                        .env("__TEST_FAIL_FAST", if ff { "1" } else { "0" });
                    if use_wslpath {
                        append_wslenv(
                            &mut cmd,
                            &["__TEST_BATCH", "__TEST_BATCH_OUT", "__TEST_FAIL_FAST"],
                        );
                    }
                    cmd
                },
                |idx, _| {
                    let mut cmd = Command::new(&node_bin);
                    cmd.arg(&node_script).env("__TEST_INDEX", idx.to_string());
                    if use_wslpath {
                        append_wslenv(&mut cmd, &["__TEST_INDEX"]);
                    }
                    cmd
                },
            ))
        }
        TestBackend::Py => {
            let Some(py_bin) = find_python() else {
                return Err(vec![Diagnostic::unsupported(
                    "`--backend py` requires `python3` in PATH",
                )]);
            };
            let runnable_defs: Vec<lang_hir::DefinitionId> =
                runnable.iter().map(|c| c.def_id).collect();
            let lowered = mir::lower_tests_for_target(
                typed,
                &runnable_defs,
                CompileTarget::Py,
                compiler.lower_options_for(loaded.package.no, analysis),
            )
            .map_err(|d| vec![d])?;
            let tmp_dir =
                tempfile::tempdir().map_err(|e| vec![Diagnostic::unsupported(e.to_string())])?;
            let py_out = lang_cgen_py::emit(
                &lowered.program,
                &PyEmitOptions {
                    is_executable: true,
                    emit_pyi: false,
                    output_file_name: "test_suite.py".to_owned(),
                    test_batch: true,
                },
            )
            .map_err(|d| vec![d])?;
            let py_path = tmp_dir.path().join("test_suite.py");
            fs::write(&py_path, &py_out.py)
                .map_err(|e| vec![Diagnostic::unsupported(format!("write test py: {e}"))])?;
            let entry = if runnable.len() > 1 {
                compile_python_tests(&py_bin, &py_path)?
            } else {
                py_path
            };
            let batch_out_path = tmp_dir.path().join("batch_results.tsv");
            let _ = fs::write(&batch_out_path, b"");
            Ok(execute_batched_subprocess_indices(
                target_name,
                typed,
                &loaded.disk_paths,
                runnable,
                lowered.program.statics.is_empty(),
                default_timeout,
                timeout_explicit,
                force_isolate,
                jobs,
                fail_fast,
                &batch_out_path,
                |batch_csv, ff| {
                    let mut cmd = Command::new(&py_bin);
                    cmd.arg(&entry)
                        .env("__TEST_BATCH", batch_csv)
                        .env("__TEST_BATCH_OUT", &batch_out_path)
                        .env("__TEST_FAIL_FAST", if ff { "1" } else { "0" });
                    cmd
                },
                |idx, _| {
                    let mut cmd = Command::new(&py_bin);
                    cmd.arg(&entry).env("__TEST_INDEX", idx.to_string());
                    cmd
                },
            ))
        }
        TestBackend::C => {
            let mut results: Vec<Option<TestResultRecord>> = vec![None; runnable.len()];
            let mut nogc_cases: Vec<(usize, &TestCaseDesc)> = Vec::new();
            for (idx, case) in runnable.iter().enumerate() {
                if case.may_gc {
                    let (file, line) = case_file_and_line(typed, &loaded.disk_paths, case);
                    if let Some(slot) = results.get_mut(idx) {
                        *slot = Some(TestResultRecord {
                            target: target_name.to_owned(),
                            full_id: case.full_id.clone(),
                            display_name: case.display_name.clone(),
                            file,
                            line,
                            is_io: case.is_io,
                            tags: case.tags.clone(),
                            duration_ms: 0,
                            status: TestStatus::Skipped {
                                reason: "requires GC (unsupported on C11 backend)".to_owned(),
                            },
                            stdout: String::new(),
                            stderr: String::new(),
                        });
                    }
                } else {
                    nogc_cases.push((idx, *case));
                }
            }
            if nogc_cases.is_empty() {
                let mut out: Vec<TestResultRecord> = results.into_iter().flatten().collect();
                out.extend(target_skipped_records);
                return Ok(out);
            }
            let Some(cc) = find_c_compiler(None) else {
                return Err(vec![Diagnostic::unsupported(
                    "`--backend c` requires a C11 compiler (`cc`/`gcc`/`clang`) in PATH",
                )]);
            };
            let nogc_defs: Vec<lang_hir::DefinitionId> =
                nogc_cases.iter().map(|(_, c)| c.def_id).collect();
            let nogc_profile = loaded.package.no.union(NoProfile::NOGC);
            let lowered = mir::lower_tests_for_target(
                typed,
                &nogc_defs,
                CompileTarget::C,
                compiler.lower_options_for(nogc_profile, analysis),
            )
            .map_err(|d| vec![d])?;
            let tmp_dir =
                tempfile::tempdir().map_err(|e| vec![Diagnostic::unsupported(e.to_string())])?;
            let c_out = lang_cgen_c::emit(
                &lowered.program,
                &CEmitOptions {
                    is_executable: true,
                    emit_header: false,
                    inline_runtime: false,
                    freestanding: false,
                    module_stem: "test_suite".to_owned(),
                },
            )
            .map_err(|d| vec![d])?;
            let c_path = tmp_dir.path().join("test_suite.c");
            fs::write(&c_path, &c_out.c_source)
                .map_err(|e| vec![Diagnostic::unsupported(format!("write test C: {e}"))])?;
            if let Some(rt_h) = &c_out.runtime_header {
                fs::write(tmp_dir.path().join("ril_core_rt.h"), rt_h).map_err(|e| {
                    vec![Diagnostic::unsupported(format!("write ril_core_rt.h: {e}"))]
                })?;
            }
            for (name, content) in &c_out.decl_headers {
                fs::write(tmp_dir.path().join(name), content).map_err(|e| {
                    vec![Diagnostic::unsupported(format!(
                        "write C decl header `{name}`: {e}"
                    ))]
                })?;
            }
            let staged = crate::ffi_c::stage_c_plan(
                &loaded.package,
                &lowered.program,
                tmp_dir.path(),
                None,
                &c_out.decl_headers,
                "test_suite",
            )?;
            let mut vendor_objs = Vec::with_capacity(staged.vendor_units.len());
            for (idx, unit) in staged.vendor_units.iter().enumerate() {
                let obj = tmp_dir.path().join(format!("vendor_{idx}.o"));
                let mut vcmd = Command::new(&cc);
                vcmd.arg("-O1").arg("-c").arg("-I").arg(tmp_dir.path());
                if !cfg!(target_os = "windows") {
                    vcmd.arg("-fPIC");
                }
                for inc in &unit.include_dirs {
                    vcmd.arg("-I").arg(inc);
                }
                for def in &unit.defines {
                    vcmd.arg(format!("-D{def}"));
                }
                vcmd.args(&unit.cflags);
                vcmd.arg(&unit.source).arg("-o").arg(&obj);
                let vout = vcmd
                    .output()
                    .map_err(|e| vec![Diagnostic::unsupported(format!("spawn {cc}: {e}"))])?;
                if !vout.status.success() {
                    return Err(vec![Diagnostic::unsupported(format!(
                        "C11 vendor compile failed for `{}`:\n{}",
                        unit.source.display(),
                        String::from_utf8_lossy(&vout.stderr)
                    ))]);
                }
                vendor_objs.push(obj);
            }
            let exe_path = tmp_dir
                .path()
                .join(format!("test_suite{}", std::env::consts::EXE_SUFFIX));
            let mut build = Command::new(&cc);
            build
                .arg("-std=c11")
                .arg("-O1")
                .arg("-I")
                .arg(tmp_dir.path());
            for unit in &staged.vendor_units {
                for inc in &unit.include_dirs {
                    build.arg("-I").arg(inc);
                }
            }
            build.arg(&c_path);
            for ffi_c in &staged.companion_files {
                build.arg(ffi_c);
            }
            for obj in &vendor_objs {
                build.arg(obj);
            }
            build.arg("-o").arg(&exe_path);
            if !cfg!(target_os = "windows") {
                build.arg("-lm").arg("-lpthread");
            }
            for lib in &staged.libs {
                build.arg(format!("-l{lib}"));
            }
            let build_out = build
                .output()
                .map_err(|e| vec![Diagnostic::unsupported(format!("spawn {cc}: {e}"))])?;
            if !build_out.status.success() {
                return Err(vec![Diagnostic::unsupported(format!(
                    "C11 test suite compile failed:\n{}",
                    String::from_utf8_lossy(&build_out.stderr)
                ))]);
            }
            let nogc_refs: Vec<&TestCaseDesc> = nogc_cases.iter().map(|(_, c)| *c).collect();
            let sub_indices: Vec<usize> = (0..nogc_refs.len()).collect();
            let sub_records = execute_subprocess_indices(
                target_name,
                typed,
                &loaded.disk_paths,
                &nogc_refs,
                &sub_indices,
                default_timeout,
                jobs,
                fail_fast,
                |sub_idx, _| {
                    let mut cmd = Command::new(&exe_path);
                    cmd.env("__TEST_INDEX", sub_idx.to_string());
                    cmd
                },
            );
            for ((orig_idx, _), rec) in nogc_cases.into_iter().zip(sub_records) {
                if let Some(slot) = results.get_mut(orig_idx) {
                    *slot = Some(rec);
                }
            }
            Ok(results.into_iter().flatten().collect())
        }
        TestBackend::All => unreachable!("TestBackend::All is expanded by caller"),
    }?;
    records.extend(target_skipped_records);
    Ok(records)
}

fn append_wslenv(cmd: &mut Command, vars: &[&str]) {
    let mut parts: Vec<String> = std::env::var("WSLENV")
        .unwrap_or_default()
        .split(':')
        .filter(|entry| !entry.is_empty())
        .map(ToOwned::to_owned)
        .collect();
    for &var in vars {
        if !parts.iter().any(|existing| existing == var) {
            parts.push(var.to_owned());
        }
    }
    cmd.env("WSLENV", parts.join(":"));
}

#[allow(clippy::too_many_arguments)]
fn execute_batched_subprocess_indices<B, F>(
    target_name: &str,
    typed: &lang_ty::TypedProgram,
    disk_paths: &BTreeMap<PathBuf, PathBuf>,
    runnable: &[&TestCaseDesc],
    statics_empty: bool,
    default_timeout: u64,
    timeout_explicit: bool,
    force_isolate: bool,
    jobs: usize,
    fail_fast: bool,
    batch_out_path: &Path,
    make_batch_cmd: B,
    make_single_cmd: F,
) -> Vec<TestResultRecord>
where
    B: Fn(&str, bool) -> Command,
    F: Fn(usize, &TestCaseDesc) -> Command + Sync,
{
    let mut batch_indices = Vec::new();
    let mut isolated_indices = Vec::new();
    for (idx, case) in runnable.iter().enumerate() {
        if !force_isolate
            && statics_empty
            && !case.is_io
            && !case.may_abort
            && !case.may_diverge
            && case.should_panic.is_none()
            && case.timeout_ms.is_none()
            && !timeout_explicit
        {
            batch_indices.push(idx);
        } else {
            isolated_indices.push(idx);
        }
    }

    if batch_indices.len() <= 1 {
        let all_indices: Vec<usize> = (0..runnable.len()).collect();
        return execute_subprocess_indices(
            target_name,
            typed,
            disk_paths,
            runnable,
            &all_indices,
            default_timeout,
            jobs,
            fail_fast,
            make_single_cmd,
        );
    }

    let meta: Vec<(String, usize)> = runnable
        .iter()
        .map(|c| case_file_and_line(typed, disk_paths, c))
        .collect();
    let mut results: Vec<Option<TestResultRecord>> = vec![None; runnable.len()];
    let mut batch_recorded: BTreeMap<usize, (bool, u64)> = BTreeMap::new();

    let batch_csv = batch_indices
        .iter()
        .map(usize::to_string)
        .collect::<Vec<_>>()
        .join(",");
    let batch_timeout = default_timeout
        .saturating_mul(batch_indices.len().min(8) as u64)
        .max(default_timeout);
    let _ = run_command_with_timeout(make_batch_cmd(&batch_csv, fail_fast), batch_timeout);
    if let Ok(text) = fs::read_to_string(batch_out_path) {
        for line in text.lines() {
            let mut cols = line.split('\t');
            let Some(raw_idx) = cols.next() else { continue };
            let Some(status_col) = cols.next() else {
                continue;
            };
            let Some(raw_ms) = cols.next() else { continue };
            let Ok(idx) = raw_idx.parse::<usize>() else {
                continue;
            };
            let ms = raw_ms.parse::<u64>().unwrap_or(0);
            batch_recorded.insert(idx, (status_col == "PASS", ms));
        }
    }

    let mut batch_saw_fail = false;
    let mut fallback_indices = Vec::new();
    for &idx in &batch_indices {
        match batch_recorded.get(&idx).copied() {
            Some((true, duration_ms)) => {
                if let Some(case) = runnable.get(idx) {
                    let (file, line) = meta.get(idx).cloned().unwrap_or_default();
                    if let Some(slot) = results.get_mut(idx) {
                        *slot = Some(TestResultRecord {
                            target: target_name.to_owned(),
                            full_id: case.full_id.clone(),
                            display_name: case.display_name.clone(),
                            file,
                            line,
                            is_io: case.is_io,
                            tags: case.tags.clone(),
                            duration_ms,
                            status: TestStatus::Passed,
                            stdout: String::new(),
                            stderr: String::new(),
                        });
                    }
                }
            }
            Some((false, _)) => {
                batch_saw_fail = true;
                fallback_indices.push(idx);
            }
            None => {
                if !(fail_fast && batch_saw_fail) {
                    fallback_indices.push(idx);
                }
            }
        }
    }

    if !(fail_fast && batch_saw_fail) {
        fallback_indices.extend(isolated_indices);
    }
    fallback_indices.sort_unstable();
    if !fallback_indices.is_empty() {
        let fallback_recs = execute_subprocess_indices(
            target_name,
            typed,
            disk_paths,
            runnable,
            &fallback_indices,
            default_timeout,
            jobs,
            fail_fast,
            make_single_cmd,
        );
        let id_to_idx: BTreeMap<&str, usize> = runnable
            .iter()
            .enumerate()
            .map(|(idx, c)| (c.full_id.as_str(), idx))
            .collect();
        for rec in fallback_recs {
            if let Some(&idx) = id_to_idx.get(rec.full_id.as_str())
                && let Some(slot) = results.get_mut(idx)
            {
                *slot = Some(rec);
            }
        }
    }

    results.into_iter().flatten().collect()
}

#[allow(clippy::too_many_arguments)]
fn execute_subprocess_indices<F>(
    target_name: &str,
    typed: &lang_ty::TypedProgram,
    disk_paths: &BTreeMap<PathBuf, PathBuf>,
    runnable: &[&TestCaseDesc],
    indices: &[usize],
    default_timeout: u64,
    jobs: usize,
    fail_fast: bool,
    make_cmd: F,
) -> Vec<TestResultRecord>
where
    F: Fn(usize, &TestCaseDesc) -> Command + Sync,
{
    let workers = jobs.max(1).min(indices.len().max(1));
    let queue = Arc::new(Mutex::new(
        indices.iter().copied().collect::<VecDeque<usize>>(),
    ));
    let results: Arc<Mutex<Vec<Option<TestResultRecord>>>> =
        Arc::new(Mutex::new(vec![None; runnable.len()]));
    let failed_flag = Arc::new(AtomicBool::new(false));

    let meta: Vec<(String, usize)> = runnable
        .iter()
        .map(|c| case_file_and_line(typed, disk_paths, c))
        .collect();

    thread::scope(|scope| {
        for _ in 0..workers {
            let queue = Arc::clone(&queue);
            let results = Arc::clone(&results);
            let failed_flag = Arc::clone(&failed_flag);
            let meta = &meta;
            let make_cmd = &make_cmd;
            scope.spawn(move || {
                loop {
                    if fail_fast && failed_flag.load(Ordering::Relaxed) {
                        break;
                    }
                    let next_idx = queue.lock().ok().and_then(|mut q| q.pop_front());
                    let Some(idx) = next_idx else { break };
                    let Some(case) = runnable.get(idx) else {
                        continue;
                    };
                    let cmd = make_cmd(idx, case);
                    let timeout = case.timeout_ms.unwrap_or(default_timeout);
                    let (raw, stdout, stderr, duration_ms) = run_command_with_timeout(cmd, timeout);
                    let status = evaluate_outcome(case, raw);
                    if matches!(status, TestStatus::Failed { .. }) {
                        failed_flag.store(true, Ordering::Relaxed);
                    }
                    let (file, line) = meta.get(idx).cloned().unwrap_or_default();
                    let rec = TestResultRecord {
                        target: target_name.to_owned(),
                        full_id: case.full_id.clone(),
                        display_name: case.display_name.clone(),
                        file,
                        line,
                        is_io: case.is_io,
                        tags: case.tags.clone(),
                        duration_ms,
                        status,
                        stdout,
                        stderr,
                    };
                    if let Ok(mut guard) = results.lock()
                        && let Some(slot) = guard.get_mut(idx)
                    {
                        *slot = Some(rec);
                    }
                }
            });
        }
    });

    results
        .lock()
        .map(|mut g| g.drain(..).flatten().collect())
        .unwrap_or_default()
}

#[allow(clippy::too_many_arguments)]
fn execute_aot_indices(
    target_name: &str,
    typed: &lang_ty::TypedProgram,
    disk_paths: &BTreeMap<PathBuf, PathBuf>,
    runnable: &[&TestCaseDesc],
    indices: &[usize],
    test_bin: &Path,
    global_gc_stress: bool,
    default_timeout: u64,
    jobs: usize,
    fail_fast: bool,
) -> Vec<TestResultRecord> {
    execute_subprocess_indices(
        target_name,
        typed,
        disk_paths,
        runnable,
        indices,
        default_timeout,
        jobs,
        fail_fast,
        |idx, case| {
            let mut cmd = Command::new(test_bin);
            cmd.env("__TEST_INDEX", idx.to_string());
            if global_gc_stress || case.gc_stress {
                cmd.env("RIL_GC_STRESS", "1");
            }
            cmd
        },
    )
}

#[allow(clippy::too_many_arguments)]
fn execute_jit_two_tier(
    compiler: &Compiler,
    target_name: &str,
    loaded: &LoadedTestTarget,
    typed: &lang_ty::TypedProgram,
    lowered: &mir::LoweredTestSuite,
    runnable: &[&TestCaseDesc],
    compile_opts: CompileOptions,
    backend_opt: cranelift::OptLevel,
    global_gc_stress: bool,
    default_timeout: u64,
    timeout_explicit: bool,
    force_isolate: bool,
    jobs: usize,
    fail_fast: bool,
) -> Result<Vec<TestResultRecord>, Vec<Diagnostic>> {
    let mut tier1_indices = Vec::new();
    let mut tier2_indices = Vec::new();
    for (idx, case) in runnable.iter().enumerate() {
        if force_isolate
            || case.is_io
            || case.may_abort
            || case.may_diverge
            || case.timeout_ms.is_some()
            || timeout_explicit
        {
            tier2_indices.push(idx);
        } else {
            tier1_indices.push(idx);
        }
    }

    let meta: Vec<(String, usize)> = runnable
        .iter()
        .map(|c| case_file_and_line(typed, &loaded.disk_paths, c))
        .collect();
    let mut results: Vec<Option<TestResultRecord>> = vec![None; runnable.len()];
    let mut failed_any = false;

    // Tier 1: single in-process JIT session for pure tests (fresh Runtime per test, zero re-analysis).
    if !tier1_indices.is_empty() {
        let session = cranelift::JitTestSession::compile(&lowered.program, backend_opt)
            .map_err(|d| vec![d])?;
        for idx in tier1_indices {
            if fail_fast && failed_any {
                break;
            }
            let Some(case) = runnable.get(idx) else {
                continue;
            };
            let stress = global_gc_stress || case.gc_stress;
            let start = Instant::now();
            let raw = match lowered.test_fns.get(idx).copied() {
                Some(fn_id) => match session.run(fn_id, stress) {
                    Ok(cranelift::FinishOutcome::Ok) => RawOutcome::Ok,
                    Ok(cranelift::FinishOutcome::Err(msg)) => RawOutcome::Err(msg),
                    Ok(cranelift::FinishOutcome::Panic(msg)) => RawOutcome::Panic(msg),
                    Ok(cranelift::FinishOutcome::Exit(code)) => RawOutcome::Exit(code),
                    Err(diag) => RawOutcome::Err(diag.to_string()),
                },
                None => RawOutcome::Err("test function index out of range".to_owned()),
            };
            let duration_ms = u64::try_from(start.elapsed().as_millis()).unwrap_or(u64::MAX);
            let status = evaluate_outcome(case, raw);
            if matches!(status, TestStatus::Failed { .. }) {
                failed_any = true;
            }
            let (file, line) = meta.get(idx).cloned().unwrap_or_default();
            if let Some(slot) = results.get_mut(idx) {
                *slot = Some(TestResultRecord {
                    target: target_name.to_owned(),
                    full_id: case.full_id.clone(),
                    display_name: case.display_name.clone(),
                    file,
                    line,
                    is_io: case.is_io,
                    tags: case.tags.clone(),
                    duration_ms,
                    status,
                    stdout: String::new(),
                    stderr: String::new(),
                });
            }
        }
    }

    // Tier 2: OS-process isolated execution for `@io`, hard-abort, or `--isolate` tests.
    // Compiles a single temp AOT binary from the already-lowered MIR (1-3ms per test),
    // falling back to `--__test_worker --single` only if no C linker is available.
    if !tier2_indices.is_empty() && !(fail_fast && failed_any) {
        if let Ok((_tmp_dir, test_bin)) =
            build_temp_test_binary(compiler, &loaded.package, &lowered.program, backend_opt)
        {
            let tier2_records = execute_aot_indices(
                target_name,
                typed,
                &loaded.disk_paths,
                runnable,
                &tier2_indices,
                &test_bin,
                global_gc_stress,
                default_timeout,
                jobs,
                fail_fast,
            );
            for (idx, rec) in tier2_indices.into_iter().zip(tier2_records) {
                if let Some(slot) = results.get_mut(idx) {
                    *slot = Some(rec);
                }
            }
        } else {
            let exe = std::env::current_exe()
                .map_err(|e| vec![Diagnostic::unsupported(e.to_string())])?;
            let wire_file = tempfile::NamedTempFile::new()
                .map_err(|e| vec![Diagnostic::unsupported(e.to_string())])?;
            let wire = TestWorkerWireRef {
                program: &lowered.program,
                test_fns: &lowered.test_fns,
                opt_level: compile_opts.opt_level,
            };
            {
                let mut writer = BufWriter::new(wire_file.as_file());
                serde_json::to_writer(&mut writer, &wire)
                    .map_err(|e| vec![Diagnostic::unsupported(e.to_string())])?;
                writer
                    .flush()
                    .map_err(|e| vec![Diagnostic::unsupported(e.to_string())])?;
            }
            let worker_count = jobs.max(1).min(tier2_indices.len());
            let queue = Arc::new(Mutex::new(
                tier2_indices.into_iter().collect::<VecDeque<usize>>(),
            ));
            let shared_results: Arc<Mutex<Vec<Option<TestResultRecord>>>> =
                Arc::new(Mutex::new(results));
            let failed_flag = Arc::new(AtomicBool::new(failed_any));
            let wire_path = wire_file.path();

            thread::scope(|scope| {
                for _ in 0..worker_count {
                    let queue = Arc::clone(&queue);
                    let shared_results = Arc::clone(&shared_results);
                    let failed_flag = Arc::clone(&failed_flag);
                    let meta = &meta;
                    let exe = &exe;
                    scope.spawn(move || {
                        loop {
                            if fail_fast && failed_flag.load(Ordering::Relaxed) {
                                break;
                            }
                            let next_idx = queue.lock().ok().and_then(|mut q| q.pop_front());
                            let Some(idx) = next_idx else { break };
                            let Some(case) = runnable.get(idx) else {
                                continue;
                            };
                            let mut cmd = Command::new(exe);
                            cmd.arg("--__test_worker")
                                .arg(wire_path)
                                .arg("--single")
                                .arg(idx.to_string());
                            if global_gc_stress || case.gc_stress {
                                cmd.arg("--gc-stress");
                            }
                            let timeout = case.timeout_ms.unwrap_or(default_timeout);
                            let (raw, stdout, stderr, duration_ms) =
                                run_command_with_timeout(cmd, timeout);
                            let status = evaluate_outcome(case, raw);
                            if matches!(status, TestStatus::Failed { .. }) {
                                failed_flag.store(true, Ordering::Relaxed);
                            }
                            let (file, line) = meta.get(idx).cloned().unwrap_or_default();
                            let rec = TestResultRecord {
                                target: target_name.to_owned(),
                                full_id: case.full_id.clone(),
                                display_name: case.display_name.clone(),
                                file,
                                line,
                                is_io: case.is_io,
                                tags: case.tags.clone(),
                                duration_ms,
                                status,
                                stdout,
                                stderr,
                            };
                            if let Ok(mut guard) = shared_results.lock()
                                && let Some(slot) = guard.get_mut(idx)
                            {
                                *slot = Some(rec);
                            }
                        }
                    });
                }
            });

            return Ok(shared_results
                .lock()
                .map(|mut g| g.drain(..).flatten().collect())
                .unwrap_or_default());
        }
    }

    Ok(results.into_iter().flatten().collect())
}

fn emit_record(writer: &mut impl std::io::Write, rec: &TestResultRecord, format: TestOutputFormat) {
    match format {
        TestOutputFormat::Json => {
            if let Ok(line) = serde_json::to_string(&serde_json::json!({
                "event": match rec.status {
                    TestStatus::Passed => "test_pass",
                    TestStatus::Failed { .. } => "test_fail",
                    TestStatus::Skipped { .. } => "test_skip",
                },
                "test": rec,
            })) {
                let _ = writeln!(writer, "{line}");
            }
        }
        TestOutputFormat::Compact => match &rec.status {
            TestStatus::Passed => {
                let _ = write!(writer, ".");
            }
            TestStatus::Skipped { .. } => {
                let _ = write!(writer, "s");
            }
            TestStatus::Failed { .. } => {
                let _ = write!(writer, "F");
            }
        },
        TestOutputFormat::Pretty => {
            let label = rec
                .display_name
                .as_deref()
                .map_or_else(|| rec.full_id.clone(), |d| format!("{} ({d})", rec.full_id));
            match &rec.status {
                TestStatus::Passed => {
                    let _ = writeln!(
                        writer,
                        "  PASS [{}ms] {} :: {}",
                        rec.duration_ms, rec.target, label
                    );
                }
                TestStatus::Skipped { reason } => {
                    if reason.is_empty() {
                        let _ = writeln!(writer, "  SKIP {} :: {}", rec.target, label);
                    } else {
                        let _ = writeln!(writer, "  SKIP {} :: {} ({})", rec.target, label, reason);
                    }
                }
                TestStatus::Failed { reason } => {
                    let _ = writeln!(
                        writer,
                        "  FAIL [{}ms] {} :: {} ({}:{})",
                        rec.duration_ms, rec.target, label, rec.file, rec.line
                    );
                    for line in reason.lines() {
                        let _ = writeln!(writer, "       {line}");
                    }
                    if !rec.stdout.trim().is_empty() {
                        let _ = writeln!(writer, "       --- stdout ---");
                        for line in rec.stdout.lines() {
                            let _ = writeln!(writer, "       {line}");
                        }
                    }
                }
            }
        }
    }
}

fn emit_summary(writer: &mut impl std::io::Write, summary: &TestSummary, format: TestOutputFormat) {
    match format {
        TestOutputFormat::Json => {
            if let Ok(line) = serde_json::to_string(&serde_json::json!({
                "event": "suite_end",
                "total": summary.total,
                "passed": summary.passed,
                "failed": summary.failed,
                "skipped": summary.skipped,
                "duration_ms": summary.duration_ms,
            })) {
                let _ = writeln!(writer, "{line}");
            }
        }
        TestOutputFormat::Compact => {
            let _ = writeln!(writer);
            for rec in &summary.records {
                if let TestStatus::Failed { reason } = &rec.status {
                    let _ = writeln!(
                        writer,
                        "FAIL {} :: {} ({}:{}): {}",
                        rec.target, rec.full_id, rec.file, rec.line, reason
                    );
                }
            }
            let _ = writeln!(
                writer,
                "test result: {} passed, {} failed, {} skipped in {}ms",
                summary.passed, summary.failed, summary.skipped, summary.duration_ms
            );
        }
        TestOutputFormat::Pretty => {
            let _ = writeln!(
                writer,
                "\ntest result: {} passed, {} failed, {} skipped in {}ms",
                summary.passed, summary.failed, summary.skipped, summary.duration_ms
            );
        }
    }
}
