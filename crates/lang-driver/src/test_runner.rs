//! Native Ril test runner: single-compile multi-entry discovery and two-tier execution.

use std::{
    collections::{BTreeMap, BTreeSet, HashSet, VecDeque},
    ffi::OsStr,
    fs,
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
use lang_codegen as cranelift;
use lang_mir as mir;
use lang_pkg::{Unit, VirtualPackage};
use lang_source::{
    diag::Diagnostic,
    span::{FileId, SourceMap},
};
use serde::{Deserialize, Serialize};

use crate::{
    CompileOptions, Compiler, Driver, LoadedTestTarget, TestTarget, load_test_target,
    native::link_objects,
};

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum TestBackend {
    #[default]
    Jit,
    Aot,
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

#[derive(Serialize, Deserialize)]
struct TestWorkerWire {
    entry: PathBuf,
    budget: Option<u64>,
    opt_stack_promote: bool,
    opt_level: crate::OptLevel,
    files: Vec<(PathBuf, Vec<u8>)>,
    test_logical_paths: Vec<PathBuf>,
    runnable_ids: Vec<String>,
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

impl TestWorkerWire {
    fn from_loaded(
        loaded: &LoadedTestTarget,
        options: CompileOptions,
        runnable_ids: Vec<String>,
    ) -> Self {
        Self {
            entry: loaded.package.entry.clone(),
            budget: loaded.package.budget,
            opt_stack_promote: options.opt_stack_promote,
            opt_level: options.opt_level,
            files: loaded
                .package
                .files
                .iter()
                .map(|(path, file)| (path.clone(), file.bytes.clone()))
                .collect(),
            test_logical_paths: loaded.test_logical_paths.iter().cloned().collect(),
            runnable_ids,
        }
    }

    fn into_package(
        self,
    ) -> (
        VirtualPackage,
        CompileOptions,
        BTreeSet<PathBuf>,
        Vec<String>,
    ) {
        let mut package = VirtualPackage::new(Unit::Lib);
        package.entry = self.entry;
        package.budget = self.budget;
        for (path, bytes) in self.files {
            package.insert(path, bytes);
        }
        let options = CompileOptions {
            opt_stack_promote: self.opt_stack_promote,
            opt_level: self.opt_level,
        };
        let paths = self.test_logical_paths.into_iter().collect();
        (package, options, paths, self.runnable_ids)
    }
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
    let wire: TestWorkerWire = match serde_json::from_reader(file) {
        Ok(w) => w,
        Err(err) => {
            eprintln!("failed to decode test worker wire: {err}");
            return 125;
        }
    };
    let (package, compile_opts, test_logical_paths, runnable_ids) = wire.into_package();
    let compiler = Driver.with_options(compile_opts);
    let (typed, analysis, _, _) = match compiler.analyze_arc(&package) {
        Ok(res) => res,
        Err(diags) => {
            for d in diags {
                eprintln!("{d}");
            }
            return 125;
        }
    };
    let only_files: HashSet<FileId> = test_logical_paths
        .iter()
        .map(|p| FileId::from_path(p))
        .collect();
    let (all_tests, test_diags) =
        lang_access::tests::discover_tests(&typed, &analysis, Some(&only_files));
    if !test_diags.is_empty() {
        for d in test_diags {
            eprintln!("{d}");
        }
        return 125;
    }

    let by_id: BTreeMap<&str, lang_hir::DefinitionId> = all_tests
        .iter()
        .map(|t| (t.full_id.as_str(), t.def_id))
        .collect();
    let mut def_ids = Vec::with_capacity(runnable_ids.len());
    for id in &runnable_ids {
        let Some(&def_id) = by_id.get(id.as_str()) else {
            eprintln!("missing test definition `{id}` in worker");
            return 125;
        };
        def_ids.push(def_id);
    }

    let lowered =
        match mir::lower_tests_with_options(&typed, &def_ids, compile_opts.lower_options()) {
            Ok(s) => s,
            Err(diag) => {
                eprintln!("{diag}");
                return 125;
            }
        };
    let session = match cranelift::JitTestSession::compile(
        &lowered.program,
        compile_opts.opt_level.to_backend(),
    ) {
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
    let Some(&fn_id) = lowered.test_fns.get(idx) else {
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
    link_objects(&[object], &[], &test_bin)?;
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
        Vec<TestCaseDesc>,
    );
    type PreparedRes = Result<PreparedOk, Box<TargetCompileError>>;
    type PreparedSlot = std::sync::Mutex<Option<PreparedRes>>;

    let prepare_target = |target: &TestTarget| -> PreparedRes {
        let loaded = load_test_target(target).map_err(|msg| {
            Box::new(TargetCompileError {
                target_name: target.name.clone(),
                sources: SourceMap::default(),
                disk_paths: BTreeMap::new(),
                diagnostics: vec![Diagnostic::unsupported(msg)],
            })
        })?;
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
        Ok((loaded, typed, all_tests))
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
        let (loaded, typed, all_tests) = match prepared_res {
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

        let runnable_defs: Vec<lang_hir::DefinitionId> =
            runnable.iter().map(|c| c.def_id).collect();
        let runnable_ids: Vec<String> = runnable.iter().map(|c| c.full_id.clone()).collect();
        let lowered = match mir::lower_tests_with_options(
            &typed,
            &runnable_defs,
            compiler.options().lower_options(),
        ) {
            Ok(s) => s,
            Err(diag) => {
                let prepared = crate::prepare_inputs(&loaded.package, compiler.cache());
                compile_errors.push(TargetCompileError {
                    target_name: target.name.clone(),
                    sources: prepared.sources,
                    disk_paths: loaded.disk_paths,
                    diagnostics: vec![diag],
                });
                continue;
            }
        };
        let backend_opt = compiler.options().opt_level.to_backend();

        let target_records = match target_backend {
            TestBackend::Aot => {
                let (_tmp_dir, test_bin) =
                    match build_temp_test_binary(&lowered.program, backend_opt) {
                        Ok(pair) => pair,
                        Err(diags) => {
                            compile_errors.push(TargetCompileError {
                                target_name: target.name.clone(),
                                sources: SourceMap::default(),
                                disk_paths: loaded.disk_paths,
                                diagnostics: diags,
                            });
                            continue;
                        }
                    };
                let all_indices: Vec<usize> = (0..runnable.len()).collect();
                execute_aot_indices(
                    &target.name,
                    &typed,
                    &loaded.disk_paths,
                    &runnable,
                    &all_indices,
                    &test_bin,
                    target_gc_stress,
                    default_timeout,
                    options.jobs,
                    options.fail_fast,
                )
            }
            TestBackend::Jit => match execute_jit_two_tier(
                &target.name,
                &loaded,
                &typed,
                &lowered,
                &runnable,
                &runnable_ids,
                compiler.options(),
                backend_opt,
                target_gc_stress,
                default_timeout,
                options.isolate,
                options.jobs,
                options.fail_fast,
            ) {
                Ok(recs) => recs,
                Err(diags) => {
                    compile_errors.push(TargetCompileError {
                        target_name: target.name.clone(),
                        sources: SourceMap::default(),
                        disk_paths: loaded.disk_paths,
                        diagnostics: diags,
                    });
                    continue;
                }
            },
        };

        for rec in skipped_records.into_iter().chain(target_records) {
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

    summary.duration_ms = u64::try_from(suite_start.elapsed().as_millis()).unwrap_or(u64::MAX);

    if !compile_errors.is_empty() {
        return Err(compile_errors);
    }

    if !options.list_only {
        emit_summary(writer, &summary, options.format);
    }
    Ok(summary)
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
                    let mut cmd = Command::new(test_bin);
                    cmd.env("__TEST_INDEX", idx.to_string());
                    if global_gc_stress || case.gc_stress {
                        cmd.env("RIL_GC_STRESS", "1");
                    }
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
fn execute_jit_two_tier(
    target_name: &str,
    loaded: &LoadedTestTarget,
    typed: &lang_ty::TypedProgram,
    lowered: &mir::LoweredTestSuite,
    runnable: &[&TestCaseDesc],
    runnable_ids: &[String],
    compile_opts: CompileOptions,
    backend_opt: cranelift::OptLevel,
    global_gc_stress: bool,
    default_timeout: u64,
    force_isolate: bool,
    jobs: usize,
    fail_fast: bool,
) -> Result<Vec<TestResultRecord>, Vec<Diagnostic>> {
    let mut tier1_indices = Vec::new();
    let mut tier2_indices = Vec::new();
    for (idx, case) in runnable.iter().enumerate() {
        if force_isolate || case.is_io || case.may_abort {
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
        if let Ok((_tmp_dir, test_bin)) = build_temp_test_binary(&lowered.program, backend_opt) {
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
            let wire = TestWorkerWire::from_loaded(loaded, compile_opts, runnable_ids.to_vec());
            serde_json::to_writer(wire_file.as_file(), &wire)
                .map_err(|e| vec![Diagnostic::unsupported(e.to_string())])?;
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
