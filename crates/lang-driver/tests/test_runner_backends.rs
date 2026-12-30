#![forbid(unsafe_code)]
#![allow(clippy::expect_used, clippy::panic)]

//! Integration tests for `ril test` multi-backend execution (`jit`, `aot`, `c`, `js`, `py`, `all`),
//! parallel `-j` worker pool execution, GC-skipping on `--backend c`, and Tier-2 timeout killing.

use std::fs;

use lang_driver::{
    Compiler, discover_test_targets,
    test_runner::{TestBackend, TestOutputFormat, TestRunOptions, TestStatus, run_native_tests},
};

fn write_test_package(dir: &std::path::Path, main_test_src: &str) {
    fs::write(
        dir.join("ril.toml"),
        "[package]\nname = \"runner_demo\"\nversion = \"0.1.0\"\n",
    )
    .expect("write ril.toml");
    let src_dir = dir.join("src");
    fs::create_dir_all(&src_dir).expect("mkdir src");
    fs::write(
        src_dir.join("lib.ril"),
        "pub fn add_u32(a: U16, b: U16) @no(gc) -> U32 { a + b }\n",
    )
    .expect("write lib.ril");
    fs::write(src_dir.join("demo_test.ril"), main_test_src).expect("write demo_test.ril");
}

#[test]
fn test_runner_executes_across_jit_aot_c_js_py_and_all_backends() {
    let dir = tempfile::tempdir().expect("tempdir");
    write_test_package(
        dir.path(),
        r#"
use std/test
use pkg/lib

meta[Test::Case]
fn nogc_math_passes() @no(gc) -> () {
    let x: U32 = Lib::add_u32(19, 23)
    if x != 42 {
        panic("wrong sum")
    }
}

meta[Test::Case, Test::should_panic("boom")]
fn nogc_should_panic_passes() @no(gc) -> () {
    panic("expected boom here")
}

meta[Test::Case]
fn gc_array_passes() -> !<(), str> {
    let xs = [1, 2, 3, 4]
    if len(xs) != 4 {
        return Err("wrong len")
    }
    Ok()
}
"#,
    );

    let targets = discover_test_targets(dir.path()).expect("discover targets");
    assert_eq!(targets.len(), 1);
    let compiler = Compiler::default();

    // 1. JIT, AOT, JS, Py: all 3 tests pass cleanly under `-j 2`.
    for backend in [
        TestBackend::Jit,
        TestBackend::Aot,
        TestBackend::Js,
        TestBackend::Py,
    ] {
        let mut out = Vec::new();
        let summary = run_native_tests(
            &compiler,
            &targets,
            &TestRunOptions {
                backend,
                jobs: 2,
                format: TestOutputFormat::Compact,
                ..TestRunOptions::default()
            },
            &mut out,
        )
        .unwrap_or_else(|e| {
            panic!(
                "backend {backend:?} compile errors: {:?}",
                e.iter()
                    .map(|x| (&x.target_name, &x.diagnostics))
                    .collect::<Vec<_>>()
            )
        });
        assert_eq!(
            (
                summary.total,
                summary.passed,
                summary.failed,
                summary.skipped
            ),
            (3, 3, 0, 0),
            "backend {backend:?} unexpected summary: {summary:?}"
        );
    }

    // 2. C11 backend: 2 `@no(gc)` tests pass (including `ShouldPanic`), 1 GC test skipped cleanly.
    let mut c_out = Vec::new();
    let c_summary = run_native_tests(
        &compiler,
        &targets,
        &TestRunOptions {
            backend: TestBackend::C,
            jobs: 2,
            format: TestOutputFormat::Compact,
            ..TestRunOptions::default()
        },
        &mut c_out,
    )
    .unwrap_or_else(|e| {
        panic!(
            "C backend compile errors: {:?}",
            e.iter()
                .map(|x| (&x.target_name, &x.diagnostics))
                .collect::<Vec<_>>()
        )
    });
    assert_eq!(
        (
            c_summary.total,
            c_summary.passed,
            c_summary.failed,
            c_summary.skipped
        ),
        (3, 2, 0, 1),
        "C backend unexpected summary: {c_summary:?}"
    );
    assert!(c_summary.records.iter().any(|r| {
        r.full_id.ends_with("gc_array_passes")
            && matches!(&r.status, TestStatus::Skipped { reason } if reason.contains("GC"))
    }));

    // 3. `--backend all`: runs all 5 backends (15 total = 14 passed, 0 failed, 1 skipped on C).
    let mut all_out = Vec::new();
    let all_summary = run_native_tests(
        &compiler,
        &targets,
        &TestRunOptions {
            backend: TestBackend::All,
            jobs: 2,
            format: TestOutputFormat::Compact,
            ..TestRunOptions::default()
        },
        &mut all_out,
    )
    .unwrap_or_else(|e| {
        panic!(
            "All backends compile errors: {:?}",
            e.iter()
                .map(|x| (&x.target_name, &x.diagnostics))
                .collect::<Vec<_>>()
        )
    });
    assert_eq!(
        (
            all_summary.total,
            all_summary.passed,
            all_summary.failed,
            all_summary.skipped
        ),
        (15, 14, 0, 1),
        "All backends unexpected summary: {all_summary:?}"
    );
}

#[test]
fn test_runner_tier2_kills_diverging_test_on_timeout_without_hanging() {
    let dir = tempfile::tempdir().expect("tempdir");
    write_test_package(
        dir.path(),
        r#"
use std/test

meta[Test::Case, Test::timeout_ms(150)]
fn infinite_loop_is_killed_by_tier2() -> () {
    loop @diverge 0 as x {
        recur(x + 1)
    }
}

meta[Test::Case]
fn fast_neighbor_still_passes() -> () {
    Test::assert_eq(2 + 2, 4)
}
"#,
    );

    let targets = discover_test_targets(dir.path()).expect("discover targets");
    let compiler = Compiler::default();
    let mut out = Vec::new();
    let start = std::time::Instant::now();
    let summary = run_native_tests(
        &compiler,
        &targets,
        &TestRunOptions {
            backend: TestBackend::Jit,
            jobs: 2,
            format: TestOutputFormat::Compact,
            ..TestRunOptions::default()
        },
        &mut out,
    )
    .unwrap_or_else(|e| {
        panic!(
            "timeout test compile errors: {:?}",
            e.iter()
                .map(|x| (&x.target_name, &x.diagnostics))
                .collect::<Vec<_>>()
        )
    });
    assert!(
        start.elapsed() < std::time::Duration::from_secs(15),
        "diverging test hung past timeout"
    );
    assert_eq!(summary.passed, 1);
    assert_eq!(summary.failed, 1);
    assert!(summary.records.iter().any(|r| {
        r.full_id.ends_with("infinite_loop_is_killed_by_tier2")
            && matches!(&r.status, TestStatus::Failed { reason } if reason.contains("timed out"))
    }));
}
