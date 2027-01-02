#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, reason = "integration tests assert via unwrap")]

use std::{fs, path::Path, process::Command};

fn ril_bin() -> &'static str {
    env!("CARGO_BIN_EXE_ril")
}

fn write_file(path: &Path, content: &str) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(path, content).unwrap();
}

#[test]
fn whitebox_blackbox_metadata_json_aot_and_prod_build_isolation() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();

    write_file(
        &root.join("ril.toml"),
        r#"
[package]
name = "demo"
version = "0.1.0"
"#,
    );
    write_file(
        &root.join("src/lib.ril"),
        r#"
pub type(pkg) nom Token(int)

pkg fn secret_double(x: int) -> int {
    x * 2
}

pub fn make_token(v: int) -> Token {
    Token::(secret_double(v))
}

pub fn token_value(t: Token) -> int {
    t._
}
"#,
    );
    write_file(
        &root.join("src/main.ril"),
        r#"
use pkg/lib
use std/io

fn main() @io -> () {
    with Io::host()
    let t = Lib::make_token(21)
    Io::println("{Lib::token_value(t)}")
}
"#,
    );
    // White-box test: accesses `pkg fn` and unwraps `opaque(pkg) type Token`.
    write_file(
        &root.join("src/lib_test.ril"),
        r#"
use pkg/lib
use std/test::(Case, GcStress, assert_eq, fail, should_panic, skip, tag)

meta[Case, tag("fast")]
fn whitebox_accesses_pkg_and_opaque_pkg() -> () {
    assert_eq(Lib::secret_double(5), 10)
    let tok = Lib::make_token(7)
    assert_eq(tok._, 14)
}

meta[Case, GcStress, should_panic("expected boom")]
fn expected_panic_passes() -> () {
    panic("fatal: expected boom here")
}

meta[Case, skip("deferred")]
fn skipped_case() -> () {
    fail("must not run unless --include-skipped")
}
"#,
    );
    // Black-box integration test: imports package as external dependency `use demo/lib`.
    write_file(
        &root.join("tests/api_test.ril"),
        r#"
use demo/lib
use std/test::(Case, assert_eq, tag)

meta[Case, tag("integration")]
fn public_api_roundtrip() -> () {
    let tok = Lib::make_token(9)
    assert_eq(Lib::token_value(tok), 18)
}
"#,
    );

    // 1. Default JIT run executes both white-box and black-box targets.
    let out = Command::new(ril_bin())
        .args(["test"])
        .arg(root)
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "default ril test failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(stdout.contains("3 passed, 0 failed, 1 skipped"), "{stdout}");

    // 2. `--list` enumerates all 4 tests without running them.
    let list_out = Command::new(ril_bin())
        .args(["test", "--list"])
        .arg(root)
        .output()
        .unwrap();
    assert!(list_out.status.success());
    let list_stdout = String::from_utf8_lossy(&list_out.stdout);
    assert!(list_stdout.contains("whitebox_accesses_pkg_and_opaque_pkg"));
    assert!(list_stdout.contains("public_api_roundtrip"));
    assert!(list_stdout.contains("[skipped]"));

    // 3. `--tag fast` selects only matching tagged test.
    let tag_out = Command::new(ril_bin())
        .args(["test", "--tag", "fast"])
        .arg(root)
        .output()
        .unwrap();
    assert!(tag_out.status.success());
    let tag_stdout = String::from_utf8_lossy(&tag_out.stdout);
    assert!(
        tag_stdout.contains("1 passed, 0 failed, 0 skipped"),
        "{tag_stdout}"
    );

    // 4. `--format json` emits valid JSONL events.
    let json_out = Command::new(ril_bin())
        .args(["test", "--format", "json"])
        .arg(root)
        .output()
        .unwrap();
    assert!(json_out.status.success());
    let json_stdout = String::from_utf8_lossy(&json_out.stdout);
    let mut saw_start = false;
    let mut saw_end = false;
    for line in json_stdout.lines() {
        let val: serde_json::Value = serde_json::from_str(line).unwrap();
        match val.get("event").and_then(|e| e.as_str()) {
            Some("suite_start") => saw_start = true,
            Some("suite_end") => {
                saw_end = true;
                assert_eq!(val.get("passed").and_then(|v| v.as_u64()), Some(3));
                assert_eq!(val.get("skipped").and_then(|v| v.as_u64()), Some(1));
            }
            _ => {}
        }
    }
    assert!(saw_start && saw_end, "{json_stdout}");

    // 5. `--include-skipped` actually runs the skipped test and fails with exit code 1.
    let inc_out = Command::new(ril_bin())
        .args(["test", "--include-skipped"])
        .arg(root)
        .output()
        .unwrap();
    assert_eq!(inc_out.status.code(), Some(1));

    // 6. `--backend aot` compiles a single test binary and executes all tests cleanly.
    let aot_out = Command::new(ril_bin())
        .args(["test", "--backend", "aot"])
        .arg(root)
        .output()
        .unwrap();
    let aot_stdout = String::from_utf8_lossy(&aot_out.stdout);
    let aot_stderr = String::from_utf8_lossy(&aot_out.stderr);
    assert!(
        aot_out.status.success(),
        "aot ril test failed:\nstdout:\n{aot_stdout}\nstderr:\n{aot_stderr}"
    );
    assert!(
        aot_stdout.contains("3 passed, 0 failed, 1 skipped"),
        "{aot_stdout}"
    );

    // 7. Production `ril run` compiles cleanly without test files leaking into production.
    let run_out = Command::new(ril_bin())
        .args(["run"])
        .arg(root)
        .output()
        .unwrap();
    assert!(
        run_out.status.success(),
        "prod ril run failed: {}",
        String::from_utf8_lossy(&run_out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run_out.stdout), "42\n");
}

#[test]
fn blackbox_test_cannot_unwrap_opaque_pkg_type() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();

    write_file(&root.join("ril.toml"), "[package]\nname = \"seal\"\n");
    write_file(
        &root.join("src/lib.ril"),
        r#"
pub type(pkg) nom Secret(int)
pub fn make() -> Secret { Secret::(99) }
"#,
    );
    write_file(
        &root.join("tests/seal_test.ril"),
        r#"
use seal/lib
use std/test::(Case, assert_eq)

meta[Case]
fn tries_to_break_seal() -> () {
    let s = Lib::make()
    assert_eq(s._, 99)
}
"#,
    );

    let out = Command::new(ril_bin())
        .args(["test"])
        .arg(root)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(2));
    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(combined.contains("E0308"), "{combined}");
}

#[test]
fn non_test_module_cannot_import_test_file() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();

    write_file(&root.join("ril.toml"), "[package]\nname = \"leaf\"\n");
    write_file(
        &root.join("src/helper_test.ril"),
        "pub fn bad() -> int { 1 }\n",
    );
    write_file(
        &root.join("src/main.ril"),
        r#"
use pkg/helper_test
fn main() -> () {
    let _ = HelperTest::bad()
}
"#,
    );

    let out = Command::new(ril_bin())
        .args(["check"])
        .arg(root)
        .output()
        .unwrap();
    assert!(!out.status.success());
    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(combined.contains("E0208"), "{combined}");
}

#[test]
fn invalid_test_visibility_and_signature_emit_diagnostics() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();

    write_file(&root.join("ril.toml"), "[package]\nname = \"badtests\"\n");
    write_file(
        &root.join("src/bad_test.ril"),
        r#"
use std/test::(Case)

meta[Case]
pub fn must_be_private() -> () {
    ()
}

meta[Case]
fn must_take_zero_args(x: int) -> () {
    let _ = x
}
"#,
    );

    let out = Command::new(ril_bin())
        .args(["test"])
        .arg(root)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(2));
    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(combined.contains("E0904"), "{combined}");
    assert!(
        combined.contains("test function must be private"),
        "{combined}"
    );
}

#[test]
fn err_return_and_unexpected_panic_report_failures_with_exit_code_1() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();

    write_file(&root.join("ril.toml"), "[package]\nname = \"failing\"\n");
    write_file(
        &root.join("src/fail_test.ril"),
        r#"
use std/test::(Case, assert_eq)

meta[Case]
fn returns_err() -> !<(), str> {
    Err("custom error message")
}

meta[Case]
fn assertion_fails() -> () {
    assert_eq(1 + 1, 3)
}
"#,
    );

    let out = Command::new(ril_bin())
        .args(["test"])
        .arg(root)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("custom error message"), "{stdout}");
    assert!(stdout.contains("0 passed, 2 failed, 0 skipped"), "{stdout}");
}
