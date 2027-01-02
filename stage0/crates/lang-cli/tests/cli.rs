#![forbid(unsafe_code)]

use std::{fs, process::Command};

fn ril_bin() -> &'static str {
    env!("CARGO_BIN_EXE_ril")
}

#[test]
fn cli_opt_stack_promote_matches_jit_and_aot_and_emits_promoted_ir() {
    let dir = tempfile::tempdir().unwrap();
    let src = dir.path().join("prog.ril");
    fs::write(
        &src,
        r#"
use std/io
type Point = .{ var x: int, var y: int }
fn main() @io -> () {
    with Io::host()
    let total = loop 0..40 as i..end, 0 as acc {
        let mut p = Point.{ var x: i, var y: i + 1 }
        p.x += p.y
        recur((i + 1)..end, acc + p.x)
    } else {
        acc
    }
    Io::println(String::repr(total))
}
"#,
    )
    .unwrap();

    for backend in ["jit", "aot"] {
        for flag in [None, Some("--opt-stack-promote")] {
            let mut cmd = Command::new(ril_bin());
            cmd.args(["run", "--backend", backend]);
            if let Some(flag) = flag {
                cmd.arg(flag);
            }
            cmd.arg(&src);
            let output = cmd.output().unwrap();
            assert!(
                output.status.success(),
                "{backend} {flag:?} failed: {}",
                String::from_utf8_lossy(&output.stderr)
            );
            assert_eq!(String::from_utf8_lossy(&output.stdout), "1600\n");
        }
    }

    let base_ir = Command::new(ril_bin())
        .args(["emit-ir", "--format", "mir"])
        .arg(&src)
        .output()
        .unwrap();
    let opt_ir = Command::new(ril_bin())
        .args(["emit-ir", "--format", "mir", "--opt-stack-promote"])
        .arg(&src)
        .output()
        .unwrap();
    assert!(base_ir.status.success() && opt_ir.status.success());
    assert!(String::from_utf8_lossy(&base_ir.stdout).contains("lrt_record"));
    assert!(!String::from_utf8_lossy(&opt_ir.stdout).contains("lrt_record"));
}

#[test]
fn cli_incremental_cache_reuses_and_invalidates_on_source_dep_and_option_changes() {
    let dir = tempfile::tempdir().unwrap();
    let cache = dir.path().join("cache");
    let dep_dir = dir.path().join("dep");
    let pkg_dir = dir.path().join("pkg");
    fs::create_dir_all(&dep_dir).unwrap();
    fs::create_dir_all(&pkg_dir).unwrap();

    let dep_src = dep_dir.join("cell.ril");
    let dep_rili = dep_dir.join("cell.rili");
    fs::write(
        &dep_src,
        "pub type Cell = .{ var count: int }\npub fn read(via c: Cell) -> int { c.count }\n",
    )
    .unwrap();
    let emit = Command::new(ril_bin())
        .args(["check", "--unit", "lib", "--emit-interface"])
        .arg(&dep_rili)
        .arg("--incremental")
        .arg(&cache)
        .arg(&dep_src)
        .output()
        .unwrap();
    assert!(
        emit.status.success(),
        "{}",
        String::from_utf8_lossy(&emit.stderr)
    );
    // Remove dep source so client consumes dep/cell.rili exclusively.
    fs::remove_file(&dep_src).unwrap();

    let client = pkg_dir.join("main.ril");
    fs::write(
        &client,
        "use dep/cell\nref fn use_cell(ref c: Cell::Cell) -> int { Cell::read(ref c) }\n",
    )
    .unwrap();

    // Cold and warm check with --incremental.
    for _ in 0..2 {
        let out = Command::new(ril_bin())
            .args(["check", "--unit", "lib", "--incremental"])
            .arg(&cache)
            .arg(&client)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
    }

    // Update dep/cell.rili to require mutation -> client check must invalidate and fail with E0520.
    fs::write(
        &dep_src,
        "pub type Cell = .{ var count: int }\npub mut fn read(via c: Cell) -> int { c.count += 1; c.count }\n",
    )
    .unwrap();
    let emit_v2 = Command::new(ril_bin())
        .args(["check", "--unit", "lib", "--emit-interface"])
        .arg(&dep_rili)
        .arg("--incremental")
        .arg(&cache)
        .arg(&dep_src)
        .output()
        .unwrap();
    assert!(emit_v2.status.success());
    fs::remove_file(&dep_src).unwrap();

    let failed = Command::new(ril_bin())
        .args(["check", "--unit", "lib", "--incremental"])
        .arg(&cache)
        .arg(&client)
        .output()
        .unwrap();
    assert!(!failed.status.success());
    assert!(String::from_utf8_lossy(&failed.stderr).contains("E0520"));

    // Build executable with --incremental, then edit source and toggle --opt-stack-promote.
    let app = pkg_dir.join("app.ril");
    let exe = dir.path().join("app_bin");
    fs::write(
        &app,
        "use std/io\nfn main() @io -> () { with Io::host(); Io::println(\"v1\") }\n",
    )
    .unwrap();
    for flag in [None, Some("--opt-stack-promote")] {
        let mut cmd = Command::new(ril_bin());
        cmd.args(["build", "--incremental"])
            .arg(&cache)
            .arg("-o")
            .arg(&exe);
        if let Some(flag) = flag {
            cmd.arg(flag);
        }
        cmd.arg(&app);
        let built = cmd.output().unwrap();
        assert!(
            built.status.success(),
            "{}",
            String::from_utf8_lossy(&built.stderr)
        );
        let run = Command::new(&exe).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&run.stdout), "v1\n");
    }

    fs::write(
        &app,
        "use std/io\nfn main() @io -> () { with Io::host(); Io::println(\"v2\") }\n",
    )
    .unwrap();
    let rebuilt = Command::new(ril_bin())
        .args(["build", "--incremental"])
        .arg(&cache)
        .arg("-o")
        .arg(&exe)
        .arg(&app)
        .output()
        .unwrap();
    assert!(rebuilt.status.success());
    let run = Command::new(&exe).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&run.stdout), "v2\n");
}

#[test]
fn cli_fmt_check_std_examples_run_hello_and_spawn_lsp() {
    use std::io::Write as _;
    use std::process::Stdio;

    let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let std_dir = repo_root.join("std");
    let hello_tmp = tempfile::tempdir().unwrap();
    let hello_dir = hello_tmp.path().join("hello");
    fs::create_dir_all(hello_dir.join("src")).unwrap();
    fs::write(hello_dir.join("ril.toml"), "[package]\nname = \"hello\"\n").unwrap();
    fs::write(
        hello_dir.join("src/math.ril"),
        "pub fn square(n: int) -> int {\n    n * n\n}\n",
    )
    .unwrap();
    fs::write(
        hello_dir.join("src/main.ril"),
        "use std/io\nuse pkg/math as Calc\n\nfn main() @io -> () {\n    with Io::host()\n    let mut xs: []int = [1, 2]\n    Array::push(mut xs, Calc::square(3))\n    let ys = Array::map(ref xs, \\n -> n + 1)\n    let _ = ys\n    Io::println(\"hello-ok\")\n}\n",
    )
    .unwrap();

    // 1. Verify `ril fmt --check` passes on a clean multi-module package.
    let fmt_check = Command::new(ril_bin())
        .args(["fmt", "--check"])
        .arg(&hello_dir)
        .output()
        .unwrap();
    assert!(
        fmt_check.status.success(),
        "ril fmt --check failed:\n{}",
        String::from_utf8_lossy(&fmt_check.stderr)
    );

    // 1b. Verify 0-arg `ril lint --deny warnings` config discovery from project root & subdir,
    //     plus multi-path `ril lint` on fast local fixtures (full std/ linting runs in `lang-lint` + `just lint`).
    let lint_ws = tempfile::tempdir().unwrap();
    fs::create_dir_all(lint_ws.path().join("src/sub")).unwrap();
    fs::write(
        lint_ws.path().join("ril.toml"),
        "[targets]\npaths = [\"src\"]\n",
    )
    .unwrap();
    fs::write(
        lint_ws.path().join("src/main.ril"),
        "fn main() -> () {\n    let x = 1 + 2\n    let _ = x\n}\n",
    )
    .unwrap();
    let lint_root = Command::new(ril_bin())
        .current_dir(lint_ws.path())
        .args(["lint", "--deny", "warnings"])
        .output()
        .unwrap();
    assert!(
        lint_root.status.success(),
        "0-arg ril lint --deny warnings from workspace root failed:\n{}",
        String::from_utf8_lossy(&lint_root.stderr)
    );
    let lint_from_subdir = Command::new(ril_bin())
        .current_dir(lint_ws.path().join("src/sub"))
        .args(["lint", "--deny", "warnings"])
        .output()
        .unwrap();
    assert!(
        lint_from_subdir.status.success(),
        "0-arg ril lint --deny warnings from subdir failed:\n{}",
        String::from_utf8_lossy(&lint_from_subdir.stderr)
    );
    let lint_multi = Command::new(ril_bin())
        .args(["lint", "--deny", "warnings"])
        .arg(&hello_dir)
        .arg(lint_ws.path().join("src/main.ril"))
        .output()
        .unwrap();
    assert!(
        lint_multi.status.success(),
        "multi-path ril lint --deny warnings failed:\n{}",
        String::from_utf8_lossy(&lint_multi.stderr)
    );
    let _ = &std_dir;

    // 2. Run multi-module package via `ril run`
    let run_hello = Command::new(ril_bin())
        .arg("run")
        .arg(&hello_dir)
        .output()
        .unwrap();
    assert!(
        run_hello.status.success(),
        "ril run hello failed:\n{}",
        String::from_utf8_lossy(&run_hello.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run_hello.stdout), "hello-ok\n");

    // 3. Spawn the real `ril lsp` binary over stdio and verify initialize + didOpen + shutdown
    let main_path = hello_dir.join("src/main.ril").canonicalize().unwrap();
    let main_text = fs::read_to_string(&main_path).unwrap();
    let mut child = Command::new(ril_bin())
        .arg("lsp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let frame = |body: &str| format!("Content-Length: {}\r\n\r\n{body}", body.len());
    let init = r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#;
    let open = format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"file://{}","languageId":"ril","version":1,"text":{}}}}}}}"#,
        main_path.display(),
        serde_json_escape(&main_text)
    );
    let shutdown = r#"{"jsonrpc":"2.0","id":2,"method":"shutdown","params":null}"#;
    let exit = r#"{"jsonrpc":"2.0","method":"exit"}"#;
    {
        let mut stdin = child.stdin.take().unwrap();
        stdin
            .write_all(
                format!(
                    "{}{}{}{}",
                    frame(init),
                    frame(&open),
                    frame(shutdown),
                    frame(exit)
                )
                .as_bytes(),
            )
            .unwrap();
    }
    let output = child.wait_with_output().unwrap();
    assert!(
        output.status.success(),
        "ril lsp exited with {:?}: {}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("\"hoverProvider\":true"));
    assert!(stdout.contains("\"method\":\"textDocument/publishDiagnostics\""));
    assert!(
        !stdout.contains("\"severity\":1"),
        "expected zero error diagnostics from ril lsp:\n{stdout}"
    );
}

#[test]
fn cli_test_doc_validates_examples_and_rejects_broken_examples() {
    let dir = tempfile::tempdir().unwrap();
    let good = dir.path().join("good_doc.ril");
    fs::write(
        &good,
        "-- Working example\n--\n-- ```ril\n-- let x = 1 + 2\n-- let _ = x\n-- ```\npub fn ok() -> () {}\n",
    )
    .unwrap();
    let good_out = Command::new(ril_bin())
        .args(["test", "--doc"])
        .arg(&good)
        .output()
        .unwrap();
    assert!(
        good_out.status.success(),
        "ril test --doc failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&good_out.stdout),
        String::from_utf8_lossy(&good_out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&good_out.stdout),
        "1 passed, 0 failed\n"
    );
    let bad = dir.path().join("bad_doc.ril");
    fs::write(
        &bad,
        "-- Broken example\n--\n-- ```ril\n-- @Tag(\"pk\") type User(.{ id: int })\n-- ```\npub fn ok() -> () {}\n",
    )
    .unwrap();
    let bad_out = Command::new(ril_bin())
        .args(["test", "--doc"])
        .arg(&bad)
        .output()
        .unwrap();
    assert!(
        !bad_out.status.success(),
        "expected broken doc example to fail, got stdout: {}",
        String::from_utf8_lossy(&bad_out.stdout)
    );

    let ignored = dir.path().join("ignored_doc.ril");
    fs::write(
        &ignored,
        "-- Ignored pseudocode + checked no_run\n--\n-- ```ril,ignore\n-- @NotRealRil syntax\n-- ```\n--\n-- ```ril,no_run\n-- let x = 1 + 2\n-- ```\npub fn ok() -> () {}\n",
    )
    .unwrap();
    let ok_out = Command::new(ril_bin())
        .args(["test", "--doc"])
        .arg(&ignored)
        .output()
        .unwrap();
    assert!(
        ok_out.status.success(),
        "expected ignore + no_run doc test to pass: {}",
        String::from_utf8_lossy(&ok_out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&ok_out.stdout),
        "1 passed, 0 failed\n"
    );
}

#[test]
fn cli_lint_config_targets_cli_order_and_missing_path_errors() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join(".git")).unwrap();
    fs::create_dir_all(root.join("apps/demo/src")).unwrap();
    fs::write(root.join("ril.toml"), "[targets]\npaths = [\"apps\"]\n").unwrap();
    fs::write(
        root.join("apps/demo/ril.toml"),
        "[package]\nname = \"demo\"\nentry = \"src/main.ril\"\n",
    )
    .unwrap();
    fs::write(
        root.join("apps/demo/src/main.ril"),
        "fn inc(x: int) -> int { x + 1 }\nfn main() -> () {\n    let xs = Array::map([1, 2], \\x -> inc(x))\n    let _ = xs\n}\n",
    )
    .unwrap();

    // Left-to-right CLI overrides: `--deny warnings --allow redundant_closure` passes.
    let allowed = Command::new(ril_bin())
        .current_dir(root)
        .args(["lint", "--deny", "warnings", "--allow", "redundant_closure"])
        .output()
        .unwrap();
    assert!(
        allowed.status.success(),
        "expected `--deny warnings --allow redundant_closure` to succeed:\n{}",
        String::from_utf8_lossy(&allowed.stderr)
    );

    // Reversed order: `--allow redundant_closure --deny redundant_closure` fails with exit 1.
    let denied = Command::new(ril_bin())
        .current_dir(root)
        .args([
            "lint",
            "--allow",
            "redundant_closure",
            "--deny",
            "redundant_closure",
        ])
        .output()
        .unwrap();
    assert_eq!(denied.status.code(), Some(1));

    // Explicit `--config` with a nonexistent target path exits with code 2.
    let bad_cfg = root.join("bad.toml");
    fs::write(&bad_cfg, "[targets]\npaths = [\"does_not_exist\"]\n").unwrap();
    let missing = Command::new(ril_bin())
        .args(["lint", "--config"])
        .arg(&bad_cfg)
        .output()
        .unwrap();
    assert_eq!(
        missing.status.code(),
        Some(2),
        "expected exit 2 on missing configured path, stderr: {}",
        String::from_utf8_lossy(&missing.stderr)
    );

    // Zero-arg `ril fmt --check`, `ril inspect std`, and `ril fix --check` all work cleanly.
    let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let fmt_zero = Command::new(ril_bin())
        .current_dir(&repo_root)
        .args(["fmt", "--check"])
        .output()
        .unwrap();
    assert!(
        fmt_zero.status.success(),
        "0-arg ril fmt --check failed:\n{}",
        String::from_utf8_lossy(&fmt_zero.stderr)
    );
    let inspect_std = Command::new(ril_bin())
        .args(["inspect", "--symbols-only"])
        .arg(repo_root.join("std/src/array.ril"))
        .output()
        .unwrap();
    assert!(inspect_std.status.success());
    let inspect_json = String::from_utf8_lossy(&inspect_std.stdout);
    assert!(
        inspect_json.contains("\"Array::map\"") || inspect_json.contains("\"map\""),
        "expected std/src/array.ril symbols in ril inspect output, got: {inspect_json}"
    );
    let fix_ok = Command::new(ril_bin())
        .args(["fix", "--check"])
        .arg(repo_root.join("dev/tools/commit_msg"))
        .output()
        .unwrap();
    assert!(
        fix_ok.status.success(),
        "ril fix --check dev/tools/commit_msg failed:\n{}",
        String::from_utf8_lossy(&fix_ok.stderr)
    );
}

#[test]
fn cli_lint_compact_format_and_strict_pedantic_flags() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("sample.ril");
    std::fs::write(
        &file,
        concat!(
            "pub fn f(x: int, n: int, a: ?int, b: ?int) -> int {\n",
            "    let ok = x >= 0 && x < n\n",
            "    if !ok {\n",
            "        return 0\n",
            "    }\n",
            "    match a {\n",
            "        Some(u) -> match b {\n",
            "            Some(v) -> u + v\n",
            "            None -> u\n",
            "        }\n",
            "        None -> 0\n",
            "    }\n",
            "}\n",
        ),
    )
    .unwrap();

    // Default compact output reports prefer_in_range, NOT pedantic nested_match_to_tuple.
    let compact = Command::new(ril_bin())
        .args(["lint", "--message-format", "compact"])
        .arg(&file)
        .output()
        .unwrap();
    let compact_stderr = String::from_utf8_lossy(&compact.stderr);
    assert!(
        compact_stderr.contains("warn[prefer_in_range]") && compact_stderr.contains("(fix: safe)"),
        "expected compact prefer_in_range line, got:\n{compact_stderr}"
    );
    assert!(
        !compact_stderr.contains("nested_match_to_tuple"),
        "pedantic rule should not fire without --strict:\n{compact_stderr}"
    );

    // --strict enables pedantic rules like nested_match_to_tuple.
    let strict = Command::new(ril_bin())
        .args(["lint", "--strict", "--message-format", "compact"])
        .arg(&file)
        .output()
        .unwrap();
    let strict_stderr = String::from_utf8_lossy(&strict.stderr);
    assert!(
        strict_stderr.contains("warn[nested_match_to_tuple]"),
        "expected nested_match_to_tuple under --strict, got:\n{strict_stderr}"
    );

    // --list-rules marks pedantic rules.
    let list = Command::new(ril_bin())
        .args(["lint", "--list-rules"])
        .output()
        .unwrap();
    let list_stdout = String::from_utf8_lossy(&list.stdout);
    assert!(
        list_stdout.contains("cognitive_complexity") && list_stdout.contains("[pedantic]"),
        "expected [pedantic] marker in --list-rules output"
    );
}

#[test]
fn cli_inspect_behavioral_facts_and_on_disk_rili_packages() {
    let dir = tempfile::tempdir().unwrap();

    // 1. `ril inspect --format json` behavioral facts (pure/total/may_panic/may_abort/may_diverge)
    let inspect_file = dir.path().join("behavior.ril");
    fs::write(
        &inspect_file,
        "pub fn add_pure(a: int, b: int) -> int { a + b }\n\
         pub fn may_fail(n: int) -> int { if n < 0 { panic(\"negative\") }\n n }\n",
    )
    .unwrap();
    let inspect = Command::new(ril_bin())
        .arg("inspect")
        .arg(&inspect_file)
        .output()
        .unwrap();
    assert!(
        inspect.status.success(),
        "ril inspect failed: {}",
        String::from_utf8_lossy(&inspect.stderr)
    );
    let report: serde_json::Value =
        serde_json::from_slice(&inspect.stdout).expect("valid inspect JSON");
    let symbols = report["symbols"].as_array().expect("symbols array");
    let find_fn = |name: &str| {
        symbols
            .iter()
            .find(|f| {
                f["sym"]
                    .as_str()
                    .is_some_and(|s| s == name || s.ends_with(&format!("::{name}")))
            })
            .unwrap_or_else(|| panic!("missing symbol `{name}` in inspect output: {report}"))
    };
    let add_pure = find_fn("add_pure");
    assert_eq!(add_pure["pure"], true);
    assert_eq!(add_pure["total"], true);
    assert!(add_pure.get("may_panic").is_none());
    assert!(add_pure.get("may_abort").is_none());
    assert!(add_pure.get("may_diverge").is_none());
    let may_fail = find_fn("may_fail");
    assert_eq!(may_fail["pure"], true);
    assert!(may_fail.get("total").is_none());
    assert!(
        may_fail["may_panic"]
            .as_array()
            .is_some_and(|a| !a.is_empty())
    );

    // 2. On-disk `.rili` opaque(pkg) sealing (`E0308` outside provider package)
    let opaque_root = dir.path().join("opaque_pkg");
    let prov = opaque_root.join("provider");
    let cons = opaque_root.join("consumer");
    fs::create_dir_all(prov.join("src")).unwrap();
    fs::create_dir_all(cons.join("src")).unwrap();
    fs::write(prov.join("ril.toml"), "[package]\nname = \"provider\"\n").unwrap();
    fs::write(
        prov.join("src/token.ril"),
        "pub type(pkg) nom Token(.{ id: int })\npub fn make(id: int) -> Token { Token::(.{ id }) }\n",
    )
    .unwrap();
    fs::write(
        prov.join("src/helper.ril"),
        "use pkg/token\npub fn read_id(t: Token::Token) -> int { t._.id }\n",
    )
    .unwrap();
    let iface_dir = opaque_root.join("provider_ifaces");
    fs::create_dir_all(&iface_dir).unwrap();
    let emit_token = Command::new(ril_bin())
        .args(["check", "--emit-interface"])
        .arg(iface_dir.join("token.rili"))
        .arg(prov.join("src/token.ril"))
        .output()
        .unwrap();
    assert!(
        emit_token.status.success(),
        "emit token.rili failed: {}",
        String::from_utf8_lossy(&emit_token.stderr)
    );
    let emit_helper = Command::new(ril_bin())
        .args(["check", "--emit-interface"])
        .arg(iface_dir.join("helper.rili"))
        .arg(prov.join("src/helper.ril"))
        .output()
        .unwrap();
    assert!(
        emit_helper.status.success(),
        "emit helper.rili failed: {}",
        String::from_utf8_lossy(&emit_helper.stderr)
    );
    fs::write(
        cons.join("ril.toml"),
        "[package]\nname = \"consumer\"\n\n[dependencies]\nprovider = \"../provider_ifaces\"\n",
    )
    .unwrap();
    fs::write(
        cons.join("src/consumer.ril"),
        "use provider/token\nuse provider/helper\npub fn ok() -> int { Helper::read_id(Token::make(7)) }\npub fn bad() -> int { let t = Token::make(7)\n t._.id }\n",
    )
    .unwrap();
    let check_cons = Command::new(ril_bin())
        .args(["check"])
        .arg(&cons)
        .output()
        .unwrap();
    assert!(!check_cons.status.success());
    let cons_err = String::from_utf8_lossy(&check_cons.stderr);
    assert!(
        cons_err.contains("E0308"),
        "expected E0308 on external opaque(pkg) projection via .rili, got:\n{cons_err}"
    );

    // 3. On-disk `.rili` published contracts (`via` + static proof invariants)
    let pub_root = dir.path().join("pub_contracts");
    let p_dir = pub_root.join("provider");
    let c_dir = pub_root.join("consumer");
    fs::create_dir_all(p_dir.join("src")).unwrap();
    fs::create_dir_all(c_dir.join("src")).unwrap();
    fs::write(p_dir.join("ril.toml"), "[package]\nname = \"provider\"\n").unwrap();
    fs::write(
        p_dir.join("src/provider.ril"),
        "pub type Counter = .{ var value: int }\n\
pub type nom Port(1..=65535)\n\
pub mut fn bump(mut c: Counter, delta: int |> Positive) -> () { c.value += delta }\n\
pub fn peek(via c: Counter) -> int { c.value }\n\
pub fn make_port(n: 1..=65535) -> Port { Port::(n) }\n",
    )
    .unwrap();
    fs::write(
        c_dir.join("ril.toml"),
        "[package]\nname = \"consumer\"\n\n[dependencies]\nprovider = \"../provider\"\n",
    )
    .unwrap();
    fs::write(
        c_dir.join("src/main.ril"),
        "use std/io\nuse provider\nfn main() @io -> () {\n    with Io::host()\n    let mut c = Provider::Counter.{ var value: 40 }\n    Provider::bump(mut c, 2)\n    let v = Provider::peek(ref c)\n    let p = Provider::make_port(15)\n    let port_num = p._\n    Io::println(\"{v}:{port_num}\")\n}\n",
    )
    .unwrap();
    let run_pub = Command::new(ril_bin())
        .args(["run"])
        .arg(&c_dir)
        .output()
        .unwrap();
    assert!(
        run_pub.status.success(),
        "published contracts run failed: {}",
        String::from_utf8_lossy(&run_pub.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run_pub.stdout), "42:15\n");
}

#[test]
fn cli_ariadne_compile_errors_and_default_workspace_incremental_cache() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    // Simulate a git workspace with an outer ril.toml and a nested package ril.toml.
    fs::create_dir_all(root.join(".git")).unwrap();
    fs::write(root.join("ril.toml"), "[package]\nname = \"ws\"\n").unwrap();
    let pkg = root.join("subpkg");
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::write(pkg.join("ril.toml"), "[package]\nname = \"subpkg\"\n").unwrap();

    // 1. Broken program with `std/io` (exercises isolated JIT worker pre-check!) renders ariadne on build/run/emit-ir.
    let bad_main = pkg.join("src/main.ril");
    fs::write(
        &bad_main,
        "use std/io\nfn main() @io -> () {\n    with Io::host()\n    let x: int = \"bad\"\n    Io::println(\"{x}\")\n}\n",
    )
    .unwrap();
    let out_bin = dir.path().join("bad_out");
    for (label, args) in [
        (
            "build",
            vec![
                "build".to_owned(),
                "--no-incremental".to_owned(),
                "-o".to_owned(),
                out_bin.to_string_lossy().into_owned(),
                pkg.to_string_lossy().into_owned(),
            ],
        ),
        (
            "run-jit",
            vec![
                "run".to_owned(),
                "--no-incremental".to_owned(),
                pkg.to_string_lossy().into_owned(),
            ],
        ),
        (
            "emit-ir",
            vec![
                "emit-ir".to_owned(),
                "--no-incremental".to_owned(),
                pkg.to_string_lossy().into_owned(),
            ],
        ),
    ] {
        let out = Command::new(ril_bin()).args(&args).output().unwrap();
        assert!(!out.status.success(), "{label} should fail on type error");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("[E0301]") && stderr.contains("pkg/main.ril"),
            "{label} must render ariadne diagnostic with code & file path, got:\n{stderr}"
        );
    }

    // 2. Valid program: `--no-incremental` writes nothing; default check/lint/build populates outermost `<root>/target/ril-cache`.
    fs::write(
        &bad_main,
        "use std/io\nfn main() @io -> () {\n    with Io::host()\n    Io::println(\"ok\")\n}\n",
    )
    .unwrap();
    let cache_dir = root.join("target").join("ril-cache");
    assert!(!cache_dir.exists());

    let no_inc = Command::new(ril_bin())
        .args(["check", "--no-incremental"])
        .arg(&pkg)
        .output()
        .unwrap();
    assert!(
        no_inc.status.success(),
        "check --no-incremental failed: {}",
        String::from_utf8_lossy(&no_inc.stderr)
    );
    assert!(
        !cache_dir.exists() && !pkg.join("target").exists(),
        "--no-incremental must not create target/ril-cache"
    );

    let default_check = Command::new(ril_bin())
        .arg("check")
        .arg(&pkg)
        .output()
        .unwrap();
    assert!(
        default_check.status.success(),
        "default check failed: {}",
        String::from_utf8_lossy(&default_check.stderr)
    );
    assert!(
        cache_dir.is_dir(),
        "default workspace check must populate outermost target/ril-cache"
    );
    assert!(
        !pkg.join("target").exists(),
        "nested package must NOT create its own target/ directory"
    );

    let default_lint = Command::new(ril_bin())
        .args(["lint", "--deny", "warnings"])
        .arg(&pkg)
        .output()
        .unwrap();
    assert!(
        default_lint.status.success(),
        "default lint failed: {}",
        String::from_utf8_lossy(&default_lint.stderr)
    );
    let cached_lint = Command::new(ril_bin())
        .args(["lint", "--deny", "warnings"])
        .arg(&pkg)
        .output()
        .unwrap();
    assert!(
        cached_lint.status.success(),
        "cached lint failed: {}",
        String::from_utf8_lossy(&cached_lint.stderr)
    );
}

fn serde_json_escape(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + 2);
    out.push('"');
    for ch in text.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

#[test]
fn cli_workspace_multi_target_check_build_test_fmt_lint() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::write(
        root.join("ril.toml"),
        "[workspace]\nmembers = [\"core\", \"sim\", \"cloud\", \"edge\", \"firmware\"]\n",
    )
    .unwrap();

    // 1. Shared pure zero-alloc library `core`.
    let core_dir = root.join("core");
    fs::create_dir_all(core_dir.join("src")).unwrap();
    fs::write(core_dir.join("ril.toml"), "[package]\nname = \"core\"\n").unwrap();
    fs::write(
        core_dir.join("src/core.ril"),
        "pub fn clamp_u16(x: int) -> int {\n    match {\n        x < 0 -> 0\n        x > 65535 -> 65535\n        _ -> x\n    }\n}\n",
    )
    .unwrap();
    fs::write(
        core_dir.join("src/core_test.ril"),
        "use std/test::(Case, assert_eq)\nuse pkg as Core\n\nmeta[Case]\nfn core_clamp_works() -> () {\n    assert_eq(Core::clamp_u16(-5), 0)\n    assert_eq(Core::clamp_u16(42), 42)\n    assert_eq(Core::clamp_u16(70000), 65535)\n}\n",
    )
    .unwrap();

    // 2. `sim` targeting `js/browser`.
    let sim_dir = root.join("sim");
    fs::create_dir_all(sim_dir.join("src")).unwrap();
    fs::write(
        sim_dir.join("ril.toml"),
        "[package]\nname = \"sim\"\ntarget = \"js/browser\"\n\n[dependencies]\ncore = \"../core\"\n",
    )
    .unwrap();
    fs::write(
        sim_dir.join("src/main.ril"),
        "use std/io\nuse core\n\nfn main() @io -> () {\n    with Io::output_host()\n    Io::println(\"{Core::clamp_u16(123)}\")\n}\n",
    )
    .unwrap();
    fs::write(
        sim_dir.join("src/sim_test.ril"),
        "use std/test::(Case, assert_eq)\nuse core\n\nmeta[Case]\nfn sim_uses_core() -> () {\n    assert_eq(Core::clamp_u16(123), 123)\n}\n",
    )
    .unwrap();

    // 3. `cloud` targeting `py`.
    let cloud_dir = root.join("cloud");
    fs::create_dir_all(cloud_dir.join("src")).unwrap();
    fs::write(
        cloud_dir.join("ril.toml"),
        "[package]\nname = \"cloud\"\ntarget = \"py\"\n\n[dependencies]\ncore = \"../core\"\n",
    )
    .unwrap();
    fs::write(
        cloud_dir.join("src/main.ril"),
        "use std/io\nuse core\n\nfn main() @io -> () {\n    with Io::host()\n    Io::println(\"{Core::clamp_u16(456)}\")\n}\n",
    )
    .unwrap();
    fs::write(
        cloud_dir.join("src/cloud_test.ril"),
        "use std/test::(Case, assert_eq)\nuse core\n\nmeta[Case]\nfn cloud_uses_core() -> () {\n    assert_eq(Core::clamp_u16(456), 456)\n}\n",
    )
    .unwrap();

    // 4. `edge` targeting `native`.
    let edge_dir = root.join("edge");
    fs::create_dir_all(edge_dir.join("src")).unwrap();
    fs::write(
        edge_dir.join("ril.toml"),
        "[package]\nname = \"edge\"\ntarget = \"native\"\n\n[dependencies]\ncore = \"../core\"\n",
    )
    .unwrap();
    fs::write(
        edge_dir.join("src/main.ril"),
        "use std/io\nuse core\n\nfn main() @io -> () {\n    with Io::host()\n    Io::println(\"edge:{Core::clamp_u16(789)}\")\n}\n",
    )
    .unwrap();
    fs::write(
        edge_dir.join("src/edge_test.ril"),
        "use std/test::(Case, assert_eq)\nuse core\n\nmeta[Case]\nfn edge_uses_core() -> () {\n    assert_eq(Core::clamp_u16(789), 789)\n}\n",
    )
    .unwrap();

    // 5. `firmware` targeting `c` freestanding with `no = ["alloc"]` and relative `out_dir = "gen"`.
    let fw_dir = root.join("firmware");
    fs::create_dir_all(fw_dir.join("src")).unwrap();
    fs::write(
        fw_dir.join("ril.toml"),
        "[package]\nname = \"firmware\"\ntarget = \"c\"\nno = [\"alloc\"]\n\n[dependencies]\ncore = \"../core\"\n\n[target.c]\nout_dir = \"gen\"\nfreestanding = true\n",
    )
    .unwrap();
    fs::write(
        fw_dir.join("src/main.ril"),
        "use core\n\nfn main() -> () {\n    let _ = Core::clamp_u16(99999)\n}\n",
    )
    .unwrap();
    fs::write(
        fw_dir.join("src/fw_test.ril"),
        "use std/test::(Case)\nuse core\n\nmeta[Case]\nfn fw_no_alloc_check() -> () {\n    if Core::clamp_u16(99999) != 65535 {\n        panic(\"clamp failed\")\n    }\n}\n",
    )
    .unwrap();

    // Format all files first, then verify `--workspace --check` & `lint --workspace --deny warnings`.
    let fmt_all = Command::new(ril_bin())
        .current_dir(root)
        .args(["fmt", "--workspace"])
        .output()
        .unwrap();
    assert!(
        fmt_all.status.success(),
        "fmt --workspace failed: {}",
        String::from_utf8_lossy(&fmt_all.stderr)
    );
    let fmt_chk = Command::new(ril_bin())
        .current_dir(root)
        .args(["fmt", "--workspace", "--check"])
        .output()
        .unwrap();
    assert!(
        fmt_chk.status.success(),
        "fmt --workspace --check failed: {}",
        String::from_utf8_lossy(&fmt_chk.stderr)
    );
    let lint_ws = Command::new(ril_bin())
        .current_dir(root)
        .args(["lint", "--workspace", "--deny", "warnings"])
        .output()
        .unwrap();
    assert!(
        lint_ws.status.success(),
        "lint --workspace failed: {}",
        String::from_utf8_lossy(&lint_ws.stderr)
    );

    // Check whole workspace and single member selection (`-p`), plus multi-member flag guards.
    let check_ws = Command::new(ril_bin())
        .current_dir(root)
        .args(["check", "--workspace"])
        .output()
        .unwrap();
    assert!(
        check_ws.status.success(),
        "check --workspace failed: {}",
        String::from_utf8_lossy(&check_ws.stderr)
    );
    let check_one = Command::new(ril_bin())
        .current_dir(root)
        .args(["check", "-p", "firmware"])
        .output()
        .unwrap();
    assert!(
        check_one.status.success(),
        "check -p firmware failed: {}",
        String::from_utf8_lossy(&check_one.stderr)
    );
    let bad_pkg = Command::new(ril_bin())
        .current_dir(root)
        .args(["check", "-p", "nonexistent"])
        .output()
        .unwrap();
    assert!(!bad_pkg.status.success());
    let bad_emit = Command::new(ril_bin())
        .current_dir(root)
        .args(["check", "--workspace", "--emit-interface", "out.rili"])
        .output()
        .unwrap();
    assert!(!bad_emit.status.success());

    // Build whole workspace: each member emits to its own directory (relative `out_dir` inside member!).
    let bad_build_out = Command::new(ril_bin())
        .current_dir(root)
        .args(["build", "--workspace", "-o", "single_out"])
        .output()
        .unwrap();
    assert!(!bad_build_out.status.success());

    let build_ws = Command::new(ril_bin())
        .current_dir(root)
        .args(["build", "--workspace"])
        .output()
        .unwrap();
    assert!(
        build_ws.status.success(),
        "build --workspace failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&build_ws.stdout),
        String::from_utf8_lossy(&build_ws.stderr)
    );
    assert!(core_dir.join("dist/libcore.a").is_file());
    assert!(core_dir.join("dist/core.h").is_file());
    assert!(core_dir.join("dist/core.rili").is_file());
    assert!(sim_dir.join("dist/sim.mjs").is_file());
    assert!(cloud_dir.join("dist/cloud.py").is_file());
    let edge_bin = edge_dir.join(format!("dist/edge{}", std::env::consts::EXE_SUFFIX));
    assert!(edge_bin.is_file(), "missing {}", edge_bin.display());
    let edge_run = Command::new(&edge_bin).output().unwrap();
    assert!(edge_run.status.success());
    assert_eq!(String::from_utf8_lossy(&edge_run.stdout), "edge:789\n");
    assert!(
        fw_dir.join("gen/firmware.c").is_file(),
        "relative [target.c].out_dir must resolve inside firmware/gen/"
    );
    assert!(
        !root.join("gen").exists(),
        "relative member out_dir must NOT leak into workspace root"
    );

    // Test whole workspace natively (all 5 members including js/browser, py, and c/no-alloc!).
    let test_ws = Command::new(ril_bin())
        .current_dir(root)
        .args(["test", "--workspace"])
        .output()
        .unwrap();
    assert!(
        test_ws.status.success(),
        "test --workspace failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&test_ws.stdout),
        String::from_utf8_lossy(&test_ws.stderr)
    );
    let test_stdout = String::from_utf8_lossy(&test_ws.stdout);
    assert!(
        test_stdout.contains("5 passed, 0 failed"),
        "expected all 5 workspace member tests to pass, got:\n{test_stdout}"
    );
}

#[test]
fn cli_workspace_hybrid_root_exclusion_and_nested_workspace_rejection() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src")).unwrap();
    fs::create_dir_all(root.join("subpkg/src")).unwrap();
    fs::write(
        root.join("ril.toml"),
        "[package]\nname = \"root_app\"\n\n[workspace]\nmembers = [\"subpkg\"]\n",
    )
    .unwrap();
    fs::write(root.join("src/main.ril"), "fn main() -> () {\n    ()\n}\n").unwrap();
    fs::write(
        root.join("subpkg/ril.toml"),
        "[package]\nname = \"subpkg\"\n",
    )
    .unwrap();
    // Intentionally badly formatted file inside `subpkg`.
    fs::write(
        root.join("subpkg/src/main.ril"),
        "fn main()->(){    ()   }\n",
    )
    .unwrap();

    // Selecting only `-p root_app` must exclude `subpkg` so `fmt --check` passes!
    let fmt_root_only = Command::new(ril_bin())
        .current_dir(root)
        .args(["fmt", "-p", "root_app", "--check"])
        .output()
        .unwrap();
    assert!(
        fmt_root_only.status.success(),
        "fmt -p root_app --check should exclude subpkg, stderr:\n{}",
        String::from_utf8_lossy(&fmt_root_only.stderr)
    );
    // `--workspace` includes `subpkg` so `fmt --check` fails.
    let fmt_all = Command::new(ril_bin())
        .current_dir(root)
        .args(["fmt", "--workspace", "--check"])
        .output()
        .unwrap();
    assert!(!fmt_all.status.success());

    // Nested `[workspace]` inside a member must be rejected!
    fs::write(
        root.join("subpkg/ril.toml"),
        "[package]\nname = \"subpkg\"\n\n[workspace]\nmembers = [\"inner\"]\n",
    )
    .unwrap();
    let nested = Command::new(ril_bin())
        .current_dir(root)
        .args(["check", "--workspace"])
        .output()
        .unwrap();
    assert!(!nested.status.success());
    let stderr = String::from_utf8_lossy(&nested.stderr);
    assert!(
        stderr.contains("nested `[workspace]`"),
        "expected nested workspace error, got:\n{stderr}"
    );
}

#[test]
fn cli_target_build_rt_check_rt_and_native_manifest_options() {
    let dir = tempfile::tempdir().unwrap();
    let rt_dir = dir.path().join("prebuilt_rt");

    // 1. Build core runtime archive into a custom `--out-dir` for host triple.
    let build_rt = Command::new(ril_bin())
        .args(["target", "build-rt", "--core-only", "--out-dir"])
        .arg(&rt_dir)
        .output()
        .unwrap();
    assert!(
        build_rt.status.success(),
        "target build-rt failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&build_rt.stdout),
        String::from_utf8_lossy(&build_rt.stderr)
    );
    let host_triple = lang_driver::host_target_triple();
    let expected_core = rt_dir
        .join(&host_triple)
        .join(if cfg!(target_env = "msvc") {
            "lrt_core.lib"
        } else {
            "liblrt_core.a"
        });
    assert!(
        expected_core.is_file(),
        "expected built core archive at {}",
        expected_core.display()
    );

    // 2. `ril target check-rt --core-only --rt-dir <rt_dir>` reports ready and exits 0.
    let check_host = Command::new(ril_bin())
        .args(["target", "check-rt", "--core-only", "--rt-dir"])
        .arg(&rt_dir)
        .output()
        .unwrap();
    assert!(
        check_host.status.success(),
        "target check-rt failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&check_host.stdout),
        String::from_utf8_lossy(&check_host.stderr)
    );
    let check_out = String::from_utf8_lossy(&check_host.stdout);
    assert!(
        check_out.contains("(ready)") && check_out.contains("(ok)"),
        "unexpected check-rt output:\n{check_out}"
    );

    // 3. `ril target check-rt` for an unbuilt cross triple reports `(cross)` and `missing`.
    let empty_rt = dir.path().join("empty_rt");
    fs::create_dir_all(&empty_rt).unwrap();
    let check_cross = Command::new(ril_bin())
        .args([
            "target",
            "check-rt",
            "--triple",
            "aarch64-unknown-linux-musl",
            "--rt-dir",
        ])
        .arg(&empty_rt)
        .output()
        .unwrap();
    assert!(!check_cross.status.success());
    let cross_out = String::from_utf8_lossy(&check_cross.stdout);
    assert!(
        cross_out.contains("aarch64-unknown-linux-musl (cross)")
            && cross_out.contains("lrt_core: missing"),
        "unexpected cross check-rt output:\n{cross_out}"
    );

    // 4. Reject 32-bit MCU triple in `ril target check-rt`.
    let bad_triple = Command::new(ril_bin())
        .args(["target", "check-rt", "--triple", "thumbv6m-none-eabi"])
        .output()
        .unwrap();
    assert!(!bad_triple.status.success());

    // 5. Build a `@no(gc)` native package consuming `[target.native].rt_dir` from `ril.toml`.
    let pkg_dir = dir.path().join("edge_nogc");
    fs::create_dir_all(pkg_dir.join("src")).unwrap();
    fs::write(
        pkg_dir.join("ril.toml"),
        "[package]\nname = \"edge_nogc\"\ntarget = \"native\"\nno = [\"gc\"]\n\n[target.native]\nrt_dir = \"../prebuilt_rt\"\n",
    )
    .unwrap();
    fs::write(
        pkg_dir.join("src/main.ril"),
        "use std/bits\nuse std/sys\n\nfn main() @no(gc) -> () {\n    match Sys::Buffer::alloc<U8>(4, 7) {\n        Ok(b) -> {\n            defer Sys::Buffer::free(b)\n            let _ = Bits::rotate_left_u32(b[0], 3)\n        }\n        Err(_) -> ()\n    }\n}\n",
    )
    .unwrap();
    let build_pkg = Command::new(ril_bin())
        .current_dir(&pkg_dir)
        .args(["build"])
        .output()
        .unwrap();
    assert!(
        build_pkg.status.success(),
        "build with [target.native].rt_dir failed:\n{}",
        String::from_utf8_lossy(&build_pkg.stderr)
    );
    let bin = pkg_dir.join(format!("dist/edge_nogc{}", std::env::consts::EXE_SUFFIX));
    assert!(bin.is_file());
    let run_bin = Command::new(&bin).output().unwrap();
    assert!(run_bin.status.success());
}

#[test]
fn cli_doc_and_ai_diagnostics_workflow() {
    let dir = tempfile::tempdir().unwrap();

    // 1. `ril doc std` overview, `ril doc std/array`, `--search`, `--symbol`, `--no gc --format json`.
    let overview = Command::new(ril_bin())
        .args(["doc", "std"])
        .output()
        .unwrap();
    assert!(
        overview.status.success(),
        "ril doc std failed: {}",
        String::from_utf8_lossy(&overview.stderr)
    );
    let overview_out = String::from_utf8_lossy(&overview.stdout);
    assert!(
        overview_out.contains("std/array")
            && overview_out.contains("std/sys")
            && overview_out.contains("std/core"),
        "expected stdlib overview entries, got:\n{overview_out}"
    );

    let array_map = Command::new(ril_bin())
        .args(["doc", "std/array", "--symbol", "map"])
        .output()
        .unwrap();
    assert!(array_map.status.success());
    let array_map_out = String::from_utf8_lossy(&array_map.stdout);
    assert!(
        array_map_out.contains("pub ref fn map<T, U>"),
        "expected Array::map signature, got:\n{array_map_out}"
    );

    let search = Command::new(ril_bin())
        .args(["doc", "std", "--search", "rotate_left_u32"])
        .output()
        .unwrap();
    assert!(search.status.success());
    let search_out = String::from_utf8_lossy(&search.stdout);
    assert!(
        search_out.contains("std/bits") && search_out.contains("rotate_left_u32"),
        "expected search hit in std/bits, got:\n{search_out}"
    );

    let sys_nogc = Command::new(ril_bin())
        .args(["doc", "std/sys", "--no", "gc", "--format", "json"])
        .output()
        .unwrap();
    assert!(
        sys_nogc.status.success(),
        "ril doc std/sys --no gc failed: {}",
        String::from_utf8_lossy(&sys_nogc.stderr)
    );
    let doc_json: serde_json::Value =
        serde_json::from_slice(&sys_nogc.stdout).expect("valid ril doc json");
    assert_eq!(doc_json["target"], "std/sys");
    assert_eq!(doc_json["no_filter"], serde_json::json!(["gc"]));
    let items = doc_json["modules"][0]["items"]
        .as_array()
        .expect("items array");
    assert!(!items.is_empty(), "expected @no(gc) items in std/sys");

    // 2. Local file `ril doc <file.ril>`.
    let doc_src = dir.path().join("lib.ril");
    fs::write(
        &doc_src,
        "-- Adds one to x.\npub fn inc(x: int) -> int {\n    x + 1\n}\n",
    )
    .unwrap();
    let local_doc = Command::new(ril_bin())
        .args(["doc"])
        .arg(&doc_src)
        .output()
        .unwrap();
    assert!(local_doc.status.success());
    let local_out = String::from_utf8_lossy(&local_doc.stdout);
    assert!(
        local_out.contains("Adds one to x.") && local_out.contains("pub fn inc(x: int) -> int"),
        "unexpected local ril doc output:\n{local_out}"
    );

    // 3. `ril check --with-lint` surfaces compiler + lint diagnostics, human `fix (safe):`, and footer hint.
    let lint_file = dir.path().join("with_lint.ril");
    fs::write(
        &lint_file,
        "pub fn bounded(x: int, n: int) -> bool {\n    x >= 0 && x < n\n}\n",
    )
    .unwrap();
    let check_lint = Command::new(ril_bin())
        .args(["check", "--with-lint"])
        .arg(&lint_file)
        .output()
        .unwrap();
    let check_lint_err = String::from_utf8_lossy(&check_lint.stderr);
    assert!(
        check_lint_err.contains("prefer_in_range")
            && check_lint_err.contains("fix (safe):")
            && check_lint_err.contains("auto-fixable; run `ril fix"),
        "expected prefer_in_range + human fix summary + footer hint, got:\n{check_lint_err}"
    );

    // 4. Parser `=>` help, HIR stdlib import hint (`use std/fs`), and E0612 help + call-site label.
    let syntax_hint_file = dir.path().join("fat_arrow.ril");
    fs::write(
        &syntax_hint_file,
        "pub fn f(x: int) -> int {\n    match x {\n        0 => 1\n        _ -> 2\n    }\n}\n",
    )
    .unwrap();
    let fat_arrow = Command::new(ril_bin())
        .args(["check"])
        .arg(&syntax_hint_file)
        .output()
        .unwrap();
    assert!(!fat_arrow.status.success());
    let fat_err = String::from_utf8_lossy(&fat_arrow.stderr);
    assert!(
        fat_err.contains("E0124")
            && fat_err.contains("found '=>'")
            && fat_err.contains("Ril uses '->'"),
        "expected E0124 with found '=>' and help, got:\n{fat_err}"
    );

    let import_hint_file = dir.path().join("missing_fs.ril");
    fs::write(
        &import_hint_file,
        "pub fn f() -> () {\n    let _ = Fs::read_text(\"a\")\n}\n",
    )
    .unwrap();
    let missing_fs = Command::new(ril_bin())
        .args(["check"])
        .arg(&import_hint_file)
        .output()
        .unwrap();
    assert!(!missing_fs.status.success());
    let fs_err = String::from_utf8_lossy(&missing_fs.stderr);
    assert!(
        fs_err.contains("E0204") && fs_err.contains("use std/fs"),
        "expected E0204 stdlib import hint, got:\n{fs_err}"
    );

    // 5. `ril fix` auto-fixes missing `mut fn` prefix (E0510) and prints remaining unfixable errors.
    let prefix_file = dir.path().join("fix_prefix.ril");
    fs::write(
        &prefix_file,
        "pub fn bump(mut xs: []int) -> () {\n    Array::push(mut xs, 1)\n}\n",
    )
    .unwrap();
    let fix_prefix = Command::new(ril_bin())
        .args(["fix"])
        .arg(&prefix_file)
        .output()
        .unwrap();
    assert!(
        fix_prefix.status.success(),
        "ril fix failed to fix mut fn prefix:\n{}",
        String::from_utf8_lossy(&fix_prefix.stderr)
    );
    let fixed_src = fs::read_to_string(&prefix_file).unwrap();
    assert!(
        fixed_src.contains("pub mut fn bump("),
        "expected `pub mut fn bump(`, got:\n{fixed_src}"
    );

    let unfixable_file = dir.path().join("unfixable.ril");
    fs::write(
        &unfixable_file,
        "pub fn bad() -> int {\n    \"not_an_int\"\n}\n",
    )
    .unwrap();
    let fix_rem = Command::new(ril_bin())
        .args(["fix"])
        .arg(&unfixable_file)
        .output()
        .unwrap();
    assert!(!fix_rem.status.success());
    let rem_err = String::from_utf8_lossy(&fix_rem.stderr);
    assert!(
        rem_err.contains("1 remaining error(s)") && rem_err.contains("E0301"),
        "expected ril fix to print remaining error details, got:\n{rem_err}"
    );
}

#[test]
fn cli_doc_uses_package_import_paths_and_expands_local_reexports() {
    let dir = tempfile::tempdir().unwrap();
    let pkg = dir.path().join("tests/library");
    let src = pkg.join("src");
    fs::create_dir_all(src.join("wire")).unwrap();
    fs::write(pkg.join("ril.toml"), "[package]\nname = \"protocol\"\n").unwrap();
    fs::write(
        src.join("protocol.ril"),
        "pub use pkg/api::answer\npub use pkg/wire as Wire\n",
    )
    .unwrap();
    fs::write(src.join("api.ril"), "pub use pkg/wire::answer\n").unwrap();
    fs::write(
        src.join("wire/wire.ril"),
        "pub fn answer() -> int { 42 }\nfn hidden() -> int { 0 }\n",
    )
    .unwrap();
    fs::write(src.join("api_test.ril"), "pub fn test_only() -> () {}\n").unwrap();
    let doc = |path: &str| -> serde_json::Value {
        let result = Command::new(ril_bin())
            .current_dir(dir.path())
            .args(["doc", path, "--expand", "--format", "json"])
            .output()
            .unwrap();
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        serde_json::from_slice(&result.stdout).unwrap()
    };
    let report = doc("tests/library");
    assert_eq!(report["target"], "protocol");
    let modules = report["modules"].as_array().unwrap();
    assert_eq!(modules.len(), 3);
    assert_eq!(modules[0]["module"], "protocol");
    assert_eq!(modules[1]["module"], "protocol/api");
    assert_eq!(modules[2]["module"], "protocol/wire");
    let items = &modules[0]["items"];
    assert_eq!(items[0]["qualified"], "Protocol::answer");
    assert_eq!(items[0]["signature"], "pub fn answer() -> int");
    assert_eq!(items[1]["qualified"], "Protocol::Wire");
    assert_eq!(modules[2]["items"].as_array().unwrap().len(), 1);
    let single = doc("tests/library/src/protocol.ril");
    assert_eq!(single["modules"], serde_json::json!([modules[0]]));

    // Ril allows mutually recursive glob re-exports in the same directory.
    fs::write(
        src.join("a.ril"),
        "pub use pkg/b::*\npub fn fa() -> int { 1 }\n",
    )
    .unwrap();
    fs::write(
        src.join("b.ril"),
        "pub use pkg/a::*\npub fn fb() -> int { 2 }\n",
    )
    .unwrap();
    let cycle = doc("tests/library/src/a.ril");
    let items = cycle["modules"][0]["items"].as_array().unwrap();
    assert_eq!(items.len(), 2);
    assert!(items.iter().any(|i| i["qualified"] == "A::fb"));
}

#[test]
fn cli_doc_filters_each_declaration_and_tracks_sub_contracts() {
    let dir = tempfile::tempdir().unwrap();
    let src = dir.path().join("src");
    fs::create_dir_all(&src).unwrap();
    fs::write(
        dir.path().join("ril.toml"),
        "[package]\nname = \"protocol\"\n",
    )
    .unwrap();
    fs::write(
        src.join("protocol.ril"),
        "pub use pkg/wire::(answer, step)\npub use std/array::repeat\n",
    )
    .unwrap();
    fs::write(
        src.join("wire.ril"),
        r#"
use Bridge::Raw
pub use Pure::answer
sub Pure {
    @no(alloc)
    pub fn answer() -> int { 42 }
    pub fn unlisted() -> int { 22 }
}
sub Bridge {
    @no(Effect::Managed)
    pkg ffi(c) Raw {
        fn count(n: U32) @io -> U32
    }
}
pub fn step(n: U32) @io -> U32 { Raw::count(n) }
"#,
    )
    .unwrap();
    // This module is deliberately unreachable from the package root.
    fs::write(
        src.join("optional.ril"),
        r#"
pub fn answer() -> new []int { [1] }
pub eff Pause { fn wait() @ctl -> () }
pub fn park() @Pause -> () { Pause::wait() }
pub fn alternate() -> bool { false }
"#,
    )
    .unwrap();
    let doc = |args: &[&str]| -> Vec<serde_json::Value> {
        let result = Command::new(ril_bin())
            .current_dir(dir.path())
            .arg("doc")
            .args(args)
            .args(["--format", "json"])
            .output()
            .unwrap();
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        let report: serde_json::Value = serde_json::from_slice(&result.stdout).unwrap();
        report["modules"]
            .as_array()
            .unwrap()
            .iter()
            .flat_map(|m| m["items"].as_array().unwrap().iter().cloned())
            .collect()
    };
    let expanded = doc(&["src/protocol.ril", "--expand"]);
    assert_eq!(expanded.len(), 3);
    assert_eq!(expanded[0]["qualified"], "Protocol::answer");
    assert_eq!(expanded[0]["inherited_no"], serde_json::json!(["alloc"]));
    assert_eq!(expanded[2]["name"], "repeat");

    let items = doc(&[".", "--no", "gc,ctl"]);
    let paths = items
        .iter()
        .map(|i| i["qualified"].as_str().unwrap())
        .collect::<Vec<_>>();
    assert_eq!(
        paths,
        [
            "Protocol::answer",
            "Protocol::step",
            "Optional::alternate",
            "Wire::answer",
            "Wire::step"
        ]
    );
    assert_eq!(items[0]["gc_class"], "no_alloc");
    assert_eq!(items[1]["gc_class"], "alloc");

    let bridge = doc(&[
        "src/wire.ril",
        "--no",
        "gc,ctl,panic",
        "--include-private",
        "--symbol",
        "count",
    ]);
    assert_eq!(bridge.len(), 1);
    assert_eq!(
        bridge[0]["inherited_no"],
        serde_json::json!(["Effect::Managed"])
    );
    for excluded in ["alloc", "block", "io", "abort", "diverge"] {
        let items = doc(&[
            "src/wire.ril",
            "--no",
            excluded,
            "--include-private",
            "--symbol",
            "count",
            "--symbol",
            "step",
        ]);
        assert!(items.is_empty(), "{excluded}: {items:?}");
    }
}

#[test]
fn cli_doc_expand_signatures_auto_fix_hints_and_e0120_help() {
    let dir = tempfile::tempdir().unwrap();

    // 1. `ril doc std` includes dynamic Prelude overview block.
    let overview = Command::new(ril_bin())
        .args(["doc", "std"])
        .output()
        .unwrap();
    assert!(overview.status.success());
    let overview_out = String::from_utf8_lossy(&overview.stdout);
    assert!(
        overview_out.contains("## Prelude")
            && overview_out.contains("Array")
            && overview_out.contains("clone")
            && overview_out.contains("ril doc std/prelude --expand"),
        "expected Prelude overview block in `ril doc std`, got:\n{overview_out}"
    );

    // 2. `ril doc std/array --signatures-only` omits doc comments and prints compact lines.
    let sig_only = Command::new(ril_bin())
        .args(["doc", "std/array", "--signatures-only"])
        .output()
        .unwrap();
    assert!(sig_only.status.success());
    let sig_out = String::from_utf8_lossy(&sig_only.stdout);
    assert!(
        sig_out.contains("# std/array (Array)")
            && sig_out.contains("pub mut fn push")
            && !sig_out.contains("\n\n"),
        "expected compact signatures-only output, got:\n{sig_out}"
    );

    // 3. `ril doc std/prelude --expand` recursively expands re-exported items, sub modules, and sum variants.
    let expanded = Command::new(ril_bin())
        .args(["doc", "std/prelude", "--expand", "--signatures-only"])
        .output()
        .unwrap();
    assert!(expanded.status.success());
    let exp_out = String::from_utf8_lossy(&expanded.stdout);
    for needle in [
        "pub use std/array",
        "pub type sum Option",
        "Option::Some(T)",
        "Option::None",
        "pub type sum Result",
        "Result::Ok(T)",
        "Result::Err(E)",
        "pub linear type(sub) nom Ctl",
        "pub sub Panic",
        "pub sub Effect",
        "pub type Nat",
        "pub ref fn clone",
    ] {
        assert!(
            exp_out.contains(needle),
            "expected `{needle}` in expanded prelude doc, got:\n{exp_out}"
        );
    }

    // 4. `ril check` reports both safe and API-changing auto-fixable counts without running Fix pass.
    let safe_fix_file = dir.path().join("safe_eff.ril");
    fs::write(
        &safe_fix_file,
        "eff Ping {\n    fn ping() -> ()\n}\nfn helper() -> () {\n    Ping::ping()\n}\npub fn main() -> () {\n    with Ping::ping = \\() -> ()\n    helper()\n}\n",
    )
    .unwrap();
    let safe_chk = Command::new(ril_bin())
        .args(["check"])
        .arg(&safe_fix_file)
        .output()
        .unwrap();
    assert!(!safe_chk.status.success());
    let safe_err = String::from_utf8_lossy(&safe_chk.stderr);
    assert!(
        safe_err.contains("E0612") && safe_err.contains("issue(s) are auto-fixable; run `ril fix "),
        "expected safe auto-fix hint for private E0612, got:\n{safe_err}"
    );

    let contract_fix_file = dir.path().join("pub_eff.ril");
    fs::write(
        &contract_fix_file,
        "pub eff Ping {\n    fn ping() -> ()\n}\npub fn exposed() -> () {\n    Ping::ping()\n}\n",
    )
    .unwrap();
    let contract_chk = Command::new(ril_bin())
        .args(["check"])
        .arg(&contract_fix_file)
        .output()
        .unwrap();
    assert!(!contract_chk.status.success());
    let contract_err = String::from_utf8_lossy(&contract_chk.stderr);
    assert!(
        contract_err.contains("E0612")
            && contract_err.contains(
                "API-changing issue(s) are auto-fixable; run `ril fix --allow-api-change "
            ),
        "expected contract auto-fix hint for pub E0612, got:\n{contract_err}"
    );

    // 5. High-frequency E0120 diagnostics include actionable `help:` lines.
    for (filename, src, expected_help) in [
        (
            "else_if.ril",
            "pub fn f(x: int) -> int {\n    if x == 0 { 1 } else if x == 1 { 2 } else { 3 }\n}\n",
            "match { cond1 ->",
        ),
        (
            "for_diverge.ril",
            "pub fn f(n: Nat) -> () {\n    per @diverge 0..n as _ {}\n}\n",
            "loop @diverge",
        ),
        (
            "where_brace.ril",
            "pub fn f(n: Nat) -> () {\n    per 0..n as i where { i >= 0 } {}\n}\n",
            "directly after `where`",
        ),
    ] {
        let p = dir.path().join(filename);
        fs::write(&p, src).unwrap();
        let out = Command::new(ril_bin())
            .args(["check"])
            .arg(&p)
            .output()
            .unwrap();
        assert!(!out.status.success());
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            err.contains("E0120") && err.contains("Help:") && err.contains(expected_help),
            "expected E0120 help containing `{expected_help}` for {filename}, got:\n{err}"
        );
    }

    // 6. Interactive `...` hole probe in `ril check` (without `--with-lint`) surfaces both
    //    type/DBM notes and access/linear notes.
    let hole_file = dir.path().join("hole_probe.ril");
    fs::write(
        &hole_file,
        "pub linear type nom Handle(int)\npub fn build(n: Nat) -> new []int {\n    let h = Handle::(1)\n    if n > 0 {\n        ...\n    } else {\n        let Handle::(_) = h\n        []\n    }\n}\n",
    )
    .unwrap();
    let hole_chk = Command::new(ril_bin())
        .args(["check"])
        .arg(&hole_file)
        .output()
        .unwrap();
    assert!(!hole_chk.status.success());
    let hole_err = String::from_utf8_lossy(&hole_chk.stderr);
    assert!(
        hole_err.contains("E0360")
            && hole_err.contains("expected type: `[]int`")
            && hole_err.contains("known here:")
            && hole_err.contains("n >= 1")
            && hole_err.contains("expected return access: `new`")
            && hole_err.contains("pending linear obligation(s): h: Handle"),
        "expected full interactive hole probe notes in `ril check`, got:\n{hole_err}"
    );
}

#[test]
fn cli_package_root_folding_transitive_deps_and_hybrid_unit() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();

    // Diamond transitive dependencies with distinct local aliases:
    //   app -> mid_a -> (util = leaf)
    //   app -> mid_b -> (base = leaf)
    // `app` never lists `leaf` in its own ril.toml.
    let leaf = root.join("leaf");
    let mid_a = root.join("mid_a");
    let mid_b = root.join("mid_b");
    let app = root.join("app");
    for d in [&leaf, &mid_a, &mid_b, &app] {
        fs::create_dir_all(d.join("src")).unwrap();
    }

    fs::write(leaf.join("ril.toml"), "[package]\nname = \"leaf\"\n").unwrap();
    fs::write(
        leaf.join("src/leaf.ril"),
        "pub type nom Val(int)\npub fn make(n: int) -> Val { Val::(n) }\npub fn get(v: Val) -> int { v._ }\n",
    )
    .unwrap();

    fs::write(
        mid_a.join("ril.toml"),
        "[package]\nname = \"mid_a\"\n\n[dependencies]\nutil = { path = \"../leaf\" }\n",
    )
    .unwrap();
    fs::write(
        mid_a.join("src/mid_a.ril"),
        "use util\npub fn wrap_a(n: int) -> Util::Val { Util::make(n + 10) }\n",
    )
    .unwrap();

    fs::write(
        mid_b.join("ril.toml"),
        "[package]\nname = \"mid_b\"\n\n[dependencies]\nbase = { path = \"../leaf\" }\n",
    )
    .unwrap();
    fs::write(
        mid_b.join("src/mid_b.ril"),
        "use base\nuse pkg/extra\npub fn unwrap_b(v: Base::Val) -> int { Base::get(v) + Extra::bonus() }\n",
    )
    .unwrap();
    fs::write(
        mid_b.join("src/extra.ril"),
        "use pkg as MidB\npub fn bonus() -> int { let _ = MidB::unwrap_b; 2 }\n",
    )
    .unwrap();

    // Hybrid bin+lib package: both `src/main.ril` and `src/app.ril`.
    fs::write(
        app.join("ril.toml"),
        "[package]\nname = \"app\"\n\n[dependencies]\nmid_a = { path = \"../mid_a\" }\nmid_b = { path = \"../mid_b\" }\n",
    )
    .unwrap();
    fs::write(
        app.join("src/app.ril"),
        "use mid_a\nuse mid_b\npub fn compute(x: int) -> int { MidB::unwrap_b(MidA::wrap_a(x)) }\n",
    )
    .unwrap();
    fs::write(
        app.join("src/main.ril"),
        "use std/io\nuse pkg as App\nfn main() @io -> () {\n    with Io::host()\n    Io::println(\"{App::compute(30)}\")\n}\n",
    )
    .unwrap();

    // 1. Run binary entrypoint (exercises transitive diamond + alias isolation + intra-pkg `use pkg as App`).
    let run_app = Command::new(ril_bin())
        .args(["run"])
        .arg(&app)
        .output()
        .unwrap();
    assert!(
        run_app.status.success(),
        "hybrid transitive run failed: {}",
        String::from_utf8_lossy(&run_app.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run_app.stdout), "42\n");

    // 2. Check & emit `.rili` with `--unit lib` on the hybrid package (must pick `src/app.ril`, never E0904).
    let iface_out = root.join("app.rili");
    let lib_chk = Command::new(ril_bin())
        .args(["check", "--unit", "lib", "--emit-interface"])
        .arg(&iface_out)
        .arg(&app)
        .output()
        .unwrap();
    assert!(
        lib_chk.status.success(),
        "hybrid --unit lib check failed: {}",
        String::from_utf8_lossy(&lib_chk.stderr)
    );
    assert!(iface_out.is_file());

    // 3. `ril doc` on `app` renders canonical package root `app (App)`.
    let doc_out = Command::new(ril_bin())
        .args(["doc"])
        .arg(&app)
        .output()
        .unwrap();
    assert!(
        doc_out.status.success(),
        "ril doc failed: {}",
        String::from_utf8_lossy(&doc_out.stderr)
    );
    let doc_stdout = String::from_utf8_lossy(&doc_out.stdout);
    assert!(
        doc_stdout.contains("app") && doc_stdout.contains("compute"),
        "unexpected ril doc output:\n{doc_stdout}"
    );

    // 4. Reject stuttering `src/<name>/` subdirectory eagerly.
    let bad_sub = root.join("bad_sub");
    fs::create_dir_all(bad_sub.join("src/bad_sub")).unwrap();
    fs::write(bad_sub.join("ril.toml"), "[package]\nname = \"bad_sub\"\n").unwrap();
    fs::write(
        bad_sub.join("src/bad_sub.ril"),
        "pub fn ok() -> int { 1 }\n",
    )
    .unwrap();
    fs::write(
        bad_sub.join("src/bad_sub/wire.ril"),
        "pub fn w() -> int { 2 }\n",
    )
    .unwrap();
    let bad_sub_chk = Command::new(ril_bin())
        .args(["check"])
        .arg(&bad_sub)
        .output()
        .unwrap();
    assert!(!bad_sub_chk.status.success());

    // 5. Reject `package.entry` pointing to `src/<name>.ril`.
    let bad_entry = root.join("bad_entry");
    fs::create_dir_all(bad_entry.join("src")).unwrap();
    fs::write(
        bad_entry.join("ril.toml"),
        "[package]\nname = \"bad_entry\"\nentry = \"src/bad_entry.ril\"\n",
    )
    .unwrap();
    fs::write(
        bad_entry.join("src/bad_entry.ril"),
        "pub fn ok() -> int { 1 }\n",
    )
    .unwrap();
    let bad_entry_chk = Command::new(ril_bin())
        .args(["check"])
        .arg(&bad_entry)
        .output()
        .unwrap();
    assert!(!bad_entry_chk.status.success());
}

#[test]
fn cli_ffi_c_vendored_sources_submodule_pruning_diamond_and_all_backends() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();

    // Base C-backed package with an active root module and an unused broken submodule.
    let clike = root.join("clike");
    fs::create_dir_all(clike.join("src")).unwrap();
    fs::create_dir_all(clike.join("vendor/include")).unwrap();
    fs::write(
        clike.join("ril.toml"),
        concat!(
            "[package]\nname = \"clike\"\n\n",
            "[[ffi.c]]\n",
            "module = \"clike\"\n",
            "sources = [\"vendor/add.c\"]\n",
            "include_dirs = [\"vendor/include\"]\n",
            "defines = [\"CLIKE_BIAS=10\"]\n",
            "cflags = [\"-O2\", \"-Wno-unused-parameter\"]\n\n",
            "[[ffi.c]]\n",
            "module = \"broken\"\n",
            "sources = [\"vendor/broken.c\"]\n",
        ),
    )
    .unwrap();
    fs::write(
        clike.join("vendor/include/clike_hdr.h"),
        "#pragma once\n#include <stdint.h>\nint32_t clike_add(int32_t a, int32_t b);\n",
    )
    .unwrap();
    fs::write(
        clike.join("vendor/add.c"),
        "#include \"clike_hdr.h\"\nint32_t clike_add(int32_t a, int32_t b) { return a + b + CLIKE_BIAS; }\n",
    )
    .unwrap();
    fs::write(
        clike.join("vendor/broken.c"),
        "#error \"unused submodule vendor C source must not be compiled\"\n",
    )
    .unwrap();
    fs::write(
        clike.join("src/clike.ril"),
        concat!(
            "use std/ffi\n",
            "ffi(c) Native {\n",
            "    meta[Ffi::Symbol::(\"clike_add\")]\n",
            "    fn add(a: I32, b: I32) @no(io) -> I32\n",
            "}\n",
            "pub fn add_bias(a: I32, b: I32) -> I32 { Native::add(a, b) }\n",
        ),
    )
    .unwrap();
    fs::write(
        clike.join("src/broken.ril"),
        concat!(
            "ffi(c) BrokenNative {\n",
            "    fn clike_broken() @no(io) -> I32\n",
            "}\n",
            "pub fn trigger() -> I32 { BrokenNative::clike_broken() }\n",
        ),
    )
    .unwrap();

    // Diamond intermediate packages `left_u` and `right_u`, both depending on `clike`.
    let left_u = root.join("left_u");
    fs::create_dir_all(left_u.join("src")).unwrap();
    fs::write(
        left_u.join("ril.toml"),
        "[package]\nname = \"left_u\"\n\n[dependencies]\nclike = { path = \"../clike\" }\n",
    )
    .unwrap();
    fs::write(
        left_u.join("src/left_u.ril"),
        "use clike\npub fn f(x: I32) -> I32 { Clike::add_bias(x, 1) }\n",
    )
    .unwrap();

    let right_u = root.join("right_u");
    fs::create_dir_all(right_u.join("src")).unwrap();
    fs::write(
        right_u.join("ril.toml"),
        "[package]\nname = \"right_u\"\n\n[dependencies]\nclike = { path = \"../clike\" }\n",
    )
    .unwrap();
    fs::write(
        right_u.join("src/right_u.ril"),
        "use clike\npub fn g(x: I32) -> I32 { Clike::add_bias(x, 2) }\n",
    )
    .unwrap();

    // Consumer package (zero-GC so both native and C11 backends can build/test it).
    let app = root.join("app");
    fs::create_dir_all(app.join("src")).unwrap();
    fs::create_dir_all(app.join("tests")).unwrap();
    fs::write(
        app.join("ril.toml"),
        concat!(
            "[package]\nname = \"app\"\nno = [\"gc\"]\n\n",
            "[dependencies]\n",
            "left_u = { path = \"../left_u\" }\n",
            "right_u = { path = \"../right_u\" }\n",
        ),
    )
    .unwrap();
    fs::write(
        app.join("src/app.ril"),
        concat!(
            "use left_u\nuse right_u\n",
            "pub fn total(x: I32) -> I64 {\n",
            "    LeftU::f(x) + RightU::g(x)\n",
            "}\n",
        ),
    )
    .unwrap();
    fs::write(
        app.join("src/main.ril"),
        concat!(
            "use std/sys\nuse pkg as App\n",
            "fn main() @io -> () {\n",
            "    let res = App::total(5)\n",
            "    if res != 33 { Sys::exit_immediate(1) }\n",
            "}\n",
        ),
    )
    .unwrap();
    fs::write(
        app.join("tests/app_test.ril"),
        concat!(
            "use std/test\nuse app\n",
            "meta[Test::Case]\n",
            "fn ffi_c_diamond_total() -> () {\n",
            "    Test::assert(App::total(5) == 33)\n",
            "}\n",
        ),
    )
    .unwrap();

    // 1. Native `ril run` (auto-compiles vendored C, deduplicates diamond, prunes unused `broken`).
    let run_native = Command::new(ril_bin())
        .args(["run"])
        .arg(&app)
        .output()
        .unwrap();
    assert!(
        run_native.status.success(),
        "native ril run with [[ffi.c]] failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&run_native.stdout),
        String::from_utf8_lossy(&run_native.stderr)
    );

    // 2. Native `ril build` + run executable (also exercises cached `.o` path on 2nd compile).
    let native_bin = root.join(format!("app_native{}", std::env::consts::EXE_SUFFIX));
    let build_native = Command::new(ril_bin())
        .args(["build", "-o"])
        .arg(&native_bin)
        .arg(&app)
        .output()
        .unwrap();
    assert!(
        build_native.status.success(),
        "native ril build failed: {}",
        String::from_utf8_lossy(&build_native.stderr)
    );
    let exec_native = Command::new(&native_bin).output().unwrap();
    assert!(exec_native.status.success());

    // 3. C11 staging (`dist/ffi/clike/...` + `<stem>.cbuild.json`).
    let c_dist = root.join("c_dist");
    let build_c_stage = Command::new(ril_bin())
        .args(["build", "--target", "c", "--out-dir"])
        .arg(&c_dist)
        .arg(&app)
        .output()
        .unwrap();
    assert!(
        build_c_stage.status.success(),
        "C11 staging build failed: {}",
        String::from_utf8_lossy(&build_c_stage.stderr)
    );
    assert!(c_dist.join("ffi/clike/vendor/add.c").is_file());
    assert!(
        c_dist
            .join("ffi/clike/vendor/include/clike_hdr.h")
            .is_file()
    );
    assert!(!c_dist.join("ffi/clike/vendor/broken.c").exists());
    let manifest_path = c_dist.join("app.cbuild.json");
    assert!(
        manifest_path.is_file(),
        "expected app.cbuild.json in c_dist"
    );
    let manifest_text = fs::read_to_string(&manifest_path).unwrap();
    assert!(manifest_text.contains("ffi/clike/vendor/add.c"));
    assert!(manifest_text.contains("CLIKE_BIAS=10"));

    // 4. C11 `--emit-bin` executable build + run.
    let c_bin = root.join(format!("app_c{}", std::env::consts::EXE_SUFFIX));
    let build_c_bin = Command::new(ril_bin())
        .args(["build", "--target", "c", "--emit-bin", "-o"])
        .arg(&c_bin)
        .arg(&app)
        .output()
        .unwrap();
    assert!(
        build_c_bin.status.success(),
        "C11 --emit-bin failed: {}",
        String::from_utf8_lossy(&build_c_bin.stderr)
    );
    let exec_c = Command::new(&c_bin).output().unwrap();
    assert!(exec_c.status.success());

    // 5. `ril test` (default JIT auto-routes to AOT when active ffi(c) exists).
    let test_default = Command::new(ril_bin())
        .args(["test"])
        .arg(&app)
        .output()
        .unwrap();
    assert!(
        test_default.status.success(),
        "ril test (default) with [[ffi.c]] failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&test_default.stdout),
        String::from_utf8_lossy(&test_default.stderr)
    );

    // 6. `ril test --backend c` compiles and runs vendored C units too.
    let test_c = Command::new(ril_bin())
        .args(["test", "--backend", "c"])
        .arg(&app)
        .output()
        .unwrap();
    assert!(
        test_c.status.success(),
        "ril test --backend c with [[ffi.c]] failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&test_c.stdout),
        String::from_utf8_lossy(&test_c.stderr)
    );
}

#[test]
fn doc_displays_public_buffer_and_descriptor_operations_without_private_paths() {
    for (module, name, signature) in [
        ("std/fd", "open", "pub ref fn open(\n    ref path: []U8,"),
        (
            "std/number_text",
            "parse_u32",
            "pub ref fn parse_u32(\n    ref buf: []U8,",
        ),
        ("std/sys", "write_flat", "pub mut fn write_flat<"),
    ] {
        let output = Command::new(ril_bin())
            .args(["doc", module, "--symbol", name])
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        let text = String::from_utf8_lossy(&output.stdout);
        assert!(text.contains(signature), "{text}");
        assert!(!text.contains("Native::"), "{text}");
    }
}

#[test]
fn local_inspect_and_doc_share_behavior_filters() {
    let dir = tempfile::tempdir().unwrap();
    let src = dir.path().join("jobs.ril");
    fs::write(
        &src,
        r#"
pub fn apply(enabled: bool, f: fn() -> int) -> int { if enabled { f() } else { 0 } }
pub fn skip(f: fn() -> int) -> int { apply(false, f) }
pub fn active(f: fn() -> int) -> int { apply(true, f) }
pub fn pure() -> int { 42 }
pub fn fail() -> int { panic("active") }
"#,
    )
    .unwrap();
    for profile in ["gc", "alloc", "panic", "abort", "block", "diverge", "all"] {
        let output = Command::new(ril_bin())
            .arg("inspect")
            .arg(&src)
            .args(["--no", profile, "--symbols-only"])
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(report["ok"], true, "{report}");
        let mut symbols = report["symbols"]
            .as_array()
            .unwrap()
            .iter()
            .map(|s| s["sym"].as_str().unwrap())
            .collect::<Vec<_>>();
        symbols.sort_unstable();
        let output = Command::new(ril_bin())
            .arg("doc")
            .arg(&src)
            .args(["--no", profile, "--format", "json"])
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let doc: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        let mut items = doc["modules"][0]["items"]
            .as_array()
            .unwrap()
            .iter()
            .map(|s| s["name"].as_str().unwrap())
            .collect::<Vec<_>>();
        items.sort_unstable();
        assert_eq!(symbols, items, "{profile} -- {report}");
        assert!(
            symbols.contains(&"pure") && symbols.contains(&"skip"),
            "{profile} -- {symbols:?}"
        );
        assert!(
            !symbols.contains(&"apply") && !symbols.contains(&"active"),
            "{profile} -- {symbols:?}"
        );
        if matches!(profile, "panic" | "all") {
            assert!(!symbols.contains(&"fail"));
        }
    }
}

#[test]
fn all_no_flags_show_the_complete_builtin_set() {
    for command in ["check", "build", "run", "doc", "inspect"] {
        let output = Command::new(ril_bin())
            .args([command, "--help"])
            .output()
            .unwrap();
        let help = String::from_utf8(output.stdout).unwrap();
        assert!(
            help.contains("gc,alloc,io,ctl,block,panic,abort,diverge,all"),
            "{command}: {help}"
        );
    }
}

#[test]
fn io_profile_accounts_for_unconstrained_rows_and_excludes_inactive_inputs() {
    let dir = tempfile::tempdir().unwrap();
    let src = dir.path().join("row.ril");
    fs::write(
        &src,
        r#"
pub fn run<@E>(f: fn() @E -> int) @E -> int { f() }
pub fn opened(f: fn() @.. -> int) -> int { f() }
pub fn closed(f: fn() -> int) -> int { f() }
pub fn skip(f: fn() @.. -> int) -> int { if false { return f() }; 1 }
pub fn excluded<@E>(f: fn() @E @no(io) -> int) @E @no(io) -> int { f() }
"#,
    )
    .unwrap();
    let check = Command::new(ril_bin())
        .arg("check")
        .arg(&src)
        .args(["--no", "io", "--message-format", "compact"])
        .output()
        .unwrap();
    assert!(!check.status.success());
    let err = String::from_utf8_lossy(&check.stderr);
    assert_eq!(err.matches("E0628").count(), 2, "{err}");
    for name in ["run", "opened"] {
        assert!(err.contains(&format!("`{name}`")), "{err}");
    }
    let inspect = Command::new(ril_bin())
        .arg("inspect")
        .arg(&src)
        .args(["--no", "io", "--symbols-only"])
        .output()
        .unwrap();
    let result: serde_json::Value = serde_json::from_slice(&inspect.stdout).unwrap();
    assert_eq!(result["ok"], true, "{result}");
    let symbols: Vec<_> = result["symbols"]
        .as_array()
        .unwrap()
        .iter()
        .map(|item| item["sym"].as_str().unwrap())
        .collect();
    assert_eq!(symbols, ["closed", "skip", "excluded"]);
}

#[test]
fn cli_help_subcommands_and_topics_cover_manifest_targets_and_cross_compile() {
    let root_help = Command::new(ril_bin()).arg("--help").output().unwrap();
    assert!(root_help.status.success());
    let root_out = String::from_utf8(root_help.stdout).unwrap();
    for needle in [
        "ril help guide",
        "ril help manifest",
        "ril help targets",
        "ril check --with-lint",
        "target/ril-cache",
    ] {
        assert!(
            root_out.contains(needle),
            "missing `{needle}` in root --help:\n{root_out}"
        );
    }

    let help_cmd = Command::new(ril_bin()).arg("help").output().unwrap();
    assert!(help_cmd.status.success());
    let help_cmd_out = String::from_utf8(help_cmd.stdout).unwrap();
    assert!(
        help_cmd_out.contains("Usage: ril <COMMAND>") && !help_cmd_out.contains("lang-cli"),
        "expected `Usage: ril` in `ril help`:\n{help_cmd_out}"
    );

    for alias in ["guide", "syntax"] {
        let guide = Command::new(ril_bin())
            .args(["help", alias])
            .output()
            .unwrap();
        assert!(guide.status.success());
        let guide_out = String::from_utf8(guide.stdout).unwrap();
        for needle in [
            "# Ril Guide and Paradigms",
            "Reserved keywords (32",
            "Protected primitive types (7",
            "defer?",
            "@ctl -> never",
            "Super::",
        ] {
            assert!(
                guide_out.contains(needle),
                "missing `{needle}` in `ril help {alias}`:\n{guide_out}"
            );
        }
    }

    let manifest = Command::new(ril_bin())
        .args(["help", "manifest"])
        .output()
        .unwrap();
    assert!(manifest.status.success());
    let manifest_out = String::from_utf8(manifest.stdout).unwrap();
    for section in [
        "[package]",
        "[workspace]",
        "[dependencies]",
        "[resources]",
        "[targets]",
        "[test]",
        "src/*_test.ril",
        "tests/*_test.ril",
        "[lint]",
        "[lint.options]",
        "[target.native]",
        "[target.c]",
        "[[ffi.c]]",
        "gc, alloc, io, ctl, block, panic, abort, diverge, all",
    ] {
        assert!(
            manifest_out.contains(section),
            "missing `{section}` in `ril help manifest`:\n{manifest_out}"
        );
    }

    let targets = Command::new(ril_bin())
        .args(["help", "targets"])
        .output()
        .unwrap();
    assert!(targets.status.success());
    let targets_out = String::from_utf8(targets.stdout).unwrap();
    for needle in [
        "ril_core_rt.h",
        "<stem>.decl.d.ts",
        "<stem>.decl.pyi",
        "<stem>.decl.h",
        "--emit-interface",
        "--verify-compat",
        "Parallel::join",
        "Task::join",
    ] {
        assert!(
            targets_out.contains(needle),
            "missing `{needle}` in `ril help targets`:\n{targets_out}"
        );
    }

    let target_help = Command::new(ril_bin())
        .args(["help", "target"])
        .output()
        .unwrap();
    assert!(target_help.status.success());
    let target_out = String::from_utf8(target_help.stdout).unwrap();
    assert!(target_out.contains("CC_T") && target_out.contains("RIL_RT_DIR"));

    let nested = Command::new(ril_bin())
        .args(["help", "target", "check-rt"])
        .output()
        .unwrap();
    assert!(nested.status.success());
    assert!(
        String::from_utf8(nested.stdout)
            .unwrap()
            .contains("--core-only")
    );

    let unknown = Command::new(ril_bin())
        .args(["help", "not-a-topic"])
        .output()
        .unwrap();
    assert!(!unknown.status.success());
    let unknown_err = String::from_utf8(unknown.stderr).unwrap();
    assert!(
        unknown_err.contains("ril help manifest") && unknown_err.contains("ril help targets"),
        "{unknown_err}"
    );

    for cmd in [
        "check", "build", "doc", "fmt", "lint", "fix", "inspect", "lsp", "run", "emit-ir",
        "target", "test", "help",
    ] {
        let out = Command::new(ril_bin())
            .args([cmd, "--help"])
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "`ril {cmd} --help` failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

#[test]
fn cli_agent_ergonomics_macro_docs_diagnostics_safe_fixes_and_test_hints() {
    // 1. `ril doc std/macro` and `ril doc std --search` expose built-in Macro::* items.
    let macro_doc = Command::new(ril_bin())
        .args(["doc", "std/macro", "--signatures-only"])
        .output()
        .unwrap();
    assert!(macro_doc.status.success());
    let macro_out = String::from_utf8(macro_doc.stdout).unwrap();
    for needle in [
        "pub type Call",
        "pub type Arms<Subject, Result>",
        "pub type Variants",
        "pub meta fn identifier(name: str)",
    ] {
        assert!(
            macro_out.contains(needle),
            "missing `{needle}` in `ril doc std/macro`:\n{macro_out}"
        );
    }

    let search_arms = Command::new(ril_bin())
        .args(["doc", "std", "--search", "Arms"])
        .output()
        .unwrap();
    assert!(search_arms.status.success());
    assert!(
        String::from_utf8(search_arms.stdout)
            .unwrap()
            .contains("pub type Arms<Subject, Result>")
    );

    let dir = tempfile::tempdir().unwrap();

    // 2. Inline `meta[Test::Case]` in `src/<name>.ril` triggers a discovery hint on `ril test <dir>`.
    let hint_pkg = dir.path().join("hint_pkg");
    fs::create_dir_all(hint_pkg.join("src")).unwrap();
    fs::write(
        hint_pkg.join("ril.toml"),
        "[package]\nname = \"hint_pkg\"\n",
    )
    .unwrap();
    fs::write(
        hint_pkg.join("src/hint_pkg.ril"),
        "use std/test\nmeta[Test::Case]\nfn inline_case() -> () { Test::assert(true) }\n",
    )
    .unwrap();
    let test_hint = Command::new(ril_bin())
        .args(["test"])
        .arg(&hint_pkg)
        .output()
        .unwrap();
    assert!(test_hint.status.success());
    let hint_err = String::from_utf8_lossy(&test_hint.stderr);
    assert!(
        hint_err.contains("src/*_test.ril") && hint_err.contains("tests/*_test.ril"),
        "expected inline test discovery hint, got:\n{hint_err}"
    );

    // 3. E0401 (`ref` on non-writable arg) and E0357 (missing `var` field modifier) auto-fix cleanly.
    let fix_file = dir.path().join("autofix_modes.ril");
    fs::write(
        &fix_file,
        "use std/test\npub type Counter = .{ var n: int }\npub fn make(n: int) -> new Counter { Counter.{ n } }\npub fn eq_check(x: int) -> bool {\n    Test::assert_eq(ref x, ref 1)\n    true\n}\n",
    )
    .unwrap();
    let fix_out = Command::new(ril_bin())
        .args(["fix"])
        .arg(&fix_file)
        .output()
        .unwrap();
    assert!(
        fix_out.status.success(),
        "expected E0401/E0357 auto-fix to succeed, stderr:\n{}",
        String::from_utf8_lossy(&fix_out.stderr)
    );
    let fixed_src = fs::read_to_string(&fix_file).unwrap();
    assert!(
        fixed_src.contains("Counter.{ var n }") && fixed_src.contains("Test::assert_eq(x, 1)"),
        "unexpected fixed source:\n{fixed_src}"
    );

    // 4. High-value diagnostic guidance: E0535, E0314 (@ctl -> never), E0301 static check,
    //    E0523 handler hold secondary span, and E0625 linear generic note/help.
    let diag_file = dir.path().join("diag_guidance.ril");
    fs::write(
        &diag_file,
        r#"use std/test
pub type Box = .{ var n: int }
pub linear type nom Res(int)
eff Abort { fn fail(msg: str) @ctl -> never }
pub type fn OnlyStr<T> -> bool { match <T> { <str> -> true; _ -> false } }

pub fn bad_freeze() -> Box {
    let mut b = Box.{ var n: 1 }
    b.n += 1
    let snap = b
    b.n += 1
    snap
}

pub fn bad_abort_handler() -> int {
    with @ctl Abort::fail = \msg, k -> 0
    Abort::fail("boom")
}

pub fn need_str<T |> OnlyStr>(x: T) -> T { x }
pub fn bad_static_check() -> int { need_str(42) }

pub mut fn bump(mut b: Box) -> () { b.n += 1 }
pub fn bad_handler_hold() -> int {
    let mut b = Box.{ var n: 1 }
    with @ctl Abort::fail = \_ -> b.n
    bump(mut b)
    b.n
}

pub fn bad_linear_generic() -> () {
    let res: !<Res, str> = Err("nope")
    let _ = Test::expect_err(res)
}
"#,
    )
    .unwrap();
    let diag_chk = Command::new(ril_bin())
        .args(["check"])
        .arg(&diag_file)
        .output()
        .unwrap();
    assert!(!diag_chk.status.success());
    let diag_err = String::from_utf8_lossy(&diag_chk.stderr);
    for needle in [
        "clone(ref x)",
        "abort-only `@ctl -> never` handlers cannot resume",
        "does not satisfy static check `OnlyStr`",
        "active handler hold starts here",
        "must-consume type `Res` instantiated for generic parameter `T`",
    ] {
        assert!(
            diag_err.contains(needle),
            "missing guidance `{needle}` in check output:\n{diag_err}"
        );
    }

    // 5. Failed macro expansion does NOT emit false `unused_param` safe fixes on sibling macro functions,
    //    and `a generator must return a template` points to the user file (not std/macro.ril).
    let macro_err_file = dir.path().join("macro_err.ril");
    fs::write(
        &macro_err_file,
        r#"use std/macro
type sum Ev { A; B(int) }
quote fn id_macro(x: int) -> int { x }
pub fn sibling(val: int) -> int { macro(id_macro(val)) }
pub fn broken(e: Ev) -> str {
    match e {
        macro(Macro::each(Meta::sum_cases(<Ev>), \c -> c.tag))
    }
}
"#,
    )
    .unwrap();
    let macro_chk = Command::new(ril_bin())
        .args(["check", "--with-lint"])
        .arg(&macro_err_file)
        .output()
        .unwrap();
    assert!(!macro_chk.status.success());
    let macro_err = String::from_utf8_lossy(&macro_chk.stderr);
    assert!(
        macro_err.contains("a generator must return a template")
            && macro_err.contains("macro_err.ril:"),
        "expected user-file span for generator error, got:\n{macro_err}"
    );
    assert!(
        !macro_err.contains("unused_param"),
        "expected no false unused_param on sibling macro function, got:\n{macro_err}"
    );
}

#[test]
fn cli_polish_doc_tags_fix_diff_tests_flag_expansions_and_c_ffi_diags() {
    // 1. `ril doc` strips implicit `@gc`/`@alloc` from signatures and shows `-- [gc]` / `-- [alloc]` tags,
    //    while keeping explicit `@no(...)` annotations intact.
    let map_doc = Command::new(ril_bin())
        .args(["doc", "std/map", "--signatures-only"])
        .output()
        .unwrap();
    assert!(map_doc.status.success());
    let map_out = String::from_utf8(map_doc.stdout).unwrap();
    assert!(
        !map_out.contains(" @gc "),
        "expected implicit `@gc` moved out of signature:\n{map_out}"
    );
    assert!(
        map_out.contains("-- [gc]"),
        "expected trailing `-- [gc]` tag:\n{map_out}"
    );

    let sys_doc = Command::new(ril_bin())
        .args(["doc", "std/sys", "--signatures-only"])
        .output()
        .unwrap();
    assert!(sys_doc.status.success());
    let sys_out = String::from_utf8(sys_doc.stdout).unwrap();
    assert!(
        !sys_out.contains(" @alloc "),
        "expected implicit `@alloc` moved out of signature:\n{sys_out}"
    );
    assert!(
        sys_out.contains(", alloc]") || sys_out.contains("-- [alloc]"),
        "expected trailing `alloc` tag:\n{sys_out}"
    );
    assert!(
        sys_out.contains("@no(gc"),
        "expected explicit `@no(gc...)` preserved in signature:\n{sys_out}"
    );

    let dir = tempfile::tempdir().unwrap();

    // 2. `ril fix --diff` displays real relative paths and prints remaining warnings to stderr.
    let pkg = dir.path().join("demo_pkg");
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::create_dir_all(pkg.join("tests")).unwrap();
    fs::write(pkg.join("ril.toml"), "[package]\nname = \"demo_pkg\"\n").unwrap();
    fs::write(
        pkg.join("src/demo_pkg.ril"),
        "pub fn double(x: int) -> int {\n    let unused_val = 10\n    return x * 2\n}\npub fn too_many(a: int, b: int, c: int, d: int, e: int, f: int, g: int, h: int, i: int) -> int {\n    a + b + c + d + e + f + g + h + i\n}\n",
    )
    .unwrap();
    fs::write(
        pkg.join("tests/api_test.ril"),
        "use std/test\nuse demo_pkg as Demo\n\nmeta[Test::Case]\nfn checks_double() -> () {\n    let dead_test_var = 99\n    Test::assert_eq(Demo::double(2), 4)\n}\n",
    )
    .unwrap();
    fs::write(
        pkg.join("src/unit_test.ril"),
        "use std/test\nuse pkg as Demo\n\nmeta[Test::Case]\nfn checks_unit() -> () {\n    return Test::assert_eq(Demo::double(3), 6)\n}\n",
    )
    .unwrap();

    let diff_out = Command::new(ril_bin())
        .current_dir(&pkg)
        .args(["fix", "--diff", "."])
        .output()
        .unwrap();
    assert!(diff_out.status.success());
    let diff_stdout = String::from_utf8(diff_out.stdout).unwrap();
    let diff_stderr = String::from_utf8(diff_out.stderr).unwrap();
    assert!(
        diff_stdout.contains("--- a/src/demo_pkg.ril")
            && !diff_stdout.contains("a/pkg/demo_pkg.ril"),
        "expected real relative path in diff header, got:\n{diff_stdout}"
    );
    assert!(
        diff_stderr.contains("remaining") && diff_stderr.contains("too_many"),
        "expected summary and remaining warning on stderr:\n{diff_stderr}"
    );

    // 3. `ril check --with-lint --tests` checks package sources AND `src/*_test.ril` / `tests/*_test.ril`,
    //    and `ril fix --tests` fixes issues inside test files too.
    let chk_tests = Command::new(ril_bin())
        .args(["check", "--with-lint", "--tests"])
        .arg(&pkg)
        .output()
        .unwrap();
    let chk_tests_err = String::from_utf8(chk_tests.stderr).unwrap();
    assert!(
        chk_tests_err.contains("dead_test_var") && chk_tests_err.contains("needless_return"),
        "expected lint diagnostics from both src and tests, got:\n{chk_tests_err}"
    );

    let fix_tests = Command::new(ril_bin())
        .args(["fix", "--tests"])
        .arg(&pkg)
        .output()
        .unwrap();
    assert!(
        fix_tests.status.success(),
        "expected `ril fix --tests` to succeed, stderr:\n{}",
        String::from_utf8_lossy(&fix_tests.stderr)
    );
    let fixed_src = fs::read_to_string(pkg.join("src/demo_pkg.ril")).unwrap();
    let fixed_unit = fs::read_to_string(pkg.join("src/unit_test.ril")).unwrap();
    let fixed_api = fs::read_to_string(pkg.join("tests/api_test.ril")).unwrap();
    assert!(!fixed_src.contains("return x * 2"), "{fixed_src}");
    assert!(
        !fixed_unit.contains("return Test::assert_eq"),
        "{fixed_unit}"
    );
    assert!(
        fixed_api.contains("_dead_test_var") || !fixed_api.contains("dead_test_var"),
        "{fixed_api}"
    );

    // 4. `ril inspect --include expansions` formats `let val` cleanly and omits probe `let _ : ...`.
    let macro_file = dir.path().join("expand_clean.ril");
    fs::write(
        &macro_file,
        "quote fn log_if(cond: bool, msg: quote<str>) -> str {\n    if cond { quote[msg] } else { \"off\" }\n}\npub fn run(flag: bool) -> str { macro(log_if(flag, quote(\"hi\"))) }\n",
    )
    .unwrap();
    let inspect_out = Command::new(ril_bin())
        .args(["inspect", "--include", "expansions"])
        .arg(&macro_file)
        .output()
        .unwrap();
    assert!(inspect_out.status.success());
    let inspect_json: serde_json::Value = serde_json::from_slice(&inspect_out.stdout).unwrap();
    let expansion = inspect_json["macros"][0]["expansion"].as_str().unwrap();
    assert!(
        expansion.contains("let cond") && !expansion.contains("letcond"),
        "expected clean spacing after `let`, got:\n{expansion}"
    );
    assert!(
        !expansion.contains("let _ : str"),
        "expected probe statement stripped from expansion output, got:\n{expansion}"
    );

    // 5. `ril build --target c --unit lib` renders unsupported tuple types in clean Ril syntax.
    let c_pkg = dir.path().join("c_tuple_pkg");
    fs::create_dir_all(c_pkg.join("src")).unwrap();
    fs::write(
        c_pkg.join("ril.toml"),
        "[package]\nname = \"c_tuple_pkg\"\n",
    )
    .unwrap();
    fs::write(
        c_pkg.join("src/c_tuple_pkg.ril"),
        "pub fn unpack(x: 0..4) -> (0..4, 0..16) { (x, x * 2) }\n",
    )
    .unwrap();
    let c_build = Command::new(ril_bin())
        .args(["build", "--target", "c", "--unit", "lib"])
        .arg(&c_pkg)
        .output()
        .unwrap();
    assert!(!c_build.status.success());
    let c_err = String::from_utf8_lossy(&c_build.stderr);
    assert!(
        c_err.contains("(0..=3, 0..=15)")
            && c_err.contains("in exported function `unpack`")
            && !c_err.contains("Tuple(["),
        "expected clean Ril type in C FFI diagnostic, got:\n{c_err}"
    );
}
