use lang_lint::{LintConfig, LintLevel};

use super::run;

#[test]
fn effects_default_lints_cover_mixed_io_unnecessary_ctl_untagged_test_and_callback()
-> Result<(), String> {
    let src = concat!(
        "use std/fs\n",
        "use std/io\n",
        "use std/testing::(Test, tag)\n",
        "\n",
        "-- 1. mixed_ambient_io_and_capability: fires on helper, exempts with_host\n",
        "pub fn bad_mix() @io @Io::Ops -> () {\n",
        "    let td = Fs::temp_dir(\"x_\")\n",
        "    match td { Ok(d) -> Fs::cleanup_temp_dir(d); Err(_) -> () }\n",
        "    Io::println(\"hi\")\n",
        "}\n",
        "pub fn with_custom_host<T, @E>(via action: fn() @Io::Ops @E & -> infer T) @io @E -> infer T {\n",
        "    with Io::with_host\n",
        "    action()\n",
        "}\n",
        "\n",
        "-- 2. unnecessary_ctl_op: fires on private strictly tail-resumptive ctl, exempts pub and aborting\n",
        "eff PrivTail {\n",
        "    ctl ask(x: int) -> int\n",
        "}\n",
        "eff PrivAbort {\n",
        "    ctl stop(x: int) -> int\n",
        "}\n",
        "pub eff PubTail {\n",
        "    ctl read() -> int\n",
        "}\n",
        "pub fn use_ctls() -> int {\n",
        "    let a = with {\n",
        "        ctl PrivTail::ask = \\x, k -> k(x + 1)\n",
        "        PrivTail::ask(10)\n",
        "    }\n",
        "    let b = with {\n",
        "        ctl PrivAbort::stop = \\x, _ -> x\n",
        "        PrivAbort::stop(20)\n",
        "    }\n",
        "    let c = with {\n",
        "        ctl PubTail::read = \\k -> k(30)\n",
        "        PubTail::read()\n",
        "    }\n",
        "    a + b + c\n",
        "}\n",
        "\n",
        "-- 3. io_in_untagged_test: fires on untagged @io test, exempts tagged & sub-tagged\n",
        "meta(Test)\n",
        "fn untagged_io_test() @io -> () {\n",
        "    with Io::with_host\n",
        "    Io::println(\"untagged\")\n",
        "}\n",
        "meta(Test, tag(\"os\"))\n",
        "fn tagged_io_test() @io -> () {\n",
        "    with Io::with_host\n",
        "    Io::println(\"tagged\")\n",
        "}\n",
        "meta(tag(\"integration\"))\n",
        "sub SubTagged {\n",
        "    meta(Test)\n",
        "    fn inherited_tag_io_test() @io -> () {\n",
        "        with Io::with_host\n",
        "        Io::println(\"inherited\")\n",
        "    }\n",
        "}\n",
        "\n",
        "-- 4. missing_open_effect_on_callback: fires on pub via callback omitting @/@fn/@E, exempts @ and non-via\n",
        "pub fn bad_hof(via f: fn(int) -> int) -> int {\n",
        "    f(1)\n",
        "}\n",
        "pub fn good_hof(via f: fn(int) @ -> int) -> int {\n",
        "    f(1)\n",
        "}\n",
        "pub fn intentionally_pure(f: fn(int) -> int) -> int {\n",
        "    f(1)\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let count = |rule: &str| {
        report
            .diagnostics
            .iter()
            .filter(|d| d.rule == rule)
            .collect::<Vec<_>>()
    };
    assert_eq!(
        count("mixed_ambient_io_and_capability").len(),
        1,
        "expected 1 mixed_ambient_io_and_capability, got: {:?}",
        count("mixed_ambient_io_and_capability")
    );
    assert_eq!(
        count("unnecessary_ctl_op").len(),
        1,
        "expected 1 unnecessary_ctl_op (PrivTail::ask only), got: {:?}",
        count("unnecessary_ctl_op")
    );
    assert_eq!(
        count("io_in_untagged_test").len(),
        1,
        "expected 1 io_in_untagged_test (untagged_io_test only), got: {:?}",
        count("io_in_untagged_test")
    );
    assert_eq!(
        count("missing_open_effect_on_callback").len(),
        1,
        "expected 1 missing_open_effect_on_callback (bad_hof only), got: {:?}",
        count("missing_open_effect_on_callback")
    );
    Ok(())
}

#[test]
fn effects_opt_in_lints_cover_ambient_io_mixed_computation_too_many_effects_and_pub_ctl()
-> Result<(), String> {
    let src = concat!(
        "use std/env\n",
        "use std/fs\n",
        "use std/io\n",
        "use std/process\n",
        "use std/time\n",
        "\n",
        "pub eff Yield {\n",
        "    ctl emit(x: int) -> ()\n",
        "}\n",
        "\n",
        "pub fn exposes_ctl(x: int) @Yield -> () {\n",
        "    Yield::emit(x)\n",
        "}\n",
        "\n",
        "pub fn pub_ambient_io() @io -> () {\n",
        "    with Io::with_host\n",
        "    Io::println(\"hi\")\n",
        "}\n",
        "\n",
        "pub fn many_effects() @Io::Ops @Fs::Read @Env::Ops @Time::Clock @Process::Ops -> () {\n",
        "    let _ = Env::args()\n",
        "    let _ = Fs::exists(\".\")\n",
        "    let _ = Time::now_ms()\n",
        "    let _ = Process::run_args(\"true\", [])\n",
        "    Io::println(\"done\")\n",
        "}\n",
        "\n",
        "fn heavy_io(n: int) @io -> int {\n",
        "    with Io::with_host\n",
        "    let sum = recur 0..n as i, 0 as acc {\n",
        "        let v = if i > 0 {\n",
        "            i * 2\n",
        "        } else {\n",
        "            0\n",
        "        }\n",
        "        let w = if v > 10 {\n",
        "            v - 1\n",
        "        } else {\n",
        "            v + 1\n",
        "        }\n",
        "        let z = if w > 20 {\n",
        "            w\n",
        "        } else {\n",
        "            w + 2\n",
        "        }\n",
        "        Io::println(\"{z}\")\n",
        "        recur(i + 1, acc + z)\n",
        "    } else {\n",
        "        acc\n",
        "    }\n",
        "    sum\n",
        "}\n",
    );
    let mut cfg = LintConfig::default();
    for rule in [
        "ambient_io_in_pub_fn",
        "mixed_io_and_computation",
        "too_many_effects",
        "pub_unhandled_ctl_effect",
    ] {
        cfg.rules.insert(rule.to_owned(), LintLevel::Warn);
    }
    let report = run(src, &cfg)?;
    let count = |rule: &str| {
        report
            .diagnostics
            .iter()
            .filter(|d| d.rule == rule)
            .collect::<Vec<_>>()
    };
    assert_eq!(
        count("ambient_io_in_pub_fn").len(),
        1,
        "expected 1 ambient_io_in_pub_fn, got: {:?}",
        count("ambient_io_in_pub_fn")
    );
    assert_eq!(
        count("pub_unhandled_ctl_effect").len(),
        1,
        "expected 1 pub_unhandled_ctl_effect, got: {:?}",
        count("pub_unhandled_ctl_effect")
    );
    assert_eq!(
        count("too_many_effects").len(),
        1,
        "expected 1 too_many_effects, got: {:?}",
        count("too_many_effects")
    );
    assert_eq!(
        count("mixed_io_and_computation").len(),
        1,
        "expected 1 mixed_io_and_computation, got: {:?}",
        count("mixed_io_and_computation")
    );
    Ok(())
}

#[test]
fn may_abort_is_deny_may_diverge_is_warn_and_both_require_reason_on_allow() -> Result<(), String> {
    // 1. Default enforcement:
    //    - recursion -> `may_abort` (Error/Deny) + `may_diverge` (Warning)
    //    - bounded left shift `0..=65536` -> clean (no `may_abort`; `<<` domain is enforced by E0361)
    //    - unproved `recur` -> `may_diverge` (Warning); bounded `recur` with heap alloc -> clean (no LoopAlloc!)
    //    - callers of annotated functions do NOT re-trigger `may_abort`/`may_diverge`
    let src = concat!(
        "pub fn bad_rec(n: int) -> int {\n",
        "    if n <= 0 { 0 } else { bad_rec(n + 1) }\n",
        "}\n",
        "\n",
        "pub fn ok_large_shift(x: int, k |> Between<0, 65536>) -> int {\n",
        "    x << k\n",
        "}\n",
        "\n",
        "pub fn ok_shift(x: int, k |> Between<0, 64>) -> int {\n",
        "    x << k\n",
        "}\n",
        "\n",
        "pub fn explicit_diverge_loop(x: int) -> int {\n",
        "    recur @diverge x as v {\n",
        "        if v == 0 { 0 } else { recur(v + 1) }\n",
        "    }\n",
        "}\n",
        "\n",
        "pub fn ok_loop_alloc(n |> Nat) -> new []int {\n",
        "    let mut out: []int = []\n",
        "    recur 0..n as i {\n",
        "        Array::push(mut out, i)\n",
        "        recur(i + 1)\n",
        "    }\n",
        "    out\n",
        "}\n",
        "\n",
        "-- lint: allow(may_abort, may_diverge) -- bounded by caller depth\n",
        "fn allowed_rec(n: int) -> int {\n",
        "    if n <= 0 { 0 } else { allowed_rec(n - 1) }\n",
        "}\n",
        "\n",
        "pub fn caller_of_allowed(n: int) -> int {\n",
        "    allowed_rec(n)\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let aborts: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "may_abort")
        .collect();
    let diverges: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "may_diverge")
        .collect();
    assert_eq!(
        aborts.len(),
        1,
        "expected 1 may_abort hit (bad_rec only), got: {aborts:?}"
    );
    assert!(
        aborts.iter().all(|d| d.level == lang_lint::LintLevel::Deny),
        "may_abort must default to Deny: {aborts:?}"
    );
    assert_eq!(
        diverges.len(),
        1,
        "expected 1 may_diverge hit (bad_rec only; explicit recur @diverge is exempt), got: {diverges:?}"
    );
    assert!(
        diverges
            .iter()
            .all(|d| d.level == lang_lint::LintLevel::Warn),
        "may_diverge must default to Warn: {diverges:?}"
    );

    // 2. Bare `allow(may_abort)` / `allow(may_diverge)` / `allow(all)` without `-- <reason>`
    //    MUST NOT suppress and MUST flag `malformed_lint_directive` for explicit bare allow.
    let bare_src = concat!(
        "-- lint: allow(may_abort, may_diverge)\n",
        "pub fn bare_rec(n: int) -> int {\n",
        "    if n <= 0 { 0 } else { bare_rec(n + 1) }\n",
        "}\n",
        "\n",
        "-- lint: allow(all)\n",
        "pub fn bare_all_rec(x: int) -> int {\n",
        "    if x == 0 { 0 } else { bare_all_rec(x + 1) }\n",
        "}\n",
    );
    let bare_report = run(bare_src, &LintConfig::default())?;
    assert!(
        bare_report
            .diagnostics
            .iter()
            .any(|d| d.rule == "malformed_lint_directive"
                && d.message.contains("requires an explanatory `-- <reason>`")),
        "expected malformed_lint_directive for bare allow, got: {:?}",
        bare_report.diagnostics
    );
    assert!(
        bare_report
            .diagnostics
            .iter()
            .any(|d| d.rule == "may_abort"),
        "bare allow(may_abort) must NOT suppress may_abort: {:?}",
        bare_report.diagnostics
    );
    assert_eq!(
        bare_report
            .diagnostics
            .iter()
            .filter(|d| d.rule == "may_diverge")
            .count(),
        2,
        "neither bare allow(may_diverge) nor bare allow(all) may suppress may_diverge: {:?}",
        bare_report.diagnostics
    );
    Ok(())
}
