use lang_lint::{LintConfig, LintLevel};

use super::{run, run_exec};

#[test]
fn effects_default_lints_cover_mixed_io_unnecessary_ctl_untagged_test_and_callback()
-> Result<(), String> {
    let src = concat!(
        "use std/fs\n",
        "use std/io\n",
        "use std/test::(Case, tag)\n",
        "\n",
        "-- 1. mixed_ambient_io_and_capability: fires on helper, exempts *_host\n",
        "pub fn bad_mix() @io @Io::Console -> () {\n",
        "    let td = Fs::TempDir::create(\"x_\")\n",
        "    match td { Ok(d) -> Fs::TempDir::cleanup(d); Err(_) -> () }\n",
        "    Io::println(\"hi\")\n",
        "}\n",
        "pub fn custom_host<T, @E>(via action: fn() @Io::Console @E &.. -> via T) @io @E -> via(action) T {\n",
        "    with Io::host()\n",
        "    action()\n",
        "}\n",
        "\n",
        "-- 2. unnecessary_ctl_op: fires on private strictly tail-resumptive ctl, exempts pub and aborting\n",
        "eff PrivTail {\n",
        "    fn ask(x: int) @ctl -> int\n",
        "}\n",
        "eff PrivAbort {\n",
        "    fn stop(x: int) @ctl -> int\n",
        "}\n",
        "pub eff PubTail {\n",
        "    fn read() @ctl -> int\n",
        "}\n",
        "pub fn use_ctls() -> int {\n",
        "    let a = {\n",
        "        with @ctl PrivTail::ask = \\x, k -> Ctl::resume(k, x + 1)\n",
        "        PrivTail::ask(10)\n",
        "    }\n",
        "    let b = {\n",
        "        with @ctl PrivAbort::stop = \\x, _ -> x\n",
        "        PrivAbort::stop(20)\n",
        "    }\n",
        "    let c = {\n",
        "        with @ctl PubTail::read = \\k -> Ctl::resume(k, 30)\n",
        "        PubTail::read()\n",
        "    }\n",
        "    a + b + c\n",
        "}\n",
        "\n",
        "-- 3. io_in_untagged_test: fires on untagged @io test, exempts tagged & sub-tagged\n",
        "meta[Case]\n",
        "fn untagged_io_test() @io -> () {\n",
        "    with Io::host()\n",
        "    Io::println(\"untagged\")\n",
        "}\n",
        "meta[Case, tag(\"os\")]\n",
        "fn tagged_io_test() @io -> () {\n",
        "    with Io::host()\n",
        "    Io::println(\"tagged\")\n",
        "}\n",
        "meta[tag(\"integration\")]\n",
        "sub SubTagged {\n",
        "    meta[Case]\n",
        "    fn inherited_tag_io_test() @io -> () {\n",
        "        with Io::host()\n",
        "        Io::println(\"inherited\")\n",
        "    }\n",
        "}\n",
        "\n",
        "-- 4. missing_open_effect_on_callback: fires on pub via callback omitting @/@E, exempts @ and non-via\n",
        "pub fn bad_hof(via f: fn(int) -> int) -> int {\n",
        "    f(1)\n",
        "}\n",
        "pub fn good_hof(via f: fn(int) @.. -> int) -> int {\n",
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
    let unnecessary_ctls = count("unnecessary_ctl_op");
    assert_eq!(
        unnecessary_ctls.len(),
        1,
        "expected 1 unnecessary_ctl_op (PrivTail::ask only), got: {unnecessary_ctls:?}",
    );
    let ctl_fix = unnecessary_ctls
        .first()
        .and_then(|d| d.fixes.first())
        .expect("unnecessary_ctl_op should offer an autofix");
    assert_eq!(ctl_fix.edits.len(), 1);
    let edit = ctl_fix.edits.first().expect("single edit");
    let mut fixed = src.to_string();
    fixed.replace_range(edit.span.start..edit.span.end, &edit.replacement);
    assert!(
        fixed.contains("    fn ask(x: int) -> int\n"),
        "expected autofix to strip ` @ctl`, got:\n{fixed}"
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
        "    fn emit(x: int) @ctl -> ()\n",
        "}\n",
        "\n",
        "pub fn exposes_ctl(x: int) @Yield -> () {\n",
        "    Yield::emit(x)\n",
        "}\n",
        "\n",
        "pub fn pub_ambient_io() @io -> () {\n",
        "    with Io::host()\n",
        "    Io::println(\"hi\")\n",
        "}\n",
        "\n",
        "pub fn many_effects() @Io::Console @Fs::Read @Env::Environment @Time::MonotonicClock @Process::Runner -> () {\n",
        "    let _ = Env::args()\n",
        "    let _ = Fs::exists(\".\")\n",
        "    let _ = Time::now_ms()\n",
        "    let _ = Process::run_args(\"true\", [])\n",
        "    Io::println(\"done\")\n",
        "}\n",
        "\n",
        "fn heavy_io(n: int) @io -> int {\n",
        "    with Io::host()\n",
        "    let sum = loop 0..n as i, 0 as acc {\n",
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
    //    - the left shift count is proved in `0..=65536` (E0361), so it cannot cause an abort
    //    - unproved `recur` -> `may_diverge` (Warning); bounded `recur` with heap alloc -> clean (no LoopAlloc!)
    //    - callers of annotated functions do NOT re-trigger `may_abort`/`may_diverge`
    let src = concat!(
        "pub fn bad_rec(n: int) -> int {\n",
        "    if n <= 0 { 0 } else { bad_rec(n + 1) }\n",
        "}\n",
        "\n",
        "pub fn pack(first: U8, second: U8) -> U16 {\n",
        "    macro(bits { {first} | {second} })\n",
        "}\n",
        "\n",
        "pub fn ok_large_shift(x: int, k: 0..=65536) -> int {\n",
        "    macro(bits { integer shift_left {x} {k} })\n",
        "}\n",
        "\n",
        "pub fn ok_shift(x: int, k: 0..=64) -> int {\n",
        "    macro(bits { integer shift_left {x} {k} })\n",
        "}\n",
        "\n",
        "pub fn explicit_diverge_loop(x: int) -> int {\n",
        "    loop @diverge x as v {\n",
        "        if v == 0 { 0 } else { recur(v + 1) }\n",
        "    }\n",
        "}\n",
        "\n",
        "pub fn ok_loop_alloc(n |> Nat) -> new []int {\n",
        "    let mut out: []int = []\n",
        "    loop 0..n as i {\n",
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

#[test]
fn unhandled_panic_in_main_warns_requires_reason_and_exempts_recover_and_abort()
-> Result<(), String> {
    // 1. Unhandled panic in executable `main` warns with panic witness note.
    let panicking = concat!(
        "fn boom(x: int) -> int {\n",
        "    if x < 0 { panic(\"neg\") } else { x }\n",
        "}\n",
        "fn main() -> () {\n",
        "    let _ = boom(-1)\n",
        "}\n",
    );
    let safe = run_exec(
        &panicking.replace("boom(-1)", "boom(1)"),
        &LintConfig::default(),
    )?;
    assert!(
        !safe
            .diagnostics
            .iter()
            .any(|d| d.rule == "unhandled_panic_in_main")
    );
    let report = run_exec(panicking, &LintConfig::default())?;
    let hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "unhandled_panic_in_main")
        .collect();
    assert_eq!(hits.len(), 1, "expected 1 hit, got: {hits:?}");
    assert_eq!(hits[0].level, LintLevel::Warn);
    assert!(
        hits[0].notes.iter().any(|n| n.contains("panic path:")),
        "expected panic witness note, got: {:?}",
        hits[0].notes
    );

    // 2. Isolated with `Panic::recover` -> clean.
    let recovered = concat!(
        "fn boom(x: int) -> int {\n",
        "    if x < 0 { panic(\"neg\") } else { x }\n",
        "}\n",
        "fn main() -> () {\n",
        "    let _ = Panic::recover(\\-> boom(-1))\n",
        "}\n",
    );
    let rec_report = run_exec(recovered, &LintConfig::default())?;
    assert!(
        !rec_report
            .diagnostics
            .iter()
            .any(|d| d.rule == "unhandled_panic_in_main"),
        "Panic::recover should clear unhandled_panic_in_main: {:?}",
        rec_report.diagnostics
    );

    // 3. `@abort` only (no `@panic`) in `main` -> does NOT trigger `unhandled_panic_in_main`.
    let abort_only = concat!(
        "-- lint: allow(may_abort) -- bounded recursion\n",
        "fn rec(n |> Nat) -> int where recur(n) {\n",
        "    if n == 0 { 0 } else { rec(n - 1) }\n",
        "}\n",
        "fn main() -> () {\n",
        "    let _ = rec(5)\n",
        "}\n",
    );
    let abort_report = run_exec(abort_only, &LintConfig::default())?;
    assert!(
        !abort_report
            .diagnostics
            .iter()
            .any(|d| d.rule == "unhandled_panic_in_main"),
        "@abort alone must not fire unhandled_panic_in_main: {:?}",
        abort_report.diagnostics
    );

    // 4. Non-executable module `pub fn main()` -> does NOT fire.
    let lib_main = concat!(
        "pub fn main() -> () {\n",
        "    panic(\"library helper named main\")\n",
        "}\n",
    );
    let lib_report = run(lib_main, &LintConfig::default())?;
    assert!(
        !lib_report
            .diagnostics
            .iter()
            .any(|d| d.rule == "unhandled_panic_in_main"),
        "module fn main must not fire unhandled_panic_in_main: {:?}",
        lib_report.diagnostics
    );

    // 5. Bare allow without `-- <reason>` is rejected; allow with `-- <reason>` suppresses cleanly.
    let bare = concat!(
        "fn check(x: int) -> () {\n",
        "    if x < 0 { panic(\"neg\") }\n",
        "}\n",
        "-- lint: allow(unhandled_panic_in_main)\n",
        "fn main() -> () {\n",
        "    check(-1)\n",
        "}\n",
    );
    let bare_report = run_exec(bare, &LintConfig::default())?;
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
            .any(|d| d.rule == "unhandled_panic_in_main"),
        "bare allow must not suppress unhandled_panic_in_main: {:?}",
        bare_report.diagnostics
    );

    let justified = concat!(
        "fn check(x: int) -> () {\n",
        "    if x < 0 { panic(\"neg\") }\n",
        "}\n",
        "-- lint: allow(unhandled_panic_in_main) -- CLI assertions\n",
        "fn main() -> () {\n",
        "    check(-1)\n",
        "}\n",
    );
    let just_report = run_exec(justified, &LintConfig::default())?;
    assert!(
        !just_report
            .diagnostics
            .iter()
            .any(|d| d.rule == "unhandled_panic_in_main"),
        "allow with reason should suppress unhandled_panic_in_main: {:?}",
        just_report.diagnostics
    );
    Ok(())
}

#[test]
fn accessor_callbacks_are_pure_and_total() -> Result<(), String> {
    let src = concat!(
        "type Pair = .{ a: int, b: str }\n",
        "fn main() -> () {\n",
        "    let tuples = [(1, \"x\"), (2, \"y\")]\n",
        "    let _ = Array::map(ref tuples, \\.1)\n",
        "    let items = [Pair.{ a: 1, b: \"x\" }]\n",
        "    let get_a = \\.a\n",
        "    let _ = Array::map(ref items, get_a)\n",
        "    let opts: []?Pair = [Some(Pair.{ a: 3, b: \"z\" }), None]\n",
        "    let _ = Array::map(ref opts, \\?.a)\n",
        "}\n",
    );
    let report = run_exec(src, &LintConfig::default())?;
    let behavior_hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| {
            matches!(
                d.rule.as_str(),
                "may_diverge" | "may_abort" | "unhandled_panic_in_main"
            )
        })
        .collect();
    assert!(
        behavior_hits.is_empty(),
        "accessor callbacks must be recognized as total and pure, got: {behavior_hits:?}"
    );
    Ok(())
}

#[test]
fn known_factory_record_fields_are_total_while_var_slots_and_fields_stay_conservative()
-> Result<(), String> {
    // 1. Immutable local binding of a known `where` factory with non-`var` record fields
    //    is recognized as total and pure (no `may_diverge` or `unhandled_panic_in_main`).
    let clean_src = concat!(
        "type State = .{ var count: int }\n",
        "type Handle = .{\n",
        "    ^mut bump: fn(int) &up -> (),\n",
        "    ref read: fn() &up(ref) -> int,\n",
        "}\n",
        "\n",
        "fn make_handle() -> new Handle {\n",
        "    let mut st = State.{ count: 0 }\n",
        "    Handle.{ bump: ^mut bump, read: ref read }\n",
        "where\n",
        "    mut fn bump(delta: int) &up(mut st) -> () {\n",
        "        st.count += delta\n",
        "    }\n",
        "    ref fn read() &up(ref st) -> int {\n",
        "        st.count\n",
        "    }\n",
        "}\n",
        "\n",
        "fn main() -> () {\n",
        "    let mut h = make_handle()\n",
        "    h.bump(2)\n",
        "    let _ = h.read()\n",
        "}\n",
    );
    let clean_report = run_exec(clean_src, &LintConfig::default())?;
    let clean_hits: Vec<_> = clean_report
        .diagnostics
        .iter()
        .filter(|d| {
            matches!(
                d.rule.as_str(),
                "may_diverge" | "may_abort" | "unhandled_panic_in_main"
            )
        })
        .collect();
    assert!(
        clean_hits.is_empty(),
        "total known-factory record calls must not warn, got: {clean_hits:?}"
    );

    // 2. Reassignable `var` local binding OR reassignable `var` record field MUST stay
    //    conservative and still trigger `may_diverge`.
    let conservative_src = concat!(
        "type Handle = .{ read: fn() -> int }\n",
        "type MutableField = .{ var read: fn() -> int }\n",
        "\n",
        "fn read_one() -> int { 1 }\n",
        "fn read_two() -> int { 2 }\n",
        "\n",
        "fn make_handle() -> Handle {\n",
        "    Handle.{ read: read_one }\n",
        "}\n",
        "\n",
        "fn make_mut_field() -> new MutableField {\n",
        "    MutableField.{ var read: read_one }\n",
        "}\n",
        "\n",
        "pub fn via_var_slot(flag: bool) -> int {\n",
        "    var h = make_handle()\n",
        "    if flag {\n",
        "        h = Handle.{ read: read_two }\n",
        "    }\n",
        "    h.read()\n",
        "}\n",
        "\n",
        "pub fn via_var_field(flag: bool) -> int {\n",
        "    let mut h = make_mut_field()\n",
        "    if flag {\n",
        "        h.read = read_two\n",
        "    }\n",
        "    h.read()\n",
        "}\n",
    );
    let conservative_report = run(conservative_src, &LintConfig::default())?;
    let diverge_hits: Vec<_> = conservative_report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "may_diverge")
        .collect();
    assert_eq!(
        diverge_hits.len(),
        2,
        "expected both var-slot and var-field handle calls to stay conservative, got: {diverge_hits:?}"
    );
    Ok(())
}

#[test]
fn explicit_alloc_gc_and_forbid_justification_lints() -> Result<(), String> {
    let mixed = concat!(
        "use std/sys\n",
        "pub fn is_zero(n: int) -> bool { n == 0 }\n",
        "pub fn gc_wrap(x: int) -> new []int { [x] }\n",
        "pub fn os_buf() -> !<Sys::Buffer<U8>, Sys::AllocError> { Sys::Buffer::alloc<U8>(8, 0) }\n",
        "pub fn poly_hof<@E>(f: fn() @E -> int) @E -> int { f() }\n",
    );

    // 1. Default config (`explicit_alloc_gc = allow`): stays silent on normal user libraries.
    let default_report = run(mixed, &LintConfig::default())?;
    assert!(
        default_report
            .diagnostics
            .iter()
            .all(|d| d.rule != "explicit_alloc_gc"),
        "explicit_alloc_gc must stay silent by default, got: {:?}",
        default_report.diagnostics
    );

    // 2. Opt-in `explicit_alloc_gc = deny` (as in `std/ril.toml`): requires `@gc` on `gc_wrap`
    //    and `@alloc` on `os_buf`, while leaving zero-alloc `is_zero` and polymorphic `poly_hof`
    //    unannotated, and provides safe auto-fixes that satisfy `explicit_implicit_behavior`.
    let mut cfg = LintConfig::default();
    cfg.insert_manifest_entry("explicit_alloc_gc", "deny")?;
    let report = run(mixed, &cfg)?;
    let alloc_gc_hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "explicit_alloc_gc")
        .collect();
    assert_eq!(
        alloc_gc_hits.len(),
        2,
        "expected 2 explicit_alloc_gc hits (gc_wrap, os_buf), got: {alloc_gc_hits:?}"
    );
    let fixed = crate::apply_safe_fixes(mixed, &report);
    assert!(fixed.contains("pub fn gc_wrap(x: int) @gc -> new []int"));
    assert!(fixed.contains("pub fn os_buf() @alloc -> !<Sys::Buffer<U8>, Sys::AllocError>"));
    let clean_report = run(&fixed, &cfg)?;
    assert!(
        clean_report
            .diagnostics
            .iter()
            .all(|d| d.rule != "explicit_alloc_gc" && d.rule != "explicit_implicit_behavior"),
        "annotated functions must satisfy both explicit_alloc_gc and explicit_implicit_behavior, got: {:?}",
        clean_report.diagnostics
    );

    // 3. `explicit_forbid_implicit_behavior` defaults to Warn, while `explicit_forbid_alloc_gc`
    //    is opt-in (`Allow` by default, `deny` in `std/ril.toml`), requires `-- <reason>` on allow
    //    directives, expands behavior aliases, and exempts callback parameter types and `@no(ctl|block)`.
    let forbid_src = concat!(
        "eff Unbounded = alloc + ctl + block + panic + abort + diverge\n",
        "eff Suspend = ctl + block\n",
        "pub fn no_gc_unjustified(n: int) @no(gc) -> bool { n == 0 }\n",
        "pub fn no_panic_unjustified(n: int) @no(panic) -> bool { n == 0 }\n",
        "pub fn no_unbounded(n: int) @no(Unbounded) -> bool { n == 0 }\n",
        "-- lint: allow(explicit_forbid_alloc_gc)\n",
        "pub fn missing_reason(n: int) @no(gc) -> bool { n == 0 }\n",
        "-- lint: allow(explicit_forbid_alloc_gc) -- hot-path scanner\n",
        "pub fn justified_nogc(n: int) @no(gc) -> bool { n == 0 }\n",
        "pub fn exempt_suspend(via f: fn() @no(Suspend, panic) -> int) @no(Suspend) -> int {\n",
        "    f()\n",
        "}\n",
    );
    let default_forbid_report = run(forbid_src, &LintConfig::default())?;
    assert!(
        default_forbid_report
            .diagnostics
            .iter()
            .all(|d| d.rule != "explicit_forbid_alloc_gc"),
        "explicit_forbid_alloc_gc must stay silent by default, got: {:?}",
        default_forbid_report.diagnostics
    );
    let mut forbid_cfg = LintConfig::default();
    forbid_cfg.insert_manifest_entry("explicit_forbid_alloc_gc", "warn")?;
    let forbid_report = run(forbid_src, &forbid_cfg)?;
    let gc_forbid_hits: Vec<_> = forbid_report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "explicit_forbid_alloc_gc")
        .collect();
    assert_eq!(
        gc_forbid_hits.len(),
        3,
        "expected explicit_forbid_alloc_gc on no_gc_unjustified, no_unbounded, and missing_reason (not justified_nogc or exempt_suspend), got: {gc_forbid_hits:?}"
    );
    let imp_forbid_hits: Vec<_> = forbid_report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "explicit_forbid_implicit_behavior")
        .collect();
    assert_eq!(
        imp_forbid_hits.len(),
        2,
        "expected explicit_forbid_implicit_behavior on no_panic_unjustified and no_unbounded (not callback param), got: {imp_forbid_hits:?}"
    );
    assert!(
        forbid_report
            .diagnostics
            .iter()
            .any(|d| d.rule == "malformed_lint_directive"
                && d.message.contains("explicit_forbid_alloc_gc")),
        "allow(explicit_forbid_alloc_gc) without `-- <reason>` must warn via malformed_lint_directive, got: {:?}",
        forbid_report.diagnostics
    );

    Ok(())
}

#[test]
fn prefer_open_both_lint_warns_and_fixes_split_open_rows() -> Result<(), String> {
    let src = concat!(
        "pub fn split_adj(f: fn(int) @.. &.. -> int) -> int { f(1) }\n",
        "pub fn split_ctl(f: fn(int) @.. @no(ctl) &.. -> int) -> int { f(1) }\n",
        "pub fn already_shorthand(f: fn(int) @& @no(ctl) -> int) -> int { f(1) }\n",
        "pub fn only_eff(f: fn(int) @.. -> int) -> int { f(1) }\n",
        "pub fn only_state(f: fn(int) &.. -> int) -> int { f(1) }\n",
    );
    let report = run(src, &LintConfig::default())?;
    let hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "prefer_open_both")
        .collect();
    assert_eq!(
        hits.len(),
        2,
        "expected prefer_open_both on split_adj and split_ctl only, got: {hits:?}"
    );
    let fixed = crate::apply_safe_fixes(src, &report);
    assert!(
        fixed.contains("pub fn split_adj(f: fn(int) @& -> int) -> int"),
        "expected `@.. &..` fixed to `@&`, got:\n{fixed}"
    );
    assert!(
        fixed.contains("pub fn split_ctl(f: fn(int) @& @no(ctl) -> int) -> int"),
        "expected `@.. @no(ctl) &..` fixed to `@& @no(ctl)`, got:\n{fixed}"
    );
    let after = run(&fixed, &LintConfig::default())?;
    assert!(
        after
            .diagnostics
            .iter()
            .all(|d| d.rule != "prefer_open_both"),
        "fixed source must have zero prefer_open_both diagnostics, got: {:?}",
        after.diagnostics
    );
    Ok(())
}

#[test]
fn accidental_stackful_ctl_warns_on_non_tail_and_unguarded_defer_exempts_defer_k_and_requires_reason()
-> Result<(), String> {
    let src = concat!(
        "pub eff Emit {\n",
        "    fn send(x: int) @ctl -> int\n",
        "    fn fail(msg: str) @ctl -> never\n",
        "}\n",
        "\n",
        "-- 1. Non-tail resume -> WARN\n",
        "pub fn bad_non_tail() -> int {\n",
        "    with @ctl Emit::send = \\v, k -> {\n",
        "        let r = Ctl::resume(k, v)\n",
        "        r + 1\n",
        "    }\n",
        "    Emit::send(5)\n",
        "}\n",
        "\n",
        "-- 2. Preceded by unguarded defer -> WARN\n",
        "pub fn bad_defer() -> int {\n",
        "    var n = 0\n",
        "    with @ctl Emit::send = \\v, k -> {\n",
        "        defer n += 1\n",
        "        Ctl::resume(k, v)\n",
        "    }\n",
        "    Emit::send(5)\n",
        "}\n",
        "\n",
        "-- 3. Guarded defer? before tail resume -> OK (exempt)\n",
        "pub fn ok_guarded_defer() -> int {\n",
        "    with @ctl Emit::send = \\v, k -> {\n",
        "        defer? Ctl::unwind(k)\n",
        "        Ctl::resume(k, v)\n",
        "    }\n",
        "    Emit::send(5)\n",
        "}\n",
        "\n",
        "-- 4. Strictly tail-resumptive -> OK\n",
        "pub fn ok_tail() -> int {\n",
        "    with @ctl Emit::send = \\v, k -> Ctl::resume(k, v + 1)\n",
        "    Emit::send(5)\n",
        "}\n",
        "\n",
        "-- 5. Abort-only ctl -> OK\n",
        "pub fn ok_abort() -> int {\n",
        "    with @ctl Emit::fail = \\_ -> 0\n",
        "    Emit::fail(\"stop\")\n",
        "}\n",
        "\n",
        "-- 6. Justified allow with reason -> suppressed cleanly\n",
        "pub fn ok_justified() -> int {\n",
        "    -- lint: allow(accidental_stackful_ctl) -- accumulate post-resume sum\n",
        "    with @ctl Emit::send = \\v, k -> {\n",
        "        let r = Ctl::resume(k, v)\n",
        "        r + v\n",
        "    }\n",
        "    Emit::send(5)\n",
        "}\n",
        "\n",
        "-- 7. Bare allow without `-- <reason>` -> rejected by malformed_lint_directive and NOT suppressed\n",
        "pub fn bad_bare_allow() -> int {\n",
        "    -- lint: allow(accidental_stackful_ctl)\n",
        "    with @ctl Emit::send = \\v, k -> {\n",
        "        let r = Ctl::resume(k, v)\n",
        "        r + v\n",
        "    }\n",
        "    Emit::send(5)\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "accidental_stackful_ctl")
        .collect();
    assert_eq!(
        hits.len(),
        3,
        "expected accidental_stackful_ctl on bad_non_tail, bad_defer, and bad_bare_allow only, got: {hits:?}"
    );
    assert!(
        hits.iter().any(|d| d.message.contains("non-tail position")),
        "expected non-tail reason in {hits:?}"
    );
    assert!(
        hits.iter().any(|d| d.message.contains("unguarded `defer`")),
        "expected unguarded defer reason in {hits:?}"
    );
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.rule == "malformed_lint_directive"
                && d.message.contains("accidental_stackful_ctl")),
        "bare allow(accidental_stackful_ctl) must trigger malformed_lint_directive, got: {:?}",
        report.diagnostics
    );
    Ok(())
}

#[test]
fn explicit_alloc_gc_route_a_covers_private_where_and_nested_fns() -> Result<(), String> {
    let src = concat!(
        "pkg fn pkg_gc(x: int) -> new []int { [x] }\n",
        "fn priv_gc(x: int) -> new []int {\n",
        "    helper(x)\n",
        "where\n",
        "    fn helper(v: int) -> new []int {\n",
        "        nested(v)\n",
        "    where\n",
        "        fn nested(n: int) -> new []int { [n] }\n",
        "    }\n",
        "}\n",
        "pub fn entry(x: int) @gc -> new []int {\n",
        "    let a = pkg_gc(x)\n",
        "    let b = priv_gc(x)\n",
        "    Array::concat(a, b)\n",
        "}\n",
    );
    let mut cfg = LintConfig::default();
    cfg.insert_manifest_entry("explicit_alloc_gc", "deny")?;
    let report = run(src, &cfg)?;
    let hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "explicit_alloc_gc")
        .collect();
    assert_eq!(
        hits.len(),
        4,
        "expected explicit_alloc_gc on pkg_gc, priv_gc, where helper, and block-where nested fn, got: {hits:?}"
    );
    let fixed = crate::apply_safe_fixes(src, &report);
    let clean = run(&fixed, &cfg)?;
    assert!(
        clean
            .diagnostics
            .iter()
            .all(|d| d.rule != "explicit_alloc_gc" && d.rule != "explicit_implicit_behavior"),
        "expected clean report after fixing Route A explicit_alloc_gc, got: {:?}",
        clean.diagnostics
    );
    Ok(())
}

#[test]
fn foreign_assumptions_distinguish_checked_boundaries_and_trace_exclusions() -> Result<(), String> {
    let src = r"
sub Native {
    @no(Effect::Managed)
    pkg ffi(c) Raw {
        fn valid() @io -> I32
        fn explicit() @io @no(abort) -> I32
        fn callback(f: fn() @no(panic, abort, diverge) -> ()) @io -> ()
    }
}
sub Promises {
    @no(Terminates)
    eff Terminates = diverge
    pkg ffi(c) Other {
        fn inherited() @io -> I32
        fn combined() @io @no(abort) -> I32
    }
}
ffi(c) Pure { fn all_flags() @no(all) -> U32 }
";
    let mut cfg = LintConfig::default();
    let defaults = run(src, &cfg)?;
    assert!(
        defaults.diagnostics.iter().all(|d| !matches!(
            d.rule.as_str(),
            "unverified_ffi_contract" | "explicit_forbid_implicit_behavior"
        )),
        "{defaults:?}"
    );
    cfg.insert_manifest_entry("unverified_ffi_contract", "warn")?;
    let report = run(src, &cfg)?;
    let hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "unverified_ffi_contract")
        .collect();
    assert_eq!(hits.len(), 4, "{report:?}");
    assert_eq!(
        hits.iter()
            .map(|d| &src[d.primary.start..d.primary.end])
            .collect::<Vec<_>>(),
        ["explicit", "inherited", "combined", "all_flags"]
    );
    assert!(hits.iter().all(|d| d.fixes.is_empty()));
    assert_eq!(hits[2].labels.len(), 2);
    assert!(hits[2].message.contains("abort, diverge"));
    assert!(
        hits[2]
            .labels
            .iter()
            .any(|label| &src[label.span.start..label.span.end] == "Terminates")
    );
    Ok(())
}

#[test]
fn foreign_assumptions_inherit_file_headers_and_require_a_local_reason() -> Result<(), String> {
    let src = r#"
@no(diverge)
sub Bridge {
    pkg ffi(c) Raw {
        -- lint: allow(unverified_ffi_contract) -- audited bounded scalar conversion
        fn checked(x: U8) @no(io) -> U32

        -- lint: allow(unverified_ffi_contract)
        fn unjustified() @io -> I32
    }
}
"#;
    let mut cfg = LintConfig::default();
    cfg.insert_manifest_entry("unverified_ffi_contract", "warn")?;
    let report = run(src, &cfg)?;
    let hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "unverified_ffi_contract")
        .collect();
    assert_eq!(hits.len(), 1, "{report:?}");
    assert!(hits[0].message.contains("unjustified"));
    assert!(
        hits[0]
            .labels
            .iter()
            .any(|label| &src[label.span.start..label.span.end] == "diverge")
    );
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.rule == "malformed_lint_directive")
    );
    Ok(())
}

#[test]
fn mixed_sub_still_checks_explicit_ril_behavior_annotations() -> Result<(), String> {
    let src = r"
sub Bridge {
    @no(Effect::Managed)
    ffi(c) Raw { fn step() @io -> I32 }
    pkg fn run() @io -> I32 { Raw::step() }
}
";
    let report = run(src, &LintConfig::default())?;
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.rule == "explicit_forbid_implicit_behavior")
    );
    Ok(())
}

#[test]
fn explicit_panic_follows_the_primitive_into_helpers_and_handlers() -> Result<(), String> {
    let src = r#"
use std/core::(panic as stop)
use std/test
pub eff Read { fn get() -> int }
pub with fn broken() @with(Read) -> () {
    with Read::get = \-> stop("unavailable")
}
pub fn public(x: int) -> U8 {
    if in(x, 0..=255) { x } else { panic("narrowing") }
}
pub fn wrapped() -> int { nested()
where
    fn nested() -> int { panic("invalid") }
}
pub fn fallible() -> !<int, str> { panic("not an error") }
pub fn ordinary() -> int { 1 }
pub meta fn compile_only() -> int { panic("static") }
meta[Test::Case]
fn in_test() -> () { panic("deliberate assertion") }
"#;
    let mut cfg = LintConfig::default();
    assert!(
        run(src, &cfg)?
            .diagnostics
            .iter()
            .all(|d| d.rule != "explicit_panic")
    );
    cfg.insert_manifest_entry("explicit_panic", "deny")?;
    let report = run(src, &cfg)?;
    let hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "explicit_panic")
        .collect();
    assert_eq!(
        hits.iter()
            .map(|d| &src[d.primary.start..d.primary.end])
            .collect::<Vec<_>>(),
        ["stop", "panic", "panic", "panic"],
        "{report:?}"
    );
    assert!(
        hits.iter()
            .all(|d| d.fixes.is_empty() && d.level == LintLevel::Deny)
    );
    Ok(())
}

#[test]
fn explicit_panic_requires_justification_and_ignores_unrelated_names() -> Result<(), String> {
    let src = r#"
sub Domain { pub fn panic() -> int { 42 } }
pub fn unrelated() -> int { Domain::panic() }
-- lint: allow(explicit_panic)
pub fn hidden() -> int { panic("hidden") }
-- lint: expect(explicit_panic) -- the API under test deliberately raises a panic
pub fn deliberate() -> int { panic("deliberate") }
"#;
    let mut cfg = LintConfig::default();
    cfg.insert_manifest_entry("explicit_panic", "deny")?;
    let report = run(src, &cfg)?;
    let count = |rule| report.diagnostics.iter().filter(|d| d.rule == rule).count();
    assert_eq!(count("malformed_lint_directive"), 1, "{report:?}");
    assert_eq!(count("explicit_panic"), 1, "{report:?}");
    assert_eq!(count("unfulfilled_expect"), 0, "{report:?}");
    Ok(())
}

#[test]
fn explicit_panic_includes_test_assertions_used_as_runtime_proofs() -> Result<(), String> {
    let src = r#"
use std/test
use std/test::(assert as insist)
pub fn byte(n: int) -> U8 {
    insist(in(n, 0..=255))
    n
}
pub fn choose(x: ?int) -> int { Test::expect_some(x) }
pub fn broken() -> never { Test::fail("nothing") }
pub fn soft() @Test::Check -> () { Test::check(true) }
meta[Test::Case]
fn in_test() -> () { Test::assert(true) }
"#;
    let mut cfg = LintConfig::default();
    cfg.insert_manifest_entry("explicit_panic", "deny")?;
    let report = run(src, &cfg)?;
    let hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "explicit_panic")
        .map(|d| &src[d.primary.start..d.primary.end])
        .collect();
    assert_eq!(
        hits,
        ["insist", "Test::expect_some", "Test::fail"],
        "{report:?}"
    );
    Ok(())
}
