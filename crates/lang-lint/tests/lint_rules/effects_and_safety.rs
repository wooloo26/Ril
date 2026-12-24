use lang_lint::{LintConfig, LintLevel};

use super::{run, run_exec};

#[test]
fn effects_default_lints_cover_mixed_io_unnecessary_ctl_untagged_test_and_callback()
-> Result<(), String> {
    let src = concat!(
        "use std/fs\n",
        "use std/io\n",
        "use std/testing::(Test, tag)\n",
        "\n",
        "-- 1. mixed_ambient_io_and_capability: fires on helper, exempts with_host\n",
        "pub fn bad_mix() @io @Io::Console -> () {\n",
        "    let td = Fs::temp_dir(\"x_\")\n",
        "    match td { Ok(d) -> Fs::cleanup_temp_dir(d); Err(_) -> () }\n",
        "    Io::println(\"hi\")\n",
        "}\n",
        "pub fn with_custom_host<T, @E>(via action: fn() @Io::Console @E & -> infer T) @io @E -> infer T {\n",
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
        "pub fn many_effects() @Io::Console @Fs::Read @Env::Environment @Time::Clock @Process::Runner -> () {\n",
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

#[test]
fn unhandled_panic_in_main_warns_requires_reason_and_exempts_recover_and_abort()
-> Result<(), String> {
    // 1. Unhandled panic in executable `main` warns with panic witness note.
    let panicking = concat!(
        "fn boom(x: int) -> int {\n",
        "    if x < 0 { panic(\"neg\") } else { x }\n",
        "}\n",
        "fn main() -> () {\n",
        "    let _ = boom(1)\n",
        "}\n",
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
        "use std/panic\n",
        "fn boom(x: int) -> int {\n",
        "    if x < 0 { panic(\"neg\") } else { x }\n",
        "}\n",
        "fn main() -> () {\n",
        "    let _ = Panic::recover(\\-> boom(1))\n",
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
        "use std/testing\n",
        "-- lint: allow(unhandled_panic_in_main)\n",
        "fn main() -> () {\n",
        "    Testing::assert(1 == 1)\n",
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
        "use std/testing\n",
        "-- lint: allow(unhandled_panic_in_main) -- CLI assertions\n",
        "fn main() -> () {\n",
        "    Testing::assert(1 == 1)\n",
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
        "fn make_handle() &capture -> new Handle {\n",
        "    let mut st = State.{ count: 0 }\n",
        "    Handle.{ bump: ^mut bump, read: ref read }\n",
        "where\n",
        "    fn bump(delta: int) &up(mut st) -> () {\n",
        "        st.count += delta\n",
        "    }\n",
        "    fn read() &up(ref st) -> int {\n",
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
        "fn make_handle() -> new Handle {\n",
        "    Handle.{ read: read_one }\n",
        "}\n",
        "\n",
        "fn make_mut_field() -> new MutableField {\n",
        "    MutableField.{ read: read_one }\n",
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
fn nogc_sub_opt_in_and_private_facade_rules() -> Result<(), String> {
    let mixed_top_level = concat!(
        "pub fn is_zero(n: int) -> bool { n == 0 }\n",
        "pub fn gc_wrap(x: int) -> new []int { [x] }\n",
    );

    // 1. Default config (`nogc_sub = allow`): must NOT fire even on a module named `std/foo.ril`.
    let std_named = lang_source::span::SourceFile::from_bytes(
        lang_source::span::FileId(1),
        std::path::PathBuf::from("std/custom.ril"),
        mixed_top_level.as_bytes(),
    )
    .map_err(|d| d.message)?;
    let default_report = lang_lint::lint_source(
        &std_named,
        lang_syntax::parser::FileKind::Module,
        &LintConfig::default(),
    );
    assert!(
        default_report
            .diagnostics
            .iter()
            .all(|d| d.rule != "nogc_sub"),
        "nogc_sub must stay silent by default even for packages named `std`, got: {:?}",
        default_report.diagnostics
    );

    // Enable `nogc_sub = warn` via config (same mechanism as `std/ril.toml`).
    let mut cfg = LintConfig::default();
    cfg.insert_manifest_entry("nogc_sub", "warn")?;

    // 2. Top-level unconditionally zero-GC `pub fn` in a mixed module warns, while GC `pub fn` does not.
    let top_report = run(mixed_top_level, &cfg)?;
    let top_hits: Vec<_> = top_report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "nogc_sub")
        .collect();
    assert_eq!(
        top_hits.len(),
        1,
        "expected 1 nogc_sub hit, got: {top_hits:?}"
    );
    assert!(top_hits[0].message.contains("is_zero"));

    // 3. `pub sub NoGc` warns with a safe fix turning it into private `sub NoGc`,
    //    and missing `use @no(gc)` also warns.
    let pub_sub_src = concat!(
        "pub sub NoGc {\n",
        "    pub fn answer() -> int { 42 }\n",
        "}\n",
        "pub use NoGc::answer\n",
    );
    let pub_sub_report = run(pub_sub_src, &cfg)?;
    let pub_sub_hits: Vec<_> = pub_sub_report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "nogc_sub")
        .collect();
    assert_eq!(
        pub_sub_hits.len(),
        2,
        "expected both visibility and missing `use @no(gc)` warnings, got: {pub_sub_hits:?}"
    );
    let fixed = crate::apply_safe_fixes(pub_sub_src, &pub_sub_report);
    assert!(
        fixed.starts_with("sub NoGc {\n"),
        "expected safe fix to make `sub NoGc` private, got:\n{fixed}"
    );

    // 4. Clean private `sub NoGc { use @no(gc) ... }` + `pub use NoGc::...` produces ZERO warnings
    //    (including `nogc_sub`, `unreachable_pub`, and `unused_private_item`), while forgetting
    //    `pub use` for a `pub fn` inside private `sub NoGc` still triggers `unreachable_pub`.
    let clean_src = concat!(
        "sub NoGc {\n",
        "    use @no(gc)\n",
        "    pub fn answer() -> int { 42 }\n",
        "}\n",
        "pub use NoGc::answer\n",
        "pub fn gc_wrap(x: int) -> new []int { [x] }\n",
    );
    let clean_report = run(clean_src, &cfg)?;
    assert!(
        clean_report.diagnostics.is_empty(),
        "expected clean private `sub NoGc` facade, got: {:?}",
        clean_report.diagnostics
    );

    let forgotten_src = concat!(
        "sub NoGc {\n",
        "    use @no(gc)\n",
        "    pub fn answer() -> int { 42 }\n",
        "    pub fn forgotten() -> int { 7 }\n",
        "}\n",
        "pub use NoGc::answer\n",
    );
    let forgotten_report = run(forgotten_src, &cfg)?;
    assert!(
        forgotten_report
            .diagnostics
            .iter()
            .any(|d| d.rule == "unreachable_pub"),
        "expected unreachable_pub for un-reexported `pub fn forgotten`, got: {:?}",
        forgotten_report.diagnostics
    );

    // 5. Whole-file `use @no(gc)` allows top-level zero-GC `pub fn`s and flags redundant `sub NoGc`.
    let whole_clean = concat!("use @no(gc)\n", "pub fn answer() -> int { 42 }\n",);
    let whole_clean_report = run(whole_clean, &cfg)?;
    assert!(
        whole_clean_report
            .diagnostics
            .iter()
            .all(|d| d.rule != "nogc_sub"),
        "whole-file `use @no(gc)` must not warn, got: {:?}",
        whole_clean_report.diagnostics
    );

    let whole_redundant = concat!(
        "use @no(gc)\n",
        "sub NoGc {\n",
        "    use @no(gc)\n",
        "    pub fn answer() -> int { 42 }\n",
        "}\n",
        "pub use NoGc::answer\n",
    );
    let whole_redundant_report = run(whole_redundant, &cfg)?;
    assert!(
        whole_redundant_report
            .diagnostics
            .iter()
            .any(|d| d.rule == "nogc_sub" && d.message.contains("redundant")),
        "expected redundant `sub NoGc` warning in whole-file `use @no(gc)`, got: {:?}",
        whole_redundant_report.diagnostics
    );

    Ok(())
}
