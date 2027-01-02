#![forbid(unsafe_code)]
#![allow(clippy::expect_used, clippy::unwrap_used, clippy::indexing_slicing)]

use std::path::Path;

use lang_driver::{
    CompileOptions, Driver,
    inspect::{AtQuery, InspectQuery},
};
use lang_test::{Unit, VirtualPackage};
use serde_json::Value;

fn inspect_src(src: &str, unit: Unit, query: &InspectQuery) -> Value {
    let mut pkg = VirtualPackage::new(unit);
    pkg.insert(pkg.entry.clone(), src.as_bytes().to_vec());
    let compiler = Driver.with_options(CompileOptions::default());
    let report = compiler.inspect_package(&pkg, query);
    let json = report.to_json(false);
    serde_json::from_str(&json).expect("inspect must emit valid JSON")
}

#[test]
fn pure_and_total_functions_including_stdlib_combinators() {
    let src = r#"
fn clamp(x: int, lo: int, hi: int) -> int {
    match { x < lo -> lo; x > hi -> hi; _ -> x }
}

fn map_plus_one(xs: []int) -> new []int {
    Array::map(xs, \x -> x + 1)
}

fn safe_div(a: int, b |> NonZero) -> int {
    a / b
}

fn main() -> () {
    let _ = clamp(5, 0, 10)
    let _ = map_plus_one([1, 2, 3])
    let _ = safe_div(10, 2)
}
"#;
    let out = inspect_src(src, Unit::Bin, &InspectQuery::default());
    assert_eq!(out["schema_version"], 1);
    assert_eq!(out["ok"], true);
    assert_eq!(out["stage"], "access");
    let syms = out["symbols"].as_array().expect("symbols");

    let find = |name: &str| {
        syms.iter()
            .find(|s| s["sym"] == name)
            .unwrap_or_else(|| panic!("missing symbol {name}: {out}"))
    };

    let clamp = find("clamp");
    assert_eq!(clamp["pure"], true);
    assert_eq!(clamp["total"], true);
    assert!(clamp.get("may_panic").is_none());
    assert!(clamp.get("may_abort").is_none());
    assert!(clamp.get("may_diverge").is_none());

    let safe_div = find("safe_div");
    assert_eq!(safe_div["pure"], true);
    assert_eq!(safe_div["total"], true);

    // Array::map uses `recur`, so its own loop is terminating and panic-free;
    // with a pure total callback, `map_plus_one` has no panic and no divergence.
    let map_plus_one = find("map_plus_one");
    assert_eq!(map_plus_one["pure"], true);
    assert!(map_plus_one.get("may_panic").is_none());
    assert!(map_plus_one.get("may_diverge").is_none());
}

#[test]
fn panic_propagation_defer_double_panic_and_recover_panic_sealing() {
    let src = r#"

fn read_head(xs: []int) -> int {
    match xs?[0] {
        Some(v) -> v
        None -> panic("empty")
    }
}

fn caller_panics(xs: []int) -> int {
    read_head(xs)
}

fn sealed_panic(xs: []int) -> !<int, Panic::Report> {
    Panic::recover(\-> read_head(xs))
}

mut fn safe_defer(mut buf: []int, idx: int) -> int {
    defer Array::clear(mut buf)
    buf?[idx] ?? 0
}

fn recursive_boom(n: int) -> int {
    if n <= 0 { 0 } else { 1 + recursive_boom(n + 1) }
}

fn main() -> () {
    let mut a = [1, 2]
    let _ = caller_panics([1])
    match sealed_panic([1]) {
        Ok(_) -> ()
        Err(_) -> ()
    }
    let _ = safe_defer(mut a, 0)
    let _ = recursive_boom(3)
}
"#;
    let out = inspect_src(src, Unit::Bin, &InspectQuery::default());
    assert_eq!(out["ok"], true, "unexpected diagnostics: {out}");

    let syms = out["symbols"].as_array().expect("symbols");
    let find = |name: &str| syms.iter().find(|s| s["sym"] == name).unwrap();

    // Multi-hop shortest panic chain: caller_panics -> read_head -> panic -> cause: panic
    let caller = find("caller_panics");
    assert_eq!(caller["pure"], true);
    assert!(caller.get("total").is_none());
    let panic_chain = caller["may_panic"].as_array().expect("may_panic witness");
    assert_eq!(
        panic_chain.len(),
        3,
        "expected 3-hop chain: {panic_chain:?}"
    );
    assert_eq!(panic_chain[0]["call"], "read_head");
    assert_eq!(panic_chain[2]["cause"], "panic");

    // `Panic::recover` seals implicit `@panic` outside `defer`
    let sealed = find("sealed_panic");
    assert_eq!(sealed["pure"], true);
    assert_eq!(sealed["total"], true);
    assert!(sealed.get("may_panic").is_none());

    // `safe_defer` records mutated params, has no `may_panic` and no `defer_double_panic`
    let sd = find("safe_defer");
    assert_eq!(sd["mut"], serde_json::json!(["buf"]));
    assert!(sd.get("may_panic").is_none());
    assert!(sd.get("may_abort").is_none());

    // Recursive SCC -> `may_diverge` (recursion) AND `may_abort` (stack_overflow)
    let rec = find("recursive_boom");
    assert_eq!(rec["may_diverge"][0]["cause"], "recursion");
    assert_eq!(rec["may_abort"][0]["cause"], "stack_overflow");

    // Hard error E0628 statically prevents panic inside `defer` (implicit `@no(ctl, panic)`)
    let bad_defer_src = r#"
use std/test::assert
mut fn dangerous_defer(mut buf: []int) -> () {
    defer assert(len(ref buf) == 0, "not empty")
    Array::clear(mut buf)
}
fn main() -> () {
    let mut a = [1, 2]
    dangerous_defer(mut a)
}
"#;
    let bad_out = inspect_src(bad_defer_src, Unit::Bin, &InspectQuery::default());
    assert_eq!(
        bad_out["ok"], false,
        "defer panic must be hard error E0628: {bad_out}"
    );
    let diags = bad_out["diagnostics"].as_array().expect("diagnostics");
    assert!(
        diags
            .iter()
            .any(|d| d["sev"] == "error" && d["code"] == "E0628"),
        "expected E0628 hard error on panicking defer, got {diags:?}"
    );
}

#[test]
fn sites_filters_and_partial_broken_file_contract() {
    let src = r#"
eff Emit {
    fn send(v: int) @ctl -> ()
}

fn pick<T>(via xs: []T) -> via(xs) ?T {
    xs?[0]
}

mut fn run(mut items: []int) -> int {
    var total = 0
    with @ctl Emit::send = \v, k -> {
        total += v
        if total < 10 { Ctl::resume(k) } else { Ctl::unwind(k); total }
    }
    let h = pick(ref items) ?? 0
    Array::push(mut items, h)
    Emit::send(h)
    total
}

fn main() -> () {
    let mut xs = [3, 4]
    let _ = run(mut xs)
}
"#;
    // Filter by `--symbol run`
    let q = InspectQuery {
        symbols: vec!["run".into()],
        ..InspectQuery::default()
    };
    let out = inspect_src(src, Unit::Bin, &q);
    assert_eq!(out["ok"], true, "unexpected diagnostics: {out}");
    let syms = out["symbols"].as_array().unwrap();
    assert_eq!(syms.len(), 1);
    assert_eq!(syms[0]["sym"], "run");
    assert_eq!(syms[0]["mut"], serde_json::json!(["items"]));

    let sites = out["sites"].as_array().expect("sites");
    assert!(
        sites
            .iter()
            .any(|s| s["kind"] == "with" && s["op"] == "@ctl Emit::send")
    );
    assert!(sites.iter().any(|s| s["kind"] == "effect_call"
        && s["op"] == "@ctl Emit::send"
        && s["bound_by"] != "caller"));
    assert!(
        sites
            .iter()
            .any(|s| s["kind"] == "via_call" && s["callee"] == "pick")
    );
    assert!(
        sites
            .iter()
            .any(|s| s["kind"] == "closure"
                && s["captures"].as_array().is_some_and(|c| !c.is_empty()))
    );

    // Broken file still produces valid JSON with `ok: false`, `stage: "type"`:
    // healthy siblings get full access/behavior analysis (`partial: false`), while tainted
    // definitions stay `partial: true`.
    let broken =
        "fn ok_fn(x: int) -> int { x }\nfn bad() -> int { \"nope\" }\nfn main() -> () {}\n";
    let broken_out = inspect_src(broken, Unit::Bin, &InspectQuery::default());
    assert_eq!(broken_out["ok"], false);
    assert_eq!(broken_out["stage"], "type");
    assert!(!broken_out["diagnostics"].as_array().unwrap().is_empty());
    let ok_fn = broken_out["symbols"]
        .as_array()
        .unwrap()
        .iter()
        .find(|s| s["sym"] == "ok_fn")
        .unwrap();
    assert!(ok_fn.get("partial").is_none());
    assert_eq!(ok_fn["pure"], true);
    let bad_fn = broken_out["symbols"]
        .as_array()
        .unwrap()
        .iter()
        .find(|s| s["sym"] == "bad")
        .unwrap();
    assert_eq!(bad_fn["partial"], true);

    // Per-function partial access isolation: healthy siblings report E0510/E0612 alongside
    // another function's E0301, while a caller of the broken function emits zero spurious
    // E0527/E0626 diagnostics.
    let isolated = concat!(
        "eff Ping { fn ping() -> () }\n",
        "fn broken_type() -> int { \"bad\" }\n",
        "fn calls_broken() -> int { broken_type() }\n",
        "fn healthy_missing_mut(mut xs: []int) -> () { Array::push(mut xs, 1) }\n",
        "fn healthy_missing_eff() -> () { Ping::ping() }\n",
        "fn main() -> () {}\n",
    );
    let isolated_out = inspect_src(isolated, Unit::Bin, &InspectQuery::default());
    let codes: Vec<&str> = isolated_out["diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|d| d["code"].as_str())
        .collect();
    assert!(
        codes.contains(&"E0301"),
        "expected E0301 from broken_type, got {codes:?}"
    );
    assert!(
        codes.contains(&"E0510"),
        "expected E0510 from healthy_missing_mut in same pass, got {codes:?}"
    );
    assert!(
        codes.contains(&"E0612"),
        "expected E0612 from healthy_missing_eff in same pass, got {codes:?}"
    );
    assert!(
        !codes.contains(&"E0527") && !codes.contains(&"E0626"),
        "tainted caller must not emit spurious E0527/E0626, got {codes:?}"
    );
    let calls_broken = isolated_out["symbols"]
        .as_array()
        .unwrap()
        .iter()
        .find(|s| s["sym"] == "calls_broken")
        .unwrap();
    assert_eq!(calls_broken["partial"], true);

    // `--at` parser & `--include` fail-fast validation
    let at = AtQuery::parse("src/main.ril:10-20").unwrap();
    assert_eq!(at.file.as_deref(), Some("src/main.ril"));
    assert_eq!((at.start_line, at.end_line), (10, 20));
    let reserved = InspectQuery {
        includes: vec!["via_domains".into()],
        ..InspectQuery::default()
    };
    assert!(reserved.validate().unwrap_err().contains("reserved"));
}

#[test]
fn cross_package_behavior_propagates_via_rili_without_changing_abi_hash() {
    let compiler = Driver.with_options(CompileOptions::default());

    let mut lib_v1 = VirtualPackage::new(Unit::Lib);
    lib_v1.entry = Path::new("pkg/calc.ril").into();
    lib_v1.insert(
        Path::new("pkg/calc.ril").into(),
        b"pub fn compute(a: int, b: int) -> int { a + b }\n".to_vec(),
    );
    let iface_v1 = compiler.interface(&lib_v1).expect("iface v1");
    assert!(
        iface_v1
            .behavior
            .values()
            .all(|b| !b.may_panic && !b.may_abort && !b.may_diverge),
        "total fn has no panic/abort/diverge behavior"
    );

    let mut lib_v2 = VirtualPackage::new(Unit::Lib);
    lib_v2.entry = Path::new("pkg/calc.ril").into();
    lib_v2.insert(
        Path::new("pkg/calc.ril").into(),
        b"pub fn compute(a: int, b: int) -> int { if b == 0 { panic(\"zero\") } else { a / b } }\n"
            .to_vec(),
    );
    let iface_v2 = compiler.interface(&lib_v2).expect("iface v2");
    assert_eq!(
        iface_v1.abi_hash, iface_v2.abi_hash,
        "behavior must NOT invalidate abi_hash"
    );
    assert!(
        iface_v2
            .behavior
            .values()
            .any(|b| b.may_panic && !b.may_diverge)
    );
    assert!(
        iface_v1.compare(&iface_v2).is_empty(),
        "behavior change must not trigger E0552"
    );

    // Downstream consumer importing `.rili` sees `may_panic` from `lib_v2`!
    let encoded = iface_v2.encode().expect("encode v2 .rili");
    let mut app = VirtualPackage::new(Unit::Bin);
    app.insert(Path::new("dep/calc.rili").into(), encoded);
    app.insert(
        app.entry.clone(),
        b"use dep/calc\nfn use_dep(x: int) -> int { Calc::compute(x, 0) }\nfn main() -> () { let _ = use_dep(1) }\n".to_vec(),
    );
    let report = compiler.inspect_package(&app, &InspectQuery::default());
    let out: Value = serde_json::from_str(&report.to_json(false)).unwrap();
    let use_dep = out["symbols"]
        .as_array()
        .unwrap()
        .iter()
        .find(|s| s["sym"] == "use_dep")
        .unwrap();
    assert!(
        use_dep.get("may_panic").is_some(),
        "expected cross-package may_panic propagation: {use_dep}"
    );
    assert!(use_dep.get("total").is_none());
}

#[test]
fn dbm_unsat_preserves_total_behavior_and_is_allowed_in_defer() {
    let compiler = Driver.with_options(CompileOptions::default());
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.insert(
        pkg.entry.clone(),
        br#"
type nom HttpClass(100..=599)

fn total_with_dbm_exhaustiveness(x: int, c: HttpClass) -> int {
    let base = match c._ {
        100..=399 -> 1
        400..=599 -> 2
    }
    let sign = match {
        x < 0 -> -1
        x == 0 -> 0
        x > 0 -> 1
    }
    base + sign
}

fn main() -> () {
    let _ = total_with_dbm_exhaustiveness(1, HttpClass::(200))
}
"#
        .to_vec(),
    );
    let report = compiler.inspect_package(&pkg, &InspectQuery::default());
    let out: Value = serde_json::from_str(&report.to_json(false)).unwrap();
    assert_eq!(out["ok"], true, "expected ok inspect report: {out}");
    let sym = out["symbols"]
        .as_array()
        .unwrap()
        .iter()
        .find(|s| s["sym"] == "total_with_dbm_exhaustiveness")
        .unwrap();
    assert_eq!(
        sym["total"], true,
        "DBM-exhaustive match/if must keep fn total: {sym}"
    );
    assert!(sym.get("may_panic").is_none());
    assert!(sym.get("may_abort").is_none());
    assert!(sym.get("may_diverge").is_none());
}

#[test]
fn recur_gc_safe_sct_clears_diverge_for_ranges_and_acyclic_adts_and_preserves_cyclic_diverge() {
    let src = r#"
type sum IntList {
    Nil
    Cons(int, IntList)
}

type nom MutNode(.{ val: int, var next: ?MutNode })

fn sum_range(n: int) -> int {
    loop 0..n as i..end, 0 as acc {
        recur((i + 1)..end, acc + i)
    } else {
        acc
    }
}

fn sum_list(xs: IntList) -> int {
    loop xs as cur, 0 as acc {
        match cur {
            IntList::Nil -> acc
            IntList::Cons(h, t) -> recur(t, acc + h)
        }
    }
}

fn walk_cyclic(node: MutNode) -> int {
    loop @diverge node as cur, 0 as acc {
        match cur {
            MutNode::(.{ val, next: None }) -> acc + val
            MutNode::(.{ val, next: Some(nxt) }) -> recur(nxt, acc + val)
        }
    }
}

fn unbounded_count(n: int) -> int {
    loop @diverge n as k {
        if k != 0 {
            recur(k + 1)
        } else {
            0
        }
    }
}

fn main() -> () {
    let _ = sum_range(10)
    let _ = sum_list(IntList::Cons(1, IntList::Cons(2, IntList::Nil)))
    let _ = walk_cyclic(MutNode::(.{ val: 1, var next: None }))
    let _ = unbounded_count(0)
}
"#;
    let out = inspect_src(src, Unit::Bin, &InspectQuery::default());
    assert_eq!(out["ok"], true, "unexpected diagnostics: {out}");

    let syms = out["symbols"].as_array().expect("symbols");
    let find = |name: &str| {
        syms.iter()
            .find(|s| s["sym"] == name)
            .expect("missing inspected symbol")
    };

    // 1. Bounded range `recur` clears `may_diverge` and never emits `stack_overflow`.
    let sum_range = find("sum_range");
    assert_eq!(sum_range["pure"], true);
    assert_eq!(sum_range["total"], true);
    assert!(
        sum_range.get("may_diverge").is_none(),
        "range recur must not report may_diverge: {sum_range}"
    );
    assert!(
        sum_range.get("may_abort").is_none(),
        "range recur must not report stack_overflow/may_abort: {sum_range}"
    );
    assert!(sum_range.get("may_panic").is_none());

    // 2. Inductively acyclic immutable ADT `recur` clears `may_diverge` and never emits `stack_overflow`.
    let sum_list = find("sum_list");
    assert_eq!(sum_list["pure"], true);
    assert_eq!(sum_list["total"], true);
    assert!(
        sum_list.get("may_diverge").is_none(),
        "acyclic ADT recur must not report may_diverge: {sum_list}"
    );
    assert!(
        sum_list.get("may_abort").is_none(),
        "acyclic ADT recur must not report stack_overflow/may_abort: {sum_list}"
    );
    assert!(sum_list.get("may_panic").is_none());

    // 3. Mutable recursive ADT (`var next`) may form GC cycles: must preserve `may_diverge`,
    //    while still emitting zero `stack_overflow` (`recur` runs in constant stack space).
    let walk_cyclic = find("walk_cyclic");
    assert!(walk_cyclic.get("total").is_none());
    assert_eq!(
        walk_cyclic["may_diverge"][0]["cause"], "loop",
        "mutable recursive ADT recur must keep may_diverge (loop): {walk_cyclic}"
    );
    assert!(
        walk_cyclic.get("may_abort").is_none(),
        "cyclic recur must still never emit stack_overflow: {walk_cyclic}"
    );

    // 4. Non-decreasing integer `recur` also preserves `may_diverge` without `stack_overflow`.
    let unbounded = find("unbounded_count");
    assert!(unbounded.get("total").is_none());
    assert_eq!(
        unbounded["may_diverge"][0]["cause"], "loop",
        "non-decreasing int recur must keep may_diverge (loop): {unbounded}"
    );
    assert!(
        unbounded.get("may_abort").is_none(),
        "non-decreasing int recur must still never emit stack_overflow: {unbounded}"
    );
}

#[test]
fn recur_ljba_sct_and_soundness_regressions() {
    let src = r#"
fn ping_pong(a0 |> Nat, b0 |> Nat) -> int {
    loop @diverge a0 as a, b0 as b {
        match {
            a <= 0 || b <= 0 -> 0
            a > b -> recur(a - 1, b + 100)
            _ -> recur(a + 100, b - 1)
        }
    }
}

fn lex_decrease(a0 |> Nat, b0 |> Nat) -> int {
    loop a0 as a, b0 as b {
        match {
            a <= 0 -> 0
            b > 0 -> recur(a, b - 1)
            _ -> recur(a - 1, 100)
        }
    }
}

fn moving_upper_bound() -> int {
    var limit = 10
    loop @diverge 0 as i {
        if i < limit {
            limit += 2
            recur(i + 1)
        } else {
            i
        }
    }
}

fn zero_jump_alloc() -> new []int {
    loop 0 as i {
        [i, i + 1]
    }
}

fn main() -> () {
    let _ = ping_pong(1, 1)
    let _ = lex_decrease(2, 2)
    let _ = moving_upper_bound()
    let _ = zero_jump_alloc()
}
"#;
    let out = inspect_src(src, Unit::Bin, &InspectQuery::default());
    assert_eq!(out["ok"], true, "unexpected diagnostics: {out}");

    let syms = out["symbols"].as_array().expect("symbols");
    let find = |name: &str| {
        syms.iter()
            .find(|s| s["sym"] == name)
            .expect("missing inspected symbol")
    };

    // 1. Ping-pong multi-jump cycle is NOT terminating under LJBA SCT.
    let ping_pong = find("ping_pong");
    assert_eq!(
        ping_pong["may_diverge"][0]["cause"], "loop",
        "ping-pong multi-jump recur must retain may_diverge: {ping_pong}"
    );

    // 2. Lexicographic decrease IS proved terminating under LJBA SCT.
    let lex_decrease = find("lex_decrease");
    assert_eq!(lex_decrease["total"], true);
    assert!(
        lex_decrease.get("may_diverge").is_none(),
        "lexicographic multi-jump recur must clear may_diverge: {lex_decrease}"
    );

    // 3. Counter racing against a mutated outer upper bound is NOT terminating.
    let moving_upper_bound = find("moving_upper_bound");
    assert_eq!(
        moving_upper_bound["may_diverge"][0]["cause"], "loop",
        "mutated outer upper bound must retain may_diverge: {moving_upper_bound}"
    );

    // 4. Zero-jump recur executes once and must not report loop_alloc may_abort.
    let zero_jump_alloc = find("zero_jump_alloc");
    assert!(
        zero_jump_alloc.get("may_abort").is_none(),
        "zero-jump recur must not emit loop_alloc may_abort: {zero_jump_alloc}"
    );
}

#[test]
fn recur_container_draining_and_cursor_postcondition_soundness() {
    let src = r#"
mut fn drain_array(mut xs: []int) -> int {
    var acc = 0
    loop {
        if let Some(v) = Array::pop(mut xs) {
            acc += v
            recur()
        }
    }
    acc
}

mut fn drain_let_else(mut xs: []int) -> int {
    var acc = 0
    loop {
        let Some(v) = Array::pop(mut xs) else {
            return acc
        }
        acc += v
        recur()
    }
}

mut fn drain_map(mut m: [str: int]) -> int {
    var acc = 0
    loop {
        match Map::pop_entry(mut m) {
            Some((_, v)) -> {
                acc += v
                recur()
            }
            None -> return acc
        }
    }
}

mut fn defer_refill_unsound_probe(mut xs: []int) -> () {
    loop @diverge {
        if let Some(v) = Array::pop(mut xs) {
            defer {
                Array::push(mut xs, v)
            }
            recur()
        }
    }
}

fn where_capture_refill_probe(init: int) -> () {
    let mut work: []int = [init]
    loop @diverge {
        if let Some(v) = Array::pop(mut work) {
            refill(v)
            recur()
        }
    }
where
    mut fn refill(v: int) &up(mut work) -> () {
        Array::push(mut work, v)
    }
}

type SharedBox = .{ ^mut items: []int }

^mut fn shared_drain_probe(^mut xs: []int) -> new(^mut xs) SharedBox {
    loop @diverge {
        if let Some(_) = Array::pop(mut xs) {
            recur()
        }
    }
    SharedBox.{ ^mut items: xs }
}

mut fn refutable_pop_probe(mut xs: []int) -> int {
    if let Some(0) = Array::pop(mut xs) {
        0
    } else {
        len(ref xs)
    }
}

fn step_ge(start: int) -> start.. {
    start
}

fn cursor_advance_via_call_arg(n |> Nat) -> int {
    loop 0 as pos {
        if pos < n {
            recur(step_ge(pos + 1))
        } else {
            pos
        }
    }
}

fn main() -> () {
    let mut a = [1, 2, 3]
    let _ = drain_array(mut a)
    let mut b = [4, 5]
    let _ = drain_let_else(mut b)
    let mut m: [str: int] = ["a": 1]
    let _ = drain_map(mut m)
    let mut c = [1]
    defer_refill_unsound_probe(mut c)
    where_capture_refill_probe(1)
    let mut s_orig = [1]
    let ^mut s = s_orig
    let mut box_s = shared_drain_probe(^mut s)
    Array::push(mut s, 8)
    Array::push(mut box_s.items, 9)
    let mut d = [1, 2]
    let _ = refutable_pop_probe(mut d)
    let _ = cursor_advance_via_call_arg(3)
}
"#;
    let out = inspect_src(src, Unit::Bin, &InspectQuery::default());
    assert_eq!(out["ok"], true, "unexpected diagnostics: {out}");
    let syms = out["symbols"].as_array().expect("symbols");
    let find = |name: &str| {
        syms.iter()
            .find(|s| s["sym"] == name)
            .expect("missing inspected symbol")
    };

    for terminating in [
        "drain_array",
        "drain_let_else",
        "drain_map",
        "cursor_advance_via_call_arg",
    ] {
        let sym = find(terminating);
        assert!(
            sym.get("may_diverge").is_none(),
            "{terminating} must be proved terminating: {sym}"
        );
    }

    for diverging in [
        "defer_refill_unsound_probe",
        "where_capture_refill_probe",
        "shared_drain_probe",
    ] {
        let sym = find(diverging);
        assert_eq!(
            sym["may_diverge"][0]["cause"], "loop",
            "{diverging} MUST retain may_diverge for soundness: {sym}"
        );
    }
}

#[test]
fn function_level_sct_and_rank_termination() {
    let src = r#"
type sum Tree {
    Leaf(int)
    Node(Tree, Tree)
}

fn countdown(n: int) -> int {
    if n <= 0 { 0 } else { 1 + countdown(n - 1) }
}

fn tree_sum(t: Tree) -> int {
    match t {
        Tree::Leaf(v) -> v
        Tree::Node(l, r) -> tree_sum(l) + tree_sum(r)
    }
}

fn ack(m |> Nat, n |> Nat) -> Nat
where
    recur(m, n)
{
    match {
        m == 0 -> n + 1
        n == 0 -> ack(m - 1, 1)
        _ -> ack(m - 1, ack(m, n - 1))
    }
}

fn is_even(n |> Nat) -> bool {
    if n == 0 { true } else { is_odd(n - 1) }
}

fn is_odd(n |> Nat) -> bool {
    if n == 0 { false } else { is_even(n - 1) }
}

fn collatz(n |> Nat) -> int {
    match {
        n <= 1 -> 0
        n % 2 == 0 -> 1 + collatz(n / 2)
        _ -> 1 + collatz(3 * n + 1)
    }
}

fn main() -> () {
    let _ = countdown(3)
    let _ = tree_sum(Tree::Node(Tree::Leaf(1), Tree::Leaf(2)))
    let _ = ack(1, 1)
    let _ = is_even(4)
    let _ = collatz(3)
}
"#;
    let out = inspect_src(src, Unit::Bin, &InspectQuery::default());
    assert_eq!(out["ok"], true, "unexpected diagnostics: {out}");
    let syms = out["symbols"].as_array().expect("symbols");
    let find = |name: &str| {
        syms.iter()
            .find(|s| s["sym"] == name)
            .expect("missing inspected symbol")
    };

    for terminating in ["countdown", "tree_sum", "ack", "is_even", "is_odd"] {
        let sym = find(terminating);
        assert!(
            sym.get("may_diverge").is_none(),
            "{terminating} must be proved terminating by function-level SCT/measure: {sym}"
        );
        assert_eq!(
            sym["may_abort"][0]["cause"], "stack_overflow",
            "{terminating} still uses call stack and must keep may_abort stack_overflow: {sym}"
        );
    }

    let col = find("collatz");
    assert_eq!(
        col["may_diverge"][0]["cause"], "recursion",
        "collatz must retain may_diverge: {col}"
    );
}

#[test]
fn proof_failure_notes_expand_temp_atoms_and_loop_invalidation() {
    let check_notes = |src: &str| -> Vec<String> {
        let mut pkg = VirtualPackage::new(Unit::Lib);
        pkg.entry = Path::new("src/main.ril").into();
        pkg.insert(Path::new("src/main.ril").into(), src.as_bytes().to_vec());
        let partial = Driver
            .with_options(CompileOptions::default())
            .analyze_partial(&pkg);
        partial
            .diagnostics
            .iter()
            .flat_map(|d| d.notes().iter().cloned())
            .collect()
    };

    // 1. `xs[i + 1]` builds an `Atom::Temp` for `i + 1`; 1-hop expansion must surface `i` and `len(xs)`.
    let temp_src = r#"
pub fn bad_next(xs: []int, i: int |> InBounds<xs>) -> int {
    xs[i + 1]
}
"#;
    let temp_notes = check_notes(temp_src);
    assert!(
        temp_notes
            .iter()
            .any(|n| n.starts_with("known here:") && n.contains("i < len(xs)")),
        "expected 1-hop temp known-facts note with `i < len(xs)`, got {temp_notes:?}"
    );
    assert!(
        temp_notes
            .iter()
            .any(|n| n.starts_with("counterexample:") && n.contains("i =")),
        "expected counterexample to mention `i =`, got {temp_notes:?}"
    );

    // 2. Resizing `xs` inside a loop emits an explicit loop-invalidation note for `len(xs)`.
    let resize_src = r#"
pub mut fn bad_pop_in_loop(mut xs: []int, i: int |> InBounds<xs>, n: Nat) -> () {
    per 0..n as _ {
        let _ = Array::pop(mut xs)
        let _ = xs[i]
    }
}
"#;
    let resize_notes = check_notes(resize_src);
    assert!(
        resize_notes
            .iter()
            .any(|n| n.contains("len(xs) may change in enclosing loop")),
        "expected loop-invalidation note for resized `xs`, got {resize_notes:?}"
    );

    // 3. Element-only mutation `xs[0] = 0` preserves `len(xs)` and must NOT emit a false len-invalidation note.
    let elem_only_src = r#"
pub mut fn bad_elem_write_only(mut xs: []int |> NonEmpty, i: int |> InBounds<xs>, n: Nat) -> () {
    per 0..n as _ {
        xs[0] = 0
        let _ = xs[i + 1]
    }
}
"#;
    let elem_notes = check_notes(elem_only_src);
    assert!(
        !elem_notes
            .iter()
            .any(|n| n.contains("len(xs) may change in enclosing loop")),
        "element-only mutation must not emit false len(xs) invalidation note, got {elem_notes:?}"
    );
}

#[test]
fn hole_probe_reports_expected_type_known_facts_locals_access_linear_and_no_cascades() {
    let analyze = |src: &str| {
        let mut pkg = VirtualPackage::new(Unit::Lib);
        pkg.entry = Path::new("src/main.ril").into();
        pkg.insert(Path::new("src/main.ril").into(), src.as_bytes().to_vec());
        Driver
            .with_options(CompileOptions::default())
            .analyze_partial(&pkg)
    };

    // 1. Expected refined type + DBM known facts + lexical locals.
    let refined_src = r#"
pub fn fill_pos(xs: []int, x: int) -> Positive {
    let y = x + 1
    if x > 0 && len(xs) > 2 {
        ...
    } else {
        1
    }
}
"#;
    let partial = analyze(refined_src);
    assert_eq!(
        partial.diagnostics.len(),
        1,
        "expected only E0360 without cascades, got {:#?}",
        partial.diagnostics
    );
    let diag = &partial.diagnostics[0];
    assert_eq!(diag.code, Some(lang_source::diag::Code::E0360));
    let notes = diag.notes();
    assert!(
        notes
            .iter()
            .any(|n| n.starts_with("expected type:") && n.contains("1..")),
        "expected refined return type note, got {notes:?}"
    );
    assert!(
        notes.iter().any(|n| n.starts_with("known here:")
            && n.contains("x >= 1")
            && n.contains("len(xs) >= 3")),
        "expected DBM known facts note, got {notes:?}"
    );
    assert!(
        notes
            .iter()
            .any(|n| n.starts_with("in scope:") && n.contains("xs: []int") && n.contains("y: int")),
        "expected lexical locals note, got {notes:?}"
    );

    // 2. Access return mode (`new`), pending linear binding, uninspected Result, active handler,
    //    and zero cascading E0527/E0625/E0626/E0529 errors.
    let access_src = r#"
pub linear type nom Tok(int)
pub eff Ping { fn ping() -> () }

fn fallible() -> !<int, str> { Ok(1) }

pub mut fn wip(mut buf: []int) @Ping -> new []int {
    let tok = Tok::(7)
    let res = fallible()
    ...
}
"#;
    let access_partial = analyze(access_src);
    let codes: Vec<_> = access_partial
        .diagnostics
        .iter()
        .filter_map(|d| d.code)
        .collect();
    assert_eq!(
        codes,
        vec![lang_source::diag::Code::E0360],
        "hole must suppress cascading E0527/E0625/E0626/E0529, got {:#?}",
        access_partial.diagnostics
    );
    let anotes = access_partial.diagnostics[0].notes();
    assert!(
        anotes
            .iter()
            .any(|n| n.contains("expected return access: `new`")),
        "expected `new` return access note, got {anotes:?}"
    );
    assert!(
        anotes
            .iter()
            .any(|n| n.starts_with("pending linear obligation(s):") && n.contains("tok: Tok")),
        "expected pending linear note, got {anotes:?}"
    );
    assert!(
        anotes
            .iter()
            .any(|n| n.starts_with("uninspected fallible result(s):") && n.contains("res:")),
        "expected uninspected result note, got {anotes:?}"
    );
    assert!(
        anotes
            .iter()
            .any(|n| n.starts_with("enclosing signature:") && n.contains("@Ping")),
        "expected signature effect note, got {anotes:?}"
    );

    // 3. Unconstrained hole (`let x = ...`) and caller of stubbed helper still checked cleanly.
    let unconstrained_src = r#"
fn helper() -> int { ... }
pub fn caller() -> int {
    let v = helper()
    let u = ...
    v + u
}
"#;
    let u_partial = analyze(unconstrained_src);
    let hole_diags: Vec<_> = u_partial
        .diagnostics
        .iter()
        .filter(|d| d.code == Some(lang_source::diag::Code::E0360))
        .collect();
    assert_eq!(hole_diags.len(), 2, "expected 2 E0360 holes");
    assert!(
        hole_diags.iter().any(|d| d
            .notes()
            .iter()
            .any(|n| n == "expected type: unconstrained")),
        "expected unconstrained note for `let u = ...`, got {:#?}",
        hole_diags
    );
}

#[test]
fn inspect_effect_tiers_reports_static_tiers_reasons_and_post_mir_outcomes() {
    let src = r#"
eff Log { fn emit(x: int) -> int }
eff Step { fn step(x: int) @ctl -> int }
eff Stop { fn stop() @ctl -> never }

fn run_direct() -> int {
    with Log::emit = \x -> x + 1
    Log::emit(10)
}

fn run_tail() -> int {
    with @ctl Step::step = \x, k -> Ctl::resume(k, x + 2)
    Step::step(10)
}

fn run_abort() -> int {
    with @ctl Stop::stop = \-> 42
    Stop::stop()
}

fn run_stackful() -> int {
    with @ctl Step::step = \x, k -> {
        let r = Ctl::resume(k, x)
        r + 1
    }
    Step::step(10)
}

fn main() -> () {
    let _ = run_direct() + run_tail() + run_abort() + run_stackful()
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.entry = Path::new("src/main.ril").into();
    pkg.insert(Path::new("src/main.ril").into(), src.as_bytes().to_vec());
    let query = InspectQuery {
        includes: vec!["effect_tiers".to_owned()],
        ..InspectQuery::default()
    };
    query
        .validate()
        .expect("effect_tiers include must validate");
    let report = Driver
        .with_options(CompileOptions::default())
        .inspect_package(&pkg, &query);
    assert!(report.ok, "unexpected errors: {:?}", report.diagnostics);
    assert_eq!(
        report.effect_tiers.len(),
        4,
        "expected 4 handler tiers, got: {:#?}",
        report.effect_tiers
    );
    let find = |enclosing: &str| {
        report
            .effect_tiers
            .iter()
            .find(|t| t.enclosing.as_deref() == Some(enclosing))
            .unwrap_or_else(|| panic!("missing tier for {enclosing}: {:#?}", report.effect_tiers))
    };
    assert_eq!(find("run_direct").static_tier, "direct_fn");
    assert_eq!(find("run_direct").mir_outcome, Some("eliminated"));
    assert_eq!(find("run_tail").static_tier, "ctl_tail_resumptive");
    assert_eq!(find("run_tail").mir_outcome, Some("eliminated"));
    assert_eq!(find("run_abort").static_tier, "ctl_abort_only");
    assert_eq!(find("run_abort").mir_outcome, Some("eliminated"));
    let st = find("run_stackful");
    assert_eq!(st.static_tier, "ctl_stackful");
    assert_eq!(st.stackful_reason, Some("non_tail_resume"));
    assert_eq!(st.mir_outcome, Some("stackful_runtime"));
}

#[test]
fn inspection_separates_called_and_returned_callbacks() {
    let out = inspect_src(
        r#"
type nom Delay(fn() -> int)
fn store(f: fn() -> int) -> Delay { Delay::(f) }
fn run(d: Delay) -> int { d._() }
fn pure_run() -> int { run(store(\-> 42)) }
fn main() -> () { let _ = pure_run() }
"#,
        Unit::Bin,
        &InspectQuery::default(),
    );
    assert_eq!(out["ok"], true, "{out}");
    let symbols = out["symbols"].as_array().expect("symbol list");
    let find = |name: &str| symbols.iter().find(|s| s["sym"] == name).expect("symbol");
    let store = find("store");
    assert!(store.get("behavior_inputs").is_none());
    assert!(store.get("may_panic").is_none());
    assert_eq!(store["returned_behavior"][0]["inputs"][0]["parameter"], 0);
    let run = find("run");
    assert_eq!(run["behavior_inputs"][0]["parameter"], 0);
    assert!(run.get("total").is_none());
    let pure = find("pure_run");
    assert!(pure.get("behavior_inputs").is_none());
    assert!(pure.get("may_panic").is_none());
}

#[test]
fn inspection_reports_conditional_upper_bounds_and_qualified_control_operations() {
    let out = inspect_src(
        r#"
eff Pause<T> { fn stop(x:T) @ctl -> () }
eff Audit { fn note() -> () }
fn pending<@E>(f:fn() @E -> ()) @E -> () { f() }
fn later() @Pause<int> @Audit -> () {
    defer { Audit::note() }
    Pause<int>::stop(3)
}
fn main() -> () {}
"#,
        Unit::Bin,
        &InspectQuery::default(),
    );
    assert_eq!(out["ok"], true, "{out}");
    let symbols = out["symbols"].as_array().unwrap();
    let find = |name: &str| symbols.iter().find(|item| item["sym"] == name).unwrap();
    let pending = find("pending");
    assert_eq!(pending["may_io"], true);
    assert_eq!(pending["may_panic"][0]["cause"], "indirect_call");
    let later = find("later");
    assert!(
        later["effect_ops"]
            .as_array()
            .unwrap()
            .iter()
            .any(|v| v == "@ctl Pause<int>::stop"),
        "{later}"
    );
    assert_eq!(later["suspension"]["until"]["operation"], "stop");
    assert!(later["suspension"]["cleanup"].is_object());
    assert!(
        later["effect_conditions"]
            .as_array()
            .unwrap()
            .iter()
            .any(|item| item["phase"] == "cleanup")
    );
}

#[test]
fn qualified_types_in_effect_arguments_keep_their_owner_in_reports() {
    let out = inspect_src(
        r#"
type nom Ticket(int)
eff Stop<T> { fn send(value:T) @ctl -> () }
fn producer() @Stop<Ticket> -> () { Stop<Ticket>::send(Ticket::(99)) }
fn main() -> () { with @ctl Stop<Ticket>::send=\_,k -> Ctl::unwind(k); producer() }
"#,
        Unit::Bin,
        &InspectQuery::default(),
    );
    assert_eq!(out["ok"], true, "{out}");
    let producer = out["symbols"]
        .as_array()
        .unwrap()
        .iter()
        .find(|s| s["sym"] == "producer")
        .unwrap();
    let name = producer["effect_ops"][0].as_str().unwrap();
    assert!(
        name.starts_with("@ctl Stop<") && name.ends_with("::Ticket>::send"),
        "{name}"
    );
    for kind in ["effect_call", "with"] {
        let site = out["sites"]
            .as_array()
            .unwrap()
            .iter()
            .find(|s| s["kind"] == kind)
            .unwrap();
        assert_eq!(site["op"], name);
    }
}

#[test]
fn inspect_macro_reports_source_order_and_expands_only_on_request() {
    let source = concat!(
        "quote fn pick(left: int, right: int) -> int { left }\n",
        "quote fn number(value: int) -> int { value + 1 }\n",
        "fn demo() -> int { macro(pick(right: 41, left: macro(number(1)))) }\n",
        "fn next() -> int { 42 }\n",
    );
    let facts = inspect_src(source, Unit::Lib, &InspectQuery::default());
    assert_eq!(facts["ok"], true, "{facts}");
    let calls = facts["macros"].as_array().expect("expansion facts");
    assert_eq!(calls.len(), 2, "{calls:?}");
    let root = &calls[0];
    assert_eq!(root["name"], "pick");
    assert!(root["definition"].as_str().unwrap().starts_with("0:1:"));
    assert!(root["loc"].as_str().unwrap().starts_with("0:3:"));
    assert_eq!(root["inputs"][0]["name"], "right");
    assert_eq!(root["inputs"][0]["evaluation_order"], 1);
    assert_eq!(root["inputs"][1]["name"], "left");
    assert_eq!(root["inputs"][1]["evaluation_order"], 2);
    assert!(root.get("expansion").is_none());
    assert_eq!(calls[1]["backtrace"][0]["name"], "pick", "{facts}");
    assert!(
        facts["symbols"].as_array().unwrap().iter().any(|fact| {
            fact["sym"] == "next"
                && fact["loc"]
                    .as_str()
                    .is_some_and(|loc| loc.starts_with("0:4:"))
        }),
        "{facts}"
    );
    let expanded = inspect_src(
        source,
        Unit::Lib,
        &InspectQuery {
            includes: vec!["expansions".into()],
            symbols: vec!["number".into()],
            ..InspectQuery::default()
        },
    );
    let expansions = expanded["macros"].as_array().unwrap();
    assert_eq!(expansions.len(), 1);
    assert!(
        expansions[0]["expansion"]
            .as_str()
            .unwrap()
            .contains("value + 1"),
        "{expanded}"
    );
}

#[test]
fn inspect_macro_block_preserves_call_and_tail_sites() {
    let source = concat!(
        "quote fn adjust(meta amount: int, value: int) -> int { value + amount }\n",
        "fn demo(value: int) -> int {\n",
        "    macro {\n",
        "        let amount = 2\n",
        "        amount |> adjust(value)\n",
        "    }\n",
        "}\n",
    );
    let facts = inspect_src(source, Unit::Lib, &InspectQuery::default());
    assert_eq!(facts["ok"], true, "{facts}");
    let [call] = facts["macros"].as_array().unwrap().as_slice() else {
        panic!("expected one authored macro call: {facts}")
    };
    assert_eq!(call["name"], "adjust");
    assert!(call["loc"].as_str().unwrap().starts_with("0:3:"));
    assert!(call["reference"].as_str().unwrap().starts_with("0:5:"));
    assert_eq!(call["inputs"][0]["mode"], "meta");
    assert!(call["inputs"][0].get("evaluation_order").is_none());
    assert_eq!(call["inputs"][1]["evaluation_order"], 1);
}

#[test]
fn inspect_macro_distinguishes_static_quoted_and_domain_inputs() {
    let source = concat!(
        "quote fn ignore(meta size: int, lazy: quote<int>) -> int { size }\n",
        "fn run() -> int { macro(ignore(9, quote(5))) }\n",
        "fn low(number: int) -> int { macro(bits(number) { integer and number 7 }) }\n",
    );
    let facts = inspect_src(source, Unit::Lib, &InspectQuery::default());
    assert_eq!(facts["ok"], true, "{facts}");
    let calls = facts["macros"].as_array().expect("macro sites");
    assert_eq!(calls[0]["inputs"][0]["mode"], "meta");
    assert_eq!(calls[0]["inputs"][1]["mode"], "quote");
    assert!(calls[0]["inputs"][1].get("evaluation_order").is_none());
    assert_eq!(calls[1]["name"], "bits");
    assert_eq!(calls[1]["inputs"][0]["mode"], "strict");
    let line = inspect_src(
        source,
        Unit::Lib,
        &InspectQuery {
            at: vec![AtQuery::parse("3").unwrap()],
            ..InspectQuery::default()
        },
    );
    assert_eq!(line["macros"].as_array().unwrap().len(), 1);
    assert_eq!(line["macros"][0]["name"], "bits");
}

#[test]
fn inspect_macro_generated_call_preserves_two_definitions_and_distinct_outputs() {
    let source = concat!(
        "quote fn inner(value: int) -> int { value + 1 }\n",
        "quote fn outer(value: int) -> int { macro(inner(value)) + 20 }\n",
        "fn demo() -> int { macro(outer(21)) }\n",
    );
    let facts = inspect_src(
        source,
        Unit::Lib,
        &InspectQuery {
            includes: vec!["expansions".into()],
            ..InspectQuery::default()
        },
    );
    assert_eq!(facts["ok"], true, "{facts}");
    let calls = facts["macros"].as_array().unwrap();
    let outer = calls.iter().find(|call| call["name"] == "outer").unwrap();
    let inner = calls.iter().find(|call| call["name"] == "inner").unwrap();
    assert!(outer["expansion"].as_str().unwrap().contains("+ 20"));
    assert!(
        !inner["expansion"].as_str().unwrap().contains("+ 20"),
        "{facts}"
    );
    assert_eq!(inner["backtrace"][0]["definition"], outer["definition"]);
    assert_ne!(inner["definition"], outer["definition"]);
}

#[test]
fn inspect_macro_forwarded_quote_keeps_the_authored_block_location() {
    let source = concat!(
        "quote fn receive(action: quote<int>) -> int { quote[action] }\n",
        "quote fn relay(action: quote<int>) -> int { macro(receive(quote(quote[action]))) }\n",
        "fn demo() -> int { macro(relay(quote { 42 })) }\n",
    );
    let facts = inspect_src(source, Unit::Lib, &InspectQuery::default());
    assert_eq!(facts["ok"], true, "{facts}");
    let calls = facts["macros"].as_array().unwrap();
    assert_eq!(calls[1]["backtrace"][0]["name"], "relay", "{facts}");
    let input = &calls[1]["inputs"][0];
    assert_eq!(input["mode"], "quote");
    assert_eq!(input["loc"], calls[0]["inputs"][0]["loc"], "{facts}");
    assert!(input.get("evaluation_order").is_none());
}

#[test]
fn inspect_macro_body_uses_selected_input_modes_and_names() {
    let source = concat!(
        "quote fn pick(ready: bool, body: Macro::Body) -> int {\n",
        "    quote[match body {\n",
        "        quote { {let first: int} else {quote(let other: int)} } ->\n",
        "            quote { if ready { first } else { quote[other] } }\n",
        "        _ -> Meta::compile_error(\"expected fallback\")\n",
        "    }]\n",
        "}\n",
        "fn demo() -> int { macro(pick(true) { {1} else {quote(2)} }) }\n",
    );
    let facts = inspect_src(source, Unit::Lib, &InspectQuery::default());
    assert_eq!(facts["ok"], true, "{facts}");
    let inputs = &facts["macros"][0]["inputs"];
    assert_eq!(inputs[0]["name"], "ready");
    assert_eq!(inputs[1]["name"], "first");
    assert_eq!(inputs[1]["evaluation_order"], 2);
    assert_eq!(inputs[2]["name"], "other");
    assert_eq!(inputs[2]["mode"], "quote");
}
