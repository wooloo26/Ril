use lang_lint::{LintConfig, LintLevel};

use super::run;

#[test]
fn recur_lint_rules_cover_all_four_checks_without_false_positives() -> Result<(), String> {
    let src = concat!(
        "pub fn missing_recur(n: int) -> () {\n",
        "    let mut out: []int = []\n",
        "    loop 0 as i {\n",
        "        if i < n {\n",
        "            if i % 2 == 0 {\n",
        "                Array::push(mut out, i)\n",
        "                recur(i + 1)\n",
        "            } else {\n",
        "                Array::push(mut out, -i)\n",
        "            }\n",
        "        }\n",
        "    }\n",
        "}\n",
        "pub fn ok_guard_match_and_explicit_unit(n: int, m: int) -> () {\n",
        "    let mut out: []int = []\n",
        "    loop 0 as a, 0 as b {\n",
        "        match {\n",
        "            a < n -> {\n",
        "                Array::push(mut out, a)\n",
        "                recur(a + 1, b)\n",
        "            }\n",
        "            b < m -> {\n",
        "                Array::push(mut out, b)\n",
        "                recur(a, b + 1)\n",
        "            }\n",
        "            _ -> ()\n",
        "        }\n",
        "    }\n",
        "    loop 0 as i {\n",
        "        if i < n {\n",
        "            if i == 3 {\n",
        "                Array::push(mut out, i)\n",
        "                ()\n",
        "            } else {\n",
        "                recur(i + 1)\n",
        "            }\n",
        "        }\n",
        "    }\n",
        "}\n",
        "pub fn trivial_loop() -> int {\n",
        "    loop 0 as i {\n",
        "        i + 1\n",
        "    }\n",
        "}\n",
        "pub fn invariant_slot(n: int) -> int {\n",
        "    loop 0 as i, 42 as k {\n",
        "        if i < n {\n",
        "            recur(i + 1, k)\n",
        "        } else {\n",
        "            k\n",
        "        }\n",
        "    }\n",
        "}\n",
        "pub fn arg_dup_swap(n: int) -> int {\n",
        "    loop n as a, 1 as b {\n",
        "        if a <= 0 {\n",
        "            b\n",
        "        } else {\n",
        "            recur(a, a)\n",
        "        }\n",
        "    }\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let rules: Vec<&str> = report.diagnostics.iter().map(|d| d.rule.as_str()).collect();
    assert_eq!(
        rules
            .iter()
            .filter(|&&r| r == "missing_recur_in_unit_branch")
            .count(),
        1,
        "expected exactly 1 missing_recur_in_unit_branch (none on else-if or explicit unit), got: {rules:?}"
    );
    assert!(
        rules.contains(&"trivial_non_recurring_loop"),
        "expected trivial_non_recurring_loop, got: {rules:?}"
    );
    assert!(
        rules.contains(&"recur_invariant_slot"),
        "expected recur_invariant_slot, got: {rules:?}"
    );
    assert!(
        rules.contains(&"recur_arg_swap"),
        "expected recur_arg_swap, got: {rules:?}"
    );
    Ok(())
}

#[test]
fn migrated_style_and_dead_code_lints_fire_by_default() -> Result<(), String> {
    let src = concat!(
        "pub type HTTPServer = .{ port: int }\n",
        "pub type Bad_Server = .{ port: int }\n",
        "meta let max_size = 10\n",
        "pub linear type nom Token\n",
        "pub fn consume_token(t: Token) -> () {\n",
        "    let Token = t\n",
        "}\n",
        "pub fn checks(flag: bool) -> int {\n",
        "    meta let LOCAL_CONST = 1\n",
        "    let badCamel = max_size + LOCAL_CONST\n",
        "    let () = ()\n",
        "    let s: HTTPServer = .{ port: badCamel }\n",
        "    let _: Bad_Server = .{ port: 1 }\n",
        "    match flag {\n",
        "        _ -> s.port\n",
        "        false -> 1\n",
        "    }\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let rules: Vec<&str> = report.diagnostics.iter().map(|d| d.rule.as_str()).collect();
    assert_eq!(
        rules.iter().filter(|&&r| r == "naming_convention").count(),
        4,
        "expected 4 naming_convention warnings (Bad_Server, max_size, LOCAL_CONST, badCamel; HTTPServer allowed), got: {rules:?}"
    );
    assert_eq!(
        rules
            .iter()
            .filter(|&&r| r == "unreachable_match_arm")
            .count(),
        1,
        "expected 1 unreachable_match_arm warning, got: {rules:?}"
    );
    assert_eq!(
        rules.iter().filter(|&&r| r == "zero_binding_let").count(),
        1,
        "expected 1 zero_binding_let warning (and none for linear Token), got: {rules:?}"
    );
    Ok(())
}

#[test]
fn identity_match_flags_redundant_rewrap_and_exempts_new_return() -> Result<(), String> {
    let src = concat!(
        "pub fn bad_opt(x: ?int) -> ?int {\n",
        "    match x {\n",
        "        Some(v) -> Some(v)\n",
        "        None -> None\n",
        "    }\n",
        "}\n",
        "pub fn bad_res(r: !<int, str>) -> !<int, str> {\n",
        "    match r {\n",
        "        Err(e) -> Err(e)\n",
        "        Ok(v) -> Ok(v)\n",
        "    }\n",
        "}\n",
        "pub fn ok_detach_opt(x: ?[]int) -> new ?[]int {\n",
        "    match x {\n",
        "        Some(v) -> Some(clone(v))\n",
        "        None -> None\n",
        "    }\n",
        "}\n",
        "pub fn ok_detach_res(r: !<[]int, str>) -> new !<[]int, str> {\n",
        "    match r {\n",
        "        Ok(v) -> Ok(clone(v))\n",
        "        Err(e) -> Err(e)\n",
        "    }\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "identity_match")
        .collect();
    assert_eq!(
        hits.len(),
        2,
        "expected 2 identity_match hits (and 0 on -> new returns), got: {hits:?}"
    );
    Ok(())
}

#[test]
fn prefer_match_over_if_chain_flags_single_nested_if_and_exempts_multi_stmt_else()
-> Result<(), String> {
    let src = concat!(
        "pub fn bad_chain(a: bool, b: bool) -> int {\n",
        "    if a {\n",
        "        1\n",
        "    } else {\n",
        "        if b {\n",
        "            2\n",
        "        } else {\n",
        "            3\n",
        "        }\n",
        "    }\n",
        "}\n",
        "pub fn ok_multi_stmt_else(a: bool, b: bool) -> int {\n",
        "    if a {\n",
        "        1\n",
        "    } else {\n",
        "        let k = 2\n",
        "        if b {\n",
        "            k\n",
        "        } else {\n",
        "            3\n",
        "        }\n",
        "    }\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "prefer_match_over_if_chain")
        .collect();
    assert_eq!(
        hits.len(),
        1,
        "expected 1 prefer_match_over_if_chain hit, got: {hits:?}"
    );
    Ok(())
}

#[test]
fn manual_propagation_and_prefer_let_else_cover_variants_without_duplicates() -> Result<(), String>
{
    let src = concat!(
        "pub fn res_unit_ok(r: !<(), str>) -> !<int, str> {\n",
        "    match r {\n",
        "        Ok(()) -> ()\n",
        "        Err(e) -> return Err(e)\n",
        "    }\n",
        "    match r {\n",
        "        Err(e) -> return Err(e)\n",
        "        Ok(_) -> ()\n",
        "    }\n",
        "    Ok(1)\n",
        "}\n",
        "pub fn res_reversed(r: !<int, str>) -> !<int, str> {\n",
        "    let x = match r {\n",
        "        Err(e) -> return Err(e)\n",
        "        Ok(v) -> v\n",
        "    }\n",
        "    Ok(x)\n",
        "}\n",
        "pub fn opt_in_opt_fn(o: ?int) -> ?int {\n",
        "    let a = match o {\n",
        "        Some(v) -> v\n",
        "        None -> return None\n",
        "    }\n",
        "    let b = match o {\n",
        "        None -> return None\n",
        "        Some(v) -> v\n",
        "    }\n",
        "    Some(a + b)\n",
        "}\n",
        "pub fn opt_err_in_res_fn(o: ?int) -> !<int, str> {\n",
        "    let a = match o {\n",
        "        Some(v) -> v\n",
        "        None -> return Err(\"missing\")\n",
        "    }\n",
        "    Ok(a)\n",
        "}\n",
        "pub fn let_else_variants(o: ?int, r: !<int, str>) -> int {\n",
        "    let a = match r {\n",
        "        Ok(v) -> v\n",
        "        Err(_) -> return 0\n",
        "    }\n",
        "    let b = match r {\n",
        "        Ok(v) -> v\n",
        "        Err(e) -> return len(e)\n",
        "    }\n",
        "    if let Some(c) = o {\n",
        "        a + b + c\n",
        "    } else {\n",
        "        return 0\n",
        "    }\n",
        "}\n",
        "pub fn both_diverge_if_let(o: ?int) -> int {\n",
        "    if let Some(v) = o {\n",
        "        return v\n",
        "    } else {\n",
        "        return 0\n",
        "    }\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let mqm: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "manual_propagation")
        .collect();
    assert_eq!(
        mqm.len(),
        5,
        "expected 5 manual_propagation hits (2 unit-ok, 1 res-reversed, 2 opt-in-opt; none on None->Err), got: {mqm:?}"
    );
    let ple: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "prefer_let_else")
        .collect();
    assert_eq!(
        ple.len(),
        3,
        "expected 3 prefer_let_else hits (opt_err_in_res_fn, Err(_), stmt if-let; none on opt_in_opt_fn, Err(e), or both-diverge), got: {ple:?}"
    );
    Ok(())
}

#[test]
fn manual_fallback_and_option_combinator_cover_option_and_result() -> Result<(), String> {
    let src = concat!(
        "pub type Boxed = .{ val: int }\n",
        "pub fn fallbacks(o: ?int, r: !<int, int>) -> int {\n",
        "    let a = match o {\n",
        "        Some(v) -> v\n",
        "        _ -> 0\n",
        "    }\n",
        "    let b = match r {\n",
        "        Ok(v) -> v\n",
        "        Err(_) -> 1\n",
        "    }\n",
        "    let c = match r {\n",
        "        Ok(v) -> v\n",
        "        _ -> 2\n",
        "    }\n",
        "    let d = match r {\n",
        "        Ok(v) -> v\n",
        "        Err(e) -> e + 1\n",
        "    }\n",
        "    a + b + c + d\n",
        "}\n",
        "pub fn combinators(o: ?int, b: ?Boxed, r: !<int, str>) -> !<(?int, ?int, ?int, ?int), str> {\n",
        "    let m1 = match o {\n",
        "        Some(v) -> Some(v + 1)\n",
        "        None -> None\n",
        "    }\n",
        "    let m2 = match o {\n",
        "        None -> None\n",
        "        Some(v) -> Some(v * 2)\n",
        "    }\n",
        "    let nav = match b {\n",
        "        Some(v) -> Some(v.val)\n",
        "        None -> None\n",
        "    }\n",
        "    let with_q = match o {\n",
        "        Some(v) -> Some(v + ^r)\n",
        "        None -> None\n",
        "    }\n",
        "    Ok((m1, m2, nav, with_q))\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let fb: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "manual_fallback")
        .collect();
    assert_eq!(
        fb.len(),
        3,
        "expected 3 manual_fallback hits (opt _, res Err(_), res _; none on Err(e)), got: {fb:?}"
    );
    let comb: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "manual_option_combinator")
        .collect();
    assert_eq!(
        comb.len(),
        2,
        "expected 2 manual_option_combinator hits (m1 and m2; none on nav or with_q), got: {comb:?}"
    );
    let nav: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "manual_safe_nav")
        .collect();
    assert_eq!(nav.len(), 1, "expected 1 manual_safe_nav hit, got: {nav:?}");
    Ok(())
}

#[test]
fn redundant_closure_generalizes_to_zero_and_multi_arg_and_respects_exclusions()
-> Result<(), String> {
    let src = concat!(
        "fn zero() -> int { 1 }\n",
        "fn two(a: int, b: int) -> int { a + b }\n",
        "fn with_proof(x |> Positive) -> int { x }\n",
        "fn with_default(x: int = 1) -> int { x }\n",
        "pub fn demo() -> int {\n",
        "    let f0: fn() -> int = \\-> zero()\n",
        "    let f2: fn(int, int) -> int = \\a, b -> two(a, b)\n",
        "    let swapped: fn(int, int) -> int = \\a, b -> two(b, a)\n",
        "    let ok_proof: fn(int |> Positive) -> int = \\x -> with_proof(x)\n",
        "    let ok_def: fn(int) -> int = \\x -> with_default(x)\n",
        "    f0() + f2(1, 2) + swapped(1, 2) + ok_proof(3) + ok_def(4)\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "redundant_closure")
        .collect();
    assert_eq!(
        hits.len(),
        2,
        "expected 2 redundant_closure hits (f0 and f2; none on swapped/proof/default), got: {hits:?}"
    );
    Ok(())
}

#[test]
fn redundant_checked_access_and_fallback_use_proved_checked_ops_without_duplicates()
-> Result<(), String> {
    let src = concat!(
        "pub fn check_ops(\n",
        "    xs: []int |> NonEmpty,\n",
        "    m: [str: int],\n",
        "    k |> in(m),\n",
        "    i: int,\n",
        "    u: str,\n",
        ") -> (int, int, ?int, int, int) {\n",
        "    let a = xs?[0] ?? 0\n",
        "    let b = m?[k] ?? 0\n",
        "    let c = xs?[0]\n",
        "    let d = xs?[i] ?? 0\n",
        "    let e = m?[u] ?? 0\n",
        "    (a, b, c, d, e)\n",
        "}\n",
    );
    let mut cfg = LintConfig::default();
    cfg.rules
        .insert("redundant_checked_access".to_owned(), LintLevel::Warn);
    let report = run(src, &cfg)?;
    let fb_hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "redundant_checked_access_fallback")
        .collect();
    assert_eq!(
        fb_hits.len(),
        2,
        "expected 2 redundant_checked_access_fallback hits (a and b; none on unproved d/e), got: {fb_hits:?}"
    );
    let bare_hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "redundant_checked_access")
        .collect();
    assert_eq!(
        bare_hits.len(),
        1,
        "expected 1 redundant_checked_access hit (only standalone c, not suppressed a/b), got: {bare_hits:?}"
    );
    Ok(())
}

#[test]
fn set_len_via_to_array_flags_and_preserves_callee_and_mode() -> Result<(), String> {
    let src = concat!(
        "use std/core\n",
        "use std/set\n",
        "use std/set::Set\n",
        "pub fn check(s: Set<int>) -> (int, int, int) {\n",
        "    let mut ms: Set<int> = Set::create<int>()\n",
        "    Set::insert(mut ms, 1)\n",
        "    let a = len(Set::to_array(s))\n",
        "    let b = Core::len(Set::to_array(ref ms))\n",
        "    let c = len(s)\n",
        "    (a, b, c)\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "set_len_via_to_array")
        .collect();
    assert_eq!(
        hits.len(),
        2,
        "expected 2 set_len_via_to_array hits, got: {hits:?}"
    );
    let repls: Vec<String> = hits
        .iter()
        .filter_map(|d| {
            d.fixes
                .first()?
                .edits
                .first()
                .map(|e| e.replacement.clone())
        })
        .collect();
    assert_eq!(repls, vec!["len(s)", "Core::len(ref ms)"]);
    Ok(())
}

#[test]
fn recur_single_cursor_and_named_partial_update_respect_all_exclusions() -> Result<(), String> {
    let src = concat!(
        "pub fn bad_single(xs: []int) -> int {\n",
        "    loop 0..len(xs) as i..n, 0 as sum {\n",
        "        recur((i + 1)..n, sum + xs[i])\n",
        "    } else {\n",
        "        sum\n",
        "    }\n",
        "}\n",
        "pub fn ok_binary_search(xs: []int, target: int) -> ?int {\n",
        "    loop 0..len(xs) as lo..hi {\n",
        "        let mid = lo + (hi - lo) / 2\n",
        "        match {\n",
        "            xs[mid] == target -> leave Some(mid)\n",
        "            xs[mid] < target -> recur((mid + 1)..hi)\n",
        "            _ -> recur(lo..mid)\n",
        "        }\n",
        "    } else {\n",
        "        None\n",
        "    }\n",
        "}\n",
        "pub fn ok_end_used_in_exit(xs: []int, limit: int) -> int {\n",
        "    loop 0..limit as i..n, 0 as acc {\n",
        "        if i < len(xs) {\n",
        "            recur((i + 1)..n, acc + xs[i])\n",
        "        } else {\n",
        "            acc\n",
        "        }\n",
        "    } else {\n",
        "        acc + n\n",
        "    }\n",
        "}\n",
        "pub fn ok_end_used_in_body(xs: []int) -> int {\n",
        "    loop 0..len(xs) as i..n, 0 as acc {\n",
        "        let rev = n - 1 - i\n",
        "        recur((i + 1)..n, acc + xs[rev])\n",
        "    } else {\n",
        "        acc\n",
        "    }\n",
        "}\n",
        "pub fn ok_end_used_in_invariant(xs: []int) -> int {\n",
        "    loop 0..len(xs) as i..n, 0 as acc\n",
        "    where\n",
        "        (n == Len<xs>)\n",
        "    {\n",
        "        recur((i + 1)..n, acc + xs[i])\n",
        "    } else {\n",
        "        acc\n",
        "    }\n",
        "}\n",
        "pub fn partial_update_cases(n: int) -> int {\n",
        "    let bad = loop 0 as a, 0 as b, 0 as c {\n",
        "        if a < n {\n",
        "            if a % 2 == 0 {\n",
        "                recur(a + 1, b, c)\n",
        "            } else {\n",
        "                recur(a + 1, b + 1, c + 1)\n",
        "            }\n",
        "        } else {\n",
        "            a + b + c\n",
        "        }\n",
        "    }\n",
        "    let ok_named = loop 0 as a, 0 as b, 0 as c {\n",
        "        if a < n {\n",
        "            if a % 2 == 0 {\n",
        "                recur(a: a + 1)\n",
        "            } else {\n",
        "                recur(a: a + 1, b: b + 1, c: c + 1)\n",
        "            }\n",
        "        } else {\n",
        "            a + b + c\n",
        "        }\n",
        "    }\n",
        "    bad + ok_named\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let sc_hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "recur_single_cursor")
        .collect();
    assert_eq!(
        sc_hits.len(),
        1,
        "expected 1 recur_single_cursor hit (bad_single only), got: {sc_hits:?}"
    );
    let np_hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "recur_named_partial_update")
        .collect();
    assert_eq!(
        np_hits.len(),
        1,
        "expected 1 recur_named_partial_update hit (bad positional jump only), got: {np_hits:?}"
    );
    Ok(())
}

#[test]
fn manual_array_extend_and_slice_distinguish_full_copy_subrange_and_transform() -> Result<(), String>
{
    let src = concat!(
        "pub fn cases(src: []int, k: int) -> ([]int, []int, []int, []int) {\n",
        "    let mut a: []int = []\n",
        "    loop 0..len(src) as i {\n",
        "        Array::push(mut a, src[i])\n",
        "        recur(i + 1)\n",
        "    }\n",
        "    let mut b: []int = []\n",
        "    loop 0..len(src) as i..n {\n",
        "        Array::push(mut b, src[i])\n",
        "        recur((i + 1)..n)\n",
        "    }\n",
        "    let mut c: []int = []\n",
        "    if k >= 0 && k <= len(src) {\n",
        "        loop 0..k as i {\n",
        "            Array::push(mut c, src[i])\n",
        "            recur(i + 1)\n",
        "        }\n",
        "    }\n",
        "    let mut d: []int = []\n",
        "    loop 0..len(src) as i {\n",
        "        Array::push(mut d, src[i] + 1)\n",
        "        recur(i + 1)\n",
        "    }\n",
        "    (a, b, c, d)\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let ext_hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "manual_array_extend")
        .collect();
    assert_eq!(
        ext_hits.len(),
        2,
        "expected 2 manual_array_extend hits (a and b), got: {ext_hits:?}"
    );
    let slice_hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "manual_array_slice")
        .collect();
    assert_eq!(
        slice_hits.len(),
        1,
        "expected 1 manual_array_slice hit (c only), got: {slice_hits:?}"
    );
    let sc_hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "recur_single_cursor")
        .collect();
    assert!(
        sc_hits.is_empty(),
        "manual_array_extend should not also duplicate recur_single_cursor on b: {sc_hits:?}"
    );
    Ok(())
}

#[test]
fn redundant_prelude_import_and_safe_fix_boundaries() -> Result<(), String> {
    let src = concat!(
        "use std/array\n",
        "use std/string -- keep trailing comment\n",
        "use std/set::Set\n",
        "use std/core\n",
        "use std/array::(push)\n",
        "use std/math as MathMod\n",
        "pub use std/bytes\n",
        "pkg use std/option\n",
        "\n",
        "sub Inner {\n",
        "    use std/map\n",
        "    pub fn keys_of(m: [str: int]) -> new []str { Map::keys(m) }\n",
        "}\n",
        "\n",
        "pub mut fn demo(mut xs: []int, s: Set<int>) -> int {\n",
        "    push(mut xs, 1)\n",
        "    let _ = MathMod::sqrt(4.0)\n",
        "    let _ = Inner::keys_of([\"a\": 1])\n",
        "    let _ = String::trim(\"hi\")\n",
        "    len(ref xs) + len(s)\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let prelude_hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "redundant_prelude_import")
        .collect();
    assert_eq!(
        prelude_hits.len(),
        4,
        "expected 4 redundant_prelude_import hits (array, string, set::Set, Inner::map), got: {prelude_hits:?}"
    );
    let unused_hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "unused_import")
        .collect();
    assert!(
        unused_hits.iter().all(|d| !d.message.contains("Array")
            && !d.message.contains("String")
            && !d.message.contains("Set")
            && !d.message.contains("Map")),
        "redundant_prelude_import must short-circuit unused_import: {unused_hits:?}"
    );
    // Standalone lines (`std/array`, `std/set::Set`, `std/map`) carry Safe fixes;
    // the line with a trailing comment (`std/string -- ...`) must NOT attach a destructive line-removal fix.
    let with_fix = prelude_hits.iter().filter(|d| !d.fixes.is_empty()).count();
    let without_fix = prelude_hits.iter().filter(|d| d.fixes.is_empty()).count();
    assert_eq!(
        with_fix, 3,
        "expected 3 standalone safe fixes: {prelude_hits:?}"
    );
    assert_eq!(
        without_fix, 1,
        "expected 1 commented line without fix: {prelude_hits:?}"
    );
    Ok(())
}

#[test]
fn redundant_variant_parens_covers_exprs_patterns_and_nested_one_pass_edits() -> Result<(), String>
{
    let src = concat!(
        "fn pair_fn(p: (int, int)) -> int { p.0 + p.1 }\n",
        "\n",
        "pub fn exprs() -> (!<(), str>, !<(?(int, int), int), str>, int) {\n",
        "    let a: !<(), str> = Ok(())\n",
        "    let b: !<(?(int, int), int), str> = Ok((Some((1, 2)), 3))\n",
        "    let c = pair_fn((4, 5))\n",
        "    (a, b, c)\n",
        "}\n",
        "\n",
        "pub fn patterns(r: !<(?(int, int), int), str>, u: !<(), str>) -> int {\n",
        "    let Ok(()) = u else { return 0 }\n",
        "    let mut total = 0\n",
        "    if let Ok((Some((a, b)), c)) = r {\n",
        "        total += a + b + c\n",
        "    }\n",
        "    total += match r {\n",
        "        Ok((Some((x, y)), z)) -> x + y + z\n",
        "        Ok((None, z)) -> z\n",
        "        Err(_) -> 0\n",
        "    }\n",
        "    let f = \\Ok((Some((p, q)), _)) -> p + q\n",
        "    let _ = f\n",
        "    let looped = loop 0..1 as i, r as cur {\n",
        "        match cur {\n",
        "            Ok((None, k)) -> recur(i + 1, Ok((None, k)))\n",
        "            _ -> recur(i + 1, cur)\n",
        "        }\n",
        "    } else {\n",
        "        0\n",
        "    }\n",
        "    total + looped\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "redundant_variant_parens")
        .collect();
    assert!(
        hits.len() >= 10,
        "expected redundant_variant_parens across exprs & patterns, got {} hits: {hits:?}",
        hits.len()
    );
    // Verify all edits from all hits are strictly non-overlapping (safe one-pass nested fix).
    let mut all_edits: Vec<(usize, usize)> = hits
        .iter()
        .flat_map(|d| d.fixes.iter())
        .flat_map(|f| f.edits.iter())
        .map(|e| (e.span.start, e.span.end))
        .collect();
    all_edits.sort_unstable();
    for pair in all_edits.windows(2) {
        assert!(
            pair[0].1 <= pair[1].0,
            "overlapping redundant_variant_parens edits: {:?} vs {:?}",
            pair[0],
            pair[1]
        );
    }
    // Applying all edits at once must produce valid code with zero remaining redundant_variant_parens.
    let mut fixed = src.to_owned();
    for &(start, end) in all_edits.iter().rev() {
        fixed.replace_range(start..end, "");
    }
    assert!(fixed.contains("Ok()"), "expected Ok() in:\n{fixed}");
    assert!(
        fixed.contains("Ok(Some(1, 2), 3)"),
        "expected nested Ok(Some(1, 2), 3) in one pass:\n{fixed}"
    );
    assert!(
        fixed.contains("if let Ok(Some(a, b), c) = r"),
        "expected nested pattern fix in:\n{fixed}"
    );
    let after = run(&fixed, &LintConfig::default())?;
    let remaining: Vec<_> = after
        .diagnostics
        .iter()
        .filter(|d| d.rule == "redundant_variant_parens")
        .collect();
    assert!(
        remaining.is_empty(),
        "expected zero remaining redundant_variant_parens after one-pass fix, got: {remaining:?}\nfixed:\n{fixed}"
    );
    Ok(())
}

#[test]
fn redundant_wildcards_collapses_consecutive_and_adjacent_rest_safely() -> Result<(), String> {
    let src = concat!(
        "pub type sum Node {\n",
        "    Big(int, int, int, int)\n",
        "    Split(int, int, int, int, int)\n",
        "    One(int)\n",
        "}\n",
        "pub type nom Triple(int, int, int)\n",
        "\n",
        "pub fn demo(n: Node, t: Triple, tup: (int, int, int), r: !<(int, int), str>) -> int {\n",
        "    let (a, _, _) = tup\n",
        "    let Triple::(_, _, c) = t\n",
        "    let f = \\(_, _) -> 0\n",
        "    let z = f((1, 2))\n",
        "    let v = match n {\n",
        "        Node::Big(_, _, _, _) -> 1\n",
        "        Node::Split(_, _, x, _, _) -> x\n",
        "        Node::One(_) -> 2\n",
        "    }\n",
        "    let adj = match n {\n",
        "        Node::Big(x, _, ..) -> x\n",
        "        Node::Split(.., _) -> 0\n",
        "        Node::One(x) -> x\n",
        "    }\n",
        "    let ok_v = match r {\n",
        "        Ok((_, _)) -> 1\n",
        "        Err(_) -> 0\n",
        "    }\n",
        "    a + c + z + v + adj + ok_v\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "redundant_wildcards")
        .collect();
    // 7 hits:
    // 1. (a, _, _) -> (a, ..)
    // 2. Triple::(_, _, c) -> Triple::(.., c)
    // 3. Node::Big(_, _, _, _) -> Node::Big(..)
    // 4. Node::Split(_, _, x, _, _) -> ONLY ONE hit (Node::Split(.., x, _, _)), never two `..`!
    // 5. Node::Big(x, _, ..) -> Node::Big(x, ..)
    // 6. Node::Split(.., _) -> Node::Split(..)
    // 7. Ok((_, _)) -> combines cleanly with redundant_variant_parens into Ok(..)
    // Exempt: \(_, _) -> 0 (untyped closure param), Node::One(_), Err(_)
    assert_eq!(hits.len(), 7, "expected 7 hits, got: {hits:?}");

    let fixed = super::apply_safe_fixes(src, &report);
    assert!(fixed.contains("let (a, ..) = tup"), "got:\n{fixed}");
    assert!(fixed.contains("let Triple::(.., c) = t"), "got:\n{fixed}");
    assert!(
        fixed.contains("let f = \\(_, _) -> 0"),
        "untyped closure tuple param must not be rewritten:\n{fixed}"
    );
    assert!(fixed.contains("Node::Big(..) -> 1"), "got:\n{fixed}");
    assert!(
        fixed.contains("Node::Split(.., x, _, _) -> x"),
        "only one run should collapse to avoid E0349:\n{fixed}"
    );
    assert!(fixed.contains("Node::Big(x, ..) -> x"), "got:\n{fixed}");
    assert!(fixed.contains("Node::Split(..) -> 0"), "got:\n{fixed}");
    assert!(fixed.contains("Ok(..) -> 1"), "got:\n{fixed}");

    let after = run(&fixed, &LintConfig::default())?;
    let remaining: Vec<_> = after
        .diagnostics
        .iter()
        .filter(|d| d.rule == "redundant_wildcards" || d.rule == "redundant_variant_parens")
        .collect();
    assert!(
        remaining.is_empty(),
        "expected zero remaining warnings after fix, got: {remaining:?}\nfixed:\n{fixed}"
    );
    Ok(())
}

#[test]
fn nested_angle_generic_arg_lint() -> Result<(), String> {
    let src = concat!(
        "pub type Point = .{ x: int, y: int }\n",
        "pub type fn SameTy<a: type, b: type> -> bool { a == b }\n",
        "pub meta let CHECK_QUOTE = SameTy<<int>, <Point>>\n",
        "pub type fn DirectTypeVar<T> -> type {\n",
        "    let tv = <T>\n",
        "    <Option<tv>>\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let nested_hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "nested_angle_generic_arg")
        .collect();
    assert_eq!(
        nested_hits.len(),
        2,
        "expected 2 nested_angle_generic_arg hits (<int>, <Point>), got: {nested_hits:?}"
    );

    let fixed = super::apply_safe_fixes(src, &report);
    assert!(
        fixed.contains("pub meta let CHECK_QUOTE = SameTy<int, Point>"),
        "expected SameTy<<int>, <Point>> simplified:\n{fixed}"
    );
    assert!(
        fixed.contains("<Option<tv>>"),
        "direct type-var generic arg must stay untouched:\n{fixed}"
    );

    let after = run(&fixed, &LintConfig::default())?;
    let remaining_nested: Vec<_> = after
        .diagnostics
        .iter()
        .filter(|d| d.rule == "nested_angle_generic_arg")
        .collect();
    assert!(
        remaining_nested.is_empty(),
        "expected 0 nested_angle_generic_arg warnings after fix, got: {remaining_nested:?}\nfixed:\n{fixed}"
    );
    Ok(())
}

#[test]
fn prefer_per_detects_simple_range_and_container_loops_without_false_positives()
-> Result<(), String> {
    let src = concat!(
        "pub mut fn demo(xs: []int, mut ys: []int, n: int) -> int {\n",
        "    let mut out: []int = []\n",
        "    -- 1. Container form candidate: only reads xs[i]\n",
        "    loop 0..len(xs) as i {\n",
        "        Array::push(mut out, xs[i] + 1)\n",
        "        recur(i + 1)\n",
        "    }\n",
        "    -- 2. Range form candidate: mutates ys in place (must NOT suggest `per ys as elem`)\n",
        "    loop 0..len(ref ys) as i {\n",
        "        ys[i] = ys[i] + 1\n",
        "        recur(i + 1)\n",
        "    }\n",
        "    -- 3. Range form candidate: unused counter\n",
        "    loop 0..n as k {\n",
        "        Array::push(mut out, 0)\n",
        "        recur(k + 1)\n",
        "    }\n",
        "    -- 4. Accumulator slot with `else`: suggests `per xs as elem`\n",
        "    let sum = loop 0..len(xs) as i, 0 as acc {\n",
        "        recur(i + 1, acc + xs[i])\n",
        "    } else {\n",
        "        acc\n",
        "    }\n",
        "    -- 5. Exempt: manual_array_extend already fires\n",
        "    loop 0..len(xs) as i {\n",
        "        Array::push(mut out, xs[i])\n",
        "        recur(i + 1)\n",
        "    }\n",
        "    -- 6. Exempt: variable stride / multiple jumps\n",
        "    loop 0..len(xs) as i {\n",
        "        if xs[i] > 0 {\n",
        "            recur(i + 2)\n",
        "        }\n",
        "        recur(i + 1)\n",
        "    }\n",
        "    -- 7. Exempt: `where` invariant references cursor `i`\n",
        "    let cnt = loop 0..len(xs) as i, 0 as acc\n",
        "    where 0 <= acc && acc <= i {\n",
        "        let next = if xs[i] > 0 { acc + 1 } else { acc }\n",
        "        recur(i + 1, next)\n",
        "    } else {\n",
        "        acc\n",
        "    }\n",
        "    -- 8. Exempt: `else` references cursor `i`\n",
        "    let end_i = loop 0..len(xs) as i {\n",
        "        if xs[i] == 99 {\n",
        "            i\n",
        "        } else {\n",
        "            recur(i + 1)\n",
        "        }\n",
        "    } else {\n",
        "        i\n",
        "    }\n",
        "    sum + cnt + end_i + len(ref out)\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "prefer_per")
        .collect();
    assert_eq!(
        hits.len(),
        4,
        "expected exactly 4 prefer_per hits, got: {hits:?}"
    );
    assert!(
        hits[0].message.contains("per xs as elem"),
        "expected container suggestion, got: {:?}",
        hits[0]
    );
    assert!(
        hits[1].message.contains("per 0..len(ref ys) as i"),
        "mutated array must suggest range form, got: {:?}",
        hits[1]
    );
    assert!(
        hits[2].message.contains("per 0..n"),
        "unused cursor should suggest omitted wildcard `per 0..n`, got: {:?}",
        hits[2]
    );
    assert!(
        hits[3].message.contains("per xs as elem"),
        "accumulator loop indexing xs should suggest container form, got: {:?}",
        hits[3]
    );
    Ok(())
}

#[test]
fn prefer_precondition_over_panic_guard_rules_and_exclusions() -> Result<(), String> {
    let src = concat!(
        "-- 1. Private fn with solver-expressible leading panic guard: MUST warn\n",
        "fn helper_bounds(xs: []int, i: int) -> int {\n",
        "    if i < 0 || i >= len(xs) {\n",
        "        panic(\"oob\")\n",
        "    }\n",
        "    xs[i]\n",
        "}\n",
        "-- 2. Public API boundary guard: MUST NOT warn\n",
        "pub fn pub_bounds(xs: []int, i: int) -> int {\n",
        "    if i < 0 || i >= len(xs) {\n",
        "        panic(\"oob\")\n",
        "    }\n",
        "    xs[i]\n",
        "}\n",
        "-- 3. Fallible fn: handled by panic_in_fallible_fn, MUST NOT warn here\n",
        "fn fallible_guard(n: int) -> !<int, str> {\n",
        "    if n <= 0 {\n",
        "        panic(\"bad\")\n",
        "    }\n",
        "    Ok(n)\n",
        "}\n",
        "-- 4. Non-solver call in guard: MUST NOT warn\n",
        "fn is_bad(n: int) -> bool { n % 3 == 0 }\n",
        "fn complex_guard(n: int) -> int {\n",
        "    if is_bad(n) {\n",
        "        panic(\"bad\")\n",
        "    }\n",
        "    n\n",
        "}\n",
        "-- 5. Mid-body panic guard (after local binding): MUST NOT warn\n",
        "fn mid_body_guard(n: int) -> int {\n",
        "    let doubled = n * 2\n",
        "    if doubled < 0 {\n",
        "        panic(\"neg\")\n",
        "    }\n",
        "    doubled\n",
        "}\n",
        "pub fn keep_used(xs: []int) -> int {\n",
        "    let _ = fallible_guard(1)\n",
        "    helper_bounds(xs, 0) + complex_guard(1) + mid_body_guard(1)\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "prefer_precondition_over_panic_guard")
        .collect();
    assert_eq!(
        hits.len(),
        1,
        "expected exactly 1 prefer_precondition_over_panic_guard hit, got: {hits:?}"
    );
    Ok(())
}

#[test]
fn redundant_type_fn_generic_lint_and_autofix() -> Result<(), String> {
    let src = concat!(
        "-- 1. Private single redundant generic: safe autofix\n",
        "type fn MyNonNaN<x: F, F: Float> -> bool { x == x }\n",
        "-- 2. Private multi redundant generics + inline union: non-overlapping safe autofix\n",
        "type fn BothOk<x: F, y: G, F: Float, G: int | f64> -> bool { x == x && y == y }\n",
        "-- 3. Public redundant generic: Assist autofix (NOT applied by apply_safe_fixes)\n",
        "pub type fn PubNonZeroF<x: F, F: Float> -> bool { x != 0.0 }\n",
        "-- 4. Shared generic tying two value params: MUST NOT warn\n",
        "pub type fn OrderedPair<a: T, b: T, T: Orderable> -> bool { a <= b }\n",
        "-- 5. Generic referenced in body: MUST NOT warn\n",
        "pub type fn IsF32<x: F, F: Float> -> bool { <F> == <f32> && x == x }\n",
        "-- 6. Already clean direct closed type set: MUST NOT warn\n",
        "pub type fn CleanFloat<x: Float> -> bool { x == x }\n",
        "pub meta let KEEP = MyNonNaN<1.0> && BothOk<1.0, 2> && PubNonZeroF<1.0>\n",
    );
    let report = run(src, &LintConfig::default())?;
    let hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "redundant_type_fn_generic")
        .collect();
    assert_eq!(
        hits.len(),
        4,
        "expected 4 redundant_type_fn_generic hits (F, F, G, pub F), got: {hits:?}"
    );
    let pub_hit = hits.iter().find(|d| {
        d.fixes
            .iter()
            .any(|f| f.safety == lang_source::fix::FixSafety::Assist)
    });
    assert!(
        pub_hit.is_some(),
        "expected public type fn fix to be FixSafety::Assist, got: {hits:?}"
    );

    let fixed = super::apply_safe_fixes(src, &report);
    assert!(
        fixed.contains("type fn MyNonNaN<x: Float> -> bool { x == x }"),
        "expected MyNonNaN fixed:\n{fixed}"
    );
    assert!(
        fixed.contains("type fn BothOk<x: Float, y: int | f64> -> bool { x == x && y == y }"),
        "expected BothOk multi-param fixed cleanly:\n{fixed}"
    );
    assert!(
        fixed.contains("pub type fn PubNonZeroF<x: F, F: Float> -> bool { x != 0.0 }"),
        "expected pub type fn NOT modified by safe-only fix:\n{fixed}"
    );

    let after = run(&fixed, &LintConfig::default())?;
    let remaining: Vec<_> = after
        .diagnostics
        .iter()
        .filter(|d| d.rule == "redundant_type_fn_generic")
        .collect();
    assert_eq!(
        remaining.len(),
        1,
        "expected only PubNonZeroF to remain after safe fixes, got: {remaining:?}\nfixed:\n{fixed}"
    );
    Ok(())
}

#[test]
fn needless_return_checks_tail_match_and_if_else_while_exempting_ctl_and_recur()
-> Result<(), String> {
    let src = concat!(
        "eff Stop {\n",
        "    fn abort() @ctl -> never\n",
        "}\n",
        "pub fn match_returns(opt: ?int) -> ?int {\n",
        "    match opt {\n",
        "        Some(v) -> return Some(v + 1)\n",
        "        None -> return None\n",
        "    }\n",
        "}\n",
        "pub fn if_else_returns(flag: bool) -> int {\n",
        "    if flag {\n",
        "        return 1\n",
        "    } else {\n",
        "        return 2\n",
        "    }\n",
        "}\n",
        "pub fn with_ctl_exempt(flag: bool) -> int {\n",
        "    with @ctl Stop::abort = \\-> 0\n",
        "    if flag {\n",
        "        return 1\n",
        "    } else {\n",
        "        return 2\n",
        "    }\n",
        "}\n",
        "pub fn recur_early_return_exempt(xs: []int) -> int {\n",
        "    per xs as x {\n",
        "        if x > 0 {\n",
        "            return x\n",
        "        }\n",
        "    }\n",
        "    0\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "needless_return")
        .collect();
    assert_eq!(
        hits.len(),
        4,
        "expected 4 needless_return hits (2 match arms + 2 if-else branches), got: {hits:?}"
    );
    let fixed = super::apply_safe_fixes(src, &report);
    assert!(
        fixed.contains("Some(v) -> Some(v + 1)") && fixed.contains("None -> None"),
        "expected match arms cleaned:\n{fixed}"
    );
    let after = run(&fixed, &LintConfig::default())?;
    let remaining: Vec<_> = after
        .diagnostics
        .iter()
        .filter(|d| d.rule == "needless_return")
        .collect();
    assert!(
        remaining.is_empty(),
        "expected 0 needless_return after safe fix, got: {remaining:?}"
    );
    Ok(())
}

#[test]
fn redundant_binding_mode_lint_and_autofix() -> Result<(), String> {
    let src = concat!(
        "type Cell = .{ var count: int }\n",
        "type View = .{ ref item: Cell }\n",
        "type Holder = .{ ^mut item: Cell }\n",
        "type Shelf = .{ var ref view: Cell, var ^mut target: Cell }\n",
        "pub fn demo() -> int {\n",
        "    let mut c = Cell.{ var count: 1 }\n",
        "    let mut c2 = Cell.{ var count: 2 }\n",
        "    c.count += 1\n",
        "    c2.count += 1\n",
        "    let ref r = ref c\n",
        "    let ^mut s = ^mut c\n",
        "    s.count += 1\n",
        "    var ref vr = ref c\n",
        "    vr = ref c2\n",
        "    let ref v = View.{ ref item: ref c }\n",
        "    let mut h = Holder.{ ^mut item: ^mut c }\n",
        "    h.item.count += 1\n",
        "    let mut sh = Shelf.{ var ref view: ref c, var ^mut target: ^mut c2 }\n",
        "    sh.view = ref c2\n",
        "    sh.target = ^mut c\n",
        "    sh.target.count += 1\n",
        "    let mut xs: [mut]Cell = [Cell.{ var count: 3 }]\n",
        "    xs[0].count += 1\n",
        "    let ref first = Array::first(ref xs)\n",
        "    r.count + vr.count + v.item.count + h.item.count + sh.view.count + match first { Some(x) -> x.count; None -> 0 }\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "redundant_binding_mode")
        .collect();
    assert_eq!(
        hits.len(),
        7,
        "expected 7 redundant_binding_mode hits (let ref, let ^mut, var ref, View, Holder, Shelf.view, Shelf.target), got: {hits:?}"
    );
    let fixed = super::apply_safe_fixes(src, &report);
    assert!(
        fixed.contains("let ref r = c\n")
            && fixed.contains("let ^mut s = c\n")
            && fixed.contains("var ref vr = c\n")
            && fixed.contains("vr = ref c2\n")
            && fixed.contains("View.{ ref item: c }\n")
            && fixed.contains("Holder.{ ^mut item: c }\n")
            && fixed.contains("Shelf.{ var ref view: c, var ^mut target: c2 }\n")
            && fixed.contains("let ref first = Array::first(ref xs)\n"),
        "unexpected fixed output:\n{fixed}"
    );
    let after = run(&fixed, &LintConfig::default())?;
    let remaining: Vec<_> = after
        .diagnostics
        .iter()
        .filter(|d| d.rule == "redundant_binding_mode")
        .collect();
    assert!(
        remaining.is_empty(),
        "expected 0 redundant_binding_mode after safe fix, got: {remaining:?}"
    );
    Ok(())
}

#[test]
fn new_idiom_lints_comprehension_slice_iter_alloc_and_compound_assign() -> Result<(), String> {
    let src = concat!(
        "type Counter = .{ var n: int }\n",
        "pub fn demo(xs: []int, mp: [str: int], mut m2: [str: int]) -> int {\n",
        "    -- 1. prefer_comprehension (array + map)\n",
        "    let mut doubled: []int = []\n",
        "    per xs as x {\n",
        "        Array::push(mut doubled, x * 2)\n",
        "    }\n",
        "    let mut bumped: [str: int] = [:]\n",
        "    per mp as (k, v) {\n",
        "        bumped[k] = v + 1\n",
        "    }\n",
        "    -- Exempt: conditional push (filter)\n",
        "    let mut evens: []int = []\n",
        "    per xs as x {\n",
        "        if x % 2 == 0 {\n",
        "            Array::push(mut evens, x)\n",
        "        }\n",
        "    }\n",
        "    -- 2. redundant_slice_bounds\n",
        "    let s_all = xs[0..len(xs)]\n",
        "    let s_head = if len(xs) >= 1 { xs[0..1] } else { xs }\n",
        "    let s_tail = if len(xs) >= 1 { xs[1..len(xs)] } else { xs }\n",
        "    -- 3. redundant_iter_allocation (read-only fires; mutated exempt)\n",
        "    var total = 0\n",
        "    let entries = Map::entries(mp)\n",
        "    per entries as (k, v) {\n",
        "        total = total + v\n",
        "        let _ = len(k)\n",
        "    }\n",
        "    let keys = Map::keys(ref m2)\n",
        "    per keys as k {\n",
        "        Map::remove(mut m2, k)\n",
        "    }\n",
        "    -- 4. prefer_compound_assign\n",
        "    let mut c = Counter.{ var n: 1 }\n",
        "    c.n = c.n + 5\n",
        "    len(ref doubled) + len(ref bumped) + len(ref evens) + len(s_all) + len(s_head) + len(s_tail) + total + c.n\n",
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
        count("prefer_comprehension").len(),
        2,
        "expected 2 prefer_comprehension hits, got: {:?}",
        count("prefer_comprehension")
    );
    assert_eq!(
        count("redundant_slice_bounds").len(),
        3,
        "expected 3 redundant_slice_bounds hits, got: {:?}",
        count("redundant_slice_bounds")
    );
    assert_eq!(
        count("redundant_iter_allocation").len(),
        1,
        "expected 1 redundant_iter_allocation hit (mutated m2 exempt), got: {:?}",
        count("redundant_iter_allocation")
    );
    assert_eq!(
        count("prefer_compound_assign").len(),
        2,
        "expected 2 prefer_compound_assign hits (total and c.n), got: {:?}",
        count("prefer_compound_assign")
    );
    let fixed = super::apply_safe_fixes(src, &report);
    assert!(
        fixed.contains("xs[..]")
            && fixed.contains("xs[..1]")
            && fixed.contains("xs[1..]")
            && fixed.contains("c.n += 5"),
        "expected safe fixes applied:\n{fixed}"
    );
    Ok(())
}

#[test]
fn p2_fixes_prefer_let_else_modes_and_open_state_callback_and_via_recur_in() -> Result<(), String> {
    let src = concat!(
        "type Cell = .{ var count: int }\n",
        "pub fn open_state_only(f: fn(int) &.. -> int) -> int {\n",
        "    f(1)\n",
        "}\n",
        "pub fn let_else_preserves_mut(new opt: ?Cell) -> int {\n",
        "    let mut c = match opt {\n",
        "        Some(v) -> v\n",
        "        None -> return 0\n",
        "    }\n",
        "    c.count += 1\n",
        "    c.count\n",
        "}\n",
        "pub fn let_else_skips_var(opt: ?int) -> int {\n",
        "    var x = match opt {\n",
        "        Some(v) -> v\n",
        "        None -> return 0\n",
        "    }\n",
        "    x += 1\n",
        "    x\n",
        "}\n",
        "pub ref fn via_iter_suggests_via(ref xs: [via]Cell, f: fn(via Cell) @& -> int) -> int {\n",
        "    var total = 0\n",
        "    per 0..len(ref xs) as i {\n",
        "        total += f(xs[i])\n",
        "    }\n",
        "    total\n",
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
        count("missing_open_effect_on_callback").len(),
        1,
        "expected missing_open_effect_on_callback on `&..` param, got: {:?}",
        count("missing_open_effect_on_callback")
    );
    assert_eq!(
        count("prefer_let_else").len(),
        1,
        "expected prefer_let_else on `let mut` only (skipping `var`), got: {:?}",
        count("prefer_let_else")
    );
    let via_hits = count("prefer_per");
    assert_eq!(via_hits.len(), 1, "expected 1 prefer_per on via array");
    assert!(
        via_hits[0].message.contains("per xs as via elem"),
        "expected `via elem` suggestion, got: {:?}",
        via_hits[0]
    );
    let fixed = super::apply_safe_fixes(src, &report);
    assert!(
        fixed.contains("let Some(mut c) = opt else { return 0 }"),
        "prefer_let_else must preserve `mut` mode:\n{fixed}"
    );
    let after = run(&fixed, &LintConfig::default())?;
    assert!(
        after
            .diagnostics
            .iter()
            .all(|d| d.rule != "prefer_let_else"),
        "fixed code must compile cleanly and clear prefer_let_else: {:?}",
        after.diagnostics
    );
    Ok(())
}

#[test]
fn redundant_per_wildcard_unit_return_and_loop_unit_else_autofix() -> Result<(), String> {
    let src = concat!(
        "pub fn demo(flag: bool, n: Nat) -> () {\n",
        "    if flag {\n",
        "        return ()\n",
        "    }\n",
        "    let mut zeros: [4]int = [per 0..4 as _ -> 0]\n",
        "    var count = 0\n",
        "    per 0..n as _ {\n",
        "        count += 1\n",
        "    }\n",
        "    let _ = per 0..4 as _, 0 as cur {\n",
        "        if cur < 4 {\n",
        "            zeros[cur] = cur\n",
        "            cur + 1\n",
        "        } else {\n",
        "            leave cur\n",
        "        }\n",
        "    }\n",
        "    per 0..n {\n",
        "        if count > 0 {\n",
        "            count -= 1\n",
        "        } else {\n",
        "            leave\n",
        "        }\n",
        "    } else {\n",
        "        ()\n",
        "    }\n",
        "    let _ = (zeros, count)\n",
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
        count("redundant_per_wildcard").len(),
        3,
        "expected 3 redundant_per_wildcard hits, got: {:?}",
        count("redundant_per_wildcard")
    );
    assert_eq!(
        count("redundant_unit_return").len(),
        1,
        "expected 1 redundant_unit_return hit, got: {:?}",
        count("redundant_unit_return")
    );
    assert_eq!(
        count("redundant_loop_unit_else").len(),
        1,
        "expected 1 redundant_loop_unit_else hit, got: {:?}",
        count("redundant_loop_unit_else")
    );
    let fixed = super::apply_safe_fixes(src, &report);
    assert!(
        fixed.contains("        return\n")
            && fixed.contains("[per 0..4 -> 0]")
            && fixed.contains("per 0..n {")
            && fixed.contains("per 0..4, 0 as cur {"),
        "unexpected fixed output:\n{fixed}"
    );
    let after = run(&fixed, &LintConfig::default())?;
    for rule in [
        "redundant_per_wildcard",
        "redundant_unit_return",
        "redundant_loop_unit_else",
    ] {
        let rem: Vec<_> = after
            .diagnostics
            .iter()
            .filter(|d| d.rule == rule)
            .collect();
        assert!(rem.is_empty(), "expected 0 {rule} after fix, got: {rem:?}");
    }
    Ok(())
}

#[test]
fn redundant_leave_and_redundant_onward_fire_and_autofix_safely() -> Result<(), String> {
    let src = concat!(
        "pub fn fold_sum(xs: []int) -> int {\n",
        "    per xs as x, 0 as acc {\n",
        "        if x < 0 {\n",
        "            onward acc\n",
        "        }\n",
        "        onward acc + x\n",
        "    }\n",
        "}\n",
        "pub fn skip_end(xs: []int) -> int {\n",
        "    var total = 0\n",
        "    per xs as x {\n",
        "        total += x\n",
        "        onward\n",
        "    }\n",
        "    total\n",
        "}\n",
        "pub fn tail_break_loop(n: int) -> int {\n",
        "    loop 0 as i {\n",
        "        if i < n {\n",
        "            recur(i + 1)\n",
        "        }\n",
        "        leave i\n",
        "    }\n",
        "}\n",
        "-- Exempt: 0-state search `per` MUST keep `leave` (cannot fall through with a value)\n",
        "pub fn search_exempt(xs: []int) -> ?int {\n",
        "    per xs as x {\n",
        "        if x > 5 {\n",
        "            leave Some(x)\n",
        "        }\n",
        "    } else {\n",
        "        None\n",
        "    }\n",
        "}\n",
        "-- Exempt: bounded `loop` without `else` requires explicit `leave` (cannot fall through)\n",
        "pub fn bounded_unit_exempt(n: int) -> () {\n",
        "    loop 0..n as i {\n",
        "        if i == 3 {\n",
        "            leave\n",
        "        }\n",
        "        recur(i + 1)\n",
        "    }\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let rb: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "redundant_leave")
        .collect();
    let rc: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "redundant_onward")
        .collect();
    assert_eq!(rb.len(), 1, "expected 1 redundant_leave hit, got: {rb:?}");
    assert_eq!(
        rc.len(),
        2,
        "expected 2 redundant_onward hits (fold tail + 0-state tail), got: {rc:?}"
    );
    let fixed = super::apply_safe_fixes(src, &report);
    assert!(
        fixed.contains("        acc + x\n") && fixed.contains("        i\n"),
        "expected redundant leave/onward cleaned:\n{fixed}"
    );
    let after = run(&fixed, &LintConfig::default())?;
    for rule in ["redundant_leave", "redundant_onward"] {
        let rem: Vec<_> = after
            .diagnostics
            .iter()
            .filter(|d| d.rule == rule)
            .collect();
        assert!(rem.is_empty(), "expected 0 {rule} after fix, got: {rem:?}");
    }
    Ok(())
}

#[test]
fn redundant_parens_flags_recur_init_and_defer_body_and_meta_let_discard_rewrites_to_meta_expr()
-> Result<(), String> {
    let src = concat!(
        "meta let _ = Meta::assert(1 + 1 == 2)\n",
        "meta let _ = 1 + 2\n",
        "pub fn demo(n: 1..100) -> int {\n",
        "    meta let _ = Meta::assert(true)\n",
        "    defer (noop())\n",
        "    loop (n - 1) as i\n",
        "    where 0 <= i && i <= n\n",
        "    recur(i)\n",
        "    {\n",
        "        if i == 0 { 0 } else { recur(i - 1) }\n",
        "    }\n",
        "}\n",
        "fn noop() -> () { () }\n",
    );
    let report = run(src, &LintConfig::default())?;
    let parens: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "redundant_parens")
        .collect();
    assert_eq!(
        parens.len(),
        2,
        "expected 2 redundant_parens hits, got: {parens:?}"
    );
    let discards: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "redundant_let_discard")
        .collect();
    assert_eq!(
        discards.len(),
        2,
        "expected 2 redundant_let_discard hits (top-level + runtime meta let _ = Meta::assert, NOT non-unit 1 + 2), got: {discards:?}"
    );
    let fixed = super::apply_safe_fixes(src, &report);
    assert!(
        fixed.contains("meta(Meta::assert(1 + 1 == 2))\n")
            && fixed.contains("    meta(Meta::assert(true))\n")
            && fixed.contains("    defer noop()\n")
            && fixed.contains("    loop n - 1 as i\n"),
        "unexpected fixed output:\n{fixed}"
    );
    let after = run(&fixed, &LintConfig::default())?;
    for rule in ["redundant_parens", "redundant_let_discard"] {
        let rem: Vec<_> = after
            .diagnostics
            .iter()
            .filter(|d| d.rule == rule)
            .collect();
        assert!(rem.is_empty(), "expected 0 {rule} after fix, got: {rem:?}");
    }
    Ok(())
}

#[test]
fn phase4c_redundancy_lints_and_proof_upgrades_with_safe_fixes() -> Result<(), String> {
    let src = concat!(
        "fn id<T>(x: T) -> T { x }\n",
        "fn apply(f: fn(int) -> int, x: int) -> int { f(x) }\n",
        "mut fn bump_with(mut xs: []int, f: fn(mut []int) -> ()) -> () { f(mut xs) }\n",
        "mut fn private_keep_len(mut xs: []int) -> () where -> Len<xs> == Len<Pre<xs>> {\n",
        "    if len(ref xs) > 0 { xs[0] = 1 }\n",
        "}\n",
        "pub fn demo(n: Nat, xs: []int, i: Nat) -> int\n",
        "where n >= 0\n",
        "{\n",
        "    let y: int = 1 + 2\n",
        "    let z = id<int>(1 + 2)\n",
        "    let c = n as Nat\n",
        "    let a = apply(\\v: int -> v + 1, y + z)\n",
        "    let mut buf: []int = [1, 2]\n",
        "    bump_with(mut buf, \\mut b: []int -> { Array::push(mut b, 3) })\n",
        "    let loop_val = loop @diverge n as cur\n",
        "    where\n",
        "        0 <= cur && cur <= n\n",
        "        recur(cur)\n",
        "    {\n",
        "        if cur > 0 { recur(cur - 1) } else { cur }\n",
        "    }\n",
        "    let guarded = if n >= 0 { a } else { 0 }\n",
        "    let gmatch = match {\n",
        "        n < 0 -> 1\n",
        "        _ -> 2\n",
        "    }\n",
        "    let dead_arm = match n {\n",
        "        -1 -> 99\n",
        "        _ -> 0\n",
        "    }\n",
        "    private_keep_len(mut buf)\n",
        "    let _ = (len(ref buf), len(xs), i, c)\n",
        "    loop_val + guarded + gmatch + dead_arm\n",
        "}\n",
        "pub fn checked_opt(xs: []int) -> ?int {\n",
        "    if len(xs) > 0 {\n",
        "        let v = ^xs?[0]\n",
        "        Some(v)\n",
        "    } else {\n",
        "        None\n",
        "    }\n",
        "}\n",
        "pub fn keep_non_redundant() -> (f32, int) {\n",
        "    let x = 0.5 as f32\n",
        "    let n: Nat = 1\n",
        "    let w = id<int>(n)\n",
        "    (x, w)\n",
        "}\n",
    );
    let mut cfg = LintConfig::default();
    cfg.rules.insert(
        "redundant_local_type_annotation".to_owned(),
        lang_lint::LintLevel::Warn,
    );
    cfg.rules.insert(
        "redundant_private_postcondition".to_owned(),
        lang_lint::LintLevel::Warn,
    );
    cfg.rules.insert(
        "redundant_checked_access".to_owned(),
        lang_lint::LintLevel::Warn,
    );
    let report = run(src, &cfg)?;
    let hits = |rule: &str| -> Vec<_> {
        report
            .diagnostics
            .iter()
            .filter(|d| d.rule == rule)
            .collect()
    };
    assert_eq!(
        hits("redundant_where_clause").len(),
        1,
        "{:?}",
        report.diagnostics
    );
    assert_eq!(
        hits("redundant_generic_args").len(),
        1,
        "id<int>(n) with Nat widens and must NOT fire; got {:?}",
        hits("redundant_generic_args")
    );
    assert_eq!(
        hits("redundant_cast").len(),
        1,
        "0.5 as f32 relies on expected and must NOT fire; got {:?}",
        hits("redundant_cast")
    );
    assert_eq!(
        hits("redundant_closure_annotation").len(),
        2,
        "{:?}",
        hits("redundant_closure_annotation")
    );
    assert_eq!(
        hits("redundant_loop_diverge").len(),
        1,
        "{:?}",
        hits("redundant_loop_diverge")
    );
    assert_eq!(
        hits("redundant_loop_invariant").len(),
        1,
        "{:?}",
        hits("redundant_loop_invariant")
    );
    assert_eq!(
        hits("redundant_where_recur_measure").len(),
        1,
        "{:?}",
        hits("redundant_where_recur_measure")
    );
    assert_eq!(
        hits("redundant_bounds_check").len(),
        2,
        "expected If + GuardMatch hits: {:?}",
        hits("redundant_bounds_check")
    );
    assert_eq!(
        hits("unreachable_match_arm").len(),
        1,
        "expected DBM-unsat arm hit: {:?}",
        hits("unreachable_match_arm")
    );
    assert_eq!(
        hits("redundant_checked_access").len(),
        1,
        "{:?}",
        hits("redundant_checked_access")
    );
    assert_eq!(
        hits("redundant_local_type_annotation").len(),
        2,
        "{:?}",
        hits("redundant_local_type_annotation")
    );
    assert_eq!(
        hits("redundant_private_postcondition").len(),
        1,
        "{:?}",
        hits("redundant_private_postcondition")
    );

    // Apply all Safe fixes and ensure closure `mut` mode is preserved while `: Type` is removed!
    let fixed = super::apply_safe_fixes(src, &report);
    assert!(
        fixed.contains("bump_with(mut buf, \\mut b -> { Array::push(mut b, 3) })"),
        "Safe fix MUST preserve `mut` access mode on closure param:\n{fixed}"
    );
    assert!(
        fixed.contains("let y = 1 + 2\n")
            && fixed.contains("let z = id(1 + 2)\n")
            && fixed.contains("let c = n\n")
            && fixed.contains("apply(\\v -> v + 1, y + z)")
            && fixed.contains("loop n as cur\n")
            && fixed.contains("let guarded = a\n")
            && fixed.contains("let v = xs[0]\n")
            && fixed.contains("let x = 0.5 as f32\n")
            && fixed.contains("let w = id<int>(n)\n"),
        "unexpected Safe fix output:\n{fixed}"
    );
    let after = run(&fixed, &cfg)?;
    for rule in [
        "redundant_generic_args",
        "redundant_cast",
        "redundant_closure_annotation",
        "redundant_loop_diverge",
        "redundant_checked_access",
        "redundant_local_type_annotation",
    ] {
        let rem: Vec<_> = after
            .diagnostics
            .iter()
            .filter(|d| d.rule == rule)
            .collect();
        assert!(
            rem.is_empty(),
            "expected 0 {rule} after Safe fix, got: {rem:?}"
        );
    }
    Ok(())
}

#[test]
fn stage3_simplify_type_fn_prelude_combinators_per_loops_and_meta_args() -> Result<(), String> {
    let src = concat!(
        "use std/core::(Nat, Positive as PosAlias, U8_MAX)\n",
        "use std/option::(Some, None)\n",
        "meta let MAX_ITEM: int = 100\n",
        "type fn NonNeg<x: int> -> bool { x >= 0 }\n",
        "type fn GtZero<x: int> -> bool { x > 0 }\n",
        "type fn Bounded<x: int> -> bool { x >= 1 && x <= MAX_ITEM }\n",
        "type fn HalfOpen<x: int> -> bool { in(x, 0..MAX_ITEM) }\n",
        "pub type fn PubRange<x: int> -> bool { x >= 0 && x < 10 }\n",
        "type fn FloatPos<x: f64> -> bool { x > 0.0 }\n",
        "type fn StrictConst<x: int> -> bool { x > MAX_ITEM }\n",
        "type fn NonZeroLocal<x: int> -> bool { x != 0 }\n",
        "type fn PairOf<T> -> type { <(T, T)> }\n",
        "type fn PipedWrap<T> -> type { <[]T> }\n",
        "pub type fn PubWrap<T> -> type { <?T> }\n",
        "fn take_meta(meta flag: bool) -> int { if flag { 1 } else { 0 } }\n",
        "fn demo(\n",
        "    xs: []int,\n",
        "    opt: ?int,\n",
        "    res: !<int, str>,\n",
        "    x |> NonNeg,\n",
        "    y |> GtZero,\n",
        "    z |> Bounded,\n",
        "    h |> HalfOpen,\n",
        "    p |> PubRange,\n",
        "    f |> FloatPos,\n",
        "    sc |> StrictConst,\n",
        "    nz |> NonZeroLocal,\n",
        "    pr: PairOf<int>,\n",
        "    pw: int |> PipedWrap,\n",
        "    pubw: PubWrap<int>,\n",
        "    pa: PosAlias,\n",
        ") -> int where Bounded<MAX_ITEM> {\n",
        "    let _ = (U8_MAX, x, y, z, h, p, f, sc, nz, pr, pw, pubw, pa)\n",
        "    let _m = take_meta(meta if true { true } else { false })\n",
        "    let _r1 = match opt { Some(v) -> Ok(v); None -> Err(\"missing\") }\n",
        "    let _r2 = match opt { Some(v) -> Some(v + 1); None -> None }\n",
        "    let _r3 = match opt { Some(v) -> if v > 0 { Some(v) } else { None }; None -> None }\n",
        "    let _r4 = match opt { Some(v) -> opt_half(v); None -> None }\n",
        "    let _r5 = match res { Ok(v) -> Ok(v); Err(e) -> Err(\"e:{e}\") }\n",
        "    let _r6 = match res { Ok(v) -> Some(v); Err(_) -> None }\n",
        "    let _r7 = match res { Ok(_) -> None; Err(e) -> Some(e) }\n",
        "    let _r8 = match res { Ok(v) -> res_next(v); Err(e) -> Err(e) }\n",
        "    let _sl = xs?[0..len(xs)]\n",
        "    let mut slice_out: []int = []\n",
        "    if len(xs) >= 3 {\n",
        "        per 1..3 as i {\n",
        "            Array::push(mut slice_out, xs[i])\n",
        "        }\n",
        "    }\n",
        "    let _s = per xs as v, \"\" as acc {\n",
        "        \"{acc}{v}\"\n",
        "    }\n",
        "    let empty: []int = []\n",
        "    let _a = per xs as v, empty as acc {\n",
        "        Array::concat(acc, [v])\n",
        "    }\n",
        "    len(ref slice_out)\n",
        "}\n",
        "fn opt_half(n: int) -> ?int { if n > 0 { Some(n / 2) } else { None } }\n",
        "fn res_next(n: int) -> !<int, str> { Ok(n + 1) }\n",
    );
    let cfg = LintConfig::default();
    let report = run(src, &cfg)?;
    let hits = |rule: &str| -> Vec<_> {
        report
            .diagnostics
            .iter()
            .filter(|d| d.rule == rule)
            .collect()
    };

    assert_eq!(
        hits("simplify_type_fn").len(),
        6,
        "expected NonNeg, GtZero, Bounded, HalfOpen, PubRange, PairOf; all diagnostics: {:?}",
        report.diagnostics
    );
    assert_eq!(
        hits("redundant_prelude_import").len(),
        2,
        "expected partial std/core::Nat + whole std/option::(Some, None); got {:?}",
        hits("redundant_prelude_import")
    );
    assert!(
        hits("unused_import").is_empty(),
        "redundant_prelude_import must short-circuit unused_import; got {:?}",
        hits("unused_import")
    );
    assert_eq!(
        hits("redundant_meta").len(),
        1,
        "expected redundant_meta on runtime fn meta param arg; got {:?}",
        hits("redundant_meta")
    );
    assert_eq!(
        hits("manual_option_combinator").len(),
        3,
        "expected to_result + map + and_then (and NOT multi-branch if); got {:?}",
        hits("manual_option_combinator")
    );
    assert!(
        hits("manual_option_combinator")
            .iter()
            .any(|d| d.message.contains("Option::to_result")),
        "expected Option::to_result message: {:?}",
        hits("manual_option_combinator")
    );
    assert_eq!(
        hits("manual_result_combinator").len(),
        4,
        "expected map_error + to_option + error + and_then; got {:?}",
        hits("manual_result_combinator")
    );
    assert_eq!(
        hits("redundant_slice_bounds").len(),
        1,
        "expected checked slice xs?[0..len(xs)]; got {:?}",
        hits("redundant_slice_bounds")
    );
    assert_eq!(
        hits("manual_array_slice").len(),
        1,
        "expected per 1..3 slice copy; got {:?}",
        hits("manual_array_slice")
    );
    assert!(
        hits("prefer_comprehension").is_empty(),
        "prefer_comprehension must not double-fire alongside manual_array_slice; got {:?}",
        hits("prefer_comprehension")
    );
    assert_eq!(
        hits("string_concat_in_loop").len(),
        1,
        "expected for-state string accum; got {:?}",
        hits("string_concat_in_loop")
    );
    assert_eq!(
        hits("array_concat_in_loop").len(),
        1,
        "expected for-state array concat; got {:?}",
        hits("array_concat_in_loop")
    );

    let fixed = super::apply_safe_fixes(src, &report);
    assert!(
        fixed.contains("use std/core::(Positive as PosAlias, U8_MAX)\n")
            && !fixed.contains("use std/option::(Some, None)\n")
            && fixed.contains("type NonNeg = 0..\n")
            && fixed.contains("type GtZero = 1..\n")
            && fixed.contains("type Bounded = 1..=MAX_ITEM\n")
            && fixed.contains("type HalfOpen = 0..MAX_ITEM\n")
            && fixed.contains("type PairOf<T> = (T, T)\n")
            && fixed.contains("pub type fn PubRange<x: int> -> bool { x >= 0 && x < 10 }\n")
            && fixed.contains("take_meta(if true { true } else { false })")
            && fixed.contains("Option::to_result(opt, \"missing\")")
            && fixed.contains("Result::to_option(res)")
            && fixed.contains("Result::error(res)")
            && fixed.contains("xs?[..]"),
        "unexpected Stage 3 Safe fix output:\n{fixed}"
    );
    // Ensure Safe-fixed output still compiles cleanly (including `where Bounded<MAX_ITEM>`!)
    let after = run(&fixed, &cfg)?;
    assert_eq!(
        after
            .diagnostics
            .iter()
            .filter(|d| d.rule == "simplify_type_fn")
            .count(),
        1,
        "only pub Assist PubRange should remain: {:?}",
        after.diagnostics
    );
    assert!(
        after
            .diagnostics
            .iter()
            .all(|d| d.rule != "redundant_prelude_import"
                && d.rule != "redundant_meta"
                && d.rule != "redundant_slice_bounds"),
        "unexpected remaining diagnostics after Safe fix: {:?}",
        after.diagnostics
    );
    Ok(())
}

#[test]
fn single_arm_match_preserves_the_scrutinee_mode() -> Result<(), String> {
    let src = r"
pub fn each<T>(via x: ?T, f: fn(via T) @& -> ()) -> () {
    match via x { Some(v) -> f(v); None -> () }
}
pub ref fn visit<T>(ref x: ?T, f: fn(ref T) @& -> ()) -> () {
    match ref x { Some(v) -> f(ref v); None -> () }
}
pub fn inspect(x: ?int, f: fn(int) -> ()) -> () {
    match x { Some(v) -> f(v); None -> () }
}
";
    let report = run(src, &LintConfig::default())?;
    let messages: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "single_arm_match")
        .map(|d| d.message.as_str())
        .collect();
    assert_eq!(messages.len(), 3, "{report:?}");
    for (message, expected) in
        messages
            .iter()
            .zip(["if let via Some", "if let ref Some", "if let Some"])
    {
        assert!(message.contains(expected), "{message}");
    }
    Ok(())
}

#[test]
fn redundant_closure_retains_inferred_generic_arguments_and_refined_preconditions()
-> Result<(), String> {
    let src = r"
use std/bits
use std/core
pub fn demo() -> (Ordering, U32, Ordering) {
    let by_value: fn(int, int) -> Ordering = \x, y -> Core::compare(x, y)
    let add: fn(U32, U32) -> U32 = \a, b -> Bits::wrapping_add_u32(a, b)
    let concrete: fn(int, int) -> Ordering = \x, y -> Core::compare<int>(x, y)
    (by_value(1, 2), add(1, 2), concrete(1, 2))
}
";
    let report = run(src, &LintConfig::default())?;
    let hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "redundant_closure")
        .collect();
    assert_eq!(hits.len(), 1, "{report:?}");
    assert!(hits[0].message.contains("Core::compare<int>"), "{hits:?}");
    Ok(())
}

#[test]
fn redundant_closure_keeps_foreign_entry_adapters() -> Result<(), String> {
    let src = r"
ffi(c) Raw {
    fn ping() @io -> I32
}
fn local() -> I32 { 1 }
pub fn forward() @io -> (I32, I32) {
    let foreign: fn() @io -> I32 = \-> Raw::ping()
    let ordinary: fn() -> I32 = \-> local()
    (foreign(), ordinary())
}
";
    let report = run(src, &LintConfig::default())?;
    let hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "redundant_closure")
        .collect();
    assert_eq!(hits.len(), 1, "{report:?}");
    assert!(hits[0].message.contains("local"), "{hits:?}");
    Ok(())
}

#[test]
fn propagation_hints_group_the_operand_and_the_surrounding_postfix_chain() -> Result<(), String> {
    let src = r"
pub type Point = .{ x: int }
fn get(p: ?Point) -> ?Point { p }
pub fn projected(p: ?Point) -> ?int {
    let n = match get(p) { Some(v) -> v; None -> return None }.x
    Some(n)
}
pub fn indexed(xs: ?[1]int) -> ?int {
    let n = match xs { Some(v) -> v; None -> return None }[0]
    Some(n)
}
pub fn called(f: ?fn() -> int) -> ?int {
    let n = match f { Some(v) -> v; None -> return None }()
    Some(n)
}
pub fn chained(p: ?Point) -> ?int {
    let n = match p |> get { Some(v) -> v; None -> return None }.x
    Some(n)
}
pub fn grouped(p: ?Point) -> ?int {
    let n = match (p |> get) { Some(v) -> v; None -> return None }.x
    Some(n)
}
pub fn direct(p: ?Point) -> ?Point {
    let a = match p { Some(v) -> v; None -> return None }
    let b = match get(Some(a)) { Some(v) -> v; None -> return None }
    Some(b)
}
pub fn borrowed(p: ?Point) -> ?int {
    let item = match ref p { Some(v) -> v; None -> return None }
    Some(item.x)
}
";
    let mut report = run(src, &LintConfig::default())?;
    // Limit the raw edit list to this rule. The CLI resolves overlapping
    // redundant_parens edits before applying changes.
    report
        .diagnostics
        .retain(|finding| finding.rule == "manual_propagation");
    let hints: Vec<_> = report.diagnostics.iter().flat_map(|d| &d.help).collect();
    let expected = [
        "(^get(p))",
        "(^xs)",
        "(^f)",
        "(^(p |> get))",
        "(^(p |> get))",
        "^p",
        "^get(Some(a))",
    ];
    assert_eq!(hints.len(), expected.len(), "{hints:?}");
    for replacement in expected {
        assert!(
            hints
                .iter()
                .any(|h| h.contains(&format!("`{replacement}`"))),
            "{hints:?}"
        );
    }
    let fixed = super::apply_safe_fixes(src, &report);
    assert_eq!(fixed.matches("(^(p |> get)).x").count(), 2, "{fixed}");
    for replacement in ["(^get(p))", "(^f)", "(^(p |> get))", "^p", "^get(Some(a))"] {
        assert!(fixed.contains(replacement), "{fixed}");
    }
    // Keep the hint, but do not rewrite a writable array payload.
    assert!(fixed.contains("match xs {"));
    let second = run(&fixed, &LintConfig::default())?;
    assert_eq!(super::apply_safe_fixes(&fixed, &second), fixed);
    Ok(())
}

#[test]
fn propagation_fixes_direct_error_widening_but_keeps_user_code() -> Result<(), String> {
    let source = r#"
pub type sum Network { Closed }
pub type sum Failure { ..Network; Context(str) }
fn preserve(error: Network) -> !<int, Failure> { Err(error as Failure) }

pub fn widen(result: !<int, Network>) -> !<int, Failure> {
    let number = match result {
        Ok(value) -> value
        Err(error) -> return Err(error as Failure)
    }
    Ok(number)
}
pub fn helper(result: !<int, Network>) -> !<int, Failure> {
    let number = match result {
        Ok(value) -> value
        Err(error) -> return preserve(error)
    }
    Ok(number)
}
pub fn context(result: !<int, Network>) -> !<int, Failure> {
    let number = match result {
        Ok(value) -> value
        Err(_) -> return Err(Failure::Context("closed"))
    }
    Ok(number)
}
pub fn observed(result: !<int, Network>, log: fn(Network) -> ()) -> !<int, Network> {
    let number = match result {
        Ok(value) -> value
        Err(error) -> {
            log(error)
            return Err(error)
        }
    }
    Ok(number)
}
pub fn commented(result: !<int, Network>) -> !<int, Network> {
    let number = match result {
        Ok(value) -> value
        -- Preserve this explanation.
        Err(error) -> return Err(error)
    }
    Ok(number)
}
pub fn nested(incoming: !<int, Network>) -> ?int {
    let read: fn(!<int, Network>) -> !<int, Network> = \result -> {
        let number = match result { Ok(value) -> value; Err(error) -> return Err(error) }
        Ok(number)
    }
    Result::to_option(read(incoming))
}
"#;
    let mut report = run(source, &LintConfig::default())?;
    report
        .diagnostics
        .retain(|finding| finding.rule == "manual_propagation");
    let fixed = super::apply_safe_fixes(source, &report);
    assert_eq!(fixed.matches("let number = ^result").count(), 2, "{fixed}");
    assert!(fixed.contains("return preserve(error)"));
    assert!(fixed.contains("return Err(Failure::Context"));
    assert!(fixed.contains("log(error)"));
    assert!(fixed.contains("-- Preserve this explanation."));
    let second = run(&fixed, &LintConfig::default())?;
    assert!(
        second
            .diagnostics
            .iter()
            .all(|finding| finding.rule != "manual_propagation" || finding.fixes.is_empty())
    );
    Ok(())
}

#[test]
fn redundant_closure_forwards_exact_sum_constructors_only() -> Result<(), String> {
    let source = r"
pub type sum Failure { Wire(str); Context(str, str); Restricted(1..10) }
pub fn wrap_error(result: !<int, str>) -> !<int, Failure> {
    result |> Result::map_error(\error -> Failure::Wire(error))
}
pub fn context(message: str, detail: str) -> Failure {
    let wrap: fn(str) -> Failure = \error -> Failure::Context(message, error)
    wrap(detail)
}
pub fn restricted(value: 1..10) -> Failure {
    let wrap: fn(1..10) -> Failure = \number -> Failure::Restricted(number)
    wrap(value)
}
";
    let mut report = run(source, &LintConfig::default())?;
    report
        .diagnostics
        .retain(|finding| finding.rule == "redundant_closure");
    let fixed = super::apply_safe_fixes(source, &report);
    assert_eq!(
        fixed,
        source.replace(r"\error -> Failure::Wire(error)", "Failure::Wire")
    );
    let second = run(&fixed, &LintConfig::default())?;
    assert!(
        !second
            .diagnostics
            .iter()
            .any(|finding| finding.rule == "redundant_closure")
    );
    Ok(())
}

#[test]
fn compound_assignment_fixes_do_not_introduce_bit_operators() -> Result<(), String> {
    let source = r"
pub fn update(value: int, mask: int) -> int {
    var flags = value
    flags = macro(bits { integer or {flags} {mask} })
    flags = flags + 1
    flags
}
";
    let mut report = run(source, &LintConfig::default())?;
    report
        .diagnostics
        .retain(|finding| finding.rule == "prefer_compound_assign");
    assert_eq!(report.diagnostics.len(), 1, "{report:?}");
    let fixed = super::apply_safe_fixes(source, &report);
    assert_eq!(fixed, source.replace("flags = flags + 1", "flags += 1"));
    Ok(())
}
