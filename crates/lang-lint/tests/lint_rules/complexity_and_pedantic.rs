use std::path::PathBuf;

use lang_lint::{LintConfig, LintLevel};
use lang_source::span::FileId;

use super::{apply_safe_fixes, run};

#[test]
fn deep_nesting_reports_once_per_offending_subtree_with_peak_depth() -> Result<(), String> {
    let src = concat!(
        "pub fn deeply_nested(a: bool, b: bool, c: bool, d: bool, e: bool, f: bool) -> int {\n",
        "    if a {\n",
        "        if b {\n",
        "            if c {\n",
        "                if d {\n",
        "                    if e {\n",
        "                        if f {\n",
        "                            return 1\n",
        "                        }\n",
        "                    }\n",
        "                }\n",
        "            }\n",
        "        }\n",
        "    }\n",
        "    0\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let deep: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "deep_nesting")
        .collect();
    assert_eq!(
        deep.len(),
        1,
        "deep_nesting must not cascade inside the same offending subtree: {deep:?}"
    );
    assert!(
        deep[0].message.contains("depth 5 exceeds max 4")
            && deep[0].message.contains("peak depth 6"),
        "expected depth 5 + peak depth 6 message, got: {}",
        deep[0].message
    );
    Ok(())
}

#[test]
fn redundant_else_after_diverge_fires_fixes_and_exempts_recur_tail() -> Result<(), String> {
    let src = concat!(
        "pub fn early(x: int) -> int {\n",
        "    if x < 0 {\n",
        "        return 0\n",
        "    } else {\n",
        "        let y = x + 1\n",
        "        y * 2\n",
        "    }\n",
        "}\n",
        "\n",
        "pub fn sum_to(n: int) -> int {\n",
        "    loop 0 as i, 0 as acc {\n",
        "        if i < n {\n",
        "            recur(i + 1, acc + i)\n",
        "        } else {\n",
        "            acc\n",
        "        }\n",
        "    }\n",
        "}\n",
        "\n",
        "pub fn collision_no_safe_fix(x: int) -> int {\n",
        "    let y = 10\n",
        "    if x < 0 {\n",
        "        return y\n",
        "    } else {\n",
        "        let y = x + 1\n",
        "        y\n",
        "    }\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "redundant_else_after_diverge")
        .collect();
    assert_eq!(
        hits.len(),
        2,
        "expected early + collision_no_safe_fix (exempting sum_to recur tail), got: {hits:?}"
    );
    assert_eq!(hits[0].fixes.len(), 1, "first finding should have Safe fix");
    assert_eq!(hits[0].fixes[0].safety, lang_source::fix::FixSafety::Safe);
    assert!(
        hits[1].fixes.is_empty(),
        "E0203 same-scope binding collision must skip Safe fix: {:?}",
        hits[1].fixes
    );
    // Applying the safe fix produces valid, warning-free code for `early`.
    let fixed = apply_safe_fixes(src, &report);
    let recheck = run(&fixed, &LintConfig::default())?;
    let remaining: Vec<_> = recheck
        .diagnostics
        .iter()
        .filter(|d| d.rule == "redundant_else_after_diverge")
        .collect();
    assert_eq!(remaining.len(), 1, "only collision case should remain");
    Ok(())
}

#[test]
fn invert_if_to_early_exit_respects_f64_nan_safety() -> Result<(), String> {
    let src = concat!(
        "pub fn int_branch(x: int) -> int {\n",
        "    if x > 0 {\n",
        "        let a = x + 1\n",
        "        let b = a * 2\n",
        "        let c = b + 3\n",
        "        let d = c * 4\n",
        "        let e = d + 5\n",
        "        e\n",
        "    } else {\n",
        "        return 0\n",
        "    }\n",
        "}\n",
        "\n",
        "pub fn float_branch(x: f64) -> f64 {\n",
        "    if x > 0.0 {\n",
        "        let a = x + 1.0\n",
        "        let b = a * 2.0\n",
        "        let c = b + 3.0\n",
        "        let d = c * 4.0\n",
        "        let e = d + 5.0\n",
        "        e\n",
        "    } else {\n",
        "        return 0.0\n",
        "    }\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "invert_if_to_early_exit")
        .collect();
    assert_eq!(hits.len(), 2, "got: {hits:?}");
    assert_eq!(hits[0].fixes.len(), 1);
    assert_eq!(hits[0].fixes[0].safety, lang_source::fix::FixSafety::Safe);
    assert!(
        hits[0].fixes[0].edits[0].replacement.contains("if x <= 0"),
        "int comparison should flip to <=: {}",
        hits[0].fixes[0].edits[0].replacement
    );
    assert_eq!(hits[1].fixes.len(), 1);
    assert_eq!(
        hits[1].fixes[0].safety,
        lang_source::fix::FixSafety::Assist,
        "f64 comparison must NOT flip operator due to NaN semantics"
    );
    assert!(
        hits[1].fixes[0].edits[0]
            .replacement
            .contains("if !(x > 0.0)"),
        "f64 assist fix must use !(x > 0.0), got: {}",
        hits[1].fixes[0].edits[0].replacement
    );
    Ok(())
}

#[test]
fn prefer_let_else_handles_recur_tail_and_collapsible_if_let() -> Result<(), String> {
    let src = concat!(
        "pub fn loop_opt(opt: ?int) -> int {\n",
        "    loop 0 as acc {\n",
        "        if let Some(x) = opt {\n",
        "            if acc < 10 {\n",
        "                recur(acc + x)\n",
        "            }\n",
        "            acc\n",
        "        } else {\n",
        "            return acc\n",
        "        }\n",
        "    }\n",
        "}\n",
        "\n",
        "pub fn chain_it(a: bool, opt: ?int) -> int {\n",
        "    var res = 0\n",
        "    if a {\n",
        "        if let Some(v) = opt {\n",
        "            res = v\n",
        "        }\n",
        "    }\n",
        "    res\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let let_else: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "prefer_let_else")
        .collect();
    assert_eq!(
        let_else.len(),
        1,
        "expected prefer_let_else on recur tail: {let_else:?}"
    );
    assert_eq!(let_else[0].fixes.len(), 1);
    assert_eq!(
        let_else[0].fixes[0].safety,
        lang_source::fix::FixSafety::Safe
    );

    let c_if_let: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "collapsible_if_let")
        .collect();
    assert_eq!(
        c_if_let.len(),
        1,
        "expected collapsible_if_let: {c_if_let:?}"
    );
    assert_eq!(c_if_let[0].fixes.len(), 1);
    assert_eq!(
        c_if_let[0].fixes[0].safety,
        lang_source::fix::FixSafety::Safe
    );
    assert!(
        c_if_let[0].fixes[0].edits[0]
            .replacement
            .contains("if a && let Some(v) = opt"),
        "unexpected fix: {}",
        c_if_let[0].fixes[0].edits[0].replacement
    );
    Ok(())
}

#[test]
fn prefer_in_range_and_redundant_bounds_check_and_manual_result_combinator() -> Result<(), String> {
    let src = concat!(
        "pub fn checks(x: int, n: int) -> bool {\n",
        "    let r1 = x >= 0 && x < n\n",
        "    let r2 = x >= 1 && x <= 10\n",
        "    r1 && r2\n",
        "}\n",
        "\n",
        "pub fn proved_check(n |> Nat) -> int {\n",
        "    let m = n * 2\n",
        "    if m >= 0 {\n",
        "        m\n",
        "    } else {\n",
        "        0\n",
        "    }\n",
        "}\n",
        "\n",
        "pub fn map_res(r: !<int, str>) -> !<int, str> {\n",
        "    match r {\n",
        "        Ok(v) -> Ok(v + 1)\n",
        "        Err(e) -> Err(e)\n",
        "    }\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let rules_of = |name: &str| {
        report
            .diagnostics
            .iter()
            .filter(|d| d.rule == name)
            .collect::<Vec<_>>()
    };
    assert_eq!(rules_of("prefer_in_range").len(), 2);
    assert_eq!(rules_of("redundant_bounds_check").len(), 1);
    assert_eq!(rules_of("manual_result_combinator").len(), 1);
    assert_eq!(
        rules_of("manual_result_combinator")[0].fixes[0].safety,
        lang_source::fix::FixSafety::Assist
    );

    let fixed = apply_safe_fixes(src, &report);
    assert!(fixed.contains("in(x, 0..n)"), "got:\n{fixed}");
    assert!(fixed.contains("in(x, 1..=10)"), "got:\n{fixed}");
    Ok(())
}

#[test]
fn string_concat_in_loop_detects_recur_accumulator_and_recommends_builder() -> Result<(), String> {
    let src = concat!(
        "pub fn join_n(n: int) -> str {\n",
        "    loop 0 as i, \"\" as acc {\n",
        "        if i < n {\n",
        "            recur(i + 1, \"{acc}a\")\n",
        "        } else {\n",
        "            acc\n",
        "        }\n",
        "    }\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "string_concat_in_loop")
        .collect();
    assert_eq!(hits.len(), 1, "expected recur string concat hit: {hits:?}");
    assert!(
        hits[0]
            .help
            .iter()
            .any(|h| h.contains("String::Builder::create()") && h.contains("String::Builder::push")),
        "help should mention String::Builder::create()/String::Builder::push, got: {:?}",
        hits[0].help
    );
    Ok(())
}

#[test]
fn pedantic_rules_fire_only_when_enabled_with_compact_notes() -> Result<(), String> {
    let mut long_arm = String::from("pub fn big(a: ?int, b: ?int, c: bool) -> int {\n");
    long_arm.push_str("    let pair = match a {\n");
    long_arm.push_str("        Some(x) -> match b {\n");
    long_arm.push_str("            Some(y) -> x + y\n");
    long_arm.push_str("            None -> x\n");
    long_arm.push_str("        }\n");
    long_arm.push_str("        None -> 0\n");
    long_arm.push_str("    }\n");
    long_arm.push_str("    match a {\n");
    long_arm.push_str("        Some(v) -> {\n");
    for idx in 0..32 {
        long_arm.push_str(&format!("            let t{idx} = v + {idx}\n"));
    }
    long_arm.push_str("            if c && (pair > 0 || v > 1) {\n");
    long_arm.push_str("                t31 + pair\n");
    long_arm.push_str("            } else {\n");
    long_arm.push_str("                t0\n");
    long_arm.push_str("            }\n");
    long_arm.push_str("        }\n");
    long_arm.push_str("        None -> pair\n");
    long_arm.push_str("    }\n");
    long_arm.push_str("}\n");

    // Off by default.
    let default_rep = run(&long_arm, &LintConfig::default())?;
    assert!(
        !default_rep.diagnostics.iter().any(|d| matches!(
            d.rule.as_str(),
            "large_match_arm" | "nested_match_to_tuple" | "cognitive_complexity"
        )),
        "pedantic rules must be Allow by default"
    );

    // Enabled via CliTarget::Pedantic with low cognitive complexity threshold.
    let mut cfg = LintConfig::default();
    cfg.cli_overrides
        .push(LintConfig::parse_cli_override(LintLevel::Warn, "pedantic")?);
    cfg.options.max_cognitive_complexity = 3;
    let strict_rep = run(&long_arm, &cfg)?;
    let has = |r: &str| strict_rep.diagnostics.iter().any(|d| d.rule == r);
    assert!(has("large_match_arm"), "expected large_match_arm");
    assert!(
        has("nested_match_to_tuple"),
        "expected nested_match_to_tuple"
    );
    let cc = strict_rep
        .diagnostics
        .iter()
        .find(|d| d.rule == "cognitive_complexity")
        .expect("expected cognitive_complexity");
    assert!(!cc.notes.is_empty(), "expected Top-3 hotspot notes");
    let mut sm = lang_source::span::SourceMap::default();
    let _ = sm.add_with_id(
        FileId(1),
        PathBuf::from("pkg/test.ril"),
        long_arm.as_bytes(),
    );
    let compact = cc.to_compact_line(&sm);
    assert!(
        compact.contains("warn[cognitive_complexity]")
            && compact.contains("| note: hotspot at line"),
        "unexpected compact line: {compact}"
    );
    Ok(())
}

#[test]
fn too_many_arguments_routes_single_caller_private_helpers_to_where() -> Result<(), String> {
    let src = concat!(
        "fn step(a: int, b: int, c: int, d: int, e: int, f: int) -> int {\n",
        "    a + b + c + d + e + f\n",
        "}\n",
        "pub fn driver(x: int) -> int {\n",
        "    step(x, 1, 2, 3, 4, 5)\n",
        "}\n",
        "pub fn wide_pub(a: int, b: int, c: int, d: int, e: int, f: int) -> int {\n",
        "    a + b + c + d + e + f\n",
        "}\n",
        "pub fn with_wide_where(x: int) -> int {\n",
        "    inner(x, 1, 2, 3, 4, 5)\n",
        "where\n",
        "    fn inner(a: int, b: int, c: int, d: int, e: int, f: int) -> int {\n",
        "        a + b + c + d + e + f\n",
        "    }\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "too_many_arguments")
        .collect();
    assert_eq!(
        hits.len(),
        3,
        "expected 3 too_many_arguments hits, got: {hits:?}"
    );

    let step_hit = hits
        .iter()
        .find(|d| d.message.contains("`step`"))
        .expect("missing step hit");
    assert!(
        step_hit
            .help
            .iter()
            .any(|h| h.contains("`driver`'s `where` block") && h.contains("&up(...)")),
        "single-caller private helper should route to caller's where block: {:?}",
        step_hit.help
    );

    let pub_hit = hits
        .iter()
        .find(|d| d.message.contains("`wide_pub`"))
        .expect("missing wide_pub hit");
    assert!(
        pub_hit
            .help
            .iter()
            .any(|h| h.contains("cohesive domain record") && !h.contains("`where` block")),
        "pub function should recommend cohesive domain record: {:?}",
        pub_hit.help
    );

    let where_hit = hits
        .iter()
        .find(|d| d.message.contains("`inner`"))
        .expect("missing inner hit");
    assert!(
        where_hit
            .help
            .iter()
            .any(|h| h.contains("read outer immutable `let` bindings directly")),
        "where helper should suggest direct outer let / &up(...): {:?}",
        where_hit.help
    );
    Ok(())
}

#[test]
fn anti_pattern_static_type_and_refinement_lints() -> Result<(), String> {
    let src = concat!(
        "pub type nom Port(int) |> 1..=65535\n",
        "pub type nom GoodPort(1..=65535)\n",
        "pub type fn P1<n: int> -> bool { n >= 0 }\n",
        "pub type fn P2<n: int> -> bool { n <= 100 }\n",
        "pub type fn P3<n: int> -> bool { n != 50 }\n",
        "pub type fn P4<n: int> -> bool { n != 75 }\n",
        "pub type fn OkSecondOrder<x: int, f: type fn(type fn(int) -> bool) -> bool, p: type fn(int) -> bool> -> bool { f<p> && p<x> }\n",
        "pub type fn TooDeep<g: type fn(type fn(type fn(int) -> bool) -> bool) -> bool> -> bool { true }\n",
        "pub fn bad_inline_and_chain(\n",
        "    a: int |> in(\\n: int -> n > 0),\n",
        "    b: int |> P1 |> P2 |> P3 |> P4,\n",
        "    c: int |> P1 |> P2 |> P3,\n",
        ") -> int {\n",
        "    a + b + c\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let rules_of = |name: &str| {
        report
            .diagnostics
            .iter()
            .filter(|d| d.rule == name)
            .collect::<Vec<_>>()
    };
    assert_eq!(
        rules_of("redundant_nominal_invariant_syntax").len(),
        1,
        "expected 1 redundant_nominal_invariant_syntax: {:?}",
        report.diagnostics
    );
    assert_eq!(
        rules_of("excessive_higher_order_type_fn").len(),
        1,
        "expected 1 excessive_higher_order_type_fn: {:?}",
        report.diagnostics
    );
    assert_eq!(
        rules_of("redundant_inline_predicate").len(),
        1,
        "expected 1 redundant_inline_predicate: {:?}",
        report.diagnostics
    );
    assert_eq!(
        rules_of("complex_refinement_chain").len(),
        1,
        "expected 1 complex_refinement_chain: {:?}",
        report.diagnostics
    );
    let fixed = apply_safe_fixes(src, &report);
    assert!(
        fixed.contains("pub type nom Port(1..=65535)"),
        "got:\n{fixed}"
    );
    Ok(())
}

#[test]
fn redundant_where_param_flags_immutable_and_live_but_exempts_inner_recur_and_hof()
-> Result<(), String> {
    let src = concat!(
        "pub fn demo(limit: int, items: []int) -> new []int {\n",
        "    let mut out: []int = []\n",
        "    loop 0..len(items) as i {\n",
        "        let elem = items[i]\n",
        "        push_if_ok(limit, elem, mut out)\n",
        "        recur(i + 1)\n",
        "    }\n",
        "    let _ = Array::map(items, escaping_helper)\n",
        "    out\n",
        "where\n",
        "    mut fn push_if_ok(limit: int, val: int, mut out: []int) -> () {\n",
        "        if val < limit {\n",
        "            Array::push(mut out, val)\n",
        "        }\n",
        "    }\n",
        "    fn escaping_helper(x: int) -> int {\n",
        "        x + limit\n",
        "    }\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "redundant_where_param")
        .collect();
    // `limit` (immutable outer) and `mut out` (live outer) must both flag;
    // `val` (receives inner `recur` local `elem`) and `escaping_helper` must NOT flag.
    assert_eq!(
        hits.len(),
        2,
        "expected 2 redundant_where_param hits: {hits:?}"
    );
    assert!(
        hits.iter()
            .any(|d| d.message.contains("`limit`") && !d.fixes.is_empty()),
        "immutable same-name outer param should offer Assist fix: {hits:?}"
    );
    assert!(
        hits.iter()
            .any(|d| d.message.contains("`out`")
                && d.help.iter().any(|h| h.contains("&up(mut out)"))),
        "live outer param should suggest &up(mut out): {hits:?}"
    );
    Ok(())
}

#[test]
fn pedantic_oo_lints_cover_bundle_up_trampoline_and_shared_cluster() -> Result<(), String> {
    let src = concat!(
        "pub fn big_where() -> int {\n",
        "    let mut a: []int = []\n",
        "    let mut b: []int = []\n",
        "    let mut c: []int = []\n",
        "    let mut d: []int = []\n",
        "    step()\n",
        "    len(ref a) + len(ref b) + len(ref c) + len(ref d)\n",
        "where\n",
        "    mut fn step() &up(mut a, mut b, mut c, mut d) -> () {\n",
        "        Array::push(mut a, 1)\n",
        "        Array::push(mut b, 2)\n",
        "        Array::push(mut c, 3)\n",
        "        Array::push(mut d, 4)\n",
        "    }\n",
        "}\n",
        "\n",
        "mut fn leaf(mut xs: []int, mut ys: []str, tag: int) -> () {\n",
        "    Array::push(mut xs, tag)\n",
        "    Array::push(mut ys, \"ok\")\n",
        "}\n",
        "\n",
        "mut fn middle(mut xs: []int, mut ys: []str, tag: int) -> () {\n",
        "    leaf(mut xs, mut ys, tag)\n",
        "}\n",
        "\n",
        "pub fn entry() -> int {\n",
        "    let mut xs: []int = []\n",
        "    let mut ys: []str = []\n",
        "    middle(mut xs, mut ys, 1)\n",
        "    len(ref xs) + len(ref ys)\n",
        "}\n",
        "\n",
        "pub mut fn op_one(mut xs: []int, mut ys: []str) -> () {\n",
        "    Array::push(mut xs, 1)\n",
        "    Array::push(mut ys, \"a\")\n",
        "}\n",
        "\n",
        "pub mut fn op_two(mut xs: []int, mut ys: []str) -> () {\n",
        "    Array::push(mut xs, 2)\n",
        "    Array::push(mut ys, \"b\")\n",
        "}\n",
        "\n",
        "pub mut fn op_three(mut xs: []int, mut ys: []str) -> () {\n",
        "    Array::push(mut xs, 3)\n",
        "    Array::push(mut ys, \"c\")\n",
        "}\n",
        "\n",
        "fn value_leaf(a: int, b: int, c: int) -> int { a + b + c }\n",
        "fn value_wrapper(a: int, b: int, c: int) -> int { value_leaf(a, b, c) }\n",
        "pub fn use_value_wrapper() -> int { value_wrapper(1, 2, 3) }\n",
    );
    // `bundle_up_captures` and `parameter_trampoline` (live Writable forwarding) fire by default;
    // plain value-only wrappers are exempt; `shared_param_cluster` remains pedantic.
    let default_report = run(src, &LintConfig::default())?;
    for rule in ["bundle_up_captures", "parameter_trampoline"] {
        assert!(
            default_report.diagnostics.iter().any(|d| d.rule == rule),
            "default OO rule `{rule}` should fire under default config, got: {:?}",
            default_report.diagnostics
        );
    }
    assert!(
        !default_report
            .diagnostics
            .iter()
            .any(|d| d.rule == "parameter_trampoline" && d.message.contains("value_wrapper")),
        "plain value-only wrapper should not trigger parameter_trampoline: {:?}",
        default_report.diagnostics
    );
    assert!(
        !default_report
            .diagnostics
            .iter()
            .any(|d| d.rule == "shared_param_cluster"),
        "pedantic rule `shared_param_cluster` should not fire under default config"
    );

    let mut pedantic_cfg = LintConfig::default();
    pedantic_cfg
        .cli_overrides
        .push(LintConfig::parse_cli_override(LintLevel::Warn, "pedantic")?);
    let pedantic_report = run(src, &pedantic_cfg)?;
    for rule in [
        "bundle_up_captures",
        "parameter_trampoline",
        "shared_param_cluster",
    ] {
        assert!(
            pedantic_report.diagnostics.iter().any(|d| d.rule == rule),
            "expected pedantic rule `{rule}` to fire, got: {:?}",
            pedantic_report.diagnostics
        );
    }
    Ok(())
}

#[test]
fn too_many_arguments_exempts_record_constructors_and_tailors_live_state_help() -> Result<(), String>
{
    let src = concat!(
        "pub type BigRec = .{ a: int, b: int, c: int, d: int, e: int, f: int }\n",
        "pub fn make_rec(a: int, b: int, c: int, d: int, e: int, f: int) -> BigRec {\n",
        "    BigRec.{ a, b, c, d, e, f }\n",
        "}\n",
        "pub fn mutate_many(\n",
        "    mut a: []int,\n",
        "    mut b: []int,\n",
        "    c: int,\n",
        "    d: int,\n",
        "    e: int,\n",
        "    f: int,\n",
        ") -> int {\n",
        "    Array::push(mut a, c + d)\n",
        "    Array::push(mut b, e + f)\n",
        "    len(ref a) + len(ref b)\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "too_many_arguments")
        .collect();
    assert_eq!(
        hits.len(),
        1,
        "record constructor should be exempt: {hits:?}"
    );
    assert!(
        hits[0].message.contains("`mutate_many`")
            && hits[0].help.iter().any(|h| h.contains("Writable")),
        "expected tailored Writable state record help, got: {hits:?}"
    );
    Ok(())
}

#[test]
fn prefer_in_range_covers_contracts_and_preserves_endpoints() -> Result<(), String> {
    let source = r#"
pub fn prefix(data: []int, start: Nat, end: Nat) -> int
where start <= end && end <= Len<data> {
    end - start
}

pub fn read(data: []int, index: int) -> int
where 0 <= index && index < Len<data> {
    data[index]
}

pub fn outside(value: int, low: int, high: int) -> bool {
    high < value || value < low
}
"#;
    let report = run(source, &LintConfig::default())?;
    let ranges = report
        .diagnostics
        .iter()
        .filter(|entry| entry.rule == "prefer_in_range");
    assert_eq!(ranges.count(), 3, "{:?}", report.diagnostics);
    let fixed = apply_safe_fixes(source, &report);
    assert!(
        fixed.contains("where in(end, start..=Len<data>)"),
        "{fixed}"
    );
    assert!(fixed.contains("where in(index, 0..Len<data>)"), "{fixed}");
    assert!(fixed.contains("!in(value, low..=high)"), "{fixed}");
    let repeated = run(&fixed, &LintConfig::default())?;
    assert_eq!(apply_safe_fixes(&fixed, &repeated), fixed);
    Ok(())
}

#[test]
fn prefer_in_range_avoids_observable_or_unordered_comparisons() -> Result<(), String> {
    let source = r#"
type Counter = .{ var value: int }
pub fn rejects_unknown_bound(value: int, high: fn() -> int) -> bool {
    value >= 0 && value < high()
}
pub fn rejects_repeated_calls(read: fn() -> int) -> bool {
    read() >= 0 && read() < 10
}
pub ref fn observes_live_field(ref counter: Counter) -> bool {
    counter.value >= 0 && counter.value < 10
}
pub fn keeps_comment(value: int) -> bool {
    value >= 0 && -- preserve the upper edge
        value < 10
}
pub fn unordered(value: f64) -> bool {
    value < 0.0 || value >= 1.0
}
pub fn preserves_groups(enabled: bool, value: int) -> bool {
    (enabled && value >= 0) && value < 10
}
"#;
    let report = run(source, &LintConfig::default())?;
    assert!(
        !report
            .diagnostics
            .iter()
            .any(|entry| entry.rule == "prefer_in_range"),
        "{:?}",
        report.diagnostics,
    );
    Ok(())
}
