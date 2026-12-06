use std::path::PathBuf;

use lang_lint::{LintConfig, LintLevel, lint_source};
use lang_source::span::{FileId, SourceFile};
use lang_syntax::parser::FileKind;

fn run(src: &str, config: &LintConfig) -> Result<lang_lint::LintReport, String> {
    let source = SourceFile::from_bytes(FileId(1), PathBuf::from("pkg/test.ril"), src.as_bytes())
        .map_err(|d| d.message)?;
    Ok(lint_source(&source, FileKind::Module, config))
}

#[test]
fn detects_unused_binding_and_respects_inline_allow_and_expect() -> Result<(), String> {
    let src = concat!(
        "pub fn demo() -> int {\n",
        "    let unused_a = 1\n",
        "    -- lint: allow(unused_binding) -- intentional\n",
        "    let unused_b = 2\n",
        "    -- lint: expect(unused_binding)\n",
        "    let unused_c = 3\n",
        "    42\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let rules: Vec<&str> = report.diagnostics.iter().map(|d| d.rule.as_str()).collect();
    assert_eq!(rules, vec!["unused_binding"]);
    Ok(())
}

#[test]
fn cannot_suppress_compiler_error_code_and_reports_unfulfilled_expect() -> Result<(), String> {
    let src = concat!(
        "--! lint: allow(E0527)\n",
        "pub fn f() -> int {\n",
        "    -- lint: expect(unused_binding)\n",
        "    let x = 1\n",
        "    x\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let rules: Vec<&str> = report.diagnostics.iter().map(|d| d.rule.as_str()).collect();
    assert!(rules.contains(&"cannot_suppress_error"), "got: {rules:?}");
    assert!(rules.contains(&"unfulfilled_expect"), "got: {rules:?}");
    assert!(report.has_denied());
    Ok(())
}

#[test]
fn f64_nan_self_comparison_is_exempt_while_int_flags() -> Result<(), String> {
    let src = concat!(
        "pub fn check(x: f64, n: int) -> (bool, bool) {\n",
        "    (x != x, n == n)\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let self_cmps: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "self_comparison")
        .collect();
    assert_eq!(
        self_cmps.len(),
        1,
        "only int self comparison should fire: {self_cmps:?}"
    );
    Ok(())
}

#[test]
fn phantom_generic_on_opaque_type_is_exempt_while_alias_flags() -> Result<(), String> {
    let src = concat!(
        "pub opaque type Conn<State>(.{ fd: int })\n",
        "pub type UnusedAlias<T, U> = T\n",
    );
    let report = run(src, &LintConfig::default())?;
    let unused_gens: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "unused_generic_param")
        .collect();
    assert_eq!(
        unused_gens.len(),
        1,
        "only alias generic U should fire: {unused_gens:?}"
    );
    Ok(())
}

#[test]
fn detects_redundant_clone_and_needless_return_and_exempts_with_ctl() -> Result<(), String> {
    let src = concat!(
        "eff Ask {\n",
        "    ctl get() -> int\n",
        "}\n",
        "pub fn f(xs: []int) -> []int {\n",
        "    let copy = clone(xs)\n",
        "    return copy\n",
        "}\n",
        "pub fn g() -> int {\n",
        "    with ctl Ask::get = \\k -> k(1)\n",
        "    return Ask::get()\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let rules: Vec<&str> = report.diagnostics.iter().map(|d| d.rule.as_str()).collect();
    assert!(rules.contains(&"redundant_clone"), "got: {rules:?}");
    let returns: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "needless_return")
        .collect();
    assert_eq!(
        returns.len(),
        1,
        "only f's return should fire, not g's with ctl return"
    );
    Ok(())
}

#[test]
fn closure_braces_before_pipeline_are_exempt() -> Result<(), String> {
    let mut cfg = LintConfig::default();
    cfg.rules
        .insert("unnecessary_closure_braces".to_owned(), LintLevel::Warn);
    let src = concat!(
        "pub fn run(xs: []int) -> []int {\n",
        "    let f = \\x: int -> { x + 1 }\n",
        "    let _ = f(1)\n",
        "    xs |> Array::map \\x -> { x * 2 } |> Array::filter \\x -> x > 0\n",
        "}\n",
    );
    let report = run(src, &cfg)?;
    let brace_lints: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "unnecessary_closure_braces")
        .collect();
    assert_eq!(
        brace_lints.len(),
        1,
        "only standalone closure should fire, not closure before |>: {brace_lints:?}"
    );
    Ok(())
}

#[test]
fn proof_placement_signature_mode_checks_param_and_lightweight_exit() -> Result<(), String> {
    let src = concat!(
        "pub type Span = .{ lo: int, hi: int }\n",
        "pub fn bad_where_param(x: int) -> int\n",
        "where\n",
        "    Positive<x>\n",
        "{\n",
        "    100 / x\n",
        "}\n",
        "pub fn ok_where_exit(mut xs: []int, v: int) -> ()\n",
        "where\n",
        "    -> NonEmpty<xs>\n",
        "{\n",
        "    Array::push(mut xs, v)\n",
        "}\n",
        "pub fn ok_multi_where_exit(mut xs: []int, mut ys: []int, v: int) -> ()\n",
        "where\n",
        "    -> NonEmpty<xs>\n",
        "    -> NonEmpty<ys>\n",
        "{\n",
        "    Array::push(mut xs, v)\n",
        "    Array::push(mut ys, v)\n",
        "}\n",
        "pub fn ok_member_where(s: Span) -> int\n",
        "where\n",
        "    Positive<s.lo>\n",
        "{\n",
        "    100 / s.lo\n",
        "}\n",
        "pub fn ok_env_where(xs: []int |> NonEmpty) -> int {\n",
        "    read_first()\n",
        "where\n",
        "    fn read_first() -> int\n",
        "    where\n",
        "        NonEmpty<xs>\n",
        "    {\n",
        "        xs[0]\n",
        "    }\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "proof_placement")
        .collect();
    assert_eq!(
        hits.len(),
        1,
        "expected bad_where_param to trigger proof_placement: {hits:?}"
    );
    Ok(())
}

#[test]
fn proof_placement_where_multi_and_any_modes() -> Result<(), String> {
    let src = concat!(
        "pub fn single_param_ok(x |> Positive) -> int {\n",
        "    100 / x\n",
        "}\n",
        "pub fn multi_param_inline(m: [str: int], k |> In<m>) -> int {\n",
        "    m[k]\n",
        "}\n",
        "pub fn multi_param_where(m: [str: int], k: str) -> int\n",
        "where\n",
        "    In<k, m>\n",
        "{\n",
        "    m[k]\n",
        "}\n",
        "pub fn exit_where(mut m: [str: int], k: str) -> ()\n",
        "where\n",
        "    -> In<k, m>\n",
        "{\n",
        "    m[k] = 1\n",
        "}\n",
    );
    let mut cfg = LintConfig::default();
    cfg.options.proof_placement = lang_lint::ProofPlacement::WhereMulti;
    let report = run(src, &cfg)?;
    let hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "proof_placement")
        .collect();
    assert_eq!(
        hits.len(),
        1,
        "where_multi should flag multi_param_inline only: {hits:?}"
    );

    let mut any_cfg = LintConfig::default();
    any_cfg.options.proof_placement = lang_lint::ProofPlacement::Any;
    let any_report = run(src, &any_cfg)?;
    let any_hits: Vec<_> = any_report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "proof_placement")
        .collect();
    assert!(
        any_hits.is_empty(),
        "any mode should emit zero proof_placement warnings: {any_hits:?}"
    );
    Ok(())
}

#[test]
fn generic_orderable_self_equality_is_exempt_while_ordering_flags() -> Result<(), String> {
    let src = concat!(
        "pub fn cmp<T: Orderable>(a: T) -> (bool, bool) {\n",
        "    (a == a, a < a)\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let self_cmps: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "self_comparison")
        .collect();
    assert_eq!(
        self_cmps.len(),
        1,
        "only `a < a` should fire on generic Orderable: {self_cmps:?}"
    );
    Ok(())
}

#[test]
fn duplicate_import_module_distinguishes_module_and_member_imports() -> Result<(), String> {
    let ok_src = concat!(
        "pub use std/set\n",
        "pub use std/set::Set\n",
        "pub fn empty() -> new Set<int> { Set::new() }\n",
    );
    let ok_report = run(ok_src, &LintConfig::default())?;
    let ok_dups: Vec<_> = ok_report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "duplicate_import_module")
        .collect();
    assert!(
        ok_dups.is_empty(),
        "module + item import from same module should be allowed: {ok_dups:?}"
    );

    let dup_items_src = concat!(
        "use std/math::sin\n",
        "use std/math::cos\n",
        "pub fn f(x: f64) -> f64 { sin(x) + cos(x) }\n",
    );
    let dup_items_report = run(dup_items_src, &LintConfig::default())?;
    let dup_items: Vec<_> = dup_items_report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "duplicate_import_module")
        .collect();
    assert_eq!(
        dup_items.len(),
        1,
        "two member imports from same module should still fire: {dup_items:?}"
    );
    Ok(())
}

#[test]
fn meta_param_redundant_proof_base_type_flags_variant_of_but_not_key_of() -> Result<(), String> {
    let src = concat!(
        "pub meta fn bad_variant<T |> Meta::SumTarget>(meta tag: str |> Meta::SumTagOf<T>) -> str {\n",
        "    tag\n",
        "}\n",
        "pub meta fn ok_key<T |> Meta::NominalRecordTarget>(meta key: str |> Meta::KeyOf<T>) -> str {\n",
        "    key\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "redundant_proof_base_type")
        .collect();
    assert_eq!(
        hits.len(),
        1,
        "only `meta tag: str |> Meta::SumTagOf<T>` should flag: {hits:?}"
    );
    Ok(())
}

#[test]
fn redundant_proof_base_type_covers_let_generics_and_type_fn() -> Result<(), String> {
    let src = concat!(
        "pub type PositivePair = \\n: int |> Positive -> n > 0\n",
        "pub fn demo<cap: int |> Positive>() -> int {\n",
        "    let x: int |> Nat = cap\n",
        "    x\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "redundant_proof_base_type")
        .collect();
    assert_eq!(
        hits.len(),
        3,
        "expected type-fn param, generic param, and let binding to flag: {hits:?}"
    );
    Ok(())
}

#[test]
fn redundant_clone_exempts_live_mut_binding_via_clone() -> Result<(), String> {
    let src = concat!(
        "pub fn snap_from_mut() -> []int {\n",
        "    let mut xs: []int = [1, 2]\n",
        "    let snap = clone(ref xs)\n",
        "    Array::push(mut xs, 3)\n",
        "    snap\n",
        "}\n",
        "pub fn snap_from_plain(xs: []int) -> []int {\n",
        "    let snap = clone(xs)\n",
        "    snap\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let clones: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "redundant_clone")
        .collect();
    assert_eq!(
        clones.len(),
        1,
        "only cloning plain immutable snapshot should flag: {clones:?}"
    );
    Ok(())
}

#[test]
fn non_canonical_fallible_type_ignores_shadowed_option() -> Result<(), String> {
    let src = concat!(
        "pub type Option<T>(T)\n",
        "pub fn wrap(x: int) -> Option<int> { Option::(x) }\n",
    );
    let mut cfg = LintConfig::default();
    cfg.rules
        .insert("non_canonical_fallible_type".to_owned(), LintLevel::Warn);
    let report = run(src, &cfg)?;
    let hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "non_canonical_fallible_type")
        .collect();
    assert!(
        hits.is_empty(),
        "shadowed user Option<T> must not trigger non_canonical_fallible_type: {hits:?}"
    );
    Ok(())
}

#[test]
fn all_stdlib_modules_pass_default_lints() -> Result<(), String> {
    let std_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../std");
    let mut sources = lang_source::span::SourceMap::default();
    let mut hir_files = Vec::new();
    let mut targets = std::collections::BTreeSet::new();
    let mut entry = None;
    for (stem, _) in lang_hir::stdlib_module_specs() {
        let disk = std_dir.join(format!("{stem}.ril"));
        let bytes = std::fs::read(&disk).map_err(|e| format!("{}: {e}", disk.display()))?;
        let logical = PathBuf::from(format!("std/{stem}.ril"));
        let id = FileId::from_path(&logical);
        if stem == "prelude" {
            entry = Some(id);
        }
        let id = sources
            .add_with_id(id, logical, &bytes)
            .map_err(|d| d.message)?;
        let source = sources
            .get(id)
            .ok_or_else(|| format!("missing stdlib source {stem}"))?
            .clone();
        let lexed = lang_syntax::lexer::lex_with_recovery(&source);
        assert!(
            lexed.diagnostics.is_empty(),
            "lex diagnostics in std/{stem}.ril: {:?}",
            lexed.diagnostics
        );
        let parsed =
            lang_syntax::parser::parse_with_recovery(&source, &lexed.tokens, FileKind::Module);
        assert!(
            parsed.diagnostics.is_empty(),
            "parse diagnostics in std/{stem}.ril: {:?}",
            parsed.diagnostics
        );
        hir_files.push(lang_hir::File::new(
            source,
            FileKind::Module,
            parsed.ast,
            lexed.tokens,
        ));
        targets.insert(id);
    }
    let entry = entry.ok_or("missing std/prelude.ril")?;
    let hir =
        lang_hir::lower(hir_files, entry).map_err(|diags| format!("hir failed: {diags:?}"))?;
    let typed =
        lang_sema::ty::check(hir, None).map_err(|diags| format!("type failed: {diags:?}"))?;
    let analysis =
        lang_sema::access::check(&typed).map_err(|diags| format!("access failed: {diags:?}"))?;
    let report = lang_lint::run_partial(
        &sources,
        &targets,
        Some(&typed),
        Some(&analysis),
        &LintConfig::default(),
    );
    assert!(
        report.diagnostics.is_empty(),
        "stdlib must satisfy default lint rules with zero diagnostics, got: {:#?}",
        report.diagnostics
    );
    Ok(())
}

#[test]
fn recur_lint_rules_cover_all_four_checks_without_false_positives() -> Result<(), String> {
    let src = concat!(
        "pub fn missing_recur(n: int) -> () {\n",
        "    let mut out: []int = []\n",
        "    recur 0 as i {\n",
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
        "    recur 0 as a, 0 as b {\n",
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
        "    recur 0 as i {\n",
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
        "    recur 0 as i {\n",
        "        i + 1\n",
        "    }\n",
        "}\n",
        "pub fn invariant_slot(n: int) -> int {\n",
        "    recur 0 as i, 42 as k {\n",
        "        if i < n {\n",
        "            recur(i + 1, k)\n",
        "        } else {\n",
        "            k\n",
        "        }\n",
        "    }\n",
        "}\n",
        "pub fn arg_dup_swap(n: int) -> int {\n",
        "    recur n as a, 1 as b {\n",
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
        "meta let max_size = 10\n",
        "pub linear type Token\n",
        "pub fn consume_token(t: Token) -> () {\n",
        "    let Token = t\n",
        "}\n",
        "pub fn checks(flag: bool) -> int {\n",
        "    let badCamel = max_size\n",
        "    let () = ()\n",
        "    let s: HTTPServer = .{ port: badCamel }\n",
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
        3,
        "expected 3 naming_convention warnings (HTTPServer, max_size, badCamel), got: {rules:?}"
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
        "pub fn ok_detach_opt(x: ?int) -> new ?int {\n",
        "    match x {\n",
        "        Some(v) -> Some(v)\n",
        "        None -> None\n",
        "    }\n",
        "}\n",
        "pub fn ok_detach_res(r: !<int, str>) -> new !<int, str> {\n",
        "    match r {\n",
        "        Ok(v) -> Ok(v)\n",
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
fn manual_question_mark_and_prefer_let_else_cover_variants_without_duplicates() -> Result<(), String>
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
        .filter(|d| d.rule == "manual_question_mark")
        .collect();
    assert_eq!(
        mqm.len(),
        5,
        "expected 5 manual_question_mark hits (2 unit-ok, 1 res-reversed, 2 opt-in-opt; none on None->Err), got: {mqm:?}"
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
        "        Some(v) -> Some(v + r?)\n",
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
        "    k |> In<m>,\n",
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
        "    let mut ms: Set<int> = Set::empty<int>()\n",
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
        "    recur 0..len(xs) as i..n, 0 as sum {\n",
        "        if i < n {\n",
        "            recur((i + 1)..n, sum + xs[i])\n",
        "        } else {\n",
        "            sum\n",
        "        }\n",
        "    }\n",
        "}\n",
        "pub fn ok_binary_search(xs: []int, target: int) -> ?int {\n",
        "    recur 0..len(xs) as lo..hi {\n",
        "        if lo < hi {\n",
        "            let mid = lo + (hi - lo) / 2\n",
        "            match {\n",
        "                xs[mid] == target -> Some(mid)\n",
        "                xs[mid] < target -> recur((mid + 1)..hi)\n",
        "                _ -> recur(lo..mid)\n",
        "            }\n",
        "        } else {\n",
        "            None\n",
        "        }\n",
        "    }\n",
        "}\n",
        "pub fn ok_compound_guard(xs: []int, limit: int) -> int {\n",
        "    recur 0..limit as i..n, 0 as acc {\n",
        "        if i < n && i < len(xs) {\n",
        "            recur((i + 1)..n, acc + xs[i])\n",
        "        } else {\n",
        "            acc\n",
        "        }\n",
        "    }\n",
        "}\n",
        "pub fn ok_end_used_in_body(xs: []int) -> int {\n",
        "    recur 0..len(xs) as i..n, 0 as acc {\n",
        "        if i < n {\n",
        "            let rev = n - 1 - i\n",
        "            recur((i + 1)..n, acc + xs[rev])\n",
        "        } else {\n",
        "            acc\n",
        "        }\n",
        "    }\n",
        "}\n",
        "pub fn ok_end_used_in_invariant(xs: []int) -> int {\n",
        "    recur 0..len(xs) as i..n, 0 as acc\n",
        "    where\n",
        "        (n == Len<xs>)\n",
        "    {\n",
        "        if i < n {\n",
        "            recur((i + 1)..n, acc + xs[i])\n",
        "        } else {\n",
        "            acc\n",
        "        }\n",
        "    }\n",
        "}\n",
        "pub fn partial_update_cases(n: int) -> int {\n",
        "    let bad = recur 0 as a, 0 as b, 0 as c {\n",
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
        "    let ok_named = recur 0 as a, 0 as b, 0 as c {\n",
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
        "    recur 0..len(src) as i {\n",
        "        Array::push(mut a, src[i])\n",
        "        recur(i + 1)\n",
        "    }\n",
        "    let mut b: []int = []\n",
        "    recur 0..len(src) as i..n {\n",
        "        if i < n {\n",
        "            Array::push(mut b, src[i])\n",
        "            recur((i + 1)..n)\n",
        "        }\n",
        "    }\n",
        "    let mut c: []int = []\n",
        "    if k >= 0 && k <= len(src) {\n",
        "        recur 0..k as i {\n",
        "            Array::push(mut c, src[i])\n",
        "            recur(i + 1)\n",
        "        }\n",
        "    }\n",
        "    let mut d: []int = []\n",
        "    recur 0..len(src) as i {\n",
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

fn apply_safe_fixes(src: &str, report: &lang_lint::LintReport) -> String {
    let mut edits: Vec<(usize, usize, String)> = report
        .diagnostics
        .iter()
        .flat_map(|d| d.fixes.iter())
        .filter(|f| f.safety == lang_source::fix::FixSafety::Safe)
        .flat_map(|f| f.edits.iter())
        .map(|e| (e.span.start, e.span.end, e.replacement.clone()))
        .collect();
    edits.sort_by_key(|b| std::cmp::Reverse(b.0));
    let mut out = src.to_owned();
    for (start, end, repl) in edits {
        out.replace_range(start..end, &repl);
    }
    out
}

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
        "    recur 0 as i, 0 as acc {\n",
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
        "    recur 0 as acc {\n",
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
        "    recur 0 as i, \"\" as acc {\n",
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
            .any(|h| h.contains("String::builder()") && h.contains("String::push")),
        "help should mention String::builder()/String::push, got: {:?}",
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
        "pub type Port(int) |> 1..=65535\n",
        "pub type GoodPort(1..=65535)\n",
        "pub type P1 = \\n: int -> n >= 0\n",
        "pub type P2 = \\n: int -> n <= 100\n",
        "pub type P3 = \\n: int -> n != 50\n",
        "pub type P4 = \\n: int -> n != 75\n",
        "pub type OkSecondOrder = \\x: int, f: type(type(int) -> bool) -> bool, p: type(int) -> bool -> f<p> && p<x>\n",
        "pub type TooDeep = \\g: type(type(type(int) -> bool) -> bool) -> bool -> true\n",
        "pub fn bad_inline_and_chain(\n",
        "    a: int |> In<(\\n: int -> n > 0)>,\n",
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
    assert!(fixed.contains("pub type Port(1..=65535)"), "got:\n{fixed}");
    Ok(())
}

#[test]
fn redundant_where_param_flags_immutable_and_live_but_exempts_inner_recur_and_hof()
-> Result<(), String> {
    let src = concat!(
        "pub fn demo(limit: int, items: []int) -> new []int {\n",
        "    let mut out: []int = []\n",
        "    recur 0..len(items) as i {\n",
        "        let elem = items[i]\n",
        "        push_if_ok(limit, elem, mut out)\n",
        "        recur(i + 1)\n",
        "    }\n",
        "    let _ = Array::map(items, escaping_helper)\n",
        "    out\n",
        "where\n",
        "    fn push_if_ok(limit: int, val: int, mut out: []int) -> () {\n",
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
        "    fn step() &up(mut a, mut b, mut c, mut d) -> () {\n",
        "        Array::push(mut a, 1)\n",
        "        Array::push(mut b, 2)\n",
        "        Array::push(mut c, 3)\n",
        "        Array::push(mut d, 4)\n",
        "    }\n",
        "}\n",
        "\n",
        "fn leaf(mut xs: []int, mut ys: []str, tag: int) -> () {\n",
        "    Array::push(mut xs, tag)\n",
        "    Array::push(mut ys, \"ok\")\n",
        "}\n",
        "\n",
        "fn middle(mut xs: []int, mut ys: []str, tag: int) -> () {\n",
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
        "pub fn op_one(mut xs: []int, mut ys: []str) -> () {\n",
        "    Array::push(mut xs, 1)\n",
        "    Array::push(mut ys, \"a\")\n",
        "}\n",
        "\n",
        "pub fn op_two(mut xs: []int, mut ys: []str) -> () {\n",
        "    Array::push(mut xs, 2)\n",
        "    Array::push(mut ys, \"b\")\n",
        "}\n",
        "\n",
        "pub fn op_three(mut xs: []int, mut ys: []str) -> () {\n",
        "    Array::push(mut xs, 3)\n",
        "    Array::push(mut ys, \"c\")\n",
        "}\n",
        "\n",
        "fn value_leaf(a: int, b: int, c: int) -> int { a + b + c }\n",
        "fn value_wrapper(a: int, b: int, c: int) -> int { value_leaf(a, b, c) }\n",
        "pub fn use_value_wrapper() -> int { value_wrapper(1, 2, 3) }\n",
    );
    // `bundle_up_captures` and `parameter_trampoline` (live SharedObject forwarding) fire by default;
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
        "pub fn make_rec(a: int, b: int, c: int, d: int, e: int, f: int) -> new BigRec {\n",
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
            && hits[0].help.iter().any(|h| h.contains("SharedObject")),
        "expected tailored SharedObject state record help, got: {hits:?}"
    );
    Ok(())
}

#[test]
fn may_abort_is_deny_may_diverge_is_warn_and_both_require_reason_on_allow() -> Result<(), String> {
    // 1. Default enforcement:
    //    - recursion -> `may_abort` (Error/Deny) + `may_diverge` (Warning)
    //    - unbounded left shift -> `may_abort` (Error/Deny); proved `0..=64` shift -> clean
    //    - unproved `recur` -> `may_diverge` (Warning); bounded `recur` with heap alloc -> clean (no LoopAlloc!)
    //    - callers of annotated functions do NOT re-trigger `may_abort`/`may_diverge`
    let src = concat!(
        "pub fn bad_rec(n: int) -> int {\n",
        "    if n <= 0 { 0 } else { bad_rec(n - 1) }\n",
        "}\n",
        "\n",
        "pub fn bad_shift(x: int, k |> Nat) -> int {\n",
        "    x << k\n",
        "}\n",
        "\n",
        "pub fn ok_shift(x: int, k |> Between<0, 64>) -> int {\n",
        "    x << k\n",
        "}\n",
        "\n",
        "pub fn bad_loop(x: int) -> int {\n",
        "    recur x as v {\n",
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
        2,
        "expected 2 may_abort hits, got: {aborts:?}"
    );
    assert!(
        aborts.iter().all(|d| d.level == lang_lint::LintLevel::Deny),
        "may_abort must default to Deny: {aborts:?}"
    );
    assert_eq!(
        diverges.len(),
        2,
        "expected 2 may_diverge hits (bad_rec + bad_loop), got: {diverges:?}"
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
        "    if n <= 0 { 0 } else { bare_rec(n - 1) }\n",
        "}\n",
        "\n",
        "-- lint: allow(all)\n",
        "pub fn bare_all_loop(x: int) -> int {\n",
        "    recur x as v {\n",
        "        if v == 0 { 0 } else { recur(v + 1) }\n",
        "    }\n",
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
