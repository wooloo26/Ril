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
        "    fn read_first() &up(xs) -> int\n",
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
        "pub meta fn bad_variant<T |> Meta::SumTarget>(meta variant: str |> Meta::VariantOf<T>) -> str {\n",
        "    variant\n",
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
        "only `meta variant: str |> Meta::VariantOf<T>` should flag: {hits:?}"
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
        "            else -> ()\n",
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
