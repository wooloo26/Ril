use std::path::PathBuf;

use lang_lint::{LintConfig, LintLevel};
use lang_source::span::FileId;
use lang_syntax::parser::FileKind;

use super::run;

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
        "pub type(sub) nom Conn<State>(.{ fd: int })\n",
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
        "    fn get() @ctl -> int\n",
        "}\n",
        "pub fn f(xs: []int) -> []int {\n",
        "    let copy = clone(xs)\n",
        "    return copy\n",
        "}\n",
        "pub fn g() -> int {\n",
        "    with @ctl Ask::get = \\k -> Ctl::resume(k, 1)\n",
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
        "pub mut fn ok_where_exit(mut xs: []int, v: int) -> ()\n",
        "where\n",
        "    -> NonEmpty<xs>\n",
        "{\n",
        "    Array::push(mut xs, v)\n",
        "}\n",
        "pub mut fn ok_multi_where_exit(mut xs: []int, mut ys: []int, v: int) -> ()\n",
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
        "pub fn multi_param_inline(m: [str: int], k |> in(m)) -> int {\n",
        "    m[k]\n",
        "}\n",
        "pub fn multi_param_where(m: [str: int], k: str) -> int\n",
        "where\n",
        "    in(k, m)\n",
        "{\n",
        "    m[k]\n",
        "}\n",
        "pub mut fn exit_where(mut m: [str: int], k: str) -> ()\n",
        "where\n",
        "    -> in(k, m)\n",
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
        "pub meta fn bad_variant<T |> Meta::Sum>(meta tag: str |> Meta::SumTagOf<T>) -> str {\n",
        "    tag\n",
        "}\n",
        "pub meta fn ok_key<T |> Meta::NominalRecord>(meta key: str |> Meta::KeyOf<T>) -> str {\n",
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
        "pub type fn PositivePair<n: int |> Positive> -> bool { n > 0 }\n",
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
        "pub type nom Option<T>(T)\n",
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
    let std_src_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../std/src");
    let mut sources = lang_source::span::SourceMap::default();
    let mut hir_files = Vec::new();
    let mut targets = std::collections::BTreeSet::new();
    let mut entry = None;
    for (stem, _, vpath) in lang_hir::stdlib_file_specs() {
        let rel = vpath.strip_prefix("std/").unwrap_or(vpath);
        let disk = std_src_dir.join(rel);
        let bytes = std::fs::read(&disk).map_err(|e| format!("{}: {e}", disk.display()))?;
        let logical = PathBuf::from(vpath);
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
    let expansion = lang_ty::prepare_expansions(
        &mut hir_files,
        lang_source::target::CompileTarget::Native,
        None,
        |probes| lang_ty::lower_partial(probes, entry),
        |program| lang_ty::check_partial(program, None),
    );
    assert!(expansion.is_empty(), "expansion failed: {expansion:?}");
    let hir = lang_ty::lower(hir_files, entry).map_err(|diags| format!("hir failed: {diags:?}"))?;
    let typed = lang_ty::check(hir, None).map_err(|diags| format!("type failed: {diags:?}"))?;
    let analysis =
        lang_access::check(&typed).map_err(|diags| format!("access failed: {diags:?}"))?;
    let mut std_cfg = LintConfig::default();
    std_cfg.insert_manifest_entry("explicit_alloc_gc", "deny")?;
    std_cfg.insert_manifest_entry("explicit_panic", "deny")?;
    std_cfg.insert_manifest_entry("explicit_forbid_implicit_behavior", "deny")?;
    std_cfg.insert_manifest_entry("explicit_forbid_alloc_gc", "deny")?;
    let report =
        lang_lint::run_partial(&sources, &targets, Some(&typed), Some(&analysis), &std_cfg);
    assert!(
        report.diagnostics.is_empty(),
        "stdlib must satisfy default lint rules with zero diagnostics, got: {:#?}",
        report.diagnostics
    );
    Ok(())
}

#[test]
fn redundant_proof_base_type_uses_colon_for_ranges_and_pipe_for_predicates() -> Result<(), String> {
    let src = concat!(
        "pub fn range_param(x: int |> U32) -> U32 {\n",
        "    x\n",
        "}\n",
        "pub fn pred_param(x: int |> NonZero) -> int |> NonZero {\n",
        "    x\n",
        "}\n",
        "pub fn pipe_pure_range(n |> Nat, r |> 2..=36, m |> U64 |> NonZero) -> int |> Nat {\n",
        "    let _ = (r, m)\n",
        "    n\n",
        "}\n",
        "pub fn return_raw_range(n: Nat) -> int |> 0..=n {\n",
        "    n\n",
        "}\n",
        "pub ref fn keep_chained_and_generic<F: Float>(a |> NonZero |> Nat, b |> NonZero |> 0..=10, v: F |> 0.0..=1.0, ref xs: []int) -> int {\n",
        "    let _ = (b, v, xs)\n",
        "    a\n",
        "}\n",
        "pub fn ok_direct(a: U32, b: 0..=10, c |> NonZero) -> U32 {\n",
        "    let _ = (b, c)\n",
        "    a\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let redundant: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "redundant_proof_base_type")
        .collect();
    assert_eq!(redundant.len(), 7, "expected 7 diagnostics: {redundant:#?}");
    assert!(
        redundant.iter().any(|d| d.message.contains("x: U32")),
        "range alias should suggest colon syntax: {redundant:#?}"
    );
    assert!(
        redundant.iter().any(|d| d.message.contains("x |> NonZero")),
        "predicate should suggest pipe syntax: {redundant:#?}"
    );
    assert!(
        redundant.iter().any(|d| d.message.contains("n: Nat")),
        "guard-only pure range alias should suggest colon syntax: {redundant:#?}"
    );
    assert!(
        redundant.iter().any(|d| d.message.contains("r: 2..=36")),
        "guard-only raw range should suggest colon syntax: {redundant:#?}"
    );
    assert!(
        redundant.iter().any(|d| d.message.contains("m: U64")),
        "leading pure range alias before chained proof should suggest colon syntax: {redundant:#?}"
    );
    assert!(
        redundant
            .iter()
            .any(|d| d.message.contains("write `Nat` directly")),
        "return `-> int |> Nat` should suggest `Nat`: {redundant:#?}"
    );
    assert!(
        redundant
            .iter()
            .any(|d| d.message.contains("write `0..=n` directly")),
        "return `-> int |> 0..=n` should suggest `0..=n`: {redundant:#?}"
    );
    Ok(())
}

#[test]
fn explicit_implicit_behavior_and_redundant_forbid_effect_lints() -> Result<(), String> {
    let src = concat!(
        "pub fn loud() @panic -> never {\n",
        "    panic(\"boom\")\n",
        "}\n",
        "-- lint: allow(explicit_implicit_behavior)\n",
        "pub fn opted_in() @panic -> never {\n",
        "    panic(\"ok\")\n",
        "}\n",
        "pub fn redundant_io() @no(io) -> () {\n",
        "    ()\n",
        "}\n",
        "pub fn hof_ok(via f: fn() @.. @no(io) -> ()) @no(io) -> () {\n",
        "    f()\n",
        "}\n",
        "pub sub Pure { @no(io);\n",
        "    pub fn inside_sub() -> () { () }\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let explicit_beh: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "explicit_implicit_behavior")
        .collect();
    assert_eq!(
        explicit_beh.len(),
        1,
        "only non-allowed `@panic` should fire `explicit_implicit_behavior`: {explicit_beh:?}"
    );
    assert_eq!(
        explicit_beh[0].level,
        lang_lint::LintLevel::Deny,
        "explicit_implicit_behavior must default to Deny"
    );
    let redundant_no: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "redundant_forbid_effect")
        .collect();
    assert_eq!(
        redundant_no.len(),
        1,
        "only closed-world `@no(io)` should fire `redundant_forbid_effect`: {redundant_no:?}"
    );
    Ok(())
}

#[test]
fn redundant_proof_base_type_covers_record_fields_and_mixed_chains_safely() -> Result<(), String> {
    let src = concat!(
        "pub type Row = .{\n",
        "    n: int |> Nat,\n",
        "}\n",
        "pub fn mixed(x: int |> Nat |> x < 10) -> int {\n",
        "    x\n",
        "}\n",
        "pub fn keep_range(x: 0..=100 |> NonZero) -> int {\n",
        "    x\n",
        "}\n",
        "pub fn keep_payload(x: ?int |> Nat) -> ?int {\n",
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
        2,
        "expected only Row.n and mixed param to flag, never 0..=100 or ?int: {hits:?}"
    );
    Ok(())
}

#[test]
fn redundant_parens_flags_where_and_pipe_predicates_but_exempts_angle_gt_and_recur()
-> Result<(), String> {
    let src = concat!(
        "pub type Box<T> = .{ v: T }\n",
        "pub fn check(a: int, b: int, flag: bool) -> int\n",
        "where\n",
        "    (a <= b)\n",
        "    (flag)\n",
        "{\n",
        "    loop a..b as i\n",
        "    where\n",
        "        (a <= i && i <= b)\n",
        "        recur(b - i)\n",
        "    {\n",
        "        recur(i + 1)\n",
        "    }\n",
        "    a\n",
        "}\n",
        "pub fn refined(x: int |> (x > 0), y: Box<int |> (y > 0)>, z: Box<int |> (\\v -> v >= 0)>) -> int |> (\\r -> r >= 0) {\n",
        "    let _ = (y, z)\n",
        "    x\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "redundant_parens")
        .collect();
    assert_eq!(
        hits.len(),
        5,
        "expected (a <= b), (flag), (a <= i && i <= b), (x > 0), (\\r -> r >= 0) to flag, while recur(...) and angle-bracket '>'/'=>' stay exempt: {hits:?}"
    );
    Ok(())
}

#[test]
fn phase3_migrated_lints_shadowed_declaration_exec_unreachable_pub_and_contradictory_none()
-> Result<(), String> {
    // 1. shadowed_declaration: local shadowing top-level fn & prelude name
    let shadow_src = concat!(
        "fn helper() -> int { 1 }\n",
        "pub fn demo() -> int {\n",
        "    let helper = 2\n",
        "    let len = 3\n",
        "    helper + len\n",
        "}\n",
    );
    let shadow_report = run(shadow_src, &LintConfig::default())?;
    let shadows: Vec<_> = shadow_report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "shadowed_declaration")
        .collect();
    assert_eq!(
        shadows.len(),
        2,
        "expected 2 shadowed_declaration warnings (helper + len), got: {shadows:?}"
    );

    // 2. unreachable_pub on executable root with Safe fix stripping pub/pkg
    let exec_src = concat!(
        "pub fn helper() -> int { 1 }\n",
        "pkg type Num = int\n",
        "fn main() -> () {\n",
        "    let _: Num = helper()\n",
        "}\n",
    );
    let exec_report = super::run_exec(exec_src, &LintConfig::default())?;
    let unreach: Vec<_> = exec_report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "unreachable_pub")
        .collect();
    assert_eq!(
        unreach.len(),
        2,
        "expected 2 unreachable_pub warnings on executable root, got: {unreach:?}"
    );
    let fixed_exec = super::apply_safe_fixes(exec_src, &exec_report);
    assert!(
        fixed_exec.contains("fn helper() -> int { 1 }\n")
            && fixed_exec.contains("type Num = int\n"),
        "expected Safe fix to strip pub/pkg on executable root:\n{fixed_exec}"
    );
    let after_exec = super::run_exec(&fixed_exec, &LintConfig::default())?;
    let rem_unreach: Vec<_> = after_exec
        .diagnostics
        .iter()
        .filter(|d| d.rule == "unreachable_pub")
        .collect();
    assert!(
        rem_unreach.is_empty(),
        "expected 0 unreachable_pub after fix, got: {rem_unreach:?}"
    );

    // 3. redundant_bounds_check catches contradictory None narrowing (formerly E0311)
    let none_src = concat!(
        "pub fn check(x: ?int) -> int {\n",
        "    if x == None {\n",
        "        if x != None {\n",
        "            return 1\n",
        "        }\n",
        "    }\n",
        "    0\n",
        "}\n",
    );
    let none_report = run(none_src, &LintConfig::default())?;
    let bounds: Vec<_> = none_report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "redundant_bounds_check")
        .collect();
    assert_eq!(
        bounds.len(),
        1,
        "expected redundant_bounds_check on contradictory `x != None`, got: {bounds:?}"
    );
    Ok(())
}

#[test]
fn redundant_meta_lint_and_safe_autofix_boundaries() -> Result<(), String> {
    let src = concat!(
        "meta fn compute(meta n: int, meta m: int) -> int {\n",
        "    meta let a = n + 1\n",
        "    meta let UPPER = 2\n",
        "    var total = 0\n",
        "    meta per 0..2 as _ {\n",
        "        total += m\n",
        "    }\n",
        "    meta if a > 0 {\n",
        "        meta match UPPER {\n",
        "            2 -> a + total\n",
        "            _ -> 0\n",
        "        }\n",
        "    } else {\n",
        "        0\n",
        "    }\n",
        "}\n",
        "pub type fn Pick<Flag: bool> -> Type {\n",
        "    meta if Flag { <int> } else { <str> }\n",
        "}\n",
        "pub fn runtime_meta_if_does_not_propagate() -> int {\n",
        "    let x = meta {\n",
        "        meta let inner = compute(4, 1)\n",
        "        inner\n",
        "    }\n",
        "    let y = meta if true {\n",
        "        meta let rt_const = 5\n",
        "        rt_const\n",
        "    } else {\n",
        "        0\n",
        "    }\n",
        "    x + y\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "redundant_meta")
        .collect();
    assert_eq!(
        hits.len(),
        9,
        "expected 9 redundant_meta diagnostics (n, m, a, UPPER, meta per, meta if, meta match, type fn meta if, meta block inner — NOT runtime meta if body), got: {hits:?}"
    );
    let safe_fix_count = hits.iter().filter(|d| !d.fixes.is_empty()).count();
    assert_eq!(
        safe_fix_count, 8,
        "only UPPER binding must omit safe autofix, got: {hits:?}"
    );
    let fixed = super::apply_safe_fixes(src, &report);
    assert!(
        fixed.contains("meta fn compute(n: int, m: int) -> int")
            && fixed.contains("let a = n + 1")
            && fixed.contains("meta let UPPER = 2")
            && fixed.contains("    per 0..2 {")
            && fixed.contains("meta let rt_const = 5"),
        "unexpected autofix result:\n{fixed}"
    );
    // Re-running lint on the autofixed output should leave only the un-autofixed `meta let UPPER`.
    let after = run(&fixed, &LintConfig::default())?;
    let rem: Vec<_> = after
        .diagnostics
        .iter()
        .filter(|d| d.rule == "redundant_meta")
        .collect();
    assert_eq!(
        rem.len(),
        1,
        "expected only `meta let UPPER` to remain after safe autofix, got: {rem:?}"
    );
    Ok(())
}

#[test]
fn unused_lint_allow_per_target_inactive_and_partial_stage() -> Result<(), String> {
    let src = concat!(
        "pub fn demo() -> int {\n",
        "    -- lint: allow(unused_binding, needless_return)\n",
        "    let unused_a = 1\n",
        "    -- lint: allow(explicit_alloc_gc) -- inactive rule under default config\n",
        "    let used = 2\n",
        "    -- lint: allow(unused_lint_allow)\n",
        "    used\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let unused_allows: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "unused_lint_allow")
        .collect();
    assert_eq!(
        unused_allows.len(),
        1,
        "expected exactly 1 unused_lint_allow (for needless_return only), got: {unused_allows:?}"
    );
    assert!(
        unused_allows
            .first()
            .is_some_and(|d| d.message.contains("needless_return")),
        "expected unused_lint_allow to name needless_return, got: {unused_allows:?}"
    );

    // Partial (syntax-only) lint pass must not falsely flag HIR/Typed/Access allows.
    let mut sources = lang_source::span::SourceMap::default();
    let fid = sources
        .add(
            PathBuf::from("pkg/partial.ril"),
            concat!(
                "pub fn f() -> int {\n",
                "    -- lint: allow(unused_binding)\n",
                "    let x = 1\n",
                "    2\n",
                "}\n",
            )
            .as_bytes(),
        )
        .map_err(|e| format!("{e:?}"))?;
    let targets = std::collections::BTreeSet::from([fid]);
    let partial = lang_lint::run_partial(&sources, &targets, None, None, &LintConfig::default());
    assert!(
        partial
            .diagnostics
            .iter()
            .all(|d| d.rule != "unused_lint_allow"),
        "syntax-only partial run must not emit unused_lint_allow for HIR-stage rule, got: {:?}",
        partial.diagnostics
    );
    Ok(())
}

#[test]
fn redundant_let_discard_extended_non_tail_effectful_and_exclusions() -> Result<(), String> {
    let src = concat!(
        "mut fn bump(mut xs: []int, v: int) -> int {\n",
        "    Array::push(mut xs, v)\n",
        "    len(ref xs)\n",
        "}\n",
        "fn pure_add(x: int) -> int { x + 1 }\n",
        "fn maybe_val(flag: bool) -> ?int { if flag { Some(1) } else { None } }\n",
        "fn fallible(flag: bool) -> !<int, str> { if flag { Ok(1) } else { Err(\"no\") } }\n",
        "pub fn demo(flag: bool) -> !<int, str> {\n",
        "    let mut xs: []int = []\n",
        "    let _ = bump(mut xs, 1)\n",
        "    let _ = per 0..2 as i, 0 as acc {\n",
        "        bump(mut xs, i) + acc\n",
        "    }\n",
        "    let _ = ^fallible(flag)\n",
        "    -- Exclusions: pure fn, pure closure, Option, Result, pure if, bare path\n",
        "    let _ = pure_add(1)\n",
        "    let f = \\x: int -> x + 1\n",
        "    let _ = f(2)\n",
        "    let _ = maybe_val(flag)\n",
        "    let _ = fallible(flag)\n",
        "    let _ = if flag { 1 } else { 2 }\n",
        "    let keep = 9\n",
        "    let _ = keep\n",
        "    Ok(len(ref xs))\n",
        "}\n",
        "pub fn tail_discard_kept() -> () {\n",
        "    let mut xs: []int = []\n",
        "    let _ = bump(mut xs, 1)\n",
        "}\n",
    );
    let report = run(src, &LintConfig::default())?;
    let hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "redundant_let_discard")
        .collect();
    assert_eq!(
        hits.len(),
        3,
        "expected exactly 3 redundant_let_discard hits (bump, per, ^fallible), got: {hits:?}"
    );
    let fixed = super::apply_safe_fixes(src, &report);
    let clean = run(&fixed, &LintConfig::default())?;
    assert!(
        clean
            .diagnostics
            .iter()
            .all(|d| d.rule != "redundant_let_discard" && d.rule != "unused_pure_expr"),
        "expected zero redundant_let_discard and zero unused_pure_expr oscillation after fix, got: {:?}",
        clean.diagnostics
    );
    Ok(())
}

#[test]
fn type_qualification_fixes_only_identical_type_bindings() -> Result<(), String> {
    let src = concat!(
        "use std/fd as Handle\n",
        "pub ref fn raw(ref handle: Handle::Fd) -> I32 { Handle::raw(ref handle) }\n",
        "pub fn error(e: Handle::Error) -> Handle::Error { e }\n",
        "pub fn values(s: Set::Set<int>) -> Set::Set<int> { s }\n",
    );
    let report = run(src, &LintConfig::default())?;
    let fixes = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "redundant_type_qualification")
        .count();
    assert_eq!(fixes, 3, "{:?}", report.diagnostics);
    let fixed = super::apply_safe_fixes(src, &report);
    assert_eq!(
        fixed,
        src.replace("Handle::Fd", "Handle")
            .replace("Set::Set", "Set")
    );
    let rerun = run(&fixed, &LintConfig::default())?;
    assert!(
        rerun
            .diagnostics
            .iter()
            .all(|d| d.rule != "redundant_type_qualification")
    );
    Ok(())
}

#[test]
fn module_type_import_fix_preserves_exports_and_standalone_imports() -> Result<(), String> {
    let body = "pub ref fn raw(ref handle: Fd) -> I32 { Fd::raw(ref handle) }\n";
    let src = format!("use std/fd\nuse std/fd::Fd\n{body}");
    let report = run(&src, &LintConfig::default())?;
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.rule == "redundant_module_type_import")
    );
    assert_eq!(
        super::apply_safe_fixes(&src, &report),
        format!("use std/fd\n{body}")
    );
    for group in ["Fd, Error", "Error, Fd"] {
        let src = format!(
            "use std/fd\nuse std/fd::({group})\n{body}pub fn same(e: Error) -> Error {{ e }}\n"
        );
        let report = run(&src, &LintConfig::default())?;
        assert_eq!(
            super::apply_safe_fixes(&src, &report),
            src.replace(group, "Error")
        );
    }
    for keep in [
        format!("use std/fd\npub use std/fd::Fd\n{body}"),
        "use std/fd::Fd\npub fn keep(fd: Fd) -> Fd { fd }\n".to_owned(),
        "use std/fd as Handle\nuse std/fd::Fd\npub ref fn raw(ref h: Fd) -> I32 { Handle::raw(ref h) }\n".to_owned(),
    ] {
        let report = run(&keep, &LintConfig::default())?;
        assert!(report.diagnostics.iter().all(|d| d.rule != "redundant_module_type_import"));
    }
    Ok(())
}

#[test]
fn trailing_pipeline_fix_preserves_callback_scope() -> Result<(), String> {
    let mut cfg = LintConfig::default();
    cfg.rules
        .insert("unnecessary_closure_braces".to_owned(), LintLevel::Warn);
    let src = r"
fn touch<T>(x: T) -> T { x }
pub fn inner(xs: []int) -> []int {
    xs |> Array::map \x -> x + 1 |> touch
}
pub fn outer(xs: []int) -> []int {
    xs |> Array::map \x -> { x + 1 } |> touch
}
pub fn regular(xs: []int) -> []int {
    Array::map(xs, \x -> x + 1 |> touch)
}
";
    let report = run(src, &cfg)?;
    let hits: Vec<_> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "trailing_closure_pipeline")
        .collect();
    assert_eq!(hits.len(), 1, "{hits:?}");
    let fixed = super::apply_safe_fixes(src, &report);
    assert!(
        fixed.contains(r"Array::map \x -> { x + 1 |> touch }"),
        "{fixed}"
    );
    assert!(!run(&fixed, &cfg)?.diagnostics.iter().any(|d| matches!(
        d.rule.as_str(),
        "trailing_closure_pipeline" | "unnecessary_closure_braces"
    )));
    Ok(())
}

#[test]
fn type_pipeline_keeps_refined_inputs_grouped_by_the_constructor() -> Result<(), String> {
    let src = "pub type fn Box<T> -> type { <.{ value: T }> }\npub type Checked = Box<int |> NonZero>\npub type Plain = Box<int>\n";
    let report = run(src, &LintConfig::default())?;
    let fixed = super::apply_safe_fixes(src, &report);
    assert!(fixed.contains("Box<int |> NonZero>"), "{fixed}");
    assert!(fixed.contains("type Plain = int |> Box"), "{fixed}");
    Ok(())
}
