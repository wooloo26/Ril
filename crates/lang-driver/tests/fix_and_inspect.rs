use std::path::PathBuf;

use lang_driver::{
    CompileOptions, Compiler,
    fix::{FixOptions, fix_virtual_package},
    inspect::InspectQuery,
};
use lang_lint::LintConfig;
use lang_source::fix::{FixKind, FixSafety};
use lang_test::{Stage, Unit, VirtualPackage};

fn make_pkg(unit: Unit, source: &str) -> VirtualPackage {
    let mut pkg = VirtualPackage::new(unit);
    pkg.insert(PathBuf::from("pkg/main.ril"), source.as_bytes().to_vec());
    pkg
}

fn pkg_text(pkg: &VirtualPackage) -> Result<String, String> {
    let vfile = pkg
        .files
        .get(&PathBuf::from("pkg/main.ril"))
        .ok_or_else(|| "missing pkg/main.ril".to_owned())?;
    String::from_utf8(vfile.bytes.clone()).map_err(|e| e.to_string())
}

#[test]
fn macro_lints_and_fixes_use_only_the_callers_source() -> Result<(), String> {
    let source = r#"quote fn compare(value: bool) -> bool { (value == value) && (value == true) }
quote fn when(active: bool, read: quote<bool>) -> bool { if active { quote[read] } else { false } }

fn main() -> () {
    let enabled = true
    let checked = macro(compare(enabled))
    let valid = macro(when(checked, quote { enabled == true }))
    let _ = valid == true
}
"#;
    let compiler = Compiler::new(CompileOptions::default());
    let mut package = make_pkg(Unit::Bin, source);
    let config = LintConfig::default();
    let report = compiler.lint_package(&package, &config);
    assert!(
        report.partial.diagnostics.is_empty(),
        "{:?}",
        report.partial.diagnostics
    );
    let diagnostics = &report.lint.diagnostics;
    assert!(
        !diagnostics
            .iter()
            .any(|finding| finding.rule == "self_comparison"),
        "{diagnostics:#?}"
    );
    let comparisons = diagnostics
        .iter()
        .filter(|finding| finding.rule == "redundant_bool_branch")
        .map(|finding| source.get(finding.primary.start..finding.primary.end))
        .collect::<Vec<_>>();
    assert_eq!(
        comparisons,
        [Some("enabled == true"), Some("valid == true")]
    );
    let options = FixOptions::default();
    let fixed = fix_virtual_package(&compiler, &mut package, &options, &config);
    assert!(
        fixed.converged && fixed.remaining_errors.is_empty(),
        "{fixed:#?}"
    );
    let expected = source
        .replace("enabled == true", "enabled")
        .replace("valid == true", "valid");
    assert_eq!(pkg_text(&package)?, expected);
    let second = fix_virtual_package(&compiler, &mut package, &options, &config);
    assert!(second.applied.is_empty(), "{second:#?}");
    Ok(())
}

#[test]
fn macro_expansion_keeps_signature_insertions_on_the_original_function() -> Result<(), String> {
    let source = r#"use std/io
quote fn repeated(value: int) -> (int, int) { (value, value) }

fn before() -> (int, int) { macro(repeated(42)) }
-- Preserve this comment when the signature changes.
fn print_value(value: int) -> () { Io::println("{value}") }
fn main() -> () {
    with Io::host()
    print_value(before().0)
}
"#;
    let compiler = Compiler::new(CompileOptions::default());
    let mut package = make_pkg(Unit::Bin, source);
    let result = fix_virtual_package(
        &compiler,
        &mut package,
        &FixOptions::default(),
        &LintConfig::default(),
    );
    let updated = pkg_text(&package)?;
    assert!(
        result.converged && result.remaining_errors.is_empty(),
        "{result:#?}"
    );
    let (unchanged, _) = source
        .split_once("fn print_value")
        .ok_or("missing function")?;
    assert!(updated.starts_with(unchanged), "{updated}");
    assert!(
        updated.contains("fn print_value(value: int) @Io::Output -> ()"),
        "{updated}"
    );
    Ok(())
}

#[test]
fn fix_converges_missing_stdlib_import_and_multihop_io_chain() -> Result<(), String> {
    let src = concat!(
        "fn leaf(msg: str) -> () {\n",
        "    Io::println(msg)\n",
        "}\n\n",
        "fn mid(msg: str) -> () {\n",
        "    leaf(msg)\n",
        "}\n\n",
        "fn main() -> () {\n",
        "    with Io::host()\n",
        "    mid(\"hello\")\n",
        "}\n",
    );
    let compiler = Compiler::new(CompileOptions::default());
    let mut pkg = make_pkg(Unit::Bin, src);
    let report = fix_virtual_package(
        &compiler,
        &mut pkg,
        &FixOptions::default(),
        &LintConfig::default(),
    );

    assert!(report.syntax_errors.is_empty(), "{report:#?}");
    assert!(report.converged, "expected convergence: {report:#?}");
    assert!(!report.oscillated, "unexpected oscillation: {report:#?}");
    let updated = pkg_text(&pkg)?;
    assert!(
        report.remaining_errors.is_empty(),
        "expected zero remaining errors, got: {:?}\nupdated:\n{updated}",
        report.remaining_errors,
    );
    assert!(
        report.has_capability_widening(),
        "expected capability delta banner for @io / @Io::Console"
    );
    let banner = report
        .format_capability_banner()
        .ok_or_else(|| "expected non-empty capability banner".to_owned())?;
    assert!(banner.contains("+@io"), "banner missing +@io:\n{banner}");

    assert!(
        updated.contains("use std/io\n"),
        "missing import:\n{updated}"
    );
    assert!(
        updated.contains("fn leaf(msg: str) @Io::Output -> ()"),
        "leaf:\n{updated}"
    );
    assert!(
        updated.contains("fn mid(msg: str) @Io::Output -> ()"),
        "mid:\n{updated}"
    );
    assert!(updated.contains("fn main() @io -> ()"), "main:\n{updated}");

    // Verify final package passes full Stage::Access cleanly.
    let checked = compiler.check(&pkg, Stage::Access);
    assert!(
        checked.result.diagnostics.is_empty(),
        "checked diagnostics: {:?}",
        checked.result.diagnostics
    );
    Ok(())
}

#[test]
fn fix_repairs_callsite_mode_pipeline_and_mut_signature_multipass() -> Result<(), String> {
    let src = concat!(
        "use std/array\n\n",
        "fn make_items() -> []int {\n",
        "    [1, 2]\n",
        "}\n\n",
        "mut fn push_one(mut xs: []int) -> () {\n",
        "    Array::push(xs, 3)\n",
        "}\n\n",
        "fn main() -> () {\n",
        "    let mut xs = make_items()\n",
        "    xs |> push_one\n",
        "    let _ = len(ref xs)\n",
        "}\n",
    );
    let compiler = Compiler::new(CompileOptions::default());
    let mut pkg = make_pkg(Unit::Bin, src);
    let report = fix_virtual_package(
        &compiler,
        &mut pkg,
        &FixOptions::default(),
        &LintConfig::default(),
    );

    assert!(report.syntax_errors.is_empty(), "{report:#?}");
    let updated = pkg_text(&pkg)?;
    assert!(
        report.remaining_errors.is_empty(),
        "remaining errors: {:?}\nupdated:\n{updated}",
        report.remaining_errors,
    );
    assert!(
        updated.contains("-> new []int"),
        "expected -> new on make_items:\n{updated}"
    );
    assert!(
        updated.contains("mut fn push_one(mut xs: []int) -> ()"),
        "expected push_one signature:\n{updated}"
    );
    assert!(
        updated.contains("Array::push(mut xs, 3)"),
        "expected call-site mut marker:\n{updated}"
    );
    assert!(
        updated.contains("xs |> mut push_one"),
        "expected pipeline mut marker:\n{updated}"
    );
    Ok(())
}

#[test]
fn fix_stops_at_pub_api_boundary_unless_allow_api_change() -> Result<(), String> {
    let src = concat!(
        "use std/io\n\n",
        "fn inner() -> () {\n",
        "    Io::println(\"hi\")\n",
        "}\n\n",
        "pub fn greet() -> () {\n",
        "    inner()\n",
        "}\n",
    );
    let compiler = Compiler::new(CompileOptions::default());
    let mut pkg = make_pkg(Unit::Lib, src);

    // Default run: fixes private `inner`, refuses `pub fn greet` with Contract skip + causal chain.
    let report = fix_virtual_package(
        &compiler,
        &mut pkg,
        &FixOptions::default(),
        &LintConfig::default(),
    );
    assert!(
        report
            .skipped
            .iter()
            .any(|s| s.safety == FixSafety::Contract && s.title.contains("greet")),
        "expected Contract skip for pub fn greet, got: {:#?}",
        report.skipped
    );
    let mid_text = pkg_text(&pkg)?;
    assert!(
        mid_text.contains("fn inner() @Io::Output -> ()"),
        "private inner should be fixed:\n{mid_text}"
    );
    assert!(
        mid_text.contains("pub fn greet() -> ()"),
        "pub fn greet must remain unchanged by default:\n{mid_text}"
    );

    // Explicit opt-in `--allow-api-change`: updates `pub fn greet` and converges cleanly.
    let opts = FixOptions {
        allow_api_change: true,
        ..FixOptions::default()
    };
    let report2 = fix_virtual_package(&compiler, &mut pkg, &opts, &LintConfig::default());
    assert!(
        report2.remaining_errors.is_empty(),
        "remaining errors after --allow-api-change: {:?}",
        report2.remaining_errors
    );
    let final_text = pkg_text(&pkg)?;
    assert!(
        final_text.contains("pub fn greet() @Io::Output -> ()"),
        "expected pub fn greet to receive @Io::Output:\n{final_text}"
    );
    Ok(())
}

#[test]
fn fix_refuses_syntax_errors_and_user_effects_on_main() -> Result<(), String> {
    let compiler = Compiler::new(CompileOptions::default());

    // 1. Syntax error refusal
    let bad = "fn broken( -> int { 1 }\n";
    let mut bad_pkg = make_pkg(Unit::Lib, bad);
    let bad_report = fix_virtual_package(
        &compiler,
        &mut bad_pkg,
        &FixOptions::default(),
        &LintConfig::default(),
    );
    assert!(
        !bad_report.syntax_errors.is_empty(),
        "expected syntax error refusal"
    );
    assert!(bad_report.modified_files.is_empty());
    assert_eq!(pkg_text(&bad_pkg)?, bad);

    // 2. User effect on `fn main` must never be added
    let user_eff_main = concat!(
        "eff Log {\n",
        "    fn write(msg: str) -> ()\n",
        "}\n\n",
        "fn main() -> () {\n",
        "    Log::write(\"hi\")\n",
        "}\n",
    );
    let mut main_pkg = make_pkg(Unit::Bin, user_eff_main);
    let main_report = fix_virtual_package(
        &compiler,
        &mut main_pkg,
        &FixOptions::default(),
        &LintConfig::default(),
    );
    assert_eq!(
        pkg_text(&main_pkg)?,
        user_eff_main,
        "fn main must not be rewritten with user @Log"
    );
    assert!(
        main_report
            .skipped
            .iter()
            .any(|s| s.reason.contains("fn main")),
        "expected skip explaining fn main restriction: {:#?}",
        main_report.skipped
    );
    Ok(())
}

#[test]
fn fix_dry_run_does_not_mutate_package_and_inspect_fix_hints_works() -> Result<(), String> {
    let src = concat!(
        "use std/io\n\n",
        "fn say() -> () {\n",
        "    Io::println(\"hello\")\n",
        "}\n\n",
        "fn main() -> () {\n",
        "    say()\n",
        "}\n",
    );
    let compiler = Compiler::new(CompileOptions::default());
    let mut pkg = make_pkg(Unit::Bin, src);

    // Dry-run produces modified_files diff but leaves VirtualPackage untouched.
    let dry_opts = FixOptions {
        dry_run: true,
        ..FixOptions::default()
    };
    let dry_report = fix_virtual_package(&compiler, &mut pkg, &dry_opts, &LintConfig::default());
    assert!(!dry_report.modified_files.is_empty());
    assert_eq!(pkg_text(&pkg)?, src, "dry-run must not mutate package");

    // Inspect `--include fix_hints` validates cleanly and returns structured signature hints.
    let query = InspectQuery {
        includes: vec!["fix_hints".into()],
        ..InspectQuery::default()
    };
    assert!(query.validate().is_ok());
    let reserved = InspectQuery {
        includes: vec!["mir_summary".into()],
        ..InspectQuery::default()
    };
    assert!(reserved.validate().is_err());

    let inspect_report = compiler.inspect_package(&pkg, &query);
    assert!(
        inspect_report.fix_hints.iter().any(|h| {
            h.kind == FixKind::SignatureSync
                && h.capability_delta.as_ref().is_some_and(|d| {
                    d.symbol == "say" && d.added.contains(&"@Io::Output".to_owned())
                })
        }),
        "expected fix_hint for `fn say` +@Io::Output, got: {:#?}",
        inspect_report.fix_hints
    );
    Ok(())
}

#[test]
fn fix_syncs_where_helper_up_adds_live_and_strips_immutable() -> Result<(), String> {
    let src = concat!(
        "use std/array\n\n",
        "pub fn collect(scale: int) -> new []int {\n",
        "    let mut out: []int = []\n",
        "    add_scaled(3)\n",
        "    out\n",
        "where\n",
        "    fn add_scaled(v: int) &up(scale) -> () {\n",
        "        Array::push(mut out, v * scale)\n",
        "    }\n",
        "}\n",
    );
    let compiler = Compiler::new(CompileOptions::default());
    let mut pkg = make_pkg(Unit::Lib, src);
    let report = fix_virtual_package(
        &compiler,
        &mut pkg,
        &FixOptions::default(),
        &LintConfig::default(),
    );
    assert!(
        report.remaining_errors.is_empty(),
        "expected 0 remaining errors after fixing &up, got: {report:#?}"
    );
    let fixed = pkg_text(&pkg)?;
    assert!(
        fixed.contains("&up(mut out)") && !fixed.contains("&up(scale)"),
        "expected `&up(mut out)` and stripped `&up(scale)`, got:\n{fixed}"
    );
    Ok(())
}

#[test]
fn macro_only_imports_remain_available_after_fixes() {
    let source = r#"
use std/macro
type sum State { Ready; Waiting }
meta fn branches() -> Macro::Arms<State, str> {
    Meta::sum_tags(<State>) |> Macro::each(\tag -> quote { State::[tag] -> tag })
}
fn describe(state: State) -> str {
    match state { macro(branches()) }
}
fn main() -> () { let _ = describe(State::Ready) }
"#;
    let package = make_pkg(Unit::Bin, source);
    let report = Compiler::default().lint_package(&package, &LintConfig::default());
    assert!(
        report.partial.diagnostics.is_empty(),
        "{:?}",
        report.partial.diagnostics
    );
    assert!(
        !report
            .lint
            .diagnostics
            .iter()
            .any(|diagnostic| diagnostic.rule == "unused_import")
    );
}

#[test]
fn template_helpers_keep_only_their_resolved_definitions_and_imports_live() {
    let source = r#"use std/macro
use pkg/data as Table

meta fn names() -> []str { ["First"] }
meta fn unrelated() -> []str { ["Second"] }

type sum Choice {
    macro(Macro::each(names(), \name -> quote { quote[Macro::identifier(name)] }))
    macro(Macro::each(Table::names(), \name -> quote { quote[Macro::identifier(name)] }))
}

fn main() -> () { let _ = Choice::First }
"#;
    let mut package = make_pkg(Unit::Bin, source);
    package.insert(
        "pkg/data.ril".into(),
        br#"pub meta fn names() -> []str { ["Imported"] }"#.to_vec(),
    );
    let report =
        Compiler::new(CompileOptions::default()).lint_package(&package, &LintConfig::default());
    assert!(
        report.partial.diagnostics.is_empty(),
        "{:?}",
        report.partial.diagnostics
    );
    let unused: Vec<_> = report
        .lint
        .diagnostics
        .iter()
        .filter(|issue| matches!(issue.rule.as_str(), "unused_private_item" | "unused_import"))
        .map(|issue| source.get(issue.primary.start..issue.primary.end))
        .collect();
    assert_eq!(unused, [Some("unrelated")], "{:?}", report.lint.diagnostics);
}

#[test]
fn macro_block_locals_keep_static_imports_live_without_scanning_the_dsl() {
    let source = r#"use pkg/data as Table
use pkg/unrelated as Ignored
quote fn choose(meta n: int, body: Macro::Body) -> int { n }
fn main() -> () {
    let _ = macro {
        let offset: Table::Count = 2
        choose(offset) { Ignored }
    }
}
"#;
    let mut package = make_pkg(Unit::Bin, source);
    package.insert("pkg/data.ril".into(), b"pub type Count = int".to_vec());
    package.insert("pkg/unrelated.ril".into(), b"pub type Other = str".to_vec());
    let report = Compiler::default().lint_package(&package, &LintConfig::default());
    assert!(
        report.partial.diagnostics.is_empty(),
        "{:?}",
        report.partial.diagnostics
    );
    let unused: Vec<_> = report
        .lint
        .diagnostics
        .iter()
        .filter(|issue| issue.rule == "unused_import")
        .map(|issue| source.get(issue.primary.start..issue.primary.end))
        .collect();
    assert_eq!(
        unused,
        [Some("use pkg/unrelated as Ignored")],
        "{:?}",
        report.lint.diagnostics
    );
}

#[test]
fn static_data_pattern_guard_retains_its_private_helper() {
    let source = r#"meta fn positive(value: int) -> bool { value > 0 }
meta fn choose(value: int) -> quote<int> {
    match value {
        n if positive(n) -> quote(n)
        _ -> quote(0)
    }
}
pub fn read() -> int { macro(choose(42)) }
"#;
    let package = make_pkg(Unit::Lib, source);
    let report =
        Compiler::new(CompileOptions::default()).lint_package(&package, &LintConfig::default());
    assert!(
        report.partial.diagnostics.is_empty(),
        "{:?}",
        report.partial.diagnostics
    );
    assert!(
        report
            .lint
            .diagnostics
            .iter()
            .all(|issue| issue.rule != "unused_private_item"),
        "{:?}",
        report.lint.diagnostics
    );
}
