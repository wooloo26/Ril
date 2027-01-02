#![forbid(unsafe_code)]

use lang_driver::{CompileOptions, Compiler};
use lang_source::diag::Code;
use lang_test::{Stage, Unit, VirtualPackage};

fn one_error(source: &str, code: Code, highlight: &str) {
    let mut package = VirtualPackage::new(Unit::Lib);
    package.insert(package.entry.clone(), source.as_bytes().to_vec());
    let compiler = Compiler::incremental(CompileOptions::default());
    let checked = compiler.check(&package, Stage::Access);
    let partial = compiler.analyze_partial_ephemeral(&package);
    for issues in [&checked.result.diagnostics, &partial.diagnostics] {
        assert_eq!(issues.len(), 1, "{issues:?}");
        let [issue] = issues.as_slice() else { continue };
        assert_eq!(issue.code, Some(code), "{issue:?}");
        let text = issue
            .primary
            .and_then(|span| source.get(span.start..span.end));
        assert_eq!(text, Some(highlight), "{issue:?}");
    }
}

#[test]
fn an_argument_mismatch_points_to_the_supplied_expression() {
    one_error(
        "quote fn double(value: int) -> int { value + value }\nfn work() -> int { macro(double(false)) }",
        Code::E0301,
        "false",
    );
}

#[test]
fn repeated_expansion_reports_one_intrinsic_definition_error() {
    one_error(
        "quote fn wrong() -> int { false }\nfn work() -> int { macro(wrong()) + macro(wrong()) }",
        Code::E0301,
        "false",
    );
}

#[test]
fn a_bad_generated_name_points_back_to_its_data() {
    one_error(
        r#"use std/macro
type sum Event {
    Start
    macro(Macro::each(["Enter", "not valid"], \label -> quote { quote[Macro::identifier(label)] }))
}"#,
        Code::E0815,
        r#""not valid""#,
    );
}

#[test]
fn out_of_bounds_slice_highlights_the_offending_endpoint() {
    one_error(
        "fn work(x: U8) -> int { macro(bits(x) { x[0..9] }) }",
        Code::E0832,
        "9",
    );
}

#[test]
fn incompatible_iteration_callback_highlights_the_supplied_function() {
    one_error(
        r#"use std/macro
meta fn wrong(number: int) -> Macro::Variants { quote { Item } }
type sum Output { Empty; macro(Macro::each(["Name"], wrong)) }"#,
        Code::E0301,
        "wrong",
    );
}

#[test]
fn template_budget_diagnostics_always_have_an_authored_anchor() {
    let items = (0..2048)
        .map(|n| format!("\"Entry{n}\""))
        .collect::<Vec<_>>()
        .join(", ");
    let source = format!(
        r#"use std/macro
meta fn variants(names: []str) -> Macro::Variants {{
    names |> Macro::each(\name -> quote {{ quote[Macro::identifier(name)] }})
}}
type sum Choice {{ macro(variants([{items}])) }}"#
    );
    let mut package = VirtualPackage::new(Unit::Lib);
    package.insert(package.entry.clone(), source.as_bytes().to_vec());
    let compiler = Compiler::incremental(CompileOptions::default());
    let checked = compiler.check(&package, Stage::Access);
    let [error] = checked.result.diagnostics.as_slice() else {
        panic!("expected one error, got {:?}", checked.result.diagnostics);
    };
    assert_eq!(error.code, Some(Code::E0811));
    assert!(
        error.primary.is_some_and(|span| span.file
            == lang_source::span::FileId::from_path(&package.entry)
            && source.get(span.start..span.end).is_some()),
        "{error:?}"
    );
}

#[test]
fn a_bad_quotation_does_not_diagnose_its_generated_arithmetic() {
    one_error(
        r#"quote fn wrap(input: quote<int>) -> int { quote[input] + 1 }
fn use_it() -> int { macro(wrap(quote("bad"))) }"#,
        Code::E0301,
        r#""bad""#,
    );
}

#[test]
fn a_missing_static_case_has_one_diagnostic_even_when_the_input_misses() {
    one_error(
        r#"meta fn select(value: bool) -> quote<int> {
    match value { true -> quote(1) }
}
fn read() -> int { macro(select(false)) }"#,
        Code::E0303,
        "match value { true -> quote(1) }",
    );
}

#[test]
fn a_static_operator_error_is_reported_once_without_evaluating_the_invalid_operand() {
    one_error(
        r#"meta fn compute() -> quote<bool> {
    let result = false < true
    quote(result)
}
fn read() -> bool { macro(compute()) }"#,
        Code::E0327,
        "<",
    );
}

#[test]
fn a_local_static_annotation_points_to_the_value_that_violated_it() {
    one_error(
        r#"type Count = int
meta fn compute() -> quote<int> {
    let size: Count = "invalid"
    quote(42)
}
fn read() -> int { macro(compute()) }"#,
        Code::E0301,
        r#""invalid""#,
    );
}

#[test]
fn a_static_helper_cannot_infer_away_excess_type_arguments() {
    one_error(
        r#"meta fn identity<Element>(value: Element) -> Element { value }
meta fn answer() -> quote<int> {
    let number = identity<int, str>(42)
    quote(number)
}
fn invalid() -> int { macro(answer()) }"#,
        Code::E0340,
        "str",
    );
}
