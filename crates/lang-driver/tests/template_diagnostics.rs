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
