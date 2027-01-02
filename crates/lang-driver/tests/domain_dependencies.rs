#![forbid(unsafe_code)]

use lang_driver::{CompileOptions, Compiler};
use lang_source::diag::Code;
use lang_test::{Stage, Unit, VirtualPackage};

fn package(source: &str) -> VirtualPackage {
    let mut package = VirtualPackage::new(Unit::Bin);
    package.insert(package.entry.clone(), source.as_bytes().to_vec());
    package
}

fn check(source: &str) -> Result<(), String> {
    let compiler = Compiler::incremental(CompileOptions::default());
    let package = package(source);
    let diagnostics = compiler.check(&package, Stage::Access).result.diagnostics;
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let partial = compiler.analyze_partial_ephemeral(&package);
    assert!(partial.diagnostics.is_empty(), "{:?}", partial.diagnostics);
    #[cfg(feature = "native")]
    {
        let status = compiler
            .execute_jit_in_process(&package)
            .map_err(|errors| format!("{errors:?}"))?;
        assert_eq!(status, 0);
    }
    Ok(())
}

#[test]
fn layout_results_supply_later_input_types_through_aliases_and_destructuring() -> Result<(), String>
{
    check(
        r#"
fn reassemble(byte: U8) -> U8 {
    let previous = macro(bits { {byte} })
    let alias = previous
    let (first, second) = macro(bits(alias) { alias -> 2 | 6 })
    let packed = macro(bits(left: first, right: second) { left | right })
    macro(bits { {packed} xor 0xff })
}
fn main() -> () {
    if reassemble(0xb5) != 0x4a { panic("incorrect regrouping") }
}
"#,
    )
}

#[test]
fn constant_layout_needs_no_input_to_supply_a_type() -> Result<(), String> {
    check(
        r#"
fn main() -> () {
    let previous = macro(bits { 12:4 | 8:4 })
    let result = macro(bits { {previous} })
    if result != 200 { panic("incorrect constant") }
}
"#,
    )
}

#[test]
fn nested_layouts_keep_source_slots_and_effect_order() -> Result<(), String> {
    check(
        r#"
mut fn record(mut trace: []int, value: U8) -> U8 {
    Array::push(mut trace, value)
    value
}
fn main() -> () {
    let mut trace: []int = []
    let value = macro(bits {
        {macro(bits { {record(mut trace, 0x12)} })}
        | {macro(bits { {record(mut trace, 0x34)} })}
    })
    if value != 0x1234 || trace != [0x12, 0x34] { panic("incorrect input order") }
}
"#,
    )
}

#[test]
fn nested_named_layouts_preserve_grouped_expressions() -> Result<(), String> {
    check(
        r#"
fn unpack(byte: U8) -> U8 {
    macro(bits(high: (macro(bits { {byte}[4..8] })), low: (macro(bits { {byte}[0..4] }))) {
        high | low
    })
}
fn main() -> () {
    if unpack(0x91) != 0x91 { panic("incorrect input binding") }
}
"#,
    )
}

#[test]
fn unresolved_input_does_not_cause_repeated_speculation() {
    let program = package(
        r"
fn invalid(value: int, byte: U8) -> int {
    let known = macro(bits { {byte} })
    macro(bits { {known} | {value} })
}
fn main() -> () {}
",
    );
    let result = Compiler::incremental(CompileOptions::default()).check(&program, Stage::Access);
    assert!(
        result
            .result
            .diagnostics
            .iter()
            .any(|error| error.code == Some(Code::E0832)),
        "{:?}",
        result.result.diagnostics
    );
}

#[test]
fn circular_layout_inputs_report_the_uninitialized_binding() {
    for body in [
        "let previous = macro(bits { {previous} })",
        "let previous = macro(bits { {later} }); let later = macro(bits { {previous} })",
    ] {
        let source = format!("fn main() -> () {{ {body} }}");
        let program = package(&source);
        let result =
            Compiler::incremental(CompileOptions::default()).check(&program, Stage::Access);
        assert!(
            result
                .result
                .diagnostics
                .iter()
                .any(|issue| issue.code == Some(Code::E0207)
                    && issue.primary.is_some_and(|span| matches!(
                        source.get(span.start..span.end),
                        Some("previous" | "later")
                    ))),
            "{body} produced {:?}",
            result.result.diagnostics
        );
    }
}
