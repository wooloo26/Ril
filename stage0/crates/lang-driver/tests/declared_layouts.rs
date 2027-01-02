//! The library authors below use ordinary static Ril. Their callers do not
//! have access to layout expressions, planner code, or unchecked proofs.
#![forbid(unsafe_code)]

use lang_driver::{CompileOptions, Compiler, Driver};
use lang_source::diag::Code;
use lang_test::{Stage, Unit, VirtualPackage};

const PROVIDER: &str = r#"
use std/bit_layout

pub meta fn packet_plan(description: BitLayout::View) -> BitLayout::Plan {
    let [BitLayout::Token::Word("header"), source] = description.nodes else {
        Meta::compile_error("expected a header")
    }
    let nodes = [
        source,
        BitLayout::Token::Word("->"),
        BitLayout::Token::Number(1),
        BitLayout::Token::Word("|"),
        BitLayout::Token::Number(3),
        BitLayout::Token::Word("|"),
        BitLayout::Token::Number(4),
    ]
    BitLayout::plan(BitLayout::View.{ inputs: description.inputs, nodes })
}

pub quote fn packet(site: Macro::Call) -> BitLayout::Output<{ packet_plan(site.view).limits }> { quote[Macro::layout(packet_plan(site.view))] }

pub meta fn nibble_plan(description: BitLayout::View) -> BitLayout::Plan {
    let [BitLayout::Token::Input(slot)] = description.nodes else {
        Meta::compile_error("expected a single input")
    }
    let source = BitLayout::Expression::Input(slot, 8)
    let mask = BitLayout::Expression::Constant(15)
    let masked = BitLayout::Expression::Binary(BitLayout::Operator::And, source, mask)
    BitLayout::Plan.{ roots: [masked], limits: [16] }
}

pub quote fn low(arguments: Macro::Call) -> BitLayout::Output<{ nibble_plan(arguments.view).limits }> { quote[Macro::layout(nibble_plan(arguments.view))] }
"#;

fn package(source: &str) -> VirtualPackage {
    let mut package = VirtualPackage::new(Unit::Bin);
    package.insert(package.entry.clone(), source.as_bytes().to_vec());
    package
}

fn execute(package: &VirtualPackage) -> Result<(), String> {
    let compiler = Compiler::incremental(CompileOptions::default());
    let checked = compiler.check(package, Stage::Access);
    assert!(
        checked.result.diagnostics.is_empty(),
        "{:?}",
        checked.result.diagnostics
    );
    let partial = compiler.analyze_partial_ephemeral(package);
    assert!(partial.diagnostics.is_empty(), "{:?}", partial.diagnostics);
    #[cfg(feature = "native")]
    {
        let status = compiler
            .execute_jit_in_process(package)
            .map_err(|errors| format!("{errors:?}"))?;
        assert_eq!(status, 0);
    }
    Ok(())
}

#[test]
fn custom_planners_reuse_the_bound_call_view_in_source_and_interfaces() -> Result<(), String> {
    let mut provider = VirtualPackage::new(Unit::Lib);
    provider.entry = "pkg/layout.ril".into();
    provider.insert(provider.entry.clone(), PROVIDER.as_bytes().to_vec());
    let interface = Driver
        .interface(&provider)
        .map_err(|errors| format!("{errors:?}"))?;
    assert!(
        !interface
            .functions
            .keys()
            .any(|name| name.ends_with("::packet"))
    );
    let wire = interface.encode().map_err(|error| error.to_string())?;
    for (path, contents) in [
        ("dep/layout.ril", PROVIDER.as_bytes().to_vec()),
        ("dep/layout.rili", wire),
    ] {
        let mut consumer = package(
            r#"
use dep/layout as Wire
use dep/layout::(low as opcode)
macro(Wire::packet) fn decode(byte: U8) -> (0..2, 0..8, 0..16) {
    header byte
}
fn main() -> () {
    per 0..256 as value {
        let byte: U8 = value
        let expected = macro(bits { {byte} -> 1 | 3 | 4 })
        if decode(byte) != expected { panic("layout function") }
        let observed = macro(Wire::packet { header {byte} })
        if expected != observed { panic("layout expression") }
        let low: 0..16 = macro(opcode { {byte} })
        if low != observed.2 { panic("low nibble") }
    }
}
"#,
        );
        consumer.insert(path.into(), contents);
        execute(&consumer)?;
    }
    Ok(())
}

#[test]
fn unused_and_repeated_slots_are_still_evaluated_once_in_source_order() -> Result<(), String> {
    let consumer = format!(
        r#"{PROVIDER}
mut fn record(mut trace: []int, byte: U8) -> U8 {{
    Array::push(mut trace, byte)
    byte
}}
fn main() -> () {{
    let mut trace: []int = []
    let fields = macro(packet(unused: record(mut trace, 1), selected: record(mut trace, 0xb5)) {{ header selected }})
    if fields != (1, 3, 5) || trace != [1, 0xb5] {{ panic("input order") }}
}}
"#
    );
    execute(&package(&consumer))
}

#[test]
fn equivalent_import_paths_can_refer_to_the_same_planner() -> Result<(), String> {
    execute(&package(
        r#"
use std/bit_layout
use std/bit_layout::(plan as compute)
quote fn fields(description: Macro::Call) -> BitLayout::Output<{ compute(description.view).limits }> { quote[Macro::layout(BitLayout::plan(description.view))] }
fn main() -> () {
    let byte: U8 = 17
    let original = macro(fields { {byte} })
    if original != 17 { panic("alias") }
}
"#,
    ))
}

#[test]
fn the_planner_cannot_change_the_declared_source_or_certify_its_results() {
    for (changed, expected) in [
        (
            PROVIDER.replace(
                "Macro::layout(nibble_plan(arguments.view))",
                "Macro::layout(packet_plan(arguments.view))",
            ),
            Code::E0301,
        ),
        (
            PROVIDER.replace(
                "Macro::layout(nibble_plan(arguments.view))",
                "Macro::layout(nibble_plan(unrelated.view))",
            ),
            Code::E0301,
        ),
        (
            PROVIDER.replace("Input(slot, 8)", "Input(2, 8)"),
            Code::E0301,
        ),
        (
            PROVIDER.replace("Input(slot, 8)", "Input(slot, 4)"),
            Code::E0301,
        ),
        (PROVIDER.replace("limits: [16]", "limits: [4]"), Code::E0364),
    ] {
        let source = format!(
            "{changed}\nfn read(byte: U8) -> int {{ macro(low {{ {{byte}} }}) }}\nfn main() -> () {{ let _ = read(12) }}"
        );
        let checked = Driver.check(&package(&source), Stage::Access);
        assert!(
            checked
                .result
                .diagnostics
                .iter()
                .any(|error| error.code == Some(expected)),
            "expected {expected:?}, got {:?}",
            checked.result.diagnostics
        );
    }
}
