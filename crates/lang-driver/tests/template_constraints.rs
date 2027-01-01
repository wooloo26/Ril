#![forbid(unsafe_code)]

use lang_driver::Driver;
use lang_source::diag::Code;
use lang_test::{Stage, Unit, VirtualPackage};

fn check_constraint(source: &str, bound: &str, error: Option<Code>) -> Result<(), String> {
    let library = format!(
        r"
{source}
pub macro fn gather<Fragment |> {bound}>(
    meta names: []str,
    generate: macro fn(meta str) -> Fragment,
) -> Fragment {{
    per names as name, macro {{}} as previous {{
        let current = generate(name)
        macro {{ macro[previous] macro[current] }}
    }}
}}
"
    );
    let mut provider = VirtualPackage::new(Unit::Lib);
    provider.entry = "pkg/generators.ril".into();
    provider.insert(provider.entry.clone(), library.as_bytes().to_vec());
    let interface = Driver
        .interface(&provider)
        .map_err(|errors| format!("{errors:?}"))?;
    let serialized = interface.encode().map_err(|error| error.to_string())?;
    for (path, bytes) in [
        ("dep/generators.ril", library.as_bytes().to_vec()),
        ("dep/generators.rili", serialized),
    ] {
        let mut consumer = VirtualPackage::new(Unit::Bin);
        consumer.insert(path.into(), bytes);
        consumer.insert(
            consumer.entry.clone(),
            br#"
use dep/generators as Rules
macro fn extras() -> Macro::Variants {
    Rules::gather(["ready"], \name -> macro { Ready })
}
type sum Outcome { Start; macro(extras()) }
fn main() -> () { let _: Outcome = Outcome::Ready }
"#
            .to_vec(),
        );
        let errors = Driver.check(&consumer, Stage::Access).result.diagnostics;
        if let Some(expected) = error {
            assert!(
                errors.iter().any(|issue| issue.code == Some(expected)),
                "{path} {bound}: {errors:?}"
            );
        } else {
            assert!(errors.is_empty(), "{path} {bound}: {errors:?}");
        }
    }
    Ok(())
}

#[test]
fn imported_fragments_use_the_definition_sites_resolved_predicate() -> Result<(), String> {
    check_constraint(
        "use std/macro as Description",
        "Description::Sequence",
        None,
    )?;
    check_constraint("use std/macro::(Sequence as Repeated)", "Repeated", None)?;
    check_constraint(
        "use std/macro\npub type fn Compatible<shape: Macro::Shape> -> bool { shape.can_append && shape.minimum == 0 }",
        "Compatible",
        None,
    )?;
    check_constraint(
        "use std/macro\npub type fn Forwarded<shape: Macro::Shape> -> bool { Macro::Sequence<shape> }",
        "Forwarded",
        None,
    )?;
    check_constraint(
        "use std/macro\npub type fn VariantsOnly<shape: Macro::Shape> -> bool { shape.kind == Macro::ShapeKind::Variants }",
        "VariantsOnly",
        None,
    )
}

#[test]
fn spelling_and_permissive_predicates_do_not_license_empty_templates() -> Result<(), String> {
    check_constraint(
        "pub type fn Sequence<width: int> -> bool { width > 0 }",
        "Sequence",
        Some(Code::E0365),
    )?;
    check_constraint(
        "use std/macro\npub type fn Sequence<shape: Macro::Shape> -> bool { true }",
        "Sequence",
        Some(Code::E0365),
    )?;
    check_constraint(
        "pub type sum OtherKind { Expression; Statements; MatchArms; Variants; ForeignFunctions }\n\
         pub type OtherShape = .{ kind: OtherKind, minimum: Nat, can_append: bool }\n\
         pub type fn Sequence<shape: OtherShape> -> bool { shape.can_append }",
        "Sequence",
        Some(Code::E0365),
    )
}
