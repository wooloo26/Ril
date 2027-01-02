#![forbid(unsafe_code)]

use lang_access::iface::Interface;
use lang_driver::{CompileOptions, Driver};
use lang_source::diag::Code;
use lang_test::{Stage, Unit, VirtualPackage};

fn library(source: &str) -> VirtualPackage {
    let mut package = VirtualPackage::new(Unit::Lib);
    package.entry = "pkg/lib.ril".into();
    package.insert(package.entry.clone(), source.as_bytes().to_vec());
    package
}

fn consumer(condition: &str) -> VirtualPackage {
    let mut client = VirtualPackage::new(Unit::Bin);
    client.insert(
        client.entry.clone(),
        format!("use dep/lib\nmeta(Meta::assert({condition}))\nfn main() -> () {{}}\n")
            .into_bytes(),
    );
    client
}

fn publish(lib: &VirtualPackage) -> Result<Interface, String> {
    Driver
        .interface(lib)
        .map_err(|errors| format!("{errors:?}"))
}

fn install(client: &mut VirtualPackage, published: &Interface) -> Result<(), String> {
    client.insert(
        "dep/lib.rili".into(),
        published.encode().map_err(|error| error.to_string())?,
    );
    Ok(())
}

fn success(client: &VirtualPackage) -> Result<(), String> {
    let diagnostics = Driver.check(client, Stage::Access).result.diagnostics;
    if diagnostics.is_empty() {
        Ok(())
    } else {
        Err(format!("{diagnostics:?}"))
    }
}

#[test]
fn static_helper_arguments_keep_the_declaring_modules_type_alias() -> Result<(), String> {
    let source = r"
type Count = int
meta fn identity<Element>(value: Element) -> Element { value }
pub meta fn answer(value: int) -> quote<int> {
    let returned = identity<Count>(value)
    quote(returned)
}
";
    let interface = publish(&library(source))?;
    for from_interface in [false, true] {
        let mut client = VirtualPackage::new(Unit::Bin);
        client.insert(
            client.entry.clone(),
            b"use dep/lib\ntype Count = str\nmeta(Meta::assert(macro(Lib::answer(42)) == 42))\nfn main() -> () {}\n".to_vec(),
        );
        if from_interface {
            install(&mut client, &interface)?;
        } else {
            client.insert("dep/lib.ril".into(), source.as_bytes().to_vec());
        }
        success(&client)?;
    }
    Ok(())
}

#[test]
fn structural_aliases_round_trip_without_becoming_runtime_parameters() -> Result<(), String> {
    let provider = r"
use std/macro as Syntax
pub type Generator = .{ name: str, generate: fn(str) -> Syntax::Variants }
pub type Expression<T> = quote<T>
pub meta fn label(generator: Generator) -> str { generator.name }
";
    let interface = publish(&library(provider))?;
    for from_interface in [false, true] {
        let mut client = VirtualPackage::new(Unit::Bin);
        if from_interface {
            install(&mut client, &interface)?;
        } else {
            client.insert("dep/lib.ril".into(), provider.as_bytes().to_vec());
        }
        client.insert(
            client.entry.clone(),
            b"use dep/lib\nmeta fn name(generator: Lib::Generator) -> str { Lib::label(generator) }\nfn main() -> () {}\n".to_vec(),
        );
        success(&client)?;
        for ty in ["Lib::Generator", "Lib::Expression<int>"] {
            client.insert(
                client.entry.clone(),
                format!("use dep/lib\nfn leak(value: {ty}) -> () {{}}\nfn main() -> () {{}}\n")
                    .into_bytes(),
            );
            let diagnostics = Driver.check(&client, Stage::Access).result.diagnostics;
            assert!(
                diagnostics.iter().any(|d| d.code == Some(Code::E0816)),
                "{ty}: {diagnostics:?}"
            );
        }
    }
    Ok(())
}

const OBSERVER: &str = r"
meta fn observe(value: quote<int>) -> quote<(str, int, int, int, int)> {
    let location = value.view.span
    let start = location.start
    let end = location.end
    let line = location.line
    let column = location.column
    let source = value.view.source
    quote { (source, start, end, line, column) }
}
";

fn observed_module(hidden: &str, operand: &str) -> String {
    format!(
        "fn hidden() -> int {{ {hidden} }}\n{OBSERVER}
pub meta fn inspect() -> (str, int, int, int, int) {{ macro(observe(quote({operand}))) }}
"
    )
}

fn original_observation(source: &str, operand: &str) -> Result<VirtualPackage, String> {
    let start = source.find(operand).ok_or("missing operand")?;
    let before = source.get(..start).ok_or("missing context")?;
    let line = before.lines().count();
    let column = before.lines().last().ok_or("missing line")?.chars().count() + 1;
    let end = start + operand.len();
    Ok(consumer(&format!(
        "Lib::inspect() == (\"{operand}\", {start}, {end}, {line}, {column})"
    )))
}

#[test]
fn interface_replays_the_original_observation() -> Result<(), String> {
    let operand = "3  +  4";
    let source = observed_module("\n  42\n", operand);
    let mut client = original_observation(&source, operand)?;
    client.insert("dep/lib.ril".into(), source.as_bytes().to_vec());
    success(&client)?;
    let published = publish(&library(&source))?;
    let mut iface_client = original_observation(&source, operand)?;
    install(&mut iface_client, &published)?;
    success(&iface_client)
}

fn warm_check(
    client: &mut VirtualPackage,
    original: &Interface,
    changed: &Interface,
) -> Result<(), String> {
    assert_eq!(original.abi_hash, changed.abi_hash);
    assert_ne!(original.eval_hash, changed.eval_hash);
    let compiler = Driver.incremental(CompileOptions::default());
    for (interface, hits, passes) in [
        (original, 0, true),
        (original, 1, true),
        (changed, 0, false),
    ] {
        install(client, interface)?;
        compiler.reset_stats();
        let diagnostics = compiler.check(client, Stage::Access).result.diagnostics;
        if passes {
            assert!(diagnostics.is_empty(), "{diagnostics:?}");
        } else {
            assert!(
                diagnostics
                    .iter()
                    .any(|error| error.code == Some(Code::E0830)),
                "{diagnostics:?}"
            );
        }
        assert_eq!(
            compiler
                .stats()
                .ok_or("missing query statistics")?
                .check_hits,
            hits
        );
    }
    Ok(())
}

#[test]
fn identical_declarations_keep_distinct_original_coordinates_in_the_parse_cache()
-> Result<(), String> {
    let operand = "3  +  4";
    let source = observed_module("42", operand);
    let original = publish(&library(&source))?;
    let moved = publish(&library(&observed_module("\n    42\n", operand)))?;
    assert_eq!(original.modules, moved.modules);
    let mut client = original_observation(&source, operand)?;
    warm_check(&mut client, &original, &moved)
}

#[test]
fn same_length_trivia_changes_recompute_an_observed_argument() -> Result<(), String> {
    let operand = "3  +  4";
    let source = observed_module("42", operand);
    let original = publish(&library(&source))?;
    let revised = publish(&library(&observed_module("42", "3 +   4")))?;
    assert_eq!(original.observations, revised.observations);
    let mut client = original_observation(&source, operand)?;
    warm_check(&mut client, &original, &revised)
}

#[test]
fn macro_blocks_replay_static_locals_and_invalidate_on_edits() -> Result<(), String> {
    let provider = |number| {
        publish(&library(&format!(
            r#"pub meta fn answer() -> int {{
    macro {{ let value = {number}; quote(value + 1) }}
}}"#
        )))
    };
    let original = provider(41)?;
    let changed = provider(40)?;
    let module = original
        .modules
        .get("pkg/lib.ril")
        .ok_or("missing interface module")?;
    assert!(
        module.contains("macro { let value = 41; quote(value + 1) }"),
        "{module}"
    );
    let mut client = consumer("Lib::answer() == 42");
    warm_check(&mut client, &original, &changed)
}

#[test]
fn interface_replays_generic_macro_blocks_but_exports_concrete_members() -> Result<(), String> {
    let provider = library(
        r#"use std/macro
meta fn publish(name: str) -> Macro::Declarations {
    let id = Macro::identifier(name)
    quote { pub type quote[id] = int }
}
pub macro { publish("Count") }
pub type sum State {
    macro {
        let names = ["Idle", "Running"]
        names |> Macro::each(\tag -> quote { quote[Macro::identifier(tag)] })
    }
}
pub type fn Tags<Source |> Meta::Sum> -> type sum {
    <sum {
        macro {
            let labels = Meta::sum_tags(<Source>)
            labels |> Macro::each(\tag -> quote { quote[Macro::identifier(tag)] })
        }
    }>
}
pub meta fn high(number: int) -> int {
    macro { bits { integer shift_right {number} 4 } }
}
"#,
    );
    let interface = publish(&provider)?;
    let module = interface
        .modules
        .get("pkg/lib.ril")
        .ok_or("missing interface module")?;
    assert!(module.contains("labels |> Macro::each"), "{module}");
    assert!(
        module.contains("macro { bits { integer shift_right {number} 4 } }"),
        "{module}"
    );
    assert!(!module.contains("let names ="), "{module}");
    assert!(!module.contains("publish(\"Count\")"), "{module}");
    let mut client = library(
        r#"use dep/lib
pub type StateTags = Lib::Tags<Lib::State>
meta(Meta::assert(Lib::high(171) == 10))
pub fn state() -> StateTags { StateTags::Running }
pub fn count() -> Lib::Count { 42 }
"#,
    );
    install(&mut client, &interface)?;
    success(&client)
}

#[test]
fn private_meta_helper_invalidates_a_public_macro() -> Result<(), String> {
    let provider = |value| {
        publish(&library(&format!(
            "meta fn helper() -> int {{ {value} }}
pub meta fn answer() -> quote<int> {{ quote {{ helper() }} }}
"
        )))
    };
    let mut client = consumer("macro(Lib::answer()) == 7");
    warm_check(&mut client, &provider(7)?, &provider(8)?)
}

#[test]
fn definition_resources_are_resolved_at_the_provider() -> Result<(), String> {
    let source = r#"pub quote fn message() -> str { Meta::embed_text("assets/site.txt") }"#;
    let mut lib = library(source);
    lib.allow_resources = true;
    lib.resources.insert(
        ("pkg".into(), "assets/site.txt".into()),
        b"provider".to_vec().into(),
    );
    let published = publish(&lib)?;
    for (path, bytes) in [
        ("dep/lib.ril", source.as_bytes().to_vec()),
        (
            "dep/lib.rili",
            published.encode().map_err(|error| error.to_string())?,
        ),
    ] {
        let mut client = consumer("macro(Lib::message()) == \"provider\"");
        client.insert(path.into(), bytes);
        client.allow_resources = true;
        client
            .resource_roots
            .insert("dep".into(), vec!["assets".into()]);
        client.resources.insert(
            ("pkg".into(), "assets/site.txt".into()),
            b"consumer".to_vec().into(),
        );
        if path.ends_with(".ril") {
            client.resources.insert(
                ("dep".into(), "assets/site.txt".into()),
                b"provider".to_vec().into(),
            );
        }
        success(&client).map_err(|d| format!("{path} {d}\n{:?}", published.modules))?;
    }
    Ok(())
}

#[test]
fn a_static_resource_helper_is_replayable_without_the_provider() -> Result<(), String> {
    let source = r#"pub meta fn text() -> str { Meta::embed_text("assets/site.txt") }
pub quote fn message() -> str { text() }
meta let PRIVATE = Meta::embed_text("assets/private.txt")
"#;
    let mut lib = library(source);
    lib.allow_resources = true;
    lib.resources.insert(
        ("pkg".into(), "assets/private.txt".into()),
        b"private".to_vec().into(),
    );
    lib.resources.insert(
        ("pkg".into(), "assets/site.txt".into()),
        b"hello".to_vec().into(),
    );
    let published = publish(&lib)?;
    assert_eq!(published.blobs.len(), 1, "{:?}", published.modules);
    let mut client = consumer("macro(Lib::message()) == \"hello\"");
    install(&mut client, &published)?;
    success(&client)?;
    lib.resources.insert(
        ("pkg".into(), "assets/site.txt".into()),
        b"changed".to_vec().into(),
    );
    warm_check(&mut client, &published, &publish(&lib)?)
}

#[test]
fn a_public_macro_cannot_export_a_private_resource() {
    let source = r#"meta let PRIVATE = Meta::embed_text("assets/private.txt")
pub quote fn message() -> str { PRIVATE }
"#;
    let mut lib = library(source);
    lib.allow_resources = true;
    lib.resources.insert(
        ("pkg".into(), "assets/private.txt".into()),
        b"private".to_vec().into(),
    );
    let result = Driver.interface(&lib);
    assert!(result.is_err_and(|errors| errors.iter().any(|error| error.code == Some(Code::E0201))));
}

#[test]
fn missing_resources_never_fall_back_to_the_caller() {
    let mut client = consumer("macro(Lib::message()) == \"caller\"");
    client.insert(
        "dep/lib.ril".into(),
        br#"pub quote fn message() -> str { Meta::embed_text("assets/site.txt") }"#.to_vec(),
    );
    client.allow_resources = true;
    client
        .resource_roots
        .insert("dep".into(), vec!["assets".into()]);
    client.resources.insert(
        ("pkg".into(), "assets/site.txt".into()),
        b"caller".to_vec().into(),
    );
    let result = Driver.check(&client, Stage::Access);
    assert!(
        result
            .result
            .diagnostics
            .iter()
            .any(|d| d.code == Some(Code::E0208)),
        "{:?}",
        result.result.diagnostics
    );
}

#[test]
fn resource_arguments_preserve_the_callers_mount() -> Result<(), String> {
    let provider = publish(&library("pub quote fn pass(value: str) -> str { value }"))?;
    let mut client =
        consumer(r#"macro(Lib::pass(Meta::embed_text("assets/site.txt"))) == "caller""#);
    install(&mut client, &provider)?;
    client.allow_resources = true;
    client.resources.insert(
        ("pkg".into(), "assets/site.txt".into()),
        b"caller".to_vec().into(),
    );
    success(&client)
}

#[test]
fn changing_only_the_dependency_macro_body_rechecks_the_actual_use() -> Result<(), String> {
    let provider = |value| {
        publish(&library(&format!(
            "pub meta fn answer() -> quote<int> {{ quote {{ {value} }} }}"
        )))
    };
    let mut client = consumer("macro(Lib::answer()) == 7");
    warm_check(&mut client, &provider(7)?, &provider(8)?)
}

#[test]
fn template_bytes_are_replayed_verbatim_and_text_is_normalized() -> Result<(), String> {
    let source = r##"pub quote fn raw() -> bytes { Meta::embed_bytes(#"assets/site.txt"#) }
pub quote fn text() -> str { Meta::embed_text("assets/site.txt") }
"##;
    let mut lib = library(source);
    lib.allow_resources = true;
    lib.resources.insert(
        ("pkg".into(), "assets/site.txt".into()),
        b"x\r\n".to_vec().into(),
    );
    let published = publish(&lib)?;
    assert_eq!(published.blobs.len(), 2);
    assert!(
        published
            .modules
            .values()
            .all(|source| !source.contains("assets/"))
    );
    let mut client =
        consumer(r#"macro(Lib::raw()) == bytes"x\r\n" && macro(Lib::text()) == "x\n""#);
    install(&mut client, &published)?;
    success(&client)
}

#[test]
fn direct_static_implementation_calls_include_transitive_resources() -> Result<(), String> {
    let source = r#"pub meta fn text() -> str { Meta::embed_text("assets/site.txt") }
meta fn helper() -> str { text() }
pub meta fn message() -> quote<str> {
    let content = helper()
    quote { content }
}
"#;
    let mut lib = library(source);
    lib.allow_resources = true;
    lib.resources.insert(
        ("pkg".into(), "assets/site.txt".into()),
        b"visible".to_vec().into(),
    );
    let published = publish(&lib)?;
    assert_eq!(
        published.blobs.values().next().map(Vec::as_slice),
        Some(b"visible".as_slice())
    );
    assert!(
        published
            .modules
            .values()
            .all(|source| !source.contains("assets/"))
    );
    let mut client = consumer(r#"macro(Lib::message()) == "visible""#);
    install(&mut client, &published)?;
    success(&client)
}

#[test]
fn quoted_and_foreign_domain_text_do_not_grant_resource_access() -> Result<(), String> {
    let source = r#"pub quote fn quoted() -> str { macro(render(quote(Meta::embed_text("assets/private.txt")))) }
pub quote fn foreign() -> str { macro(render { Meta::embed_text("assets/private.txt") }) }
"#;
    let mut lib = library(source);
    lib.allow_resources = true;
    lib.resources.insert(
        ("pkg".into(), "assets/private.txt".into()),
        b"secret".to_vec().into(),
    );
    assert!(publish(&lib)?.blobs.is_empty());
    Ok(())
}

#[test]
fn match_patterns_do_not_publish_resources_but_their_output_templates_do() -> Result<(), String> {
    let source = r#"pub quote fn select(body: Macro::Body) -> str {
    quote[match body {
        quote { Meta::embed_text("assets/private.txt") } ->
            quote { Meta::embed_text("assets/site.txt") }
        _ -> quote { "other" }
    }]
}
"#;
    let mut lib = library(source);
    lib.allow_resources = true;
    lib.resources.insert(
        ("pkg".into(), "assets/site.txt".into()),
        b"public".to_vec().into(),
    );
    lib.resources.insert(
        ("pkg".into(), "assets/private.txt".into()),
        b"secret".to_vec().into(),
    );
    let published = publish(&lib)?;
    assert_eq!(published.blobs.len(), 1);
    assert_eq!(
        published.blobs.values().next().map(Vec::as_slice),
        Some(b"public".as_slice())
    );
    Ok(())
}

#[test]
fn macro_helpers_bind_at_the_declaring_module_in_source_and_interface() -> Result<(), String> {
    let source = r"
meta fn transform(input: int) -> int { input * 2 }
pub meta fn number(input: int) -> quote<int> {
    let answer = transform(input)
    quote { answer }
}
";
    let published = publish(&library(source))?;
    for interface in [false, true] {
        let mut client = consumer("macro(Lib::number(21)) == 42");
        client.insert(
            client.entry.clone(),
            br"
use dep/lib
meta fn transform(input: int) -> int { input + 1 }
meta(Meta::assert(macro(Lib::number(21)) == 42))
fn main() -> () {}
"
            .to_vec(),
        );
        if interface {
            install(&mut client, &published)?;
        } else {
            client.insert("dep/lib.ril".into(), source.as_bytes().to_vec());
        }
        success(&client)?;
    }
    Ok(())
}
