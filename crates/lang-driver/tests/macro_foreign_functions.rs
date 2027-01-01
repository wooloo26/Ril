#![forbid(unsafe_code)]

use lang_driver::Driver;
use lang_source::{diag::Code, target::CompileTarget};
use lang_test::{Stage, Unit, VirtualPackage};

const PROVIDER: &str = r#"
use std/platform

meta[Platform::NATIVE_SYS]
pub sub Host {
    use std/template

    macro fn operations(meta names: []str) -> Macro::ForeignFunctions {
        names |> Template::each(\name -> {
            let symbol = Macro::identifier(name)
            macro { fn macro[symbol](input: U32) @no(io) -> U32 }
        })
    }

    pub ffi(c) Native {
        fn manual(input: U32) @no(io) -> U32
        macro(operations(["start", "finish"]))
    }

    pub ffi(js: "./device.mjs") Web {
        macro(operations(["web_read"]))
    }

    pub ffi(py: "device") Python {
        macro(operations(["python_read"]))
    }
}
"#;

fn library(source: &str, target: CompileTarget) -> VirtualPackage {
    let mut package = VirtualPackage::new(Unit::Lib);
    package.target = target;
    package.entry = "pkg/bridge.ril".into();
    package.insert(package.entry.clone(), source.as_bytes().to_vec());
    package
}

fn consumers(provider: &str, target: CompileTarget) -> Result<[VirtualPackage; 2], String> {
    let interface = Driver
        .interface(&library(provider, target))
        .map_err(|errors| format!("publish {target}: {errors:?}"))?;
    let make = |path: &str, bytes: Vec<u8>| {
        let mut package = VirtualPackage::new(Unit::Lib);
        package.target = target;
        package.insert(path.into(), bytes);
        package
    };
    Ok([
        make("dep/bridge.ril", provider.as_bytes().to_vec()),
        make(
            "dep/bridge.rili",
            interface.encode().map_err(|error| error.to_string())?,
        ),
    ])
}

#[test]
fn target_checks_cover_generated_foreign_members_in_source_and_interface() -> Result<(), String> {
    for target in [
        CompileTarget::Native,
        CompileTarget::C,
        CompileTarget::JsNode,
        CompileTarget::JsBrowser,
        CompileTarget::Py,
    ] {
        for mut client in consumers(PROVIDER, target)? {
            let source = r#"
use dep/bridge
use std/platform
pub fn portable(value: U32) -> U32 {
    meta if Platform::IS_C_FAMILY {
        Bridge::Host::Native::finish(Bridge::Host::Native::manual(Bridge::Host::Native::start(value)))
    } else { value }
}
"#;
            client.insert(client.entry.clone(), source.as_bytes().to_vec());
            let diagnostics = Driver.check(&client, Stage::Access).result.diagnostics;
            assert!(
                diagnostics.is_empty(),
                "portable on {target}: {diagnostics:?}"
            );
            let extra = match target {
                CompileTarget::Native | CompileTarget::C => "",
                CompileTarget::JsNode | CompileTarget::JsBrowser => {
                    "pub fn local(value: U32) -> U32 { Bridge::Host::Web::web_read(value) }"
                }
                CompileTarget::Py => {
                    "pub fn local(value: U32) -> U32 { Bridge::Host::Python::python_read(value) }"
                }
            };
            let source = format!(
                "use dep/bridge\npub fn direct(value: U32) -> U32 {{ Bridge::Host::Native::start(value) }}\n{extra}\n"
            );
            client.insert(client.entry.clone(), source.into_bytes());
            let diagnostics = Driver.check(&client, Stage::Access).result.diagnostics;
            if matches!(target, CompileTarget::Native | CompileTarget::C) {
                assert!(
                    diagnostics.is_empty(),
                    "direct on {target}: {diagnostics:?}"
                );
            } else {
                assert_eq!(
                    diagnostics.len(),
                    2,
                    "live calls on {target}: {diagnostics:?}"
                );
                assert!(
                    diagnostics
                        .iter()
                        .all(|issue| issue.code == Some(Code::E0911)),
                    "{target}: {diagnostics:?}"
                );
            }
        }
    }
    Ok(())
}

#[test]
fn generated_and_handwritten_members_are_reflected_and_exported_together() -> Result<(), String> {
    let interface = Driver
        .interface(&library(PROVIDER, CompileTarget::Native))
        .map_err(|errors| format!("{errors:?}"))?;
    let module = interface
        .modules
        .get("pkg/bridge.ril")
        .ok_or("missing bridge")?;
    assert!(!module.contains("macro(operations("), "{module}");
    for member in ["manual", "start", "finish"] {
        assert!(
            interface
                .functions
                .keys()
                .any(|name| name.ends_with(&format!("::Host::Native::{member}"))),
            "{:?}\n{module}",
            interface.functions.keys()
        );
    }
    for mut client in consumers(PROVIDER, CompileTarget::Native)? {
        client.insert(
            client.entry.clone(),
            br#"
use dep/bridge
meta(Meta::assert(Meta::functions(<Bridge::Host::Native>) == ["finish", "manual", "start"]))
"#
            .to_vec(),
        );
        let errors = Driver.check(&client, Stage::Access).result.diagnostics;
        assert!(errors.is_empty(), "{errors:?}");
    }
    Ok(())
}

#[test]
fn generated_foreign_functions_must_satisfy_the_same_contracts_as_handwritten_ones() {
    let mut failures = Vec::new();
    for (member, code) in [
        ("fn absent() -> U32", Code::E0912),
        ("fn generic<T>(input: T) @io -> T", Code::E0120),
        ("fn main() @io -> ()", Code::E0904),
        ("fn body() @io -> U32 { 0 }", Code::E0120),
        ("fn duplicate() @io -> U32", Code::E0203),
        ("fn invalid() @io @no(panic) -> bool", Code::E0912),
    ] {
        let direct = format!("pub ffi(c) Raw {{ fn duplicate() @io -> U32\n{member}\n}}");
        let generated = format!(
            "macro fn members() -> Macro::ForeignFunctions {{ macro {{ {member} }} }}\npub ffi(c) Raw {{ fn duplicate() @io -> U32\nmacro(members())\n}}"
        );
        for source in [direct, generated] {
            let errors = Driver
                .check(&library(&source, CompileTarget::Native), Stage::Access)
                .result
                .diagnostics;
            if !errors.iter().any(|issue| issue.code == Some(code)) {
                failures.push(format!("{source}\nexpected {code:?}: {errors:?}"));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn a_private_foreign_namespace_is_not_a_public_macro_export() -> Result<(), String> {
    let provider = r#"
macro fn operations() -> Macro::ForeignFunctions {
    macro { fn hidden(input: U32) @no(io) -> U32 }
}
ffi(c) Device {
    fn private_read(input: U32) @no(io) -> U32
    macro(operations())
}
pub fn read(input: U32) -> U32 { Device::hidden(input) }
"#;
    let interface = Driver
        .interface(&library(provider, CompileTarget::Native))
        .map_err(|errors| format!("{errors:?}"))?;
    for mut client in consumers(provider, CompileTarget::Native)? {
        client.insert(
            client.entry.clone(),
            b"use dep/bridge\nfn access(value: U32) -> U32 { Bridge::Device::hidden(value) }\n"
                .to_vec(),
        );
        let errors = Driver.check(&client, Stage::Access).result.diagnostics;
        assert!(
            errors
                .iter()
                .any(|error| matches!(error.code, Some(Code::E0201 | Code::E0209))),
            "{errors:?}"
        );
    }
    assert_eq!(
        interface.functions.keys().collect::<Vec<_>>(),
        ["pkg/bridge.ril::read"]
    );
    Ok(())
}

#[test]
fn imported_generators_preserve_member_attributes() -> Result<(), String> {
    let provider = r#"
use std/platform
pub macro fn operation(meta name: str) -> Macro::ForeignFunctions {
    let symbol = Macro::identifier(name)
    macro {
        meta[Platform::NATIVE_SYS]
        fn macro[symbol](input: U32) @no(io) -> U32
    }
}
"#;
    for (target, family, available) in [
        (CompileTarget::Native, "c", true),
        (CompileTarget::C, "c", true),
        (CompileTarget::JsNode, "js", false),
        (CompileTarget::JsBrowser, "js", false),
        (CompileTarget::Py, "py", false),
    ] {
        for mut client in consumers(provider, target)? {
            client.insert(
                client.entry.clone(),
                format!(
                    r#"
use dep/bridge
pub ffi({family}) Device {{ macro(Bridge::operation("read")) }}
pub fn access(value: U32) -> U32 {{ Device::read(value) }}
"#
                )
                .into_bytes(),
            );
            let errors = Driver.check(&client, Stage::Access).result.diagnostics;
            if available {
                assert!(errors.is_empty(), "member on {target}: {errors:?}");
            } else {
                assert!(
                    errors.iter().any(|error| error.code == Some(Code::E0911)),
                    "member on {target}: {errors:?}"
                );
            }
        }
    }
    Ok(())
}

#[test]
fn same_named_functions_keep_distinct_exports_and_original_c_symbols() -> Result<(), String> {
    let provider = r#"
pub sub Host {
    use std/ffi
    macro fn declarations() -> Macro::ForeignFunctions {
        macro {
            fn read(input: U32) @no(io) -> U32
            meta[Ffi::Symbol::("chosen_reader")]
            fn configured(input: U32) @no(io) -> U32
        }
    }
    pub ffi(c) Device { macro(declarations()) }
}
pub ffi(c) Channel { fn read(input: U32) @no(io) -> U32 }
pub fn read(input: U32) -> U32 { input }
"#;
    let interface = Driver
        .interface(&library(provider, CompileTarget::Native))
        .map_err(|errors| format!("{errors:?}"))?;
    for member in [
        "read",
        "Channel::read",
        "Host::Device::read",
        "Host::Device::configured",
    ] {
        let key = format!("pkg/bridge.ril::{member}");
        assert!(
            interface
                .functions
                .get(&key)
                .is_some_and(|export| export.public),
            "{key}: {:?}",
            interface.functions.keys()
        );
    }
    for mut client in consumers(provider, CompileTarget::Native)? {
        client.unit = Unit::Bin;
        client.insert(
            client.entry.clone(),
            br#"
use dep/bridge
fn main() -> () {
    let _ = Bridge::Host::Device::configured(Bridge::Host::Device::read(Bridge::Channel::read(5)))
}
"#
            .to_vec(),
        );
        let diagnostics = Driver.check(&client, Stage::Access).result.diagnostics;
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        #[cfg(feature = "native")]
        {
            let program = Driver
                .lower(&client)
                .map_err(|errors| format!("{errors:?}"))?;
            for (name, symbol) in [
                ("Channel::read", "channel_read"),
                ("Host::Device::read", "device_read"),
                ("Host::Device::configured", "chosen_reader"),
            ] {
                let key = format!("dep/bridge.ril::{name}");
                assert!(
                    program
                        .foreign_fns
                        .iter()
                        .any(|member| member.ril_name == key && member.symbol == symbol),
                    "{key} / {symbol}: {:?}",
                    program.foreign_fns
                );
            }
        }
    }
    Ok(())
}

#[test]
fn republishing_an_imported_foreign_generator_keeps_its_attribute_binding() -> Result<(), String> {
    let generator = r#"
use std/platform
pub macro fn operation(meta name: str) -> Macro::ForeignFunctions {
    let symbol = Macro::identifier(name)
    macro {
        meta[Platform::NATIVE_SYS]
        fn macro[symbol](input: U32) @no(io) -> U32
    }
}
"#;
    for (target, family) in [(CompileTarget::Native, "c"), (CompileTarget::JsNode, "js")] {
        let dependency = Driver
            .interface(&library(generator, target))
            .map_err(|errors| format!("{errors:?}"))?
            .encode()
            .map_err(|error| error.to_string())?;
        let mut facade = VirtualPackage::new(Unit::Lib);
        facade.target = target;
        facade.entry = "pkg/device.ril".into();
        facade.insert("dep/bridge.rili".into(), dependency.clone());
        facade.insert(
            facade.entry.clone(),
            format!(
                r#"
use dep/bridge
pub ffi({family}) Device {{ macro(Bridge::operation("read")) }}
"#
            )
            .into_bytes(),
        );
        let rendered = Driver
            .interface(&facade)
            .map_err(|errors| format!("facade {errors:?}"))?;
        let mut package = VirtualPackage::new(Unit::Lib);
        package.target = target;
        package.insert("dep/bridge.rili".into(), dependency);
        package.insert(
            "host/device.rili".into(),
            rendered.encode().map_err(|error| error.to_string())?,
        );
        package.insert(
            package.entry.clone(),
            b"use host/device as Api\npub fn run(value: U32) -> U32 { Api::Device::read(value) }"
                .to_vec(),
        );
        let errors = Driver.check(&package, Stage::Access).result.diagnostics;
        if target == CompileTarget::Native {
            assert!(errors.is_empty(), "{errors:?}\n{:?}", rendered.modules);
        } else {
            assert!(
                errors.iter().any(|issue| issue.code == Some(Code::E0911)),
                "{errors:?}\n{:?}",
                rendered.modules
            );
        }
    }
    Ok(())
}
