#![forbid(unsafe_code)]

use lang_driver::Driver;
#[cfg(feature = "native")]
use lang_driver::{CompileOptions, Compiler};
use lang_source::diag::Code;
use lang_test::{Stage, Unit, VirtualPackage};

/// The source dependency and the interface dependency never coexist in one
/// package. The latter must expand from the published module on its own.
fn consumers(provider: &str, client: &str) -> Result<[VirtualPackage; 2], String> {
    let mut library = VirtualPackage::new(Unit::Lib);
    library.entry = "pkg/wire.ril".into();
    library.package_names.insert("pkg".into(), "wire".into());
    library.insert(library.entry.clone(), provider.as_bytes().to_vec());
    let published = Driver
        .interface(&library)
        .map_err(|errors| format!("{errors:?}"))?;
    let make = |path: &str, bytes| {
        let mut package = VirtualPackage::new(Unit::Bin);
        package.package_names.insert("vendor".into(), "wire".into());
        package
            .dep_mounts
            .insert(("pkg".into(), "protocol".into()), "vendor".into());
        package.insert(path.into(), bytes);
        package.insert(package.entry.clone(), client.as_bytes().to_vec());
        package
    };
    Ok([
        make("vendor/wire.ril", provider.as_bytes().to_vec()),
        make(
            "vendor/wire.rili",
            published.encode().map_err(|error| error.to_string())?,
        ),
    ])
}

#[test]
fn mounted_macro_aliases_and_reexports_expand_hygienically() -> Result<(), String> {
    let provider = r"
pub sub Flags {
    pub quote fn twice(value: int) -> (int, int) { let result = value; (result, result) }
}
";
    let client = r"
use std/test::assert
use protocol as Packet
use protocol::Flags::(twice as duplicate)
use pkg/facade as Forwarded
mut fn record(mut trace: []int) -> int {
    Array::push(mut trace, 1)
    len(ref trace)
}
fn main() -> () {
    let result = 7
    let mut trace: []int = []
    let first = macro(Packet::Flags::twice(record(mut trace)))
    let second = macro(duplicate(result))
    let third = macro(Forwarded::pair(8))
    assert(first == (1, 1) && len(ref trace) == 1)
    assert(second == (7, 7) && third == (8, 8))
}
";
    for mut package in consumers(provider, client)? {
        package.insert(
            "pkg/facade.ril".into(),
            b"pub use protocol::Flags::(twice as pair)\n".to_vec(),
        );
        let diagnostics = Driver.check(&package, Stage::Access).result.diagnostics;
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        #[cfg(feature = "native")]
        {
            let status = Compiler::incremental(CompileOptions::default())
                .execute_jit_in_process(&package)
                .map_err(|errors| format!("{errors:?}"))?;
            assert_eq!(status, 0);
        }
    }
    Ok(())
}

#[test]
fn a_public_macro_resolves_free_functions_in_the_declaring_module() -> Result<(), String> {
    let provider = r"
pub fn helper(value: int) -> int { value + 1 }
pub quote fn increment(value: int) -> int { helper(value) }
";
    let client = r"
use protocol as Packet
fn helper(value: bool) -> bool { !value }
fn main() -> () {
    let result: int = macro(Packet::increment(1))
    let _ = helper(false)
}
";
    for package in consumers(provider, client)? {
        let diagnostics = Driver.check(&package, Stage::Access).result.diagnostics;
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
    }
    Ok(())
}

#[test]
fn an_unresolved_macro_name_cannot_capture_the_callers_function() -> Result<(), String> {
    let mut library = VirtualPackage::new(Unit::Lib);
    library.entry = "pkg/wire.ril".into();
    // Both closed branches can already be checked in the provider.
    for invalid in [
        "pub quote fn missing() -> int { caller_only() }",
        r"pub meta fn missing(enabled: bool) -> quote<int> {
            if enabled { quote(caller_only()) } else { quote(0) }
        }",
    ] {
        library.insert(library.entry.clone(), invalid.as_bytes().to_vec());
        let Err(errors) = Driver.interface(&library) else {
            return Err("an invalid template cannot be published".into());
        };
        assert!(
            errors.iter().any(|issue| issue.code == Some(Code::E0204)
                && issue
                    .primary
                    .is_some_and(|span| invalid.get(span.start..span.end) == Some("caller_only"))),
            "{errors:?}"
        );
    }

    // When the template depends on caller-supplied structure, free names
    // still belong to the provider, in source and interface mode alike.
    let provider = r"pub meta fn missing(enabled: bool, supplied: quote<int>) -> quote<int> {
        if enabled { quote(caller_only() + quote[supplied]) } else { quote(0) }
    }";
    let client = r"
use protocol::(missing)
fn caller_only() -> int { 42 }
fn main() -> () { let _ = macro(missing(true, quote(7))) }
";
    for package in consumers(provider, client)? {
        let diagnostics = Driver.check(&package, Stage::Access).result.diagnostics;
        assert!(
            diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code == Some(Code::E0204)),
            "{diagnostics:?}"
        );
    }
    Ok(())
}

#[test]
fn direct_import_keeps_same_named_runtime_and_macro_bindings_separate() -> Result<(), String> {
    let provider = "pub fn choose(value: bool) -> bool { value }\npub quote fn choose(value: int) -> int { value }\n";
    let client = r"
use protocol::(choose as select)
fn main() -> () {
    let _: bool = select(true)
    let _: int = macro(select(7))
}
";
    for package in consumers(provider, client)? {
        let diagnostics = Driver.check(&package, Stage::Access).result.diagnostics;
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
    }
    Ok(())
}
