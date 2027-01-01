#![forbid(unsafe_code)]

use lang_driver::{CompileOptions, Driver, load_package};
use lang_source::diag::Code;
use lang_test::{Stage, Unit};
use std::fs;

const SOURCE: &str = r#"
quote fn read(body: Macro::Body) -> str {
    quote[match body {
        quote { value {let input: str} } -> quote { input }
        _ -> Meta::compile_error("expected a value")
    }]
}
meta(Meta::assert(macro(read { value {Meta::embed_text("assets/site.txt")} }) == "one"))
fn main() -> () {}
"#;

fn package(source: &str) -> Result<tempfile::TempDir, Box<dyn std::error::Error>> {
    let dir = tempfile::tempdir()?;
    let root = dir.path();
    fs::create_dir(root.join("src"))?;
    fs::create_dir(root.join("assets"))?;
    fs::write(
        root.join("ril.toml"),
        "[package]\nname = \"test\"\nentry = \"src/main.ril\"\n",
    )?;
    fs::write(root.join("src/main.ril"), source)?;
    fs::write(root.join("assets/site.txt"), "one")?;
    Ok(dir)
}

#[test]
fn changed_file_inside_a_captured_host_expression_invalidates_the_check()
-> Result<(), Box<dyn std::error::Error>> {
    let dir = package(SOURCE)?;
    let compiler = Driver.incremental(CompileOptions::default());
    let original = load_package(dir.path(), Unit::Bin)?;
    let first = compiler.check(&original, Stage::Access).result.diagnostics;
    assert!(first.is_empty(), "{first:?}");
    fs::write(dir.path().join("assets/site.txt"), "two")?;
    let changed = load_package(dir.path(), Unit::Bin)?;
    let cold = Driver.check(&changed, Stage::Access).result.diagnostics;
    assert!(cold.iter().any(|d| d.code == Some(Code::E0830)), "{cold:?}");
    let warm = compiler.check(&changed, Stage::Access).result.diagnostics;
    assert_eq!(warm, cold);
    Ok(())
}

const DYNAMIC: &str = r#"
meta fn read(name: str) -> str { Meta::embed_text("assets/{name}.txt") }
meta fn content() -> quote<str> {
    let text = read("site")
    quote { text }
}
meta(Meta::assert(macro(content()) == "one"))
fn main() -> () {}
"#;

#[test]
fn computed_static_helper_paths_are_checked_on_disk_cache_hits()
-> Result<(), Box<dyn std::error::Error>> {
    let dir = package(DYNAMIC)?;
    let cache_dir = tempfile::tempdir()?;
    let compiled =
        || Driver.with_disk_cache(CompileOptions::default(), cache_dir.path().to_owned());
    let original = load_package(dir.path(), Unit::Bin)?;
    assert!(original.resources.is_empty());
    let first = compiled()
        .check(&original, Stage::Access)
        .result
        .diagnostics;
    assert!(first.is_empty(), "{first:?}");
    let fresh = compiled();
    let unchanged = fresh.check(&original, Stage::Access).result.diagnostics;
    assert!(unchanged.is_empty(), "{unchanged:?}");
    assert_eq!(fresh.stats().ok_or("missing stats")?.disk_hits, 1);
    fs::write(dir.path().join("assets/site.txt"), "two")?;
    let changed = load_package(dir.path(), Unit::Bin)?;
    let disk = compiled().check(&changed, Stage::Access).result.diagnostics;
    let cold = Driver.check(&changed, Stage::Access).result.diagnostics;
    assert!(cold.iter().any(|d| d.code == Some(Code::E0830)), "{cold:?}");
    assert_eq!(disk, cold);
    Ok(())
}

#[test]
fn a_missing_capture_recovers_without_editing_ril() -> Result<(), Box<dyn std::error::Error>> {
    let dir = package(SOURCE)?;
    let compiler = Driver.incremental(CompileOptions::default());
    fs::remove_file(dir.path().join("assets/site.txt"))?;
    let absent = load_package(dir.path(), Unit::Bin)?;
    let missing = compiler.check(&absent, Stage::Access).result.diagnostics;
    assert!(
        missing.iter().any(|d| d.code == Some(Code::E0208)),
        "{missing:?}"
    );
    fs::write(dir.path().join("assets/site.txt"), "one")?;
    let restored = load_package(dir.path(), Unit::Bin)?;
    let diagnostics = compiler.check(&restored, Stage::Access).result.diagnostics;
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    Ok(())
}

#[test]
fn changing_a_condition_replaces_the_dependencies_of_the_previous_branch()
-> Result<(), Box<dyn std::error::Error>> {
    let dir = package(
        r#"
meta fn read(name: str) -> str { Meta::embed_text("assets/{name}.txt") }
meta let NAME = read("switch")
meta(Meta::assert(read(NAME) == "one"))
fn main() -> () {}
"#,
    )?;
    fs::write(dir.path().join("assets/switch.txt"), "site")?;
    fs::write(dir.path().join("assets/other.txt"), "one")?;
    let compiler = Driver.incremental(CompileOptions::default());
    let verify = |hits| -> Result<(), Box<dyn std::error::Error>> {
        compiler.reset_stats();
        let inputs = load_package(dir.path(), Unit::Bin)?;
        let result = compiler.check(&inputs, Stage::Access).result.diagnostics;
        assert!(result.is_empty(), "{result:?}");
        assert_eq!(compiler.stats().ok_or("missing stats")?.check_hits, hits);
        Ok(())
    };
    verify(0)?;
    verify(1)?;
    fs::write(dir.path().join("assets/switch.txt"), "other")?;
    verify(0)?;
    fs::remove_file(dir.path().join("assets/site.txt"))?;
    verify(1)?;
    Ok(())
}

#[test]
fn published_values_track_computed_resource_paths() -> Result<(), Box<dyn std::error::Error>> {
    let dir = package(
        r#"
meta let NAME = "site"
pub meta let LABEL = Meta::embed_text("assets/{NAME}.txt")
"#,
    )?;
    fs::rename(
        dir.path().join("src/main.ril"),
        dir.path().join("src/test.ril"),
    )?;
    let compiler = Driver.incremental(CompileOptions::default());
    let interface = || -> Result<_, String> {
        let package = load_package(dir.path(), Unit::Lib)?;
        assert!(package.resources.is_empty());
        compiler
            .interface(&package)
            .map_err(|errors| format!("{errors:?}"))
    };
    let first = interface()?;
    let same = interface()?;
    assert_eq!(first.eval_hash, same.eval_hash);
    assert_eq!(
        compiler
            .stats()
            .ok_or("missing stats")?
            .interface_build_hits,
        1
    );
    fs::write(dir.path().join("assets/site.txt"), "two")?;
    let next = interface()?;
    assert_ne!(first.eval_hash, next.eval_hash);
    assert_eq!(
        next.blobs.values().next().map(Vec::as_slice),
        Some(b"two".as_slice())
    );
    Ok(())
}

#[test]
fn opaque_text_does_not_create_a_resource_dependency() -> Result<(), Box<dyn std::error::Error>> {
    let dir = package(
        r#"
quote fn plain(text: Macro::Text) -> str { text }
fn main() -> () { let _ = macro(plain { Meta::embed_text("assets/site.txt") }) }
"#,
    )?;
    let compiler = Driver.incremental(CompileOptions::default());
    let check = || -> Result<(), String> {
        let package = load_package(dir.path(), Unit::Bin)?;
        assert!(package.resources.is_empty());
        let result = compiler.check(&package, Stage::Access).result.diagnostics;
        assert!(result.is_empty(), "{result:?}");
        Ok(())
    };
    check()?;
    fs::remove_file(dir.path().join("assets/site.txt"))?;
    check()?;
    assert_eq!(compiler.stats().ok_or("missing stats")?.check_hits, 1);
    Ok(())
}
