use super::{Compiler, DocQuery, build_path_doc};
use std::fs;

#[test]
fn macro_signatures_are_public_searchable_and_distinct_from_functions() -> Result<(), String> {
    let directory = tempfile::tempdir().map_err(|error| error.to_string())?;
    let folder = directory.path().join("src");
    fs::create_dir(&folder).map_err(|error| error.to_string())?;
    fs::write(
        directory.path().join("ril.toml"),
        "[package]\nname = \"examples\"\n",
    )
    .map_err(|error| error.to_string())?;
    let entry = folder.join("examples.ril");
    fs::write(
        &entry,
        r"pub fn inspect(value: int) -> int { value }
-- Inspect syntax without running the input.
pub macro fn inspect(quote value: int) -> str { macro { hidden_body } }
macro fn hidden() -> int { macro { 1 } }
pub use pkg/helpers::each as repeat
",
    )
    .map_err(|error| error.to_string())?;
    fs::write(
        folder.join("helpers.ril"),
        r"pub macro fn each<Element, Fragment>(
    meta elements: []Element,
    generate: macro fn(meta Element) -> Fragment,
) -> Fragment { macro { hidden_body } }
",
    )
    .map_err(|error| error.to_string())?;
    let compiler = Compiler::new(Default::default());
    let query = DocQuery {
        expand: true,
        ..DocQuery::default()
    };
    let report = build_path_doc(&compiler, &entry, &query)?;
    let items = &report.modules.first().ok_or("missing module")?.items;
    let definition = items
        .iter()
        .find(|item| item.qualified == "Examples::inspect" && item.kind == "macro fn")
        .ok_or("missing macro declaration")?;
    assert_eq!(
        definition.signature,
        "pub macro fn inspect(quote value: int) -> str"
    );
    assert_eq!(
        definition.doc.as_deref(),
        Some("Inspect syntax without running the input.")
    );
    assert!(
        items
            .iter()
            .any(|item| item.name == "inspect" && item.kind == "fn")
    );
    assert!(items.iter().all(|item| item.name != "hidden"));
    assert!(!report.to_text(false, true).contains("hidden_body"));
    let matches = build_path_doc(
        &compiler,
        &entry,
        &DocQuery {
            search: Some("generate: macro fn".to_owned()),
            ..query
        },
    )?;
    let [item] = matches
        .modules
        .first()
        .ok_or("missing macro result")?
        .items
        .as_slice()
    else {
        return Err("expected a single macro result".to_owned());
    };
    assert_eq!(item.qualified, "Examples::repeat");
    assert_eq!(item.kind, "macro fn");
    Ok(())
}
