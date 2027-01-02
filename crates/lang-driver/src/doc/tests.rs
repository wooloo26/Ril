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
pub quote fn inspect(value: quote<int>) -> str {
    quote[{ let hidden_body = value.view.source; quote(hidden_body) }]
}
quote fn hidden() -> int { 1 }
pub meta fn generate(value: quote<int>) -> quote<int> { quote { quote[value] + 1 } }
pub use pkg/helpers::each as repeat
",
    )
    .map_err(|error| error.to_string())?;
    fs::write(
        folder.join("helpers.ril"),
        r"pub quote fn each<Element>(
    value: Element,
    meta generate: fn(quote<Element>) -> quote<Element>,
) -> Element { quote[generate(quote(value))] }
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
        .find(|item| item.qualified == "Examples::inspect" && item.kind == "quote fn")
        .ok_or("missing macro declaration")?;
    assert_eq!(
        definition.signature,
        "pub quote fn inspect(value: quote<int>) -> str"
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
    assert!(items.iter().any(|item| item.kind == "meta fn"
        && item.signature == "pub meta fn generate(value: quote<int>) -> quote<int>"));
    assert!(!report.to_text(false, true).contains("hidden_body"));
    let matches = build_path_doc(
        &compiler,
        &entry,
        &DocQuery {
            search: Some("generate: fn".to_owned()),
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
    assert_eq!(item.kind, "quote fn");
    Ok(())
}

#[test]
fn generated_public_api_is_visible_in_docs_and_no_gc_queries() -> Result<(), String> {
    let directory = tempfile::tempdir().map_err(|error| error.to_string())?;
    let folder = directory.path().join("src");
    fs::create_dir(&folder).map_err(|error| error.to_string())?;
    fs::write(
        directory.path().join("ril.toml"),
        "[package]\nname = \"sample\"\n",
    )
    .map_err(|e| e.to_string())?;
    let entry = folder.join("sample.ril");
    let helper = folder.join("helper.ril");
    fs::write(&entry, "pub use pkg/helper::answer as get_answer\n").map_err(|e| e.to_string())?;
    fs::write(
        &helper,
        r#"pub meta fn publish(name: str, type_name: str) -> Macro::Declarations {
    let id = Macro::identifier(name)
    let label = Macro::identifier(type_name)
    quote {
        pub type quote[label] = .{ count: int }
        pub fn quote[id]() -> int { 42 }
    }
}
pub macro(publish("answer", "Counter"))
-- Ordinary API after a generated declaration.
pub fn after() -> int { answer() }
"#,
    )
    .map_err(|error| error.to_string())?;
    let compiler = Compiler::new(Default::default());
    let direct = build_path_doc(&compiler, &helper, &DocQuery::default())?;
    let items = &direct.modules.first().ok_or("missing module")?.items;
    assert!(
        items.iter().any(|item| item.name == "answer"
            && item.kind == "fn"
            && !item.signature.contains("42"))
    );
    assert!(
        items
            .iter()
            .any(|item| item.name == "Counter" && item.kind == "type")
    );
    assert!(
        items
            .iter()
            .any(|item| item.name == "publish" && item.kind == "meta fn")
    );
    assert!(items.iter().any(|item| item.name == "after"
        && item.doc.as_deref() == Some("Ordinary API after a generated declaration.")));
    for profile in [super::NoProfile::NONE, super::NoProfile::NOGC] {
        let query = DocQuery {
            expand: true,
            no_filter: profile,
            ..DocQuery::default()
        };
        let exported = build_path_doc(&compiler, &entry, &query)?;
        assert!(
            exported
                .modules
                .iter()
                .flat_map(|module| &module.items)
                .any(|item| item.qualified == "Sample::get_answer"),
            "{exported:?}"
        );
        let direct = build_path_doc(&compiler, &helper, &query)?;
        for name in ["answer", "after"] {
            assert!(
                direct
                    .modules
                    .iter()
                    .flat_map(|module| &module.items)
                    .any(|item| item.name == name),
                "{direct:?}"
            );
        }
    }
    Ok(())
}

#[test]
fn macro_blocks_document_public_output_but_keep_static_locals_private() -> Result<(), String> {
    let directory = tempfile::tempdir().map_err(|e| e.to_string())?;
    let entry = directory.path().join("generated.ril");
    fs::write(
        &entry,
        r#"pub meta fn publish(name: str) -> Macro::Declarations {
    let id = Macro::identifier(name)
    quote { pub fn quote[id]() -> int { 42 } }
}
pub macro {
    let local_name = "answer"
    publish(local_name)
}
"#,
    )
    .map_err(|e| e.to_string())?;
    let report = build_path_doc(&Compiler::default(), &entry, &DocQuery::default())?;
    let items = &report.modules.first().ok_or("missing module")?.items;
    assert!(
        items
            .iter()
            .any(|item| item.name == "answer" && item.kind == "fn"),
        "{report:?}"
    );
    assert!(!report.to_text(false, true).contains("local_name"));
    Ok(())
}

#[test]
fn body_only_expansion_does_not_shift_filtered_documentation() -> Result<(), String> {
    let directory = tempfile::tempdir().map_err(|error| error.to_string())?;
    let entry = directory.path().join("simple.ril");
    fs::write(
        &entry,
        r#"quote fn increment(value: int) -> int { value + 1 }
pub fn before() -> int { macro(increment(41)) }
pub fn after() -> int { before() }
"#,
    )
    .map_err(|e| e.to_string())?;
    let docs = build_path_doc(
        &Compiler::new(Default::default()),
        &entry,
        &DocQuery {
            no_filter: super::NoProfile::NOGC,
            ..DocQuery::default()
        },
    )?;
    let items = &docs.modules.first().ok_or("missing module")?.items;
    assert!(items.iter().any(|item| item.name == "after"));
    Ok(())
}
