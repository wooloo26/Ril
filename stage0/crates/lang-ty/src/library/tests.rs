use super::*;
use lang_hir::{DefinitionId, DefinitionKind};
use lang_source::{
    diag::Code,
    span::{SourceFile, Span},
};
use lang_syntax::{
    lexer,
    parser::{self, FileKind},
    syntax::Expr,
};

fn source(path: &str, text: &str) -> Result<File, String> {
    let path = std::path::PathBuf::from(path);
    let source = SourceFile::from_bytes(FileId::from_path(&path), path, text.as_bytes())
        .map_err(|e| e.message)?;
    let tokens = lexer::lex(&source).map_err(|e| e.to_string())?;
    let ast = parser::parse(&source, &tokens, FileKind::Module).map_err(|e| e.to_string())?;
    Ok(File::new(source, FileKind::Module, ast, tokens))
}

fn lookup(program: &Program, module: &str, name: &str) -> Result<DefinitionId, Vec<Diagnostic>> {
    program
        .definitions()
        .find_map(|(id, def)| {
            (def.kind == DefinitionKind::Function
                && def.name.value == name
                && program.file(def.name.span.file).path == std::path::Path::new(module))
            .then_some(id)
        })
        .ok_or_else(|| vec![Diagnostic::error(Code::E0204, Span::default(), name)])
}

#[test]
fn cached_library_failures_cannot_edit_a_working_copy() -> Result<(), String> {
    use lang_source::fix::{Fix, FixSafety, TextEdit};

    let file = source("std/bytes.ril", "fn current() -> int { 42 }")?;
    let stale = file.source().span(3, 10);
    let other = Span::new(FileId::from_path("std/array.ril".as_ref()), 10, 12);
    let edit = Fix::safe_lint("mode", "Insert ref", vec![TextEdit::new(stale, "ref ")]);
    let mut errors = [
        Diagnostic::error(Code::E0510, stale, "invalid function prefix")
            .with_auto_fix(FixSafety::Safe)
            .with_fix(edit.clone()),
        Diagnostic::error(Code::E0405, other, "invalid argument mode")
            .with_label(stale, "declared here")
            .with_fix(edit),
    ];
    isolate_library_diagnostics(&mut errors, &[file]);
    let [local, dependency] = errors;
    assert_eq!(local.code, Some(Code::E0510));
    assert_eq!(local.primary, Some(Span::new(FileId::BUILTIN, 0, 0)));
    assert!(local.message.contains("std/bytes.ril"));
    assert!(local.fixes().is_empty() && local.auto_fix_hint().is_none());
    assert_eq!(dependency.primary, Some(other));
    assert!(dependency.fixes().is_empty());
    assert_eq!(
        dependency.labels().first().map(|label| label.span),
        local.primary
    );
    Ok(())
}

#[test]
fn public_static_entries_prepare_transitive_expansions_on_demand() -> Result<(), String> {
    // This entry calls helpers that themselves use a library layout.
    static ENTRY: StaticEntry = StaticEntry::new("std/bits", |hir, _| {
        lookup(hir, "std/bits.ril", "reverse_bits_u32")
    });
    let target = CompileTarget::Native;
    let library = Library::declarations(target);
    let input = source("pkg/test.ril", "use std/bits\n")?;
    let (base, issues) = library.lower_with_packages(
        vec![input.clone()],
        input.id,
        BTreeMap::new(),
        BTreeMap::new(),
        false,
    );
    assert!(issues.is_empty(), "{issues:?}");
    let root = lookup(&base, "std/bits.ril", "reverse_bits_u32").map_err(|e| format!("{e:?}"))?;
    assert!(!base.expansion_dependencies(root).is_empty());
    let unrelated =
        lookup(&base, "std/bits.ril", "saturating_add_u32").map_err(|e| format!("{e:?}"))?;
    assert!(base.expansion_dependencies(unrelated).is_empty());
    assert!(base.require_expanded_library().is_err());
    let Err(issues) = crate::check_static_dependency(base, None, root) else {
        return Err("unprepared static call accepted".into());
    };
    assert!(issues.iter().any(|issue| issue.code == Some(Code::E0811)));
    let entry = ENTRY
        .load(target, None, Span::default())
        .map_err(|e| format!("{e:?}"))?;
    assert!(
        entry
            .program
            .hir
            .expansion_dependencies(entry.root)
            .is_empty()
    );
    assert!(entry.program.staging.checked_bodies.contains(&entry.root));
    let again = ENTRY
        .load(target, None, Span::default())
        .map_err(|e| format!("{e:?}"))?;
    assert!(Arc::ptr_eq(&entry, &again));
    let different = ENTRY
        .load(
            target,
            Some(lang_source::DEFAULT_STATIC_BUDGET / 2),
            Span::default(),
        )
        .map_err(|e| format!("{e:?}"))?;
    assert!(!Arc::ptr_eq(&entry, &different));
    Ok(())
}

#[test]
fn dependency_cycles_report_the_request_and_leave_no_partial_cache() {
    const REQUEST: Span = Span::new(FileId(11), 12, 25);
    const HELPER: Span = Span::new(FileId(12), 20, 29);
    const CYCLE: Span = Span::new(FileId(13), 24, 31);
    static FIRST: StaticEntry = StaticEntry::new("std/array", |hir, _| {
        SECOND.load(hir.target, None, HELPER)?;
        unreachable!("the recursive dependency must fail")
    });
    static SECOND: StaticEntry = StaticEntry::new("std/core", |hir, _| {
        FIRST.load(hir.target, None, CYCLE)?;
        unreachable!("the recursive dependency must fail")
    });
    // A probe may ignore a failed call. The enclosing library still
    // needs the original cycle and must not retry it at every call site.
    let target = CompileTarget::Native;
    let Err(errors) = dependency::prepare_library(|| {
        let _ = FIRST.load(target, None, REQUEST);
        let _ = SECOND.load(target, None, HELPER);
        Ok(Library::declarations(target))
    }) else {
        panic!("probe swallowed the dependency cycle")
    };
    assert_eq!(errors.first().and_then(|issue| issue.primary), Some(CYCLE));
    for request in [HELPER, REQUEST] {
        let Err(errors) = FIRST.load(target, None, request) else {
            panic!("cycle should fail")
        };
        let [issue] = errors.as_slice() else {
            panic!("{errors:?}")
        };
        assert_eq!(issue.code, Some(Code::E0811));
        assert_eq!(issue.primary, Some(CYCLE));
        let labels: Vec<_> = issue.labels().iter().map(|label| label.span).collect();
        assert_eq!(labels, [request, HELPER]);
    }
}

#[test]
fn embedded_templates_and_typed_layouts_use_the_same_stages_as_packages() -> Result<(), String> {
    // Supplement one library file for a single disposable compilation.
    let target = CompileTarget::Native;
    let library = Library::declarations(target);
    let path = "std/bytes.ril";
    let mut text = lang_hir::stdlib_source("bytes")
        .ok_or("missing bytes")?
        .to_owned();
    text.push_str(
        r"
meta fn added(value: int) -> int { value + 1 }
quote fn adjust(value: int, meta offset: int) -> int { value + offset }
pub fn from_template(value: int) -> int {
    macro { let offset = added(1); adjust(value, offset) }
}
pub fn unpack(value: U8) -> (0..2, 0..128) {
    macro(bits(value) { value -> 1 | 7 })
}
",
    );
    let mock = source(path, &text)?;
    let id = mock.id;
    let mut files = library.pending_sources();
    assert!(files.iter().all(File::from_embedded_catalog));
    assert!(!mock.from_embedded_catalog());
    *files
        .iter_mut()
        .find(|file| file.id == id)
        .ok_or("missing pending source")? = mock;
    let embedded = expand(library, files).map_err(|e| format!("{e:?}"))?;
    let client = source(
        "pkg/client.ril",
        r"use std/bytes
fn value(input: U8) -> int {
    let (hi,lo) = Bytes::unpack(input)
    Bytes::from_template(hi + lo)
}",
    )?;
    let (program, errors) = embedded.lower_with_packages(
        vec![client.clone()],
        client.id,
        BTreeMap::new(),
        BTreeMap::new(),
        false,
    );
    assert!(errors.is_empty(), "{errors:?}");
    assert!(program.is_embedded_stdlib_file(id));
    let expanded = program.file(id);
    assert_eq!(expanded.original().source_text(), text);
    assert!(
        !expanded
            .ast
            .expressions()
            .any(|node| matches!(node.value, Expr::Macro(_)))
    );
    crate::check(program, None).map_err(|e| format!("{e:?}"))?;
    assert!(
        !lang_hir::stdlib_source("bytes")
            .ok_or("missing bytes")?
            .contains("from_template")
    );
    Ok(())
}

#[test]
fn cold_targets_share_only_completed_bodies_and_keep_caller_fuel_separate() -> Result<(), String> {
    let file = source(
        "pkg/library_client.ril",
        "use std/bits\nfn plain() -> U32 { Bits::reverse_bits_u32(7) }\n",
    )?;
    let targets = [
        CompileTarget::JsBrowser,
        CompileTarget::C,
        CompileTarget::JsBrowser,
        CompileTarget::C,
    ];
    let programs = std::thread::scope(|threads| {
        let handles = targets
            .into_iter()
            .map(|target| {
                let mut file = file.clone();
                file.set_expansion_budget(Some(0));
                threads.spawn(move || lower_for_target(vec![file.clone()], file.id, target))
            })
            .collect::<Vec<_>>();
        handles
            .into_iter()
            .map(|handle| {
                handle
                    .join()
                    .map_err(|_| "compiler thread failed".to_string())?
                    .map_err(|e| format!("{e:?}"))
            })
            .collect::<Result<Vec<_>, String>>()
    })?;
    let Some([js, c, again_js, again_c]) = programs.first_chunk::<4>() else {
        return Err("missing results".into());
    };
    let owner = FileId::from_path(std::path::Path::new("std/bits.ril"));
    assert!(Arc::ptr_eq(&js.file(owner).ast, &again_js.file(owner).ast));
    assert!(Arc::ptr_eq(&c.file(owner).ast, &again_c.file(owner).ast));
    assert!(!Arc::ptr_eq(&js.file(owner).ast, &c.file(owner).ast));
    for program in &programs {
        let bits = program.file(owner);
        assert!(
            !bits.original().source_text().contains("Macro::binary"),
            "{:?}",
            bits.path
        );
        assert!(
            !bits
                .ast
                .expressions()
                .any(|node| matches!(node.value, Expr::Macro(_))),
            "{:?}",
            bits.path
        );
    }
    prepare_full_stdlib(CompileTarget::JsBrowser).map_err(|e| format!("{e:?}"))?;
    let full = lower_for_target(vec![file.clone()], file.id, CompileTarget::JsBrowser)
        .map_err(|e| format!("{e:?}"))?;
    for file in full
        .files()
        .filter(|file| full.is_embedded_stdlib_file(file.id))
    {
        assert!(
            !file.original().source_text().contains("Macro::binary"),
            "{:?}",
            file.path
        );
        assert!(
            !file
                .ast
                .expressions()
                .any(|node| matches!(node.value, Expr::Macro(_))),
            "{:?}",
            file.path
        );
    }
    Ok(())
}
