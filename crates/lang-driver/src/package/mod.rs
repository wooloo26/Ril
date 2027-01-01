mod loader;
mod manifest;
mod test_discovery;
mod toml_lite;

use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

use lang_session::Unit;
use lang_source::span::{FileId, SourceFile};
use lang_syntax::{
    lexer::{self, Kind, Kw, Token},
    macro_syntax::MacroExpression,
    parser,
    syntax::{Ast, Expr, StmtKind},
};

use loader::resolve_dep_root;
pub use loader::{
    collect_ril_files_checked, detect_stdlib_file, discover_targets, is_stdlib_dir, load_package,
    load_package_with_paths,
};
pub use manifest::{
    CTargetConfig, JsTargetConfig, LintOptionsOverlay, NativeTargetConfig, PackageManifest,
    ProjectTargets, ResolvedWorkspace, TestManifestConfig, WorkspaceConfig, WorkspaceMember,
    find_manifest_for, find_targets_manifest, find_workspace_root, parse_manifest,
    resolve_lint_config_for, resolve_workspace,
};
pub use test_discovery::{
    LoadedTestTarget, TestTarget, TestTargetKind, discover_package_only_test_targets,
    discover_test_targets, load_test_target,
};

/// Lightweight token-stream check for a top-level `fn main` without constructing an AST.
pub(super) fn has_top_level_main(source: &SourceFile, tokens: &[Token]) -> bool {
    lang_syntax::parser::infer_file_kind(source, tokens)
        == lang_syntax::parser::FileKind::Executable
}

pub use lang_hir::validate_resource_path;
pub(crate) use lang_hir::{
    MAX_PACKAGE_RESOURCE_BYTES, MAX_RESOURCE_FILE_BYTES, default_root_resource_roots,
    verify_case_sensitive_path,
};

#[derive(Clone, Debug)]
pub(super) struct MountInfo {
    pub(super) source_root: PathBuf,
    pub(super) package_root: Option<PathBuf>,
    pub(super) package_name: Option<String>,
    pub(super) resource_roots: Vec<String>,
    pub(super) dep_mounts: BTreeMap<String, String>,
}

fn macro_source(source: &SourceFile, tokens: &[Token]) -> Option<Ast> {
    tokens
        .iter()
        .any(|token| token.kind == Kind::Keyword(Kw::Macro))
        .then(|| {
            let kind = parser::infer_file_kind(source, tokens);
            parser::parse_with_recovery(source, tokens, kind).ast
        })
}

/// Domain text has no host meaning until the macro identifies its inputs.
/// Explicit arguments and the implementation's static helpers are host code.
fn opaque_macro_inputs(source: &SourceFile, tokens: &[Token]) -> Vec<lang_source::span::Span> {
    let Some(ast) = macro_source(source, tokens) else {
        return Vec::new();
    };
    let mut spans = Vec::new();
    let mut pending = vec![ast];
    while let Some(tree) = pending.pop() {
        let opaque = parser::opaque_macro_inputs(&tree);
        let definitions = tree.statements().filter_map(|statement| {
            let StmtKind::Macro(definition) = &statement.value.kind else {
                return None;
            };
            Some(&definition.body)
        });
        let templates = tree.expressions().filter_map(|node| {
            let Expr::Macro(expression) = &node.value else {
                return None;
            };
            let MacroExpression::Template(group) = expression.as_ref() else {
                return None;
            };
            (!opaque
                .iter()
                .any(|span| span.start <= node.span.start && node.span.end <= span.end))
            .then_some(group)
        });
        for group in definitions.chain(templates) {
            if let Ok(host) = parser::parse_macro_group(source, group) {
                pending.push(host);
            }
        }
        spans.extend(opaque);
    }
    spans.sort_unstable_by_key(|span| span.start);
    spans
}

/// Lightweight token-stream scanner collecting plain literal string arguments to
/// `Meta::embed_text("...")` / `Meta::embed_bytes("...")` (or imported `embed_text` / `embed_bytes`).
pub fn scan_embed_resources(source: &SourceFile, tokens: &[Token]) -> Vec<String> {
    let mut out = Vec::new();
    let mut opaque = opaque_macro_inputs(source, tokens).into_iter().peekable();
    let mut i = 0usize;
    while let Some(tok) = tokens.get(i) {
        if let Some(group) = opaque.next_if(|span| span.start <= tok.span.start) {
            i = tokens
                .partition_point(|token| token.span.start < group.end)
                .max(i);
            continue;
        }
        if matches!(tok.kind, Kind::Ident(lexer::IdentKind::Value))
            && matches!(tok.text(source), "embed_text" | "embed_bytes")
            && tokens.get(i + 1).is_some_and(|t| t.kind == Kind::LParen)
            && let Some(arg) = tokens.get(i + 2)
        {
            match arg.kind {
                Kind::StringStart => {
                    let mut j = i + 3;
                    let mut buf = String::new();
                    let mut ok = true;
                    while let Some(t) = tokens.get(j) {
                        match t.kind {
                            Kind::StringChunk => {
                                buf.push_str(t.text(source));
                                j += 1;
                            }
                            Kind::StringEnd => {
                                j += 1;
                                break;
                            }
                            _ => {
                                ok = false;
                                break;
                            }
                        }
                    }
                    if ok && !buf.is_empty() {
                        out.push(buf);
                    }
                    i = j;
                    continue;
                }
                Kind::RawString => {
                    let raw = arg.text(source);
                    let delimiter = raw.bytes().take_while(|&byte| byte == b'#').count() + 1;
                    if raw.len() > 2 * delimiter
                        && let Some(path) = raw.get(delimiter..raw.len() - delimiter)
                    {
                        out.push(path.to_owned());
                    }
                    i += 3;
                    continue;
                }
                _ => {}
            }
        }
        i += 1;
    }
    out
}

pub(super) fn resolve_dep_mount(
    manifest_dir: &Path,
    dep_path: &Path,
) -> Result<(MountInfo, Option<(PathBuf, PackageManifest)>), String> {
    let source_root = resolve_dep_root(manifest_dir, dep_path);
    let dep_dir = {
        let raw = if dep_path.is_absolute() {
            dep_path.to_path_buf()
        } else {
            manifest_dir.join(dep_path)
        };
        if raw.is_file() {
            raw.parent().unwrap_or(&raw).to_path_buf()
        } else {
            raw
        }
    };
    let canon_dep_dir = dep_dir.canonicalize().unwrap_or(dep_dir);
    let manifest_path = canon_dep_dir.join("ril.toml");
    let (package_root, package_name, resource_roots, dep_manifest) = if manifest_path.is_file() {
        let text = fs::read_to_string(&manifest_path)
            .map_err(|err| format!("{}: {err}", manifest_path.display()))?;
        let parsed = parse_manifest(&text)?;
        let pkg_name = parsed.name.clone();
        let roots = parsed.resource_roots.clone().unwrap_or_default();
        (
            Some(canon_dep_dir.clone()),
            pkg_name,
            roots,
            Some((canon_dep_dir, parsed)),
        )
    } else {
        (None, None, Vec::new(), None)
    };
    Ok((
        MountInfo {
            source_root,
            package_root,
            package_name,
            resource_roots,
            dep_mounts: BTreeMap::new(),
        },
        dep_manifest,
    ))
}

/// Lightweight token-stream scanner collecting module `use` import paths (both single-segment
/// package roots like `use json` / `use pkg::(...)` and multi-segment paths like `use a/b/c`).
pub(crate) fn scan_use_imports(source: &SourceFile, tokens: &[Token]) -> Vec<Vec<String>> {
    if let Some(ast) = macro_source(source, tokens) {
        return ast
            .statements()
            .filter_map(|statement| {
                let StmtKind::Import(import) = &statement.value.kind else {
                    return None;
                };
                Some(
                    import
                        .file
                        .as_ref()?
                        .iter()
                        .map(|name| name.value.clone())
                        .collect(),
                )
            })
            .collect();
    }
    let mut out = Vec::new();
    let mut i = 0;
    while let Some(tok) = tokens.get(i) {
        if tok.kind == Kind::Keyword(Kw::Use) {
            let mut j = i + 1;
            let mut parts = Vec::new();
            if let Some(first) = tokens.get(j)
                && first.kind.word().is_some()
            {
                let first_text = first.text(source);
                if tokens.get(j + 1).is_some_and(|t| t.kind == Kind::Slash) {
                    parts.push(first_text.to_owned());
                    j += 1;
                    while tokens.get(j).is_some_and(|t| t.kind == Kind::Slash) {
                        j += 1;
                        if let Some(seg) = tokens.get(j)
                            && seg.kind.word().is_some()
                        {
                            parts.push(seg.text(source).to_owned());
                            j += 1;
                        } else {
                            break;
                        }
                    }
                    if parts.len() >= 2 {
                        out.push(parts);
                    }
                    i = j;
                    continue;
                } else if first.kind == Kind::Keyword(Kw::Pkg)
                    || matches!(first.kind, Kind::Ident(lexer::IdentKind::Value))
                {
                    parts.push(first_text.to_owned());
                    out.push(parts);
                    i = j + 1;
                    continue;
                }
            }
        }
        i += 1;
    }
    out
}

pub(super) fn package_root_lib_path(dir: &Path, manifest: &PackageManifest) -> Option<PathBuf> {
    let name = manifest.name.as_deref()?;
    if manifest.is_stdlib {
        return None;
    }
    Some(dir.join("src").join(format!("{name}.ril")))
}

pub(super) fn resolve_package_entry(
    dir: &Path,
    manifest: &PackageManifest,
    unit: Option<Unit>,
) -> Result<PathBuf, String> {
    let pkg_root_lib = package_root_lib_path(dir, manifest);
    if let Some(ref entry) = manifest.entry {
        let entry_path = dir.join(entry);
        if let Some(ref lib_root) = pkg_root_lib {
            let norm_entry = entry_path
                .canonicalize()
                .unwrap_or_else(|_| entry_path.clone());
            let norm_lib = lib_root.canonicalize().unwrap_or_else(|_| lib_root.clone());
            if norm_entry == norm_lib {
                return Err(format!(
                    "ril.toml: `package.entry` is only for custom executable entries; remove `entry` so package root `src/{}.ril` is resolved automatically",
                    manifest.name.as_deref().unwrap_or("pkg")
                ));
            }
        }
    }
    match unit {
        Some(Unit::Lib | Unit::Cdylib) => {
            if let Some(lib_root) = pkg_root_lib {
                if let Some(name) = manifest.name.as_deref()
                    && !manifest::is_valid_module_ident(name)
                {
                    return Err(format!(
                        "ril.toml: library package name `{name}` must be a valid snake_case module identifier"
                    ));
                }
                if lib_root.is_file() {
                    return Ok(lib_root);
                }
                return Err(format!(
                    "missing library package root `{}`",
                    lib_root.display()
                ));
            }
            Err("library unit requires `[package].name` with `src/<name>.ril`".to_owned())
        }
        Some(Unit::Bin) => {
            if let Some(ref entry) = manifest.entry {
                return Ok(dir.join(entry));
            }
            Ok(dir.join("src/main.ril"))
        }
        None | Some(Unit::Snippet) => {
            if let Some(ref entry) = manifest.entry {
                return Ok(dir.join(entry));
            }
            let main = dir.join("src/main.ril");
            if main.is_file() {
                return Ok(main);
            }
            if let Some(lib_root) = pkg_root_lib
                && lib_root.is_file()
            {
                if let Some(name) = manifest.name.as_deref()
                    && !manifest::is_valid_module_ident(name)
                {
                    return Err(format!(
                        "ril.toml: library package name `{name}` must be a valid snake_case module identifier"
                    ));
                }
                return Ok(lib_root);
            }
            Ok(main)
        }
    }
}

pub fn infer_unit(path: &Path) -> Unit {
    let target = if path.is_dir() {
        fs::read_to_string(path.join("ril.toml"))
            .ok()
            .and_then(|text| parse_manifest(&text).ok())
            .and_then(|m| resolve_package_entry(path, &m, None).ok())
            .unwrap_or_else(|| path.join("src/main.ril"))
    } else {
        path.to_owned()
    };
    let main = (|| {
        let bytes = fs::read(&target).ok()?;
        let source =
            SourceFile::from_bytes(FileId::from_path(&target), target.clone(), &bytes).ok()?;
        let tokens = lexer::lex(&source).ok()?;
        Some(has_top_level_main(&source, &tokens))
    })();
    if main == Some(true) {
        Unit::Bin
    } else {
        Unit::Lib
    }
}

#[cfg(test)]
mod tests {
    use std::{fs, path::PathBuf};

    use super::{discover_targets, parse_manifest, resolve_lint_config_for};

    #[test]
    fn parse_manifest_supports_proof_placement_options() {
        let m = parse_manifest(
            "[package]\nname = \"demo\"\n[lint.options]\nmax_args = 5\nproof_placement = \"where_multi\"\n",
        )
        .expect("valid manifest");
        assert!(m.is_package());
        assert_eq!(m.lint.options.max_args, 5);
        assert_eq!(
            m.lint.options.proof_placement,
            lang_lint::ProofPlacement::WhereMulti
        );

        let m_any =
            parse_manifest("[lint.options]\nproof_placement = \"any\"\n").expect("valid any mode");
        assert!(!m_any.is_package());
        assert_eq!(
            m_any.lint.options.proof_placement,
            lang_lint::ProofPlacement::Any
        );

        let err = parse_manifest("[lint.options]\nproof_placement = \"bogus\"\n")
            .expect_err("invalid mode should fail");
        assert!(err.contains("proof_placement"), "got: {err}");
    }

    #[test]
    fn parse_manifest_supports_multiline_targets_and_rejects_typos() {
        let m = parse_manifest(
            "# root config\n[targets]\npaths = [\n  \"std\", # stdlib\n  \"examples\",\n]\nexclude = [\"tests\"]\n",
        )
        .expect("valid multiline array");
        assert!(!m.is_package());
        assert_eq!(
            m.targets.paths,
            Some(vec![PathBuf::from("std"), PathBuf::from("examples")])
        );
        assert_eq!(m.targets.exclude, vec![PathBuf::from("tests")]);

        let std_m = parse_manifest("[package]\nname = \"std\"\nstdlib = true\n")
            .expect("valid stdlib manifest");
        assert!(std_m.is_package());
        assert!(std_m.is_stdlib);

        let err_pkg_name = parse_manifest("[package]\nname = \"pkg\"\n")
            .expect_err("reserved package name `pkg` should fail");
        assert!(err_pkg_name.contains("reserved"), "got: {err_pkg_name}");

        let err_std_name = parse_manifest("[package]\nname = \"std\"\n")
            .expect_err("non-stdlib package named `std` should fail");
        assert!(err_std_name.contains("reserved"), "got: {err_std_name}");

        let err_std_dep = parse_manifest("[dependencies]\nstd = { path = \"../s\" }\n")
            .expect_err("reserved dependency name `std` should fail");
        assert!(err_std_dep.contains("reserved"), "got: {err_std_dep}");

        let err_pkg_dep = parse_manifest("[dev-dependencies]\npkg = { path = \"../p\" }\n")
            .expect_err("reserved dependency name `pkg` should fail");
        assert!(err_pkg_dep.contains("reserved"), "got: {err_pkg_dep}");

        let err_sec = parse_manifest("[lint.target]\npaths = [\"std\"]\n")
            .expect_err("typo section should fail");
        assert!(err_sec.contains("unknown lint section"), "got: {err_sec}");

        let err_key = parse_manifest("[targets]\ninclude = [\"std\"]\n")
            .expect_err("unknown key should fail");
        assert!(err_key.contains("unknown targets key"), "got: {err_key}");

        let err_unclosed = parse_manifest("[targets]\npaths = [\"std\"\n")
            .expect_err("unclosed array should fail");
        assert!(err_unclosed.contains("unclosed"), "got: {err_unclosed}");
    }

    #[test]
    fn resolve_lint_config_layers_outer_to_inner_and_discovers_packages() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let root = tmp.path();
        fs::create_dir_all(root.join(".git")).unwrap();
        fs::write(
            root.join("ril.toml"),
            concat!(
                "[lint]\n",
                "unused_binding = \"deny\"\n",
                "needless_return = \"deny\"\n",
                "[lint.options]\n",
                "max_args = 4\n",
                "proof_placement = \"where_multi\"\n",
                "[targets]\n",
                "paths = [\"packages\"]\n",
            ),
        )
        .unwrap();
        let pkg_a = root.join("packages/app");
        fs::create_dir_all(pkg_a.join("src")).unwrap();
        fs::write(
            pkg_a.join("ril.toml"),
            concat!(
                "[package]\n",
                "name = \"app\"\n",
                "[lint]\n",
                "needless_return = \"allow\"\n",
                "[lint.options]\n",
                "max_args = 9\n",
            ),
        )
        .unwrap();
        fs::write(pkg_a.join("src/main.ril"), "fn main() -> () {}\n").unwrap();
        fs::write(pkg_a.join("src/helper.ril"), "pub fn h() -> int { 1 }\n").unwrap();

        let layered = resolve_lint_config_for(&pkg_a.join("src/main.ril")).expect("layered cfg");
        assert_eq!(
            layered.rules.get("unused_binding"),
            Some(&lang_lint::LintLevel::Deny)
        );
        assert_eq!(
            layered.rules.get("needless_return"),
            Some(&lang_lint::LintLevel::Allow)
        );
        assert_eq!(layered.options.max_args, 9);
        assert_eq!(
            layered.options.proof_placement,
            lang_lint::ProofPlacement::WhereMulti
        );

        // Discovery stops at package root (`packages/app`) and deduplicates overlapping roots.
        let discovered = discover_targets(
            &[
                root.join("packages"),
                pkg_a.clone(),
                pkg_a.join("src/main.ril"),
            ],
            &[],
        )
        .expect("discover");
        assert_eq!(discovered, vec![pkg_a.canonicalize().unwrap()]);
    }

    #[test]
    fn load_package_resolves_directory_named_entry_and_detects_collision() {
        let dir = tempfile::tempdir().expect("tempdir");
        let root = dir.path();
        fs::create_dir_all(root.join("src/parser")).unwrap();
        fs::write(
            root.join("ril.toml"),
            "[package]\nname = \"app\"\nentry = \"src/main.ril\"\n",
        )
        .unwrap();
        fs::write(
            root.join("src/main.ril"),
            "use pkg/parser\nfn main() -> () {\n    let _ = Parser::parse_val()\n}\n",
        )
        .unwrap();
        fs::write(
            root.join("src/parser/parser.ril"),
            "use pkg/parser/helper\npub fn parse_val() -> int { Helper::step(1) }\npub fn base() -> int { 41 }\n",
        )
        .unwrap();
        fs::write(
            root.join("src/parser/helper.ril"),
            "use pkg/parser\npub fn step(x: int) -> int { x + Parser::base() }\n",
        )
        .unwrap();

        let pkg = super::load_package(&root.join("src/main.ril"), lang_session::Unit::Bin)
            .expect("directory entry package should load");
        assert!(
            pkg.files
                .contains_key(std::path::Path::new("pkg/parser/parser.ril"))
        );
        assert!(
            pkg.files
                .contains_key(std::path::Path::new("pkg/parser/helper.ril"))
        );
        let diags = crate::Driver
            .check(&pkg, lang_session::Stage::Access)
            .result
            .diagnostics;
        assert!(diags.is_empty(), "expected clean check, got: {diags:?}");

        // Adding a colliding flat `src/parser.ril` loads both and fails E0203 in HIR.
        fs::write(
            root.join("src/parser.ril"),
            "pub fn parse_val() -> int { 0 }\n",
        )
        .unwrap();
        let colliding = super::load_package(&root.join("src/main.ril"), lang_session::Unit::Bin)
            .expect("colliding package should still load both files for HIR");
        assert!(
            colliding
                .files
                .contains_key(std::path::Path::new("pkg/parser.ril"))
        );
        assert!(
            colliding
                .files
                .contains_key(std::path::Path::new("pkg/parser/parser.ril"))
        );
        let diags = crate::Driver
            .check(&colliding, lang_session::Stage::Access)
            .result
            .diagnostics;
        assert!(
            diags
                .iter()
                .any(|d| d.code == Some(lang_source::diag::Code::E0203)),
            "expected E0203 collision diagnostic, got: {diags:?}"
        );
    }

    #[test]
    fn scan_embed_resources_detects_embed_text_and_embed_bytes() {
        let src = super::SourceFile::from_bytes(
            super::FileId::from_path(super::Path::new("pkg/main.ril")),
            super::PathBuf::from("pkg/main.ril"),
            b"meta let A = Meta::embed_text(\"assets/a.txt\")\nmeta let B = Meta::embed_bytes(\"assets/b.bin\")\n",
        )
        .unwrap();
        let lexed = super::lexer::lex_with_recovery(&src);
        let found = super::scan_embed_resources(&src, &lexed.tokens);
        assert_eq!(found, vec!["assets/a.txt", "assets/b.bin"]);
    }

    #[test]
    fn macro_domains_do_not_invent_imports_or_resource_reads() {
        let source = super::SourceFile::from_bytes(
            super::FileId::from_path(super::Path::new("pkg/lib.ril")),
            "pkg/lib.ril".into(),
            br##"use dep/library
meta fn resource() -> str { Meta::embed_text(#"assets/helper.txt"#) }
macro fn original(value: int) -> int { macro { value } }
macro fn select(body: Macro::Body) -> str {
    match body {
        macro { Meta::embed_text("pattern") } ->
            macro { Meta::embed_text("assets/template.txt") }
        _ -> macro { macro(render(quote Meta::embed_text("quote")) { Meta::embed_text("raw") }) }
    }
}
pub fn first() -> int {
    macro(example(Meta::embed_bytes("assets/input.bin"), quote Meta::embed_text("ignored")) {
        use false_package/missing
        (Meta::embed_text("also-ignored"))
    })
}
pub macro(example) fn second(value: int) -> int {
    use another/missing
    Meta::embed_bytes("unused")
}
use pkg/afterwards
"##,
        )
        .unwrap();
        let tokens = super::lexer::lex(&source).unwrap();
        assert_eq!(
            super::scan_embed_resources(&source, &tokens),
            [
                "assets/helper.txt",
                "assets/template.txt",
                "assets/input.bin"
            ]
        );
        assert_eq!(
            super::scan_use_imports(&source, &tokens),
            [vec!["dep", "library"], vec!["pkg", "afterwards"]]
        );
    }
}
