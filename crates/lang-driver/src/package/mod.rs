mod loader;
mod manifest;
mod test_discovery;
mod toml_lite;

use std::{
    fs,
    path::{Path, PathBuf},
};

use lang_session::Unit;
use lang_source::span::{FileId, SourceFile};
use lang_syntax::lexer::{self, Kind, Kw, Token};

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
    pub(super) resource_roots: Vec<String>,
}

/// Lightweight token-stream scanner collecting plain literal string arguments to
/// `Meta::embed_text("...")` / `Meta::embed_bytes("...")` (or imported `embed_text` / `embed_bytes`).
pub fn scan_embed_resources(source: &SourceFile, tokens: &[Token]) -> Vec<String> {
    let mut out = Vec::new();
    let mut i = 0usize;
    while let Some(tok) = tokens.get(i) {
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
                    if let Some(after_r) = raw.strip_prefix('r') {
                        let hashes = after_r.bytes().take_while(|&b| b == b'#').count();
                        let inner = &after_r[hashes..];
                        if inner.starts_with('"') && inner.len() >= 2 + hashes {
                            let content = &inner[1..inner.len() - 1 - hashes];
                            if !content.is_empty() {
                                out.push(content.to_owned());
                            }
                        }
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

pub(super) fn resolve_dep_mount(manifest_dir: &Path, dep_path: &Path) -> MountInfo {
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
    let manifest_path = dep_dir.join("ril.toml");
    let (package_root, resource_roots) = if manifest_path.is_file() {
        let roots = fs::read_to_string(&manifest_path)
            .ok()
            .and_then(|t| parse_manifest(&t).ok())
            .and_then(|m| m.resource_roots)
            .unwrap_or_default(); // Dependency packages default to []
        (Some(dep_dir), roots)
    } else {
        (None, Vec::new())
    };
    MountInfo {
        source_root,
        package_root,
        resource_roots,
    }
}

/// Lightweight token-stream scanner collecting module `use a/b/c` import paths without full parsing.
pub(crate) fn scan_use_imports(source: &SourceFile, tokens: &[Token]) -> Vec<Vec<String>> {
    let mut out = Vec::new();
    let mut i = 0;
    while let Some(tok) = tokens.get(i) {
        if tok.kind == Kind::Keyword(Kw::Use) {
            let mut j = i + 1;
            // Collect `use a/b/c` import paths (`/` immediately after the first segment).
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
                }
            }
        }
        i += 1;
    }
    out
}

pub(super) fn resolve_package_entry(dir: &Path, manifest: &PackageManifest) -> PathBuf {
    if let Some(ref entry) = manifest.entry {
        return dir.join(entry);
    }
    let main = dir.join("src/main.ril");
    if main.is_file() {
        return main;
    }
    let lib = dir.join("src/lib.ril");
    if lib.is_file() {
        return lib;
    }
    main
}

pub fn infer_unit(path: &Path) -> Unit {
    let target = if path.is_dir() {
        fs::read_to_string(path.join("ril.toml"))
            .ok()
            .and_then(|text| parse_manifest(&text).ok())
            .map_or_else(
                || {
                    let main = path.join("src/main.ril");
                    if main.is_file() {
                        main
                    } else {
                        let lib = path.join("src/lib.ril");
                        if lib.is_file() { lib } else { main }
                    }
                },
                |m| resolve_package_entry(path, &m),
            )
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
}
