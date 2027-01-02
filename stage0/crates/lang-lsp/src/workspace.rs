use std::{
    collections::{BTreeMap, BTreeSet, HashMap, VecDeque},
    path::{Path, PathBuf},
};

use lang_driver::{detect_stdlib_file, infer_unit, is_stdlib_dir, load_package_with_paths};
use lang_session::{Unit, VirtualPackage};

use crate::protocol::{fs_path_to_uri, uri_to_fs_path, uri_to_logical_path};

/// Canonicalizes a file URI by resolving its filesystem path when present on disk.
pub(crate) fn canonicalize_uri(uri: &str) -> String {
    if let Some(fs_path) = uri_to_fs_path(uri)
        && let Ok(canon) = fs_path.canonicalize()
    {
        return fs_path_to_uri(&canon);
    }
    uri.to_owned()
}

/// Workspace dependency graph tracking forward (`importer -> imported`) and reverse
/// (`imported -> importers`) edges between canonical document URIs.
#[derive(Default)]
pub(crate) struct DepGraph {
    forward: HashMap<String, BTreeSet<String>>,
    reverse: HashMap<String, BTreeSet<String>>,
}

impl DepGraph {
    pub(crate) fn record_package(&mut self, entry_uri: &str, ws: &WorkspacePackage) {
        let entry_canon = canonicalize_uri(entry_uri);
        if let Some(old_deps) = self.forward.remove(&entry_canon) {
            for dep in old_deps {
                if let Some(rev) = self.reverse.get_mut(&dep) {
                    rev.remove(&entry_canon);
                }
            }
        }
        let mut new_deps = BTreeSet::new();
        for dep_uri in ws.logical_to_uri.values() {
            let dep_canon = canonicalize_uri(dep_uri);
            if dep_canon != entry_canon {
                new_deps.insert(dep_canon.clone());
                self.reverse
                    .entry(dep_canon)
                    .or_default()
                    .insert(entry_canon.clone());
            }
        }
        self.forward.insert(entry_canon, new_deps);
    }

    /// Returns all transitive downstream importer URIs for `uri` (excluding `uri` itself).
    pub(crate) fn transitive_dependents(&self, uri: &str) -> Vec<String> {
        let root = canonicalize_uri(uri);
        let mut visited = BTreeSet::new();
        visited.insert(root.clone());
        let mut queue = VecDeque::new();
        queue.push_back(root);
        let mut out = Vec::new();
        while let Some(cur) = queue.pop_front() {
            if let Some(importers) = self.reverse.get(&cur) {
                for imp in importers {
                    if visited.insert(imp.clone()) {
                        out.push(imp.clone());
                        queue.push_back(imp.clone());
                    }
                }
            }
        }
        out
    }

    /// Collects candidate downstream root URIs across open documents, recorded reverse
    /// dependencies, and `.ril` files under `package_dir` / `workspace_root`.
    pub(crate) fn downstream_candidates(
        &self,
        workspace_root: Option<&Path>,
        package_dir: Option<&Path>,
        open_docs: &BTreeMap<String, String>,
        target_uri: &str,
        already_loaded: &BTreeSet<String>,
    ) -> Vec<String> {
        let target_canon = canonicalize_uri(target_uri);
        let mut candidates = BTreeSet::new();
        for dep in self.transitive_dependents(&target_canon) {
            candidates.insert(dep);
        }
        for open_uri in open_docs.keys() {
            candidates.insert(canonicalize_uri(open_uri));
        }
        let mut roots = Vec::new();
        if let Some(dir) = package_dir {
            roots.push(dir.to_path_buf());
        }
        if let Some(root) = workspace_root
            && package_dir.is_none_or(|pd| !pd.starts_with(root))
        {
            roots.push(root.to_path_buf());
        }
        if !roots.is_empty()
            && let Ok(files) = lang_driver::collect_ril_files_checked(&roots, &[])
        {
            for file in files {
                if let Ok(text) = std::fs::read_to_string(&file)
                    && lang_syntax::directive::is_suite_file(&text)
                {
                    continue;
                }
                let canon = file.canonicalize().unwrap_or(file);
                candidates.insert(fs_path_to_uri(&canon));
            }
        }
        candidates
            .into_iter()
            .filter(|u| *u != target_canon && !already_loaded.contains(u))
            .collect()
    }
}

#[derive(Clone, Debug)]
pub(crate) struct LspConfig {
    pub(crate) dot_to_pipe: bool,
    pub(crate) auto_import: bool,
    pub(crate) inlay_hints: bool,
    pub(crate) lint_enabled: bool,
}

impl Default for LspConfig {
    fn default() -> Self {
        Self {
            dot_to_pipe: true,
            auto_import: true,
            inlay_hints: true,
            lint_enabled: true,
        }
    }
}

pub(crate) struct WorkspacePackage {
    pub(crate) pkg: VirtualPackage,
    pub(crate) entry_logical: PathBuf,
    pub(crate) package_dir: Option<PathBuf>,
    pub(crate) logical_to_uri: BTreeMap<PathBuf, String>,
}

pub(crate) fn build_package_with_override(
    documents: &BTreeMap<String, String>,
    uri: &str,
    override_text: Option<&str>,
) -> Option<WorkspacePackage> {
    let owned_disk_text;
    let text = if let Some(ov) = override_text {
        ov
    } else if let Some(open) = documents.get(uri) {
        open.as_str()
    } else if let Some(fs_path) = uri_to_fs_path(uri)
        && fs_path.is_file()
        && let Ok(raw) = std::fs::read_to_string(&fs_path)
    {
        owned_disk_text = if raw.contains("\r\n") {
            raw.replace("\r\n", "\n")
        } else {
            raw
        };
        owned_disk_text.as_str()
    } else {
        return None;
    };

    if let Some(fs_path) = uri_to_fs_path(uri)
        && fs_path.is_file()
    {
        // Live stdlib source editing: mount at its canonical virtual path (`std/.../*.ril`) so
        // bodyless primitives and compiler-known opaque types validate cleanly without false E0902.
        if let Some((std_dir, stem)) = detect_stdlib_file(&fs_path)
            && let Some(entry_vpath) = lang_hir::stdlib_virtual_path(stem)
        {
            let entry_logical = PathBuf::from(entry_vpath);
            let mut pkg = VirtualPackage::new(Unit::Lib);
            pkg.entry = entry_logical.clone();
            pkg.insert(entry_logical.clone(), text.as_bytes().to_vec());

            let mut logical_to_uri = BTreeMap::new();
            logical_to_uri.insert(entry_logical.clone(), uri.to_owned());

            let src_dir = std_dir.join("src");
            for (_, _, vpath) in lang_hir::stdlib_file_specs() {
                let logical = PathBuf::from(vpath);
                if logical == entry_logical {
                    continue;
                }
                let rel = vpath.strip_prefix("std/").unwrap_or(vpath);
                let disk = src_dir.join(rel);
                if disk.is_file() {
                    let canonical = disk.canonicalize().unwrap_or(disk);
                    let disk_uri = fs_path_to_uri(&canonical);
                    if let Some(open_text) = documents.get(&disk_uri) {
                        pkg.insert(logical.clone(), open_text.as_bytes().to_vec());
                    }
                    logical_to_uri.entry(logical).or_insert(disk_uri);
                }
            }
            return Some(WorkspacePackage {
                pkg,
                entry_logical,
                package_dir: Some(std_dir),
                logical_to_uri,
            });
        }

        if let Ok((mut pkg, disk_paths)) = load_package_with_paths(&fs_path, infer_unit(&fs_path)) {
            let entry_logical = pkg.entry.clone();
            let canonical = fs_path.canonicalize().unwrap_or(fs_path);
            let package_dir = entry_logical
                .strip_prefix("pkg")
                .ok()
                .and_then(|rel| {
                    let comps = rel.components().count();
                    canonical.ancestors().nth(comps).map(Path::to_path_buf)
                })
                .or_else(|| canonical.parent().map(Path::to_path_buf));

            let mut logical_to_uri = BTreeMap::new();
            logical_to_uri.insert(entry_logical.clone(), uri.to_owned());

            pkg.insert(entry_logical.clone(), text.as_bytes().to_vec());
            for (logical, disk) in disk_paths {
                if logical == entry_logical {
                    continue;
                }
                let canonical_disk = disk.canonicalize().unwrap_or(disk);
                let disk_uri = fs_path_to_uri(&canonical_disk);
                if let Some(open_text) = documents.get(&disk_uri) {
                    pkg.insert(logical.clone(), open_text.as_bytes().to_vec());
                }
                logical_to_uri.entry(logical).or_insert(disk_uri);
            }
            // Post-overlay scan: resolve resources referenced in unsaved buffers and prefer open asset buffers.
            if pkg.allow_resources
                && let Some((manifest_dir, _)) = lang_driver::find_manifest_for(&canonical)
            {
                let roots = pkg
                    .resource_roots
                    .get("pkg")
                    .cloned()
                    .unwrap_or_else(|| vec!["assets".to_owned(), "resources".to_owned()]);
                let file_snapshots: Vec<(PathBuf, Vec<u8>)> = pkg
                    .files
                    .iter()
                    .filter(|(p, _)| p.extension().is_some_and(|e| e == "ril"))
                    .map(|(p, vf)| (p.clone(), vf.bytes.clone()))
                    .collect();
                for (logical, bytes) in file_snapshots {
                    let mount = logical
                        .iter()
                        .next()
                        .and_then(std::ffi::OsStr::to_str)
                        .unwrap_or("pkg")
                        .to_owned();
                    if mount != "pkg" {
                        continue;
                    }
                    if let Ok(src) = lang_source::span::SourceFile::from_bytes(
                        lang_source::span::FileId::from_path(&logical),
                        logical,
                        &bytes,
                    ) {
                        let lexed = lang_syntax::lexer::lex_with_recovery(&src);
                        for raw_path in lang_driver::scan_embed_resources(&src, &lexed.tokens) {
                            let Ok(norm) = lang_driver::validate_resource_path(&raw_path, &roots)
                            else {
                                continue;
                            };
                            let disk = manifest_dir.join(&norm);
                            let canonical_res = disk.canonicalize().unwrap_or(disk);
                            let res_uri = fs_path_to_uri(&canonical_res);
                            if let Some(open_res) = documents.get(&res_uri) {
                                pkg.resource_errors.remove(&(mount.clone(), raw_path));
                                pkg.insert_resource(
                                    mount.clone(),
                                    PathBuf::from(&norm),
                                    open_res.as_bytes().to_vec(),
                                );
                            } else if !pkg
                                .resources
                                .contains_key(&(mount.clone(), PathBuf::from(&norm)))
                                && let Ok(disk_bytes) = std::fs::read(&canonical_res)
                                && let Ok(canon_root) = manifest_dir.canonicalize()
                                && canonical_res.starts_with(&canon_root)
                                && canonical_res.is_file()
                            {
                                pkg.resource_errors.remove(&(mount.clone(), raw_path));
                                pkg.insert_resource(
                                    mount.clone(),
                                    PathBuf::from(&norm),
                                    disk_bytes,
                                );
                            }
                        }
                    }
                }
            }
            return Some(WorkspacePackage {
                pkg,
                entry_logical,
                package_dir,
                logical_to_uri,
            });
        }
    }

    // Fallback for unsaved/virtual URIs not backed by an on-disk file.
    let logical = uri_to_logical_path(uri);
    let unit = lang_source::span::SourceFile::from_bytes(
        lang_source::span::FileId::from_path(&logical),
        logical.clone(),
        text.as_bytes(),
    )
    .ok()
    .map(|source| {
        let lexed = lang_syntax::lexer::lex_with_recovery(&source);
        match lang_syntax::parser::infer_file_kind(&source, &lexed.tokens) {
            lang_syntax::parser::FileKind::Executable => Unit::Bin,
            _ => Unit::Lib,
        }
    })
    .unwrap_or(Unit::Lib);
    let mut pkg = VirtualPackage::new(unit);
    pkg.entry = logical.clone();
    pkg.insert(logical.clone(), text.as_bytes().to_vec());
    let mut logical_to_uri = BTreeMap::new();
    logical_to_uri.insert(logical.clone(), uri.to_owned());
    for (other_uri, other_text) in documents {
        if other_uri == uri {
            continue;
        }
        let other_logical = uri_to_logical_path(other_uri);
        pkg.insert(other_logical.clone(), other_text.as_bytes().to_vec());
        logical_to_uri.insert(other_logical, other_uri.clone());
    }
    Some(WorkspacePackage {
        pkg,
        entry_logical: logical,
        package_dir: None,
        logical_to_uri,
    })
}

pub(crate) fn resolve_std_uri(
    workspace_root: Option<&Path>,
    std_rel: &Path,
    active_uri: &str,
) -> Option<String> {
    let mut std_dirs = Vec::new();
    if let Some(root) = workspace_root {
        std_dirs.push(root.join("std"));
    }
    if let Some(fs_path) = uri_to_fs_path(active_uri) {
        for ancestor in fs_path.ancestors() {
            std_dirs.push(ancestor.join("std"));
        }
    }
    std_dirs
        .into_iter()
        .filter(|dir| is_stdlib_dir(dir))
        .map(|dir| dir.join("src").join(std_rel))
        .find(|p| p.is_file())
        .map(|p| fs_path_to_uri(&p.canonicalize().unwrap_or(p)))
}

pub(crate) fn logical_path_to_uri(
    workspace_root: Option<&Path>,
    ws: &WorkspacePackage,
    logical: &Path,
    active_uri: &str,
) -> String {
    if let Some(mapped) = ws.logical_to_uri.get(logical) {
        return mapped.clone();
    }
    if let Ok(std_rel) = logical.strip_prefix("std") {
        return resolve_std_uri(workspace_root, std_rel, active_uri)
            .unwrap_or_else(|| format!("file:///{}", logical.display()));
    }
    if let Some(ref root_dir) = ws.package_dir
        && let Ok(rel) = logical.strip_prefix("pkg")
    {
        return fs_path_to_uri(&root_dir.join(rel));
    }
    active_uri.to_owned()
}
