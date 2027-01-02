use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

use lang_access::iface::Interface;
use lang_session::{Unit, VirtualPackage};
use lang_source::span::{FileId, SourceFile};
use lang_syntax::lexer;

use super::{
    MAX_PACKAGE_RESOURCE_BYTES, MAX_RESOURCE_FILE_BYTES, MountInfo, PackageManifest,
    default_root_resource_roots,
    manifest::{canonicalize_existing_prefix, find_package_manifest, parse_manifest},
    resolve_dep_mount, scan_embed_resources, scan_use_imports, validate_resource_path,
    verify_case_sensitive_path,
};

fn is_excluded(path: &Path, excludes: &[PathBuf]) -> bool {
    excludes.iter().any(|ex| path.starts_with(ex))
}

pub(super) fn is_declaration_file(path: &Path) -> bool {
    path.file_name()
        .and_then(std::ffi::OsStr::to_str)
        .is_some_and(|n| n.ends_with(".d.ril"))
}

/// Expands configured or CLI-provided root paths into a deterministic, deduplicated
/// list of package directories and standalone `.ril` files.
pub fn discover_targets(roots: &[PathBuf], excludes: &[PathBuf]) -> Result<Vec<PathBuf>, String> {
    let canon_excludes: Vec<PathBuf> = excludes
        .iter()
        .map(|p| canonicalize_existing_prefix(p))
        .collect();
    let mut package_dirs: BTreeSet<PathBuf> = BTreeSet::new();
    let mut files: BTreeSet<PathBuf> = BTreeSet::new();
    let mut visited_dirs: BTreeSet<PathBuf> = BTreeSet::new();

    fn walk_dir(
        dir: &Path,
        excludes: &[PathBuf],
        visited_dirs: &mut BTreeSet<PathBuf>,
        package_dirs: &mut BTreeSet<PathBuf>,
        files: &mut BTreeSet<PathBuf>,
    ) -> Result<(), String> {
        let canon = dir
            .canonicalize()
            .map_err(|e| format!("{}: {e}", dir.display()))?;
        if is_excluded(&canon, excludes) || !visited_dirs.insert(canon.clone()) {
            return Ok(());
        }
        if is_stdlib_dir(&canon) {
            package_dirs.insert(canon);
            return Ok(());
        }
        let manifest_path = canon.join("ril.toml");
        if manifest_path.is_file() {
            let text = fs::read_to_string(&manifest_path)
                .map_err(|e| format!("{}: {e}", manifest_path.display()))?;
            let manifest =
                parse_manifest(&text).map_err(|e| format!("{}: {e}", manifest_path.display()))?;
            if manifest.is_workspace() {
                let ws = super::manifest::resolve_workspace(&canon, &manifest)?;
                for member in ws.members {
                    if !is_excluded(&member.dir, excludes) {
                        package_dirs.insert(member.dir);
                    }
                }
                return Ok(());
            }
            if manifest.is_package() {
                package_dirs.insert(canon);
                return Ok(());
            }
        }
        let mut children: Vec<PathBuf> = fs::read_dir(&canon)
            .map_err(|e| format!("{}: {e}", canon.display()))?
            .collect::<Result<Vec<_>, _>>()
            .map_err(|e| format!("{}: {e}", canon.display()))?
            .into_iter()
            .map(|e| e.path())
            .collect();
        children.sort();
        for child in children {
            if child.is_dir() {
                if child
                    .file_name()
                    .and_then(std::ffi::OsStr::to_str)
                    .is_some_and(lang_source::is_ignored_dir_name)
                {
                    continue;
                }
                walk_dir(&child, excludes, visited_dirs, package_dirs, files)?;
            } else if child.extension().is_some_and(|ext| ext == "ril")
                && !is_declaration_file(&child)
            {
                let canon_file = child
                    .canonicalize()
                    .map_err(|e| format!("{}: {e}", child.display()))?;
                if is_excluded(&canon_file, excludes) {
                    continue;
                }
                if let Ok(text) = fs::read_to_string(&canon_file)
                    && lang_syntax::directive::is_suite_file(&text)
                {
                    continue;
                }
                files.insert(canon_file);
            }
        }
        Ok(())
    }

    for root in roots {
        let canon = root
            .canonicalize()
            .map_err(|e| format!("{}: {e}", root.display()))?;
        if is_excluded(&canon, &canon_excludes) {
            continue;
        }
        if canon.is_dir() {
            walk_dir(
                &canon,
                &canon_excludes,
                &mut visited_dirs,
                &mut package_dirs,
                &mut files,
            )?;
        } else if canon.file_name().is_some_and(|n| n == "ril.toml") {
            let parent = canon
                .parent()
                .ok_or_else(|| format!("{}: ril.toml needs a parent directory", canon.display()))?;
            walk_dir(
                parent,
                &canon_excludes,
                &mut visited_dirs,
                &mut package_dirs,
                &mut files,
            )?;
        } else if !is_declaration_file(&canon) {
            files.insert(canon);
        }
    }

    // Drop any standalone file already covered by a discovered package root.
    let mut targets: Vec<PathBuf> = package_dirs.iter().cloned().collect();
    for file in files {
        if !package_dirs.iter().any(|pkg| file.starts_with(pkg)) {
            targets.push(file);
        }
    }
    targets.sort();
    Ok(targets)
}

/// Collects all `.ril` source files under `roots` (excluding `excludes`, ignored directories,
/// and symlink cycles) in deterministic sorted order. Used by `ril fmt`.
pub fn collect_ril_files_checked(
    roots: &[PathBuf],
    excludes: &[PathBuf],
) -> Result<Vec<PathBuf>, String> {
    let canon_excludes: Vec<PathBuf> = excludes
        .iter()
        .map(|p| canonicalize_existing_prefix(p))
        .collect();
    let mut visited_dirs: BTreeSet<PathBuf> = BTreeSet::new();
    let mut files: BTreeSet<PathBuf> = BTreeSet::new();

    fn walk(
        path: &Path,
        excludes: &[PathBuf],
        visited_dirs: &mut BTreeSet<PathBuf>,
        files: &mut BTreeSet<PathBuf>,
    ) -> Result<(), String> {
        let canon = path
            .canonicalize()
            .map_err(|e| format!("{}: {e}", path.display()))?;
        if is_excluded(&canon, excludes) {
            return Ok(());
        }
        if canon.is_dir() {
            if !visited_dirs.insert(canon.clone()) {
                return Ok(());
            }
            let mut children: Vec<PathBuf> = fs::read_dir(&canon)
                .map_err(|e| format!("{}: {e}", canon.display()))?
                .collect::<Result<Vec<_>, _>>()
                .map_err(|e| format!("{}: {e}", canon.display()))?
                .into_iter()
                .map(|e| e.path())
                .collect();
            children.sort();
            for child in children {
                if child.is_dir()
                    && child
                        .file_name()
                        .and_then(std::ffi::OsStr::to_str)
                        .is_some_and(lang_source::is_ignored_dir_name)
                {
                    continue;
                }
                walk(&child, excludes, visited_dirs, files)?;
            }
        } else if canon.extension().is_some_and(|ext| ext == "ril") {
            files.insert(canon);
        }
        Ok(())
    }

    for root in roots {
        walk(root, &canon_excludes, &mut visited_dirs, &mut files)?;
    }
    Ok(files.into_iter().collect())
}

pub(super) fn resolve_dep_root(base_dir: &Path, raw: &Path) -> PathBuf {
    let joined = base_dir.join(raw);
    let resolved = joined.canonicalize().unwrap_or(joined);
    let pkg_sub = resolved.join("pkg");
    if pkg_sub.is_dir() {
        return pkg_sub;
    }
    let src_sub = resolved.join("src");
    if src_sub.is_dir() {
        return src_sub;
    }
    resolved
}

pub(super) fn check_manifest_cycles(
    root_dir: &Path,
    root_manifest: &PackageManifest,
) -> Result<(), String> {
    fn dfs(
        dir: &Path,
        manifest: &PackageManifest,
        visiting: &mut Vec<PathBuf>,
        visited: &mut BTreeSet<PathBuf>,
    ) -> Result<(), String> {
        let canonical = dir.canonicalize().unwrap_or_else(|_| dir.to_path_buf());
        visiting.push(canonical.clone());
        for (dep_name, dep_path) in &manifest.dependencies {
            let joined = dir.join(dep_path);
            let dep_dir = joined.canonicalize().unwrap_or(joined);
            if visiting.contains(&dep_dir) {
                return Err(format!(
                    "cyclic package dependency in ril.toml involving `{dep_name}` ({})",
                    dep_dir.display()
                ));
            }
            if !visited.contains(&dep_dir) {
                let toml_path = dep_dir.join("ril.toml");
                if toml_path.is_file() {
                    let text = fs::read_to_string(&toml_path)
                        .map_err(|err| format!("{}: {err}", toml_path.display()))?;
                    let dep_manifest = parse_manifest(&text)?;
                    dfs(&dep_dir, &dep_manifest, visiting, visited)?;
                }
            }
        }
        visiting.pop();
        visited.insert(canonical);
        Ok(())
    }

    let mut visiting = Vec::new();
    let mut visited = BTreeSet::new();
    dfs(root_dir, root_manifest, &mut visiting, &mut visited)
}

/// Reports whether `dir` is a Ril standard-library package directory
/// (contains `src/prelude.ril` and a `ril.toml` declaring `stdlib = true` under `[package]`).
pub fn is_stdlib_dir(dir: &Path) -> bool {
    if !dir.join("src").join("prelude.ril").is_file() {
        return false;
    }
    fs::read_to_string(dir.join("ril.toml"))
        .ok()
        .and_then(|text| parse_manifest(&text).ok())
        .is_some_and(|m| m.is_stdlib)
}

/// Detects whether `fs_path` is a Ril standard-library module file under `<std_dir>/src/...`,
/// returning `(std_dir, stem)`.
pub fn detect_stdlib_file(fs_path: &Path) -> Option<(PathBuf, &'static str)> {
    if fs_path.extension().and_then(std::ffi::OsStr::to_str) != Some("ril") {
        return None;
    }
    for ancestor in fs_path.ancestors().skip(1) {
        if is_stdlib_dir(ancestor) {
            let rel = fs_path.strip_prefix(ancestor.join("src")).ok()?;
            let rel_str = rel.to_string_lossy().replace('\\', "/");
            let expected_vpath = format!("std/{rel_str}");
            let (stem, _, _) =
                lang_hir::stdlib_file_specs().find(|&(_, _, vp)| vp == expected_vpath)?;
            return Some((ancestor.to_path_buf(), stem));
        }
    }
    None
}

pub(super) fn load_stdlib_package(
    std_dir: &Path,
    single_stem: Option<&str>,
) -> Result<(VirtualPackage, BTreeMap<PathBuf, PathBuf>), String> {
    let mut package = VirtualPackage::new(Unit::Lib);
    let mut disk_paths = BTreeMap::new();
    let src_dir = std_dir.join("src");
    if let Some(stem) = single_stem {
        let vpath = lang_hir::stdlib_virtual_path(stem)
            .ok_or_else(|| format!("unknown standard library module `std/{stem}`"))?;
        let rel = vpath.strip_prefix("std/").unwrap_or(vpath);
        let logical = PathBuf::from(vpath);
        let disk = src_dir.join(rel);
        let data = fs::read(&disk).map_err(|err| format!("{}: {err}", disk.display()))?;
        package.entry = logical.clone();
        package.insert(logical.clone(), data);
        disk_paths.insert(logical, disk);
        return Ok((package, disk_paths));
    }
    package.entry = PathBuf::from("std/prelude.ril");
    for (_, _, vpath) in lang_hir::stdlib_file_specs() {
        let rel = vpath.strip_prefix("std/").unwrap_or(vpath);
        let disk = src_dir.join(rel);
        let data = fs::read(&disk).map_err(|err| format!("{}: {err}", disk.display()))?;
        let logical = PathBuf::from(vpath);
        package.insert(logical.clone(), data);
        disk_paths.insert(logical, disk);
    }
    Ok((package, disk_paths))
}

pub(super) fn resolve_ffi_c_specs(
    manifest_dir: &Path,
    manifest: &PackageManifest,
) -> Result<Vec<lang_session::FfiCSpec>, String> {
    if manifest.ffi_c.is_empty() {
        return Ok(Vec::new());
    }
    let canon_root = manifest_dir
        .canonicalize()
        .map_err(|e| format!("{}: {e}", manifest_dir.display()))?;
    let mut out = Vec::with_capacity(manifest.ffi_c.len());
    for entry in &manifest.ffi_c {
        for rel in &entry.sources {
            let full = canon_root.join(rel);
            let canon = full.canonicalize().map_err(|e| {
                format!(
                    "{}: missing `ffi.c.sources` file `{}`: {e}",
                    manifest_dir.display(),
                    rel.display()
                )
            })?;
            if !canon.starts_with(&canon_root) || !canon.is_file() {
                return Err(format!(
                    "{}: `ffi.c.sources` entry `{}` escapes package root or is not a file",
                    manifest_dir.display(),
                    rel.display()
                ));
            }
        }
        for rel in &entry.include_dirs {
            let full = canon_root.join(rel);
            let canon = full.canonicalize().map_err(|e| {
                format!(
                    "{}: missing `ffi.c.include_dirs` directory `{}`: {e}",
                    manifest_dir.display(),
                    rel.display()
                )
            })?;
            if !canon.starts_with(&canon_root) || !canon.is_dir() {
                return Err(format!(
                    "{}: `ffi.c.include_dirs` entry `{}` escapes package root or is not a directory",
                    manifest_dir.display(),
                    rel.display()
                ));
            }
        }
        out.push(lang_session::FfiCSpec {
            pkg_root: canon_root.clone(),
            module: entry.module.clone(),
            sources: entry.sources.clone(),
            include_dirs: entry.include_dirs.clone(),
            defines: entry.defines.clone(),
            cflags: entry.cflags.clone(),
            libs: entry.libs.clone(),
        });
    }
    Ok(out)
}

pub(super) fn check_no_stuttering_pkg_subdir(
    manifest_dir: &Path,
    manifest: &PackageManifest,
) -> Result<(), String> {
    if manifest.is_stdlib {
        return Ok(());
    }
    if let Some(pkg_name) = manifest.name.as_deref() {
        let src_dir = manifest_dir.join("src");
        let bad_dir = src_dir.join(pkg_name);
        if bad_dir.is_dir() {
            return Err(format!(
                "{}: subdirectory `{}` cannot share package name `{pkg_name}`",
                bad_dir.display(),
                bad_dir.display()
            ));
        }
    }
    Ok(())
}

pub(super) fn register_dependencies(
    package: &mut VirtualPackage,
    mounts: &mut BTreeMap<String, MountInfo>,
    canon_dir_to_mount: &mut BTreeMap<PathBuf, String>,
    parent_mount: &str,
    manifest_dir: &Path,
    manifest: &PackageManifest,
    include_dev: bool,
) -> Result<(), String> {
    let mut deps: Vec<(&String, &PathBuf)> = manifest.dependencies.iter().collect();
    if include_dev {
        deps.extend(manifest.dev_dependencies.iter());
    }
    for (local_alias, dep_path) in deps {
        let (dep_mount_info, dep_manifest_opt) = resolve_dep_mount(manifest_dir, dep_path)?;
        let canon_key = dep_mount_info.package_root.clone().unwrap_or_else(|| {
            dep_mount_info
                .source_root
                .canonicalize()
                .unwrap_or_else(|_| dep_mount_info.source_root.clone())
        });
        let canonical_mount = if let Some(existing) = canon_dir_to_mount.get(&canon_key) {
            existing.clone()
        } else {
            let chosen = if !mounts.contains_key(local_alias.as_str()) {
                local_alias.clone()
            } else {
                let mut idx = 2usize;
                loop {
                    let candidate = format!("{local_alias}__{idx}");
                    if !mounts.contains_key(&candidate) {
                        break candidate;
                    }
                    idx += 1;
                }
            };
            if let Some((ref dep_dir, ref dep_m)) = dep_manifest_opt {
                check_no_stuttering_pkg_subdir(dep_dir, dep_m)?;
                let dep_ffi = resolve_ffi_c_specs(dep_dir, dep_m)?;
                if !dep_ffi.is_empty() {
                    package.ffi_c_specs.insert(chosen.clone(), dep_ffi);
                }
            }
            package
                .resource_roots
                .insert(chosen.clone(), dep_mount_info.resource_roots.clone());
            if let Some(ref pkg_name) = dep_mount_info.package_name {
                package
                    .package_names
                    .insert(chosen.clone(), pkg_name.clone());
            }
            canon_dir_to_mount.insert(canon_key, chosen.clone());
            mounts.insert(chosen.clone(), dep_mount_info);
            if let Some((ref dep_dir, ref dep_m)) = dep_manifest_opt {
                register_dependencies(
                    package,
                    mounts,
                    canon_dir_to_mount,
                    &chosen,
                    dep_dir,
                    dep_m,
                    false,
                )?;
            }
            chosen
        };
        if let Some(parent_info) = mounts.get_mut(parent_mount) {
            parent_info
                .dep_mounts
                .insert(local_alias.clone(), canonical_mount.clone());
        }
        if canonical_mount != *local_alias {
            package.dep_mounts.insert(
                (parent_mount.to_owned(), local_alias.clone()),
                canonical_mount,
            );
        }
    }
    Ok(())
}

pub fn load_package(entry: &Path, unit: Unit) -> Result<VirtualPackage, String> {
    load_package_with_paths(entry, unit).map(|(pkg, _)| pkg)
}

pub fn load_package_with_paths(
    entry: &Path,
    unit: Unit,
) -> Result<(VirtualPackage, BTreeMap<PathBuf, PathBuf>), String> {
    let mut entry = entry
        .canonicalize()
        .map_err(|err| format!("{}: {err}", entry.display()))?;
    if entry.is_dir() && is_stdlib_dir(&entry) {
        return load_stdlib_package(&entry, None);
    }
    if entry.file_name().is_some_and(|name| name == "ril.toml")
        && let Some(parent) = entry.parent()
        && is_stdlib_dir(parent)
    {
        return load_stdlib_package(parent, None);
    }
    if let Some((std_dir, stem)) = detect_stdlib_file(&entry) {
        return load_stdlib_package(&std_dir, Some(stem));
    }
    let mut manifest_info: Option<(PathBuf, PackageManifest)> = None;
    if entry.is_dir() {
        let toml_path = entry.join("ril.toml");
        let text = fs::read_to_string(&toml_path)
            .map_err(|err| format!("{}: {err}", toml_path.display()))?;
        let manifest = parse_manifest(&text)?;
        if !manifest.is_package() {
            return Err(format!(
                "{}: ril.toml has no `[package]` section (cannot load as a single package)",
                toml_path.display()
            ));
        }
        let entry_path = super::resolve_package_entry(&entry, &manifest, Some(unit))?;
        let dir = entry;
        entry = entry_path
            .canonicalize()
            .map_err(|err| format!("{}: {err}", entry_path.display()))?;
        manifest_info = Some((dir, manifest));
    } else if entry.file_name().is_some_and(|name| name == "ril.toml") {
        let dir = entry
            .parent()
            .ok_or("ril.toml needs a parent directory")?
            .to_owned();
        let text =
            fs::read_to_string(&entry).map_err(|err| format!("{}: {err}", entry.display()))?;
        let manifest = parse_manifest(&text)?;
        if !manifest.is_package() {
            return Err(format!(
                "{}: ril.toml has no `[package]` section (cannot load as a single package)",
                entry.display()
            ));
        }
        let entry_path = super::resolve_package_entry(&dir, &manifest, Some(unit))?;
        entry = entry_path
            .canonicalize()
            .map_err(|err| format!("{}: {err}", entry_path.display()))?;
        manifest_info = Some((dir, manifest));
    } else if let Some(parent) = entry.parent() {
        manifest_info = find_package_manifest(parent);
    }

    let entry_is_test = lang_hir::is_test_module_path(&entry);
    let in_manifest_tests = manifest_info
        .as_ref()
        .is_some_and(|(dir, _)| entry.starts_with(dir.join("tests")));
    let in_stdlib_internal = manifest_info.as_ref().is_some_and(|(dir, m)| {
        m.is_stdlib
            && (entry.starts_with(dir.join("tests").join("internal"))
                || (entry_is_test && entry.starts_with(dir.join("src"))))
    });

    let package_dir: PathBuf = entry
        .ancestors()
        .skip(1)
        .find(|parent| parent.file_name().is_some_and(|name| name == "pkg"))
        .map(Path::to_path_buf)
        .or_else(|| {
            manifest_info.as_ref().and_then(|(dir, _)| {
                let tests = dir.join("tests");
                if entry.starts_with(&tests) {
                    return Some(tests);
                }
                let src = dir.join("src");
                entry.starts_with(&src).then_some(src)
            })
        })
        .or_else(|| entry.parent().map(Path::to_path_buf))
        .ok_or("source path needs a parent directory")?;
    let local = entry
        .strip_prefix(&package_dir)
        .map_err(|err| err.to_string())?;
    let mut package = VirtualPackage::new(unit);
    if let Some((_, m)) = &manifest_info {
        if let Some(target) = m.target {
            package.target = target;
        }
        package.no = m.no.union(package.target.default_no());
        if package.target == lang_source::target::CompileTarget::Native
            && let Some(ref nt) = m.native_target
            && let Some(ref triple) = nt.triple
        {
            package.triple = Some(triple.clone());
        }
    }
    package.allow_resources = manifest_info.is_some();
    let entry_mount = if in_stdlib_internal { "std" } else { "pkg" };
    package.entry = if in_stdlib_internal {
        Path::new("std").join("tests_internal").join(
            entry
                .strip_prefix(package_dir.join("internal"))
                .unwrap_or(local),
        )
    } else {
        Path::new(entry_mount).join(local)
    };
    let root_resource_roots = manifest_info
        .as_ref()
        .and_then(|(_, m)| m.resource_roots.clone())
        .unwrap_or_else(default_root_resource_roots);
    let root_pkg_dir = manifest_info.as_ref().map(|(dir, _)| dir.clone());
    let root_pkg_name = if !in_manifest_tests && !in_stdlib_internal {
        manifest_info
            .as_ref()
            .filter(|(_, m)| !m.is_stdlib)
            .and_then(|(_, m)| m.name.clone())
    } else {
        None
    };
    if let Some(ref name) = root_pkg_name {
        package
            .package_names
            .insert(entry_mount.to_owned(), name.clone());
    }
    package
        .resource_roots
        .insert(entry_mount.to_owned(), root_resource_roots.clone());
    let mut mounts = BTreeMap::from([(
        entry_mount.to_owned(),
        MountInfo {
            source_root: package_dir.clone(),
            package_root: root_pkg_dir.clone(),
            package_name: root_pkg_name.clone(),
            resource_roots: root_resource_roots.clone(),
            dep_mounts: BTreeMap::new(),
        },
    )]);
    let mut canon_dir_to_mount = BTreeMap::new();
    if !in_manifest_tests
        && !in_stdlib_internal
        && let Some(ref dir) = root_pkg_dir
    {
        canon_dir_to_mount.insert(
            dir.canonicalize().unwrap_or_else(|_| dir.clone()),
            entry_mount.to_owned(),
        );
    }
    let mut pending = vec![(package.entry.clone(), entry.clone())];
    if let Some((manifest_dir, manifest)) = &manifest_info {
        check_manifest_cycles(manifest_dir, manifest)?;
        check_no_stuttering_pkg_subdir(manifest_dir, manifest)?;
        let root_ffi = resolve_ffi_c_specs(manifest_dir, manifest)?;
        if !root_ffi.is_empty() {
            if in_manifest_tests
                && !manifest.is_stdlib
                && let Some(pkg_name) = &manifest.name
            {
                package
                    .ffi_c_specs
                    .insert(pkg_name.clone(), root_ffi.clone());
            }
            package.ffi_c_specs.insert(entry_mount.to_owned(), root_ffi);
        }
        if in_manifest_tests
            && !manifest.is_stdlib
            && let Some(pkg_name) = &manifest.name
        {
            let src = manifest_dir.join("src");
            let target_root = if src.is_dir() {
                src
            } else {
                manifest_dir.clone()
            };
            package
                .resource_roots
                .insert(pkg_name.clone(), root_resource_roots.clone());
            package
                .package_names
                .insert(pkg_name.clone(), pkg_name.clone());
            canon_dir_to_mount.insert(
                manifest_dir
                    .canonicalize()
                    .unwrap_or_else(|_| manifest_dir.clone()),
                pkg_name.clone(),
            );
            mounts.insert(
                pkg_name.clone(),
                MountInfo {
                    source_root: target_root,
                    package_root: Some(manifest_dir.clone()),
                    package_name: Some(pkg_name.clone()),
                    resource_roots: root_resource_roots.clone(),
                    dep_mounts: BTreeMap::new(),
                },
            );
            register_dependencies(
                &mut package,
                &mut mounts,
                &mut canon_dir_to_mount,
                pkg_name,
                manifest_dir,
                manifest,
                false,
            )?;
        }
        register_dependencies(
            &mut package,
            &mut mounts,
            &mut canon_dir_to_mount,
            entry_mount,
            manifest_dir,
            manifest,
            entry_is_test,
        )?;
        if manifest.is_stdlib && (in_manifest_tests || in_stdlib_internal) {
            queue_stdlib_overlays(manifest_dir, &mut pending);
        }
    }
    let mut bundled = BTreeMap::new();
    let parent = package_dir.parent().unwrap_or(&package_dir).to_owned();
    let mut visited = BTreeSet::new();
    let mut disk_paths = BTreeMap::new();
    load_pending_files(
        &mut package,
        &mut mounts,
        &parent,
        &mut bundled,
        &mut pending,
        &mut visited,
        &mut disk_paths,
    )?;
    Ok((package, disk_paths))
}

pub(super) fn queue_stdlib_overlays(std_dir: &Path, pending: &mut Vec<(PathBuf, PathBuf)>) {
    let src_dir = std_dir.join("src");
    for (stem, _, vpath) in lang_hir::stdlib_file_specs() {
        let rel = vpath.strip_prefix("std/").unwrap_or(vpath);
        let on_disk = src_dir.join(rel);
        if on_disk.is_file() {
            if let Some(embedded) = lang_hir::stdlib_source(stem)
                && let Ok(disk_bytes) = fs::read(&on_disk)
                && disk_bytes == embedded.as_bytes()
            {
                continue;
            }
            let logical = PathBuf::from(vpath);
            pending.push((logical, on_disk));
        }
    }
}

pub(super) fn load_pending_files(
    package: &mut VirtualPackage,
    mounts: &mut BTreeMap<String, MountInfo>,
    parent: &Path,
    bundled: &mut BTreeMap<PathBuf, PathBuf>,
    pending: &mut Vec<(PathBuf, PathBuf)>,
    visited: &mut BTreeSet<PathBuf>,
    disk_paths: &mut BTreeMap<PathBuf, PathBuf>,
) -> Result<(), String> {
    let mut loaded_canonical_resources: BTreeMap<PathBuf, std::sync::Arc<[u8]>> = BTreeMap::new();
    let mut total_resource_bytes: usize = 0;
    while let Some((path, source_path)) = pending.pop() {
        if !visited.insert(path.clone()) {
            continue;
        }
        disk_paths.insert(path.clone(), source_path.clone());
        let data =
            fs::read(&source_path).map_err(|err| format!("{}: {err}", source_path.display()))?;
        let mut module = path.clone();
        let current_mount = path
            .iter()
            .next()
            .and_then(std::ffi::OsStr::to_str)
            .unwrap_or("pkg");
        let interface = if path
            .extension()
            .is_some_and(|extension| extension == "rili")
        {
            module.set_extension("ril");
            let interface = Interface::decode(&data)
                .map_err(|error| format!("{}: {error}", source_path.display()))?;
            if let Some(ref pkg_name) = interface.package_name {
                package
                    .package_names
                    .entry(current_mount.to_owned())
                    .or_insert_with(|| pkg_name.clone());
                if let Some(info) = mounts.get_mut(current_mount)
                    && info.package_name.is_none()
                {
                    info.package_name = Some(pkg_name.clone());
                }
            }
            for (digest, bytes) in &interface.blobs {
                package.insert_resource(
                    current_mount,
                    PathBuf::from(format!("blob:{digest}")),
                    bytes.clone(),
                );
            }
            for name in interface.modules.keys() {
                let Ok(relative) = Path::new(name).strip_prefix("pkg") else {
                    continue;
                };
                let mut logical = Path::new(current_mount).join(relative);
                logical.set_extension("rili");
                bundled
                    .entry(logical)
                    .or_insert_with(|| source_path.clone());
            }
            Some(interface)
        } else {
            None
        };
        let declaration = if let Some(interface) = &interface {
            interface
                .module(&module)
                .ok_or_else(|| {
                    format!(
                        "{}: no declarations for {}",
                        source_path.display(),
                        module.display()
                    )
                })?
                .1
                .as_bytes()
        } else {
            &data
        };
        if let Ok(src) = SourceFile::from_bytes(FileId::from_path(&module), module, declaration) {
            let lexed = lexer::lex_with_recovery(&src);
            if interface.is_none() {
                let resource_refs = scan_embed_resources(&src, &lexed.tokens);
                for raw_path in resource_refs {
                    let Some(mount_info) = mounts.get(current_mount).cloned() else {
                        continue;
                    };
                    let Some(pkg_root) = mount_info.package_root else {
                        continue;
                    };
                    let normalized =
                        match validate_resource_path(&raw_path, &mount_info.resource_roots) {
                            Ok(n) => n,
                            Err(msg) => {
                                package
                                    .resource_errors
                                    .insert((current_mount.to_owned(), raw_path), msg);
                                continue;
                            }
                        };
                    let key = (current_mount.to_owned(), PathBuf::from(&normalized));
                    if package.resources.contains_key(&key) {
                        continue;
                    }
                    let disk_target = pkg_root.join(&normalized);
                    let Ok(canon_root) = pkg_root.canonicalize() else {
                        package.resource_errors.insert(
                            (current_mount.to_owned(), raw_path),
                            format!("failed to canonicalize package root {}", pkg_root.display()),
                        );
                        continue;
                    };
                    let canon_target = match disk_target.canonicalize() {
                        Ok(c) => c,
                        Err(err) => {
                            package.resource_errors.insert(
                                (current_mount.to_owned(), raw_path),
                                format!("missing embedded resource '{normalized}': {err}"),
                            );
                            continue;
                        }
                    };
                    if !canon_target.starts_with(&canon_root) {
                        package.resource_errors.insert(
                            (current_mount.to_owned(), raw_path),
                            format!(
                                "resource path '{normalized}' escapes package root via symlink"
                            ),
                        );
                        continue;
                    }
                    if !canon_target.is_file() {
                        package.resource_errors.insert(
                            (current_mount.to_owned(), raw_path),
                            format!("resource path '{normalized}' is not a regular file"),
                        );
                        continue;
                    }
                    if let Err(msg) = verify_case_sensitive_path(&canon_root, &normalized) {
                        package
                            .resource_errors
                            .insert((current_mount.to_owned(), raw_path), msg);
                        continue;
                    }
                    if let Some(shared) = loaded_canonical_resources.get(&canon_target) {
                        package.resources.insert(key, std::sync::Arc::clone(shared));
                        continue;
                    }
                    let bytes = match fs::read(&canon_target) {
                        Ok(b) => b,
                        Err(err) => {
                            package.resource_errors.insert(
                                (current_mount.to_owned(), raw_path),
                                format!("failed to read resource '{normalized}': {err}"),
                            );
                            continue;
                        }
                    };
                    if bytes.len() > MAX_RESOURCE_FILE_BYTES {
                        package.resource_errors.insert(
                            (current_mount.to_owned(), raw_path),
                            format!(
                                "resource '{normalized}' exceeds single-file limit of {} bytes ({} bytes)",
                                MAX_RESOURCE_FILE_BYTES,
                                bytes.len()
                            ),
                        );
                        continue;
                    }
                    total_resource_bytes = total_resource_bytes.saturating_add(bytes.len());
                    if total_resource_bytes > MAX_PACKAGE_RESOURCE_BYTES {
                        package.resource_errors.insert(
                            (current_mount.to_owned(), raw_path),
                            format!(
                                "package embedded resources exceed total limit of {} bytes",
                                MAX_PACKAGE_RESOURCE_BYTES
                            ),
                        );
                        continue;
                    }
                    let shared: std::sync::Arc<[u8]> = std::sync::Arc::from(bytes);
                    loaded_canonical_resources.insert(canon_target, std::sync::Arc::clone(&shared));
                    package.resources.insert(key, shared);
                }
            }
            let imports = scan_use_imports(&src, &lexed.tokens);
            for parts in imports {
                let Some(raw_anchor) = parts.first() else {
                    continue;
                };
                if raw_anchor == "std" {
                    continue;
                }
                let resolved_anchor: String = if raw_anchor == "pkg" {
                    current_mount.to_owned()
                } else if let Some(mapped) = mounts
                    .get(current_mount)
                    .and_then(|m| m.dep_mounts.get(raw_anchor))
                {
                    mapped.clone()
                } else {
                    raw_anchor.clone()
                };
                let anchor = resolved_anchor.as_str();
                let mount = mounts
                    .entry(anchor.to_owned())
                    .or_insert_with(|| MountInfo {
                        source_root: parent.join(anchor),
                        package_root: None,
                        package_name: None,
                        resource_roots: Vec::new(),
                        dep_mounts: BTreeMap::new(),
                    });
                let mut candidate_tails = Vec::with_capacity(2);
                if parts.len() == 1 {
                    let root_stem = if anchor == "pkg" {
                        mount.package_name.as_deref()
                    } else {
                        Some(mount.package_name.as_deref().unwrap_or(anchor))
                    };
                    if let Some(stem) = root_stem {
                        candidate_tails.push(PathBuf::from(stem));
                    }
                } else {
                    let tail: PathBuf = parts.iter().skip(1).collect();
                    let expected_key = Path::new(anchor).join(&tail);
                    if lang_hir::module_key_with_packages(&expected_key, &package.package_names)
                        == expected_key
                    {
                        candidate_tails.push(tail.clone());
                    }
                    if let Some(last) = parts.last() {
                        let dir_tail = tail.join(last);
                        let dir_vpath = Path::new(anchor).join(&dir_tail);
                        if lang_hir::module_key_with_packages(&dir_vpath, &package.package_names)
                            == expected_key
                        {
                            candidate_tails.push(dir_tail);
                        }
                    }
                }
                let mut source_available = false;
                for cand_tail in &candidate_tails {
                    for extension in ["ril", "d.ril"] {
                        let mut candidate = mount.source_root.join(cand_tail);
                        candidate.set_extension(extension);
                        if candidate.is_file() {
                            source_available = true;
                            let mut vpath = Path::new(anchor).join(cand_tail);
                            vpath.set_extension(extension);
                            pending.push((vpath, candidate));
                        }
                    }
                }
                if !source_available {
                    for cand_tail in &candidate_tails {
                        let mut candidate = mount.source_root.join(cand_tail);
                        candidate.set_extension("rili");
                        let mut vpath = Path::new(anchor).join(cand_tail);
                        vpath.set_extension("rili");
                        if candidate.is_file() {
                            pending.push((vpath, candidate));
                        } else if let Some(artifact) = bundled.get(&vpath) {
                            pending.push((vpath, artifact.clone()));
                        }
                    }
                }
            }
        }
        package.insert(path, data);
    }
    for (mount, info) in mounts.iter() {
        if let Some(root) = &info.package_root {
            package.package_roots.insert(mount.clone(), root.clone());
        }
    }
    package.disk_paths = disk_paths.clone();
    Ok(())
}
