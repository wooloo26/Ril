use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

use lang_session::{Unit, VirtualPackage};

use super::{
    MountInfo, PackageManifest, TestManifestConfig, default_root_resource_roots,
    loader::{
        check_manifest_cycles, check_no_stuttering_pkg_subdir, load_package_with_paths,
        load_pending_files, queue_stdlib_overlays, register_dependencies, resolve_ffi_c_specs,
    },
    manifest::{find_package_manifest, parse_manifest},
};

/// Classification of a discovered native Ril test target.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TestTargetKind {
    WhiteBox,
    BlackBox,
    Stdlib,
    StdlibInternal,
    Standalone,
}

/// A single-compile native Ril test target grouping one or more test `.ril` files.
#[derive(Clone, Debug)]
pub struct TestTarget {
    pub name: String,
    pub kind: TestTargetKind,
    pub manifest_dir: Option<PathBuf>,
    pub package_name: Option<String>,
    pub files: Vec<PathBuf>,
    pub test_config: TestManifestConfig,
}

/// A loaded `VirtualPackage` ready for test compilation and discovery.
pub struct LoadedTestTarget {
    pub package: VirtualPackage,
    pub disk_paths: BTreeMap<PathBuf, PathBuf>,
    pub test_logical_paths: BTreeSet<PathBuf>,
}

fn collect_test_ril_files(
    dir: &Path,
    suffix_only: bool,
    skip_internal: bool,
    out: &mut Vec<PathBuf>,
) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
    paths.sort();
    for path in paths {
        let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        if name.starts_with('.') || matches!(name, "target" | "node_modules") {
            continue;
        }
        if path.is_dir() {
            if skip_internal && name == "internal" {
                continue;
            }
            collect_test_ril_files(&path, suffix_only, false, out);
        } else if path.extension().and_then(|e| e.to_str()) == Some("ril") {
            let is_match = if suffix_only {
                path.file_stem()
                    .and_then(|s| s.to_str())
                    .is_some_and(|s| s.ends_with("_test"))
            } else {
                true
            };
            if is_match {
                out.push(path);
            }
        }
    }
}

fn discover_package_test_targets(
    dir: &Path,
    manifest: &PackageManifest,
    out: &mut Vec<TestTarget>,
) -> Result<(), String> {
    let pkg_name = manifest.name.clone().unwrap_or_else(|| {
        dir.file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("pkg")
            .to_owned()
    });
    if manifest.is_stdlib {
        let mut internal_files = Vec::new();
        let src_dir = dir.join("src");
        if src_dir.is_dir() {
            collect_test_ril_files(&src_dir, true, false, &mut internal_files);
        }
        let tests_dir = dir.join("tests");
        if tests_dir.is_dir() {
            let mut std_files = Vec::new();
            collect_test_ril_files(&tests_dir, true, true, &mut std_files);
            if !std_files.is_empty() {
                out.push(TestTarget {
                    name: pkg_name.clone(),
                    kind: TestTargetKind::Stdlib,
                    manifest_dir: Some(dir.to_path_buf()),
                    package_name: Some(pkg_name.clone()),
                    files: std_files,
                    test_config: manifest.test.clone(),
                });
            }
            let internal_dir = tests_dir.join("internal");
            if internal_dir.is_dir() {
                collect_test_ril_files(&internal_dir, true, false, &mut internal_files);
            }
        }
        if !internal_files.is_empty() {
            out.push(TestTarget {
                name: format!("{pkg_name} (internal)"),
                kind: TestTargetKind::StdlibInternal,
                manifest_dir: Some(dir.to_path_buf()),
                package_name: Some(pkg_name),
                files: internal_files,
                test_config: manifest.test.clone(),
            });
        }
        return Ok(());
    }

    let src_dir = dir.join("src");
    if src_dir.is_dir() {
        let mut unit_files = Vec::new();
        collect_test_ril_files(&src_dir, true, false, &mut unit_files);
        if !unit_files.is_empty() {
            out.push(TestTarget {
                name: format!("{pkg_name} (unit)"),
                kind: TestTargetKind::WhiteBox,
                manifest_dir: Some(dir.to_path_buf()),
                package_name: Some(pkg_name.clone()),
                files: unit_files,
                test_config: manifest.test.clone(),
            });
        }
    }

    let tests_dir = dir.join("tests");
    if tests_dir.is_dir() {
        let mut integ_files = Vec::new();
        collect_test_ril_files(&tests_dir, true, false, &mut integ_files);
        if !integ_files.is_empty() {
            out.push(TestTarget {
                name: format!("{pkg_name} (integration)"),
                kind: TestTargetKind::BlackBox,
                manifest_dir: Some(dir.to_path_buf()),
                package_name: Some(pkg_name),
                files: integ_files,
                test_config: manifest.test.clone(),
            });
        }
    }
    Ok(())
}

fn discover_packages_under(dir: &Path, out: &mut Vec<TestTarget>) -> Result<(), String> {
    let manifest_path = dir.join("ril.toml");
    if manifest_path.is_file() {
        let text = fs::read_to_string(&manifest_path)
            .map_err(|err| format!("{}: {err}", manifest_path.display()))?;
        let manifest = parse_manifest(&text)?;
        if manifest.is_workspace() {
            let ws = super::manifest::resolve_workspace(dir, &manifest)?;
            for member in ws.members {
                discover_package_test_targets(&member.dir, &member.manifest, out)?;
            }
            return Ok(());
        }
        if manifest.is_package() {
            return discover_package_test_targets(dir, &manifest, out);
        }
        if let Some(paths) = &manifest.targets.paths {
            for rel in paths {
                let target = dir.join(rel);
                if target.is_dir() {
                    discover_packages_under(&target, out)?;
                }
            }
            return Ok(());
        }
    }
    let Ok(entries) = fs::read_dir(dir) else {
        return Ok(());
    };
    let mut subdirs: Vec<PathBuf> = entries
        .flatten()
        .map(|e| e.path())
        .filter(|p| {
            p.is_dir()
                && p.file_name()
                    .and_then(|n| n.to_str())
                    .is_some_and(|n| !n.starts_with('.') && !matches!(n, "target" | "node_modules"))
        })
        .collect();
    subdirs.sort();
    for sub in subdirs {
        discover_packages_under(&sub, out)?;
    }
    Ok(())
}

/// Discovers native Ril test targets for a single package directory ONLY (without expanding
/// `[workspace]` members — used when `-p <root>` selects the root package of a hybrid workspace).
pub fn discover_package_only_test_targets(dir: &Path) -> Result<Vec<TestTarget>, String> {
    let canon = dir
        .canonicalize()
        .map_err(|err| format!("{}: {err}", dir.display()))?;
    let manifest_path = canon.join("ril.toml");
    let text = fs::read_to_string(&manifest_path)
        .map_err(|err| format!("{}: {err}", manifest_path.display()))?;
    let manifest = parse_manifest(&text)?;
    let mut targets = Vec::new();
    discover_package_test_targets(&canon, &manifest, &mut targets)?;
    Ok(targets)
}

/// Discovers native Ril test targets under `path` (a single `.ril` file, package dir,
/// stdlib dir, or workspace root with `ril.toml` `[targets]` / `[workspace]`).
pub fn discover_test_targets(path: &Path) -> Result<Vec<TestTarget>, String> {
    let canon = path
        .canonicalize()
        .map_err(|err| format!("{}: {err}", path.display()))?;
    if canon.is_file() {
        let name = canon
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("test")
            .to_owned();
        let manifest_info = canon.parent().and_then(find_package_manifest);
        let (kind, manifest_dir, package_name, test_config) = match manifest_info {
            Some((dir, manifest)) => {
                let kind = if manifest.is_stdlib
                    && (canon.starts_with(dir.join("tests/internal"))
                        || canon.starts_with(dir.join("src")))
                {
                    TestTargetKind::StdlibInternal
                } else if manifest.is_stdlib && canon.starts_with(dir.join("tests")) {
                    TestTargetKind::Stdlib
                } else if canon.starts_with(dir.join("tests")) {
                    TestTargetKind::BlackBox
                } else if canon.starts_with(dir.join("src")) {
                    TestTargetKind::WhiteBox
                } else {
                    TestTargetKind::Standalone
                };
                (kind, Some(dir), manifest.name, manifest.test)
            }
            None => (
                TestTargetKind::Standalone,
                None,
                None,
                TestManifestConfig::default(),
            ),
        };
        return Ok(vec![TestTarget {
            name,
            kind,
            manifest_dir,
            package_name,
            files: vec![canon],
            test_config,
        }]);
    }
    let mut targets = Vec::new();
    discover_packages_under(&canon, &mut targets)?;
    if targets.is_empty() {
        let mut loose = Vec::new();
        collect_test_ril_files(&canon, true, false, &mut loose);
        if !loose.is_empty() {
            let name = canon
                .file_name()
                .and_then(|n| n.to_str())
                .unwrap_or("tests")
                .to_owned();
            targets.push(TestTarget {
                name,
                kind: TestTargetKind::Standalone,
                manifest_dir: None,
                package_name: None,
                files: loose,
                test_config: TestManifestConfig::default(),
            });
        }
    }
    Ok(targets)
}

/// Loads all test files in `target` plus their transitive dependencies into a single
/// `VirtualPackage` (`Unit::Lib`) for single-pass compilation.
pub fn load_test_target(target: &TestTarget) -> Result<LoadedTestTarget, String> {
    if target.files.is_empty() {
        return Err(format!(
            "test target `{}` contains no test files",
            target.name
        ));
    }
    if target.kind == TestTargetKind::Standalone && target.files.len() == 1 {
        let first = target.files.first().ok_or("missing test file")?;
        let (package, disk_paths) = load_package_with_paths(first, Unit::Lib)?;
        let test_logical_paths = BTreeSet::from([package.entry.clone()]);
        return Ok(LoadedTestTarget {
            package,
            disk_paths,
            test_logical_paths,
        });
    }

    let mut package = VirtualPackage::new(Unit::Lib);
    package.allow_resources = target.manifest_dir.is_some();
    let mut mounts: BTreeMap<String, MountInfo> = BTreeMap::new();
    let mut pending = Vec::new();
    let mut test_logical_paths = BTreeSet::new();

    let manifest_parsed = if let Some(manifest_dir) = &target.manifest_dir {
        let manifest_path = manifest_dir.join("ril.toml");
        if manifest_path.is_file() {
            let text = fs::read_to_string(&manifest_path)
                .map_err(|err| format!("{}: {err}", manifest_path.display()))?;
            let manifest = parse_manifest(&text)?;
            check_manifest_cycles(manifest_dir, &manifest)?;
            Some((manifest_dir.clone(), manifest))
        } else {
            None
        }
    } else {
        None
    };
    let root_resource_roots = manifest_parsed
        .as_ref()
        .and_then(|(_, m)| m.resource_roots.clone())
        .unwrap_or_else(default_root_resource_roots);
    if let Some((_, m)) = &manifest_parsed {
        if let Some(target) = m.target {
            package.target = target;
        }
        package.no = m.no.union(package.target.default_no());
    }
    let root_pkg_dir = target.manifest_dir.clone();

    let mut canon_dir_to_mount = BTreeMap::new();
    let (base_dir, entry_mount, logical_prefix): (PathBuf, &str, PathBuf) = match target.kind {
        TestTargetKind::WhiteBox => {
            let dir = target
                .manifest_dir
                .as_ref()
                .ok_or("white-box target missing manifest_dir")?;
            let src = dir.join("src");
            let pkg_name = manifest_parsed
                .as_ref()
                .filter(|(_, m)| !m.is_stdlib)
                .and_then(|(_, m)| m.name.clone());
            if let Some(ref name) = pkg_name {
                package.package_names.insert("pkg".to_owned(), name.clone());
            }
            package
                .resource_roots
                .insert("pkg".to_owned(), root_resource_roots.clone());
            canon_dir_to_mount.insert(
                dir.canonicalize().unwrap_or_else(|_| dir.clone()),
                "pkg".to_owned(),
            );
            mounts.insert(
                "pkg".to_owned(),
                MountInfo {
                    source_root: src.clone(),
                    package_root: root_pkg_dir.clone(),
                    package_name: pkg_name,
                    resource_roots: root_resource_roots.clone(),
                    dep_mounts: BTreeMap::new(),
                },
            );
            (src, "pkg", PathBuf::from("pkg"))
        }
        TestTargetKind::BlackBox => {
            let dir = target
                .manifest_dir
                .as_ref()
                .ok_or("black-box target missing manifest_dir")?;
            let tests_dir = dir.join("tests");
            package
                .resource_roots
                .insert("pkg".to_owned(), root_resource_roots.clone());
            mounts.insert(
                "pkg".to_owned(),
                MountInfo {
                    source_root: tests_dir.clone(),
                    package_root: root_pkg_dir.clone(),
                    package_name: None,
                    resource_roots: root_resource_roots.clone(),
                    dep_mounts: BTreeMap::new(),
                },
            );
            if let Some(pkg_name) = &target.package_name {
                let src = dir.join("src");
                package
                    .resource_roots
                    .insert(pkg_name.clone(), root_resource_roots.clone());
                package
                    .package_names
                    .insert(pkg_name.clone(), pkg_name.clone());
                canon_dir_to_mount.insert(
                    dir.canonicalize().unwrap_or_else(|_| dir.clone()),
                    pkg_name.clone(),
                );
                mounts.insert(
                    pkg_name.clone(),
                    MountInfo {
                        source_root: if src.is_dir() { src } else { dir.clone() },
                        package_root: root_pkg_dir.clone(),
                        package_name: Some(pkg_name.clone()),
                        resource_roots: root_resource_roots.clone(),
                        dep_mounts: BTreeMap::new(),
                    },
                );
            }
            (tests_dir, "pkg", PathBuf::from("pkg"))
        }
        TestTargetKind::Stdlib => {
            let dir = target
                .manifest_dir
                .as_ref()
                .ok_or("stdlib target missing manifest_dir")?;
            let tests_dir = dir.join("tests");
            mounts.insert(
                "pkg".to_owned(),
                MountInfo {
                    source_root: tests_dir.clone(),
                    package_root: root_pkg_dir.clone(),
                    package_name: None,
                    resource_roots: root_resource_roots.clone(),
                    dep_mounts: BTreeMap::new(),
                },
            );
            queue_stdlib_overlays(dir, &mut pending);
            (tests_dir, "pkg", PathBuf::from("pkg"))
        }
        TestTargetKind::StdlibInternal => {
            let dir = target
                .manifest_dir
                .as_ref()
                .ok_or("stdlib internal target missing manifest_dir")?;
            mounts.insert(
                "std".to_owned(),
                MountInfo {
                    source_root: dir.join("src"),
                    package_root: root_pkg_dir.clone(),
                    package_name: None,
                    resource_roots: root_resource_roots.clone(),
                    dep_mounts: BTreeMap::new(),
                },
            );
            queue_stdlib_overlays(dir, &mut pending);
            (dir.clone(), "std", PathBuf::from("std/tests_internal"))
        }
        TestTargetKind::Standalone => {
            let first = target.files.first().ok_or("missing test file")?;
            let base = first
                .parent()
                .ok_or("test file needs a parent directory")?
                .to_path_buf();
            mounts.insert(
                "pkg".to_owned(),
                MountInfo {
                    source_root: base.clone(),
                    package_root: None,
                    package_name: None,
                    resource_roots: Vec::new(),
                    dep_mounts: BTreeMap::new(),
                },
            );
            (base, "pkg", PathBuf::from("pkg"))
        }
    };

    if let Some((manifest_dir, manifest)) = &manifest_parsed {
        check_no_stuttering_pkg_subdir(manifest_dir, manifest)?;
        let root_ffi = resolve_ffi_c_specs(manifest_dir, manifest)?;
        if !root_ffi.is_empty() {
            if matches!(target.kind, TestTargetKind::BlackBox)
                && let Some(pkg_name) = &target.package_name
            {
                package
                    .ffi_c_specs
                    .insert(pkg_name.clone(), root_ffi.clone());
            }
            package.ffi_c_specs.insert(entry_mount.to_owned(), root_ffi);
        }
        if matches!(target.kind, TestTargetKind::BlackBox)
            && let Some(pkg_name) = &target.package_name
        {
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
            true,
        )?;
    }

    let _ = entry_mount;
    let mut first_entry: Option<PathBuf> = None;
    for disk_file in &target.files {
        let rel = disk_file
            .strip_prefix(&base_dir)
            .map_err(|err| format!("{}: {err}", disk_file.display()))?;
        let logical = logical_prefix.join(rel);
        if first_entry.is_none() {
            first_entry = Some(logical.clone());
        }
        test_logical_paths.insert(logical.clone());
        pending.push((logical, disk_file.clone()));
    }
    package.entry = first_entry.unwrap_or_else(|| PathBuf::from("pkg/test.ril"));

    let parent = base_dir.parent().unwrap_or(&base_dir).to_owned();
    let mut bundled = BTreeMap::new();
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

    Ok(LoadedTestTarget {
        package,
        disk_paths,
        test_logical_paths,
    })
}
