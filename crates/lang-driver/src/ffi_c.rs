//! Unified `[[ffi.c]]` and companion `*.ffi.c` build planning across native, C, and test backends.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
    process::Command,
};

use lang_mir as mir;
use lang_session::{FfiCSpec, VirtualPackage};
use lang_source::diag::Diagnostic;
use serde::Serialize;
use sha2::{Digest as _, Sha256};

use crate::file_lock::FileLock;

#[derive(Clone, Debug)]
pub(crate) struct VendorCUnit {
    pub(crate) pkg_label: String,
    pub(crate) rel_source: PathBuf,
    pub(crate) abs_source: PathBuf,
    pub(crate) include_dirs: Vec<PathBuf>,
    pub(crate) rel_include_dirs: Vec<PathBuf>,
    pub(crate) defines: Vec<String>,
    pub(crate) cflags: Vec<String>,
}

#[derive(Clone, Debug, Default)]
pub(crate) struct FfiCBuildPlan {
    pub(crate) companion_dirs: Vec<PathBuf>,
    pub(crate) companion_files: Vec<PathBuf>,
    pub(crate) vendor_units: Vec<VendorCUnit>,
    pub(crate) libs: Vec<String>,
}

#[derive(Clone, Debug, Default)]
pub(crate) struct StagedVendorUnit {
    pub(crate) source: PathBuf,
    pub(crate) include_dirs: Vec<PathBuf>,
    pub(crate) defines: Vec<String>,
    pub(crate) cflags: Vec<String>,
}

#[derive(Clone, Debug, Default)]
pub(crate) struct StagedCPlan {
    pub(crate) companion_files: Vec<PathBuf>,
    pub(crate) vendor_units: Vec<StagedVendorUnit>,
    pub(crate) libs: Vec<String>,
    pub(crate) build_manifest_path: Option<PathBuf>,
}

#[derive(Serialize)]
struct CBuildManifest {
    sources: Vec<String>,
    include_dirs: Vec<String>,
    defines: Vec<String>,
    cflags: Vec<String>,
    libs: Vec<String>,
}

fn failure(message: impl std::fmt::Display) -> Vec<Diagnostic> {
    vec![Diagnostic::unsupported(message.to_string())]
}

fn mount_and_module_of(
    source_file: &str,
    package_names: &BTreeMap<String, String>,
) -> (String, String) {
    let path = Path::new(source_file);
    let key = lang_hir::module_key_with_packages(path, package_names);
    let mut comps = key.components();
    let mount = comps
        .next()
        .and_then(|c| c.as_os_str().to_str())
        .unwrap_or("pkg")
        .to_owned();
    let rest: Vec<String> = comps
        .filter_map(|c| c.as_os_str().to_str().map(str::to_owned))
        .collect();
    (mount, rest.join("/"))
}

fn spec_matches_active(
    spec: &FfiCSpec,
    mount: &str,
    active_modules: &BTreeSet<String>,
    package_names: &BTreeMap<String, String>,
) -> bool {
    let Some(ref target_mod) = spec.module else {
        return true;
    };
    if active_modules.contains(target_mod) {
        return true;
    }
    // Allow `module = "<pkg_name>"` to match the folded package root (`""`).
    if active_modules.contains("") {
        let root_name = package_names
            .get(mount)
            .map(String::as_str)
            .unwrap_or(mount);
        if target_mod == root_name {
            return true;
        }
    }
    false
}

impl FfiCBuildPlan {
    pub(crate) fn collect(
        package: &VirtualPackage,
        compiled: &mir::Program,
        needed_decl_headers: &[(String, String)],
        source_dir: Option<&Path>,
    ) -> Self {
        let mut active_by_mount: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for ffn in &compiled.foreign_fns {
            if ffn.decl_target == "c" {
                let (mount, module_rel) =
                    mount_and_module_of(&ffn.source_file, &package.package_names);
                active_by_mount.entry(mount).or_default().insert(module_rel);
            }
        }

        // Collect real disk directories for companion `*.ffi.c` lookup.
        let mut companion_dirs: Vec<PathBuf> = Vec::new();
        let mut push_dir = |dir: PathBuf| {
            if !dir.as_os_str().is_empty() && !companion_dirs.contains(&dir) {
                companion_dirs.push(dir);
            }
        };
        if let Some(dir) = source_dir {
            push_dir(dir.to_path_buf());
        }
        for disk in package.disk_paths.values() {
            if let Some(parent) = disk.parent() {
                push_dir(parent.to_path_buf());
            }
        }
        // Fallback for virtual in-memory tests that put disk-relative paths directly in `package.files`.
        if let Some(p) = package.entry.parent() {
            push_dir(p.to_path_buf());
        }
        for path in package.files.keys() {
            if let Some(p) = path.parent() {
                push_dir(p.to_path_buf());
            }
        }
        for ffn in &compiled.foreign_fns {
            if ffn.decl_target == "c" {
                let logical = Path::new(&ffn.source_file);
                if let Some(disk) = package.disk_paths.get(logical)
                    && let Some(p) = disk.parent()
                {
                    push_dir(p.to_path_buf());
                } else if let Some(p) = logical.parent() {
                    push_dir(p.to_path_buf());
                }
            }
        }

        let needed_stems: BTreeSet<String> = needed_decl_headers
            .iter()
            .filter_map(|(name, _)| name.strip_suffix(".decl.h").map(|s| format!("{s}.ffi.c")))
            .collect();
        let mut companion_files: Vec<PathBuf> = Vec::new();
        let mut seen_companion: BTreeSet<PathBuf> = BTreeSet::new();
        for dir in &companion_dirs {
            if let Ok(entries) = fs::read_dir(dir) {
                for entry in entries.flatten() {
                    let p = entry.path();
                    if let Some(fname) = p.file_name().and_then(|n| n.to_str())
                        && needed_stems.contains(fname)
                    {
                        let canon = p.canonicalize().unwrap_or_else(|_| p.clone());
                        if seen_companion.insert(canon) {
                            companion_files.push(p);
                        }
                    }
                }
            }
        }
        companion_files.sort();

        // Collect active `[[ffi.c]]` vendor C sources deduplicated by canonical `(pkg_root, src)`.
        let mut vendor_units: Vec<VendorCUnit> = Vec::new();
        let mut seen_vendor: BTreeSet<(PathBuf, PathBuf)> = BTreeSet::new();
        let mut libs: Vec<String> = Vec::new();
        let mut seen_libs: BTreeSet<String> = BTreeSet::new();

        for (mount, active_mods) in &active_by_mount {
            let Some(specs) = package.ffi_c_specs.get(mount) else {
                continue;
            };
            let pkg_label = package
                .package_names
                .get(mount)
                .cloned()
                .unwrap_or_else(|| mount.clone());
            for spec in specs {
                if !spec_matches_active(spec, mount, active_mods, &package.package_names) {
                    continue;
                }
                let canon_root = spec
                    .pkg_root
                    .canonicalize()
                    .unwrap_or_else(|_| spec.pkg_root.clone());
                let abs_includes: Vec<PathBuf> = spec
                    .include_dirs
                    .iter()
                    .map(|rel| spec.pkg_root.join(rel))
                    .collect();
                for rel_src in &spec.sources {
                    let abs_src = spec.pkg_root.join(rel_src);
                    let canon_src = abs_src.canonicalize().unwrap_or_else(|_| abs_src.clone());
                    if seen_vendor.insert((canon_root.clone(), canon_src)) {
                        vendor_units.push(VendorCUnit {
                            pkg_label: pkg_label.clone(),
                            rel_source: rel_src.clone(),
                            abs_source: abs_src,
                            include_dirs: abs_includes.clone(),
                            rel_include_dirs: spec.include_dirs.clone(),
                            defines: spec.defines.clone(),
                            cflags: spec.cflags.clone(),
                        });
                    }
                }
                for lib in &spec.libs {
                    if seen_libs.insert(lib.clone()) {
                        libs.push(lib.clone());
                    }
                }
            }
        }

        Self {
            companion_dirs,
            companion_files,
            vendor_units,
            libs,
        }
    }
}

fn hash_dir_headers(dir: &Path, hasher: &mut Sha256) {
    let mut stack = vec![dir.to_path_buf()];
    let mut files = Vec::new();
    while let Some(cur) = stack.pop() {
        let Ok(entries) = fs::read_dir(&cur) else {
            continue;
        };
        for entry in entries.flatten() {
            let p = entry.path();
            if p.is_dir() {
                stack.push(p);
            } else if p
                .extension()
                .and_then(|e| e.to_str())
                .is_some_and(|e| matches!(e, "h" | "hpp" | "inc" | "inl" | "def"))
            {
                files.push(p);
            }
        }
    }
    files.sort();
    for p in files {
        if let Ok(bytes) = fs::read(&p) {
            hasher.update(p.to_string_lossy().as_bytes());
            hasher.update([0]);
            hasher.update(&bytes);
            hasher.update([0]);
        }
    }
}

fn cc_version_fingerprint(cc: &str) -> String {
    Command::new(cc)
        .arg("--version")
        .output()
        .ok()
        .map(|o| {
            let text = String::from_utf8_lossy(&o.stdout);
            text.lines().next().unwrap_or("").trim().to_owned()
        })
        .unwrap_or_default()
}

#[cfg(feature = "native")]
#[allow(clippy::too_many_arguments)]
pub(crate) fn compile_native_plan(
    package: &VirtualPackage,
    compiled: &mir::Program,
    use_core_rt: bool,
    triple: Option<&str>,
    cc: &str,
    cc_extra_args: &[String],
    sysroot: Option<&Path>,
    is_cdylib: bool,
    cache_dir: Option<&Path>,
) -> Result<(tempfile::TempDir, Vec<PathBuf>, Vec<String>), Vec<Diagnostic>> {
    let (decl_headers, thunk_src) =
        lang_cgen_c::ffi::emit_native_decl_c_artifacts(compiled, use_core_rt)
            .map_err(|e| vec![e])?;
    let plan = FfiCBuildPlan::collect(package, compiled, &decl_headers, None);
    let tmp = tempfile::tempdir().map_err(failure)?;
    for (name, content) in &decl_headers {
        fs::write(tmp.path().join(name), content).map_err(failure)?;
    }
    let thunk_c = tmp.path().join("__ril_decl_thunk.c");
    fs::write(&thunk_c, &thunk_src).map_err(failure)?;

    let target_is_windows = triple.map_or(cfg!(target_os = "windows"), |t| t.contains("windows"));
    let all_vendor_includes: Vec<PathBuf> = {
        let mut seen = BTreeSet::new();
        let mut out = Vec::new();
        for u in &plan.vendor_units {
            for inc in &u.include_dirs {
                if seen.insert(inc.clone()) {
                    out.push(inc.clone());
                }
            }
        }
        out
    };

    let mut obj_paths =
        Vec::with_capacity(1 + plan.companion_files.len() + plan.vendor_units.len());

    // 1. Compile generated thunk + companion `*.ffi.c` units.
    let mut companion_sources = Vec::with_capacity(1 + plan.companion_files.len());
    companion_sources.push(thunk_c);
    companion_sources.extend(plan.companion_files.iter().cloned());
    for (idx, c_src) in companion_sources.iter().enumerate() {
        let obj = tmp.path().join(format!("decl_c_{idx}.o"));
        let mut cmd = Command::new(cc);
        cmd.args(cc_extra_args).arg("-std=c11").arg("-O2").arg("-c");
        if !target_is_windows {
            cmd.arg("-fPIC");
            if is_cdylib {
                cmd.arg("-fvisibility=hidden");
            }
        }
        if let Some(sr) = sysroot {
            cmd.arg(format!("--sysroot={}", sr.display()));
        }
        cmd.arg("-I").arg(tmp.path());
        for dir in &plan.companion_dirs {
            cmd.arg("-I").arg(dir);
        }
        for inc in &all_vendor_includes {
            cmd.arg("-I").arg(inc);
        }
        cmd.arg(c_src).arg("-o").arg(&obj);
        let out = cmd.output().map_err(failure)?;
        if !out.status.success() {
            return Err(failure(format!(
                "C11 compiler `{cc}` failed compiling {}:\n{}",
                c_src.display(),
                String::from_utf8_lossy(&out.stderr)
            )));
        }
        obj_paths.push(obj);
    }

    // 2. Compile vendor `[[ffi.c]]` units (with isolated warning profile + content-hash cache).
    if !plan.vendor_units.is_empty() {
        let cc_ver = cc_version_fingerprint(cc);
        let ffi_cache_dir = cache_dir.map(|d| d.join("ffi-c"));
        if let Some(ref dir) = ffi_cache_dir {
            let _ = fs::create_dir_all(dir);
        }
        for (idx, unit) in plan.vendor_units.iter().enumerate() {
            let src_bytes = fs::read(&unit.abs_source).map_err(|e| {
                failure(format!(
                    "failed reading `ffi.c` source `{}`: {e}",
                    unit.abs_source.display()
                ))
            })?;
            let mut hasher = Sha256::new();
            hasher.update(triple.unwrap_or("host").as_bytes());
            hasher.update([0]);
            hasher.update(cc_ver.as_bytes());
            hasher.update([0]);
            hasher.update(
                sysroot
                    .map(|p| p.to_string_lossy().into_owned())
                    .unwrap_or_default()
                    .as_bytes(),
            );
            hasher.update([u8::from(!target_is_windows), u8::from(is_cdylib)]);
            for d in &unit.defines {
                hasher.update(d.as_bytes());
                hasher.update([0]);
            }
            for f in &unit.cflags {
                hasher.update(f.as_bytes());
                hasher.update([0]);
            }
            hasher.update(&src_bytes);
            hasher.update([0]);
            for inc in &unit.include_dirs {
                hash_dir_headers(inc, &mut hasher);
            }
            for (name, content) in &decl_headers {
                hasher.update(name.as_bytes());
                hasher.update([0]);
                hasher.update(content.as_bytes());
                hasher.update([0]);
            }
            let digest = format!("{:x}", hasher.finalize());

            let cached_obj = ffi_cache_dir
                .as_ref()
                .map(|d| d.join(format!("{digest}.o")));
            if let Some(ref cached) = cached_obj
                && cached.is_file()
            {
                obj_paths.push(cached.clone());
                continue;
            }

            let compile_into = |target_obj: &Path| -> Result<(), Vec<Diagnostic>> {
                let mut cmd = Command::new(cc);
                cmd.args(cc_extra_args).arg("-O2").arg("-c");
                if !target_is_windows {
                    cmd.arg("-fPIC");
                    if is_cdylib {
                        cmd.arg("-fvisibility=hidden");
                    }
                }
                if let Some(sr) = sysroot {
                    cmd.arg(format!("--sysroot={}", sr.display()));
                }
                cmd.arg("-I").arg(tmp.path());
                for inc in &unit.include_dirs {
                    cmd.arg("-I").arg(inc);
                }
                for def in &unit.defines {
                    cmd.arg(format!("-D{def}"));
                }
                cmd.args(&unit.cflags);
                cmd.arg(&unit.abs_source).arg("-o").arg(target_obj);
                let out = cmd.output().map_err(failure)?;
                if !out.status.success() {
                    return Err(failure(format!(
                        "C compiler `{cc}` failed compiling `ffi.c` source {}:\n{}",
                        unit.abs_source.display(),
                        String::from_utf8_lossy(&out.stderr)
                    )));
                }
                Ok(())
            };

            if let Some(ref cached) = cached_obj {
                let lock_path = cached.with_extension("lock");
                let _lock = FileLock::acquire(&lock_path).map_err(failure)?;
                if !cached.is_file() {
                    let partial = cached.with_extension(format!("o.tmp.{}", std::process::id()));
                    compile_into(&partial)?;
                    fs::rename(&partial, cached).map_err(failure)?;
                }
                obj_paths.push(cached.clone());
            } else {
                let obj = tmp.path().join(format!("vendor_c_{idx}.o"));
                compile_into(&obj)?;
                obj_paths.push(obj);
            }
        }
    }

    let is_msvc = triple.is_some_and(|t| t.contains("msvc"))
        || (triple.is_none() && cfg!(target_env = "msvc"));
    let lib_flags: Vec<String> = plan
        .libs
        .iter()
        .map(|l| {
            if is_msvc {
                format!("{l}.lib")
            } else {
                format!("-l{l}")
            }
        })
        .collect();
    Ok((tmp, obj_paths, lib_flags))
}

fn copy_dir_recursive(src: &Path, dst: &Path) -> Result<(), String> {
    fs::create_dir_all(dst).map_err(|e| format!("create {}: {e}", dst.display()))?;
    for entry in fs::read_dir(src).map_err(|e| format!("read {}: {e}", src.display()))? {
        let entry = entry.map_err(|e| e.to_string())?;
        let from = entry.path();
        let to = dst.join(entry.file_name());
        if from.is_dir() {
            copy_dir_recursive(&from, &to)?;
        } else {
            if from != to {
                fs::copy(&from, &to)
                    .map_err(|e| format!("copy {} -> {}: {e}", from.display(), to.display()))?;
            }
        }
    }
    Ok(())
}

pub(crate) fn stage_c_plan(
    package: &VirtualPackage,
    compiled: &mir::Program,
    out_dir: &Path,
    source_dir: Option<&Path>,
    decl_headers: &[(String, String)],
    module_stem: &str,
) -> Result<StagedCPlan, Vec<Diagnostic>> {
    let plan = FfiCBuildPlan::collect(package, compiled, decl_headers, source_dir);
    let mut companion_files = Vec::new();
    for src in &plan.companion_files {
        if let Some(fname) = src.file_name() {
            let dst = out_dir.join(fname);
            if dst != *src {
                fs::copy(src, &dst).map_err(failure)?;
            }
            companion_files.push(dst);
        }
    }
    companion_files.sort();

    let mut vendor_units = Vec::new();
    let mut copied_inc_dirs: BTreeSet<(PathBuf, PathBuf)> = BTreeSet::new();
    let mut manifest_sources = Vec::new();
    let mut manifest_includes = BTreeSet::new();
    let mut manifest_defines = BTreeSet::new();
    let mut manifest_cflags = BTreeSet::new();

    for unit in &plan.vendor_units {
        let pkg_out_root = out_dir.join("ffi").join(&unit.pkg_label);
        let dst_src = pkg_out_root.join(&unit.rel_source);
        if let Some(parent) = dst_src.parent() {
            fs::create_dir_all(parent).map_err(failure)?;
        }
        if dst_src != unit.abs_source {
            fs::copy(&unit.abs_source, &dst_src).map_err(failure)?;
        }
        let mut staged_incs = Vec::new();
        for (abs_inc, rel_inc) in unit.include_dirs.iter().zip(&unit.rel_include_dirs) {
            let dst_inc = pkg_out_root.join(rel_inc);
            if copied_inc_dirs.insert((abs_inc.clone(), dst_inc.clone())) && abs_inc.is_dir() {
                copy_dir_recursive(abs_inc, &dst_inc).map_err(failure)?;
            }
            if let Ok(rel) = dst_inc.strip_prefix(out_dir) {
                manifest_includes.insert(rel.to_string_lossy().replace('\\', "/"));
            }
            staged_incs.push(dst_inc);
        }
        if let Ok(rel) = dst_src.strip_prefix(out_dir) {
            manifest_sources.push(rel.to_string_lossy().replace('\\', "/"));
        }
        for d in &unit.defines {
            manifest_defines.insert(d.clone());
        }
        for f in &unit.cflags {
            manifest_cflags.insert(f.clone());
        }
        vendor_units.push(StagedVendorUnit {
            source: dst_src,
            include_dirs: staged_incs,
            defines: unit.defines.clone(),
            cflags: unit.cflags.clone(),
        });
    }

    let build_manifest_path = if !vendor_units.is_empty() || !plan.libs.is_empty() {
        let m = CBuildManifest {
            sources: manifest_sources,
            include_dirs: manifest_includes.into_iter().collect(),
            defines: manifest_defines.into_iter().collect(),
            cflags: manifest_cflags.into_iter().collect(),
            libs: plan.libs.clone(),
        };
        let json = serde_json::to_string_pretty(&m).map_err(failure)?;
        let path = out_dir.join(format!("{module_stem}.cbuild.json"));
        fs::write(&path, json).map_err(failure)?;
        Some(path)
    } else {
        None
    };

    Ok(StagedCPlan {
        companion_files,
        vendor_units,
        libs: plan.libs,
        build_manifest_path,
    })
}
