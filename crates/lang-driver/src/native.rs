use std::{
    ffi::OsStr,
    fs,
    io::{BufReader, BufWriter, Write as _},
    path::{Path, PathBuf},
    process::Command,
    sync::{Arc, OnceLock},
};

use lang_cgen_native as cranelift;
use lang_mir as mir;
use lang_session::{ExecOutput, VirtualPackage, run_worker};
use lang_source::diag::Diagnostic;
use serde::{Deserialize, Serialize};

use crate::{CompileOptions, Compiler, Driver, incremental::MirKey};

type Result<T> = std::result::Result<T, Vec<Diagnostic>>;

fn failure(error: impl ToString) -> Vec<Diagnostic> {
    vec![Diagnostic::unsupported(error.to_string())]
}

/// Configuration for native AOT / library compilation and cross-linking.
#[derive(Clone, Debug, Default)]
pub struct NativeLinkOptions<'a> {
    /// Explicit linker or C compiler driver (`--linker` / `[target.native].linker` / `--cc`).
    pub linker: Option<&'a str>,
    /// Explicit target sysroot directory (`--sysroot` / `[target.native].sysroot`).
    pub sysroot: Option<&'a Path>,
    /// Explicit prebuilt runtime archive directory (`--rt-dir` / `[target.native].rt_dir`).
    pub rt_dir: Option<&'a Path>,
    /// Extra linker flags (`[target.native].ldflags`).
    pub ldflags: &'a [String],
}

/// Availability report returned by `check_target_rt` (`ril target check-rt`).
#[derive(Clone, Debug)]
pub struct TargetRtStatus {
    pub triple: String,
    pub is_cross: bool,
    pub managed_archive: Option<PathBuf>,
    pub core_archive: Option<PathBuf>,
    pub linker: std::result::Result<(String, Vec<String>), String>,
    pub archiver: std::result::Result<(String, Vec<String>), String>,
}

/// Built archive paths returned by `build_target_rt` (`ril target build-rt`).
#[derive(Clone, Debug)]
pub struct BuiltTargetRt {
    pub triple: String,
    pub core_archive: PathBuf,
    pub managed_archive: Option<PathBuf>,
}

/// Canonical host target triple string for diagnostics and `ril target` commands.
pub fn host_target_triple() -> String {
    let arch = std::env::consts::ARCH;
    let os = std::env::consts::OS;
    match os {
        "linux" => {
            let env = if cfg!(target_env = "musl") {
                "musl"
            } else {
                "gnu"
            };
            format!("{arch}-unknown-linux-{env}")
        }
        "macos" => format!("{arch}-apple-darwin"),
        "windows" => {
            let env = if cfg!(target_env = "msvc") {
                "msvc"
            } else {
                "gnu"
            };
            format!("{arch}-pc-windows-{env}")
        }
        other => format!("{arch}-unknown-{other}"),
    }
}

/// Inspects linker, archiver, and prebuilt/cached runtime archive readiness without triggering builds.
pub fn check_target_rt(
    triple: Option<&str>,
    opts: &NativeLinkOptions<'_>,
) -> Result<TargetRtStatus> {
    if let Some(t) = triple {
        lang_source::target::parse_triple_os_arch(t).map_err(failure)?;
    }
    let effective = triple.map_or_else(host_target_triple, str::to_owned);
    let is_cross = is_cross_triple(triple);
    let managed_archive = locate_existing_runtime_archive(triple, false, opts.rt_dir);
    let core_archive = locate_existing_runtime_archive(triple, true, opts.rt_dir);
    let linker = resolve_cross_cc(triple, opts);
    let archiver = resolve_cross_ar(triple);
    Ok(TargetRtStatus {
        triple: effective,
        is_cross,
        managed_archive,
        core_archive,
        linker,
        archiver,
    })
}

/// Builds and caches native runtime static archive(s) for `triple` (or host when `None`),
/// optionally copying the outputs into `<out_dir>/<triple>/`.
pub fn build_target_rt(
    triple: Option<&str>,
    core_only: bool,
    out_dir: Option<&Path>,
    opts: &NativeLinkOptions<'_>,
) -> Result<BuiltTargetRt> {
    if let Some(t) = triple {
        lang_source::target::parse_triple_os_arch(t).map_err(failure)?;
    }
    let effective = triple.map_or_else(host_target_triple, str::to_owned);
    let mut core_archive = build_core_runtime_archive(triple, opts)?;
    let mut managed_archive = if core_only {
        None
    } else {
        Some(build_managed_runtime_archive(triple, opts)?)
    };
    if let Some(dest_root) = out_dir {
        let dest_dir = dest_root.join(&effective);
        fs::create_dir_all(&dest_dir).map_err(failure)?;
        let core_name = runtime_archive_filename(triple, true);
        let core_dest = dest_dir.join(core_name);
        fs::copy(&core_archive, &core_dest).map_err(failure)?;
        core_archive = core_dest;
        if let Some(managed_src) = managed_archive {
            let managed_name = runtime_archive_filename(triple, false);
            let managed_dest = dest_dir.join(managed_name);
            fs::copy(&managed_src, &managed_dest).map_err(failure)?;
            managed_archive = Some(managed_dest);
        }
    }
    Ok(BuiltTargetRt {
        triple: effective,
        core_archive,
        managed_archive,
    })
}

impl Compiler {
    pub fn lower(&self, package: &VirtualPackage) -> Result<mir::Program> {
        let (typed, analysis, _, _) = self.analyze_arc(package)?;
        let lower_opts = self.lower_options_for(package.no, &analysis);
        mir::lower_with_options(&typed, lower_opts).map_err(|error| vec![error])
    }

    pub fn lower_arc(&self, package: &VirtualPackage) -> Result<Arc<mir::Program>> {
        let prepared = crate::prepare_inputs(package, self.cache());
        let access = crate::incremental::TypeKey {
            package: prepared.package_key.clone(),
            budget: package.budget,
        };
        let key = MirKey {
            access: access.clone(),
            codegen_hashes: prepared.codegen_hashes.clone(),
            options: self.options(),
        };
        if let Some(cache) = self.cache()
            && let Some(hit) = cache.get_mir_disk(&key)
        {
            return hit;
        }
        let (typed, imports) = self.typed_with(package, prepared, access.clone())?;
        let (typed, analysis) = self.analyze_with(typed, &imports, access)?;
        let lower_opts = self.lower_options_for(package.no, &analysis);
        let result = mir::lower_with_options(&typed, lower_opts)
            .map(Arc::new)
            .map_err(|err| vec![err]);
        if let Some(cache) = self.cache() {
            cache.put_mir_disk(key, result.clone());
        }
        result
    }

    pub fn clif(&self, package: &VirtualPackage) -> Result<String> {
        let prepared = crate::prepare_inputs(package, self.cache());
        let access = crate::incremental::TypeKey {
            package: prepared.package_key.clone(),
            budget: package.budget,
        };
        let key = MirKey {
            access: access.clone(),
            codegen_hashes: prepared.codegen_hashes.clone(),
            options: self.options(),
        };
        if let Some(cache) = self.cache()
            && let Some(hit) = cache.get_clif(&key)
        {
            return hit.map(|text| (*text).clone());
        }
        let (typed, imports) = self.typed_with(package, prepared, access.clone())?;
        let (typed, analysis) = self.analyze_with(typed, &imports, access)?;
        let compiled = self.lower_with(typed, analysis, key.clone())?;
        let result =
            cranelift::emit_clif_with_opt(&compiled, self.options().opt_level.to_backend())
                .map(Arc::new)
                .map_err(|err| vec![err]);
        if let Some(cache) = self.cache() {
            cache.put_clif(key, result.clone());
        }
        result.map(|text| (*text).clone())
    }

    pub fn compile_object(&self, package: &VirtualPackage) -> Result<Arc<Vec<u8>>> {
        let prepared = crate::prepare_inputs(package, self.cache());
        let access = crate::incremental::TypeKey {
            package: prepared.package_key.clone(),
            budget: package.budget,
        };
        let key = MirKey {
            access: access.clone(),
            codegen_hashes: prepared.codegen_hashes.clone(),
            options: self.options(),
        };
        if let Some(cache) = self.cache()
            && let Some(hit) = cache.get_object(&key)
        {
            return hit;
        }
        let result = (|| {
            let (typed, imports) = self.typed_with(package, prepared, access.clone())?;
            let (typed, analysis) = self.analyze_with(typed, &imports, access)?;
            let compiled = self.lower_with(typed, analysis, key.clone())?;
            cranelift::object_with_opt(&compiled, self.options().opt_level.to_backend())
                .map(Arc::new)
                .map_err(|err| vec![err])
        })();
        if let Some(cache) = self.cache() {
            cache.put_object(key, result.clone());
        }
        result
    }

    pub fn compile_objects(
        &self,
        package: &VirtualPackage,
        cgu_count: usize,
    ) -> Result<Vec<Vec<u8>>> {
        if cgu_count <= 1 {
            return Ok(vec![(*self.compile_object(package)?).clone()]);
        }
        let compiled = self.lower_arc(package)?;
        let opt = self.options().opt_level.to_backend();
        let (count, owners) = cranelift::cgu_owners(&compiled, cgu_count);
        if count <= 1 {
            return Ok(vec![(*self.compile_object(package)?).clone()]);
        }
        let Some(cache) = self.cache() else {
            return cranelift::objects_with_opt(&compiled, cgu_count, opt).map_err(|err| vec![err]);
        };
        let digests: Vec<[u8; 32]> = (0..count)
            .map(|cgu| cranelift::cgu_fingerprint(&compiled, &owners, cgu, opt))
            .collect();
        let mut results: Vec<Option<Vec<u8>>> = digests
            .iter()
            .map(|digest| cache.get_cgu_object(digest))
            .collect();
        let misses: Vec<usize> = results
            .iter()
            .enumerate()
            .filter_map(|(cgu, hit)| hit.is_none().then_some(cgu))
            .collect();
        if !misses.is_empty() {
            let workers = std::thread::available_parallelism()
                .map(std::num::NonZeroUsize::get)
                .unwrap_or(1)
                .clamp(1, misses.len());
            let cursor = std::sync::atomic::AtomicUsize::new(0);
            type CguSlot = std::sync::Mutex<Option<std::result::Result<Vec<u8>, Diagnostic>>>;
            let built: Vec<CguSlot> = (0..misses.len())
                .map(|_| std::sync::Mutex::new(None))
                .collect();
            std::thread::scope(|scope| {
                for _ in 0..workers {
                    scope.spawn(|| {
                        loop {
                            let pos = cursor.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                            let Some(&cgu) = misses.get(pos) else {
                                break;
                            };
                            let res = cranelift::compile_cgu_object(&compiled, &owners, cgu, opt);
                            if let Ok(ref bytes) = res
                                && let Some(digest) = digests.get(cgu)
                            {
                                cache.put_cgu_object(digest, bytes);
                            }
                            if let Some(slot) = built.get(pos)
                                && let Ok(mut guard) = slot.lock()
                            {
                                *guard = Some(res);
                            }
                        }
                    });
                }
            });
            for (pos, slot) in built.into_iter().enumerate() {
                let bytes = slot
                    .into_inner()
                    .ok()
                    .flatten()
                    .unwrap_or_else(|| {
                        Err(Diagnostic::unsupported(
                            "missing parallel CGU compilation result",
                        ))
                    })
                    .map_err(|err| vec![err])?;
                if let Some(&cgu) = misses.get(pos)
                    && let Some(dest) = results.get_mut(cgu)
                {
                    *dest = Some(bytes);
                }
            }
        }
        Ok(results.into_iter().flatten().collect())
    }

    pub fn horn_json(&self, package: &VirtualPackage) -> Result<String> {
        serde_json::to_string_pretty(&self.horn_rules(package)?).map_err(failure)
    }

    pub fn compile_aot(&self, package: &VirtualPackage, output: &Path) -> Result<()> {
        self.compile_aot_with_links(package, output, &[])
    }

    pub fn compile_aot_with_links(
        &self,
        package: &VirtualPackage,
        output: &Path,
        links: &[PathBuf],
    ) -> Result<()> {
        self.compile_aot_with_cgus(package, output, links, 1)
    }

    pub fn compile_aot_with_cgus(
        &self,
        package: &VirtualPackage,
        output: &Path,
        links: &[PathBuf],
        cgu_count: usize,
    ) -> Result<()> {
        self.compile_aot_with_cgus_and_cc(package, output, links, cgu_count, None)
    }

    pub fn compile_aot_with_cgus_and_cc(
        &self,
        package: &VirtualPackage,
        output: &Path,
        links: &[PathBuf],
        cgu_count: usize,
        cc_override: Option<&str>,
    ) -> Result<()> {
        let link_opts = NativeLinkOptions {
            linker: cc_override,
            ..NativeLinkOptions::default()
        };
        self.compile_aot_with_options(package, output, links, cgu_count, &link_opts)
    }

    pub fn compile_aot_with_options(
        &self,
        package: &VirtualPackage,
        output: &Path,
        links: &[PathBuf],
        cgu_count: usize,
        link_opts: &NativeLinkOptions<'_>,
    ) -> Result<()> {
        let mut links = links
            .iter()
            .map(|path| {
                path.canonicalize()
                    .map_err(|err| failure(format!("{}: {err}", path.display())))
            })
            .collect::<Result<Vec<_>>>()?;
        let compiled = self.lower_arc(package)?;
        let use_core_rt = cranelift::program_uses_core_runtime(&compiled);
        let triple = package.triple.as_deref();
        let _ffi_tmp = if lang_cgen_c::ffi::has_c_foreign_fns(&compiled) {
            let (tmp, extra_objs) =
                compile_native_decl_c_objects(package, &compiled, use_core_rt, triple, link_opts)?;
            links.extend(extra_objs);
            Some(tmp)
        } else {
            None
        };
        if cgu_count <= 1 {
            let object = self.compile_object(package)?;
            link_objects_with_options(
                std::slice::from_ref(&*object),
                &links,
                output,
                use_core_rt,
                triple,
                link_opts,
            )
        } else {
            let objects = self.compile_objects(package, cgu_count)?;
            link_objects_with_options(&objects, &links, output, use_core_rt, triple, link_opts)
        }
    }

    /// Compiles a `--target native --unit lib` or `--unit cdylib` package using Cranelift PIC
    /// codegen + the unified `Program::exports` C11 header & shim, emitting `<stem>.h`,
    /// `<stem>.rili`, `ril_core_rt.h`, and `lib<stem>.{a,so,dylib,dll}`.
    #[allow(clippy::too_many_arguments)]
    pub fn compile_native_library(
        &self,
        package: &VirtualPackage,
        out_dir: &Path,
        output_override: Option<&Path>,
        module_stem: &str,
        links: &[PathBuf],
        cc_override: Option<&str>,
        release: bool,
    ) -> Result<crate::c::CdylibArtifacts> {
        let link_opts = NativeLinkOptions {
            linker: cc_override,
            ..NativeLinkOptions::default()
        };
        self.compile_native_library_with_options(
            package,
            out_dir,
            output_override,
            module_stem,
            links,
            &link_opts,
            release,
        )
    }

    /// Compiles a `--target native --unit lib` or `--unit cdylib` package with explicit
    /// cross-linking options (`--linker`, `--sysroot`, `--rt-dir`, `ldflags`).
    #[allow(clippy::too_many_arguments)]
    pub fn compile_native_library_with_options(
        &self,
        package: &VirtualPackage,
        out_dir: &Path,
        output_override: Option<&Path>,
        module_stem: &str,
        links: &[PathBuf],
        link_opts: &NativeLinkOptions<'_>,
        release: bool,
    ) -> Result<crate::c::CdylibArtifacts> {
        if !package.unit.is_library() {
            return Err(vec![Diagnostic::unsupported(
                "compile_native_library requires Unit::Lib or Unit::Cdylib",
            )]);
        }
        let (typed, analysis, _, _) = self.analyze_arc(package)?;
        let iface = self.interface_arc(package)?;
        if package.unit == lang_session::Unit::Cdylib {
            for (name, export) in &iface.functions {
                if !export.public || export.compile_time {
                    continue;
                }
                if export.summary.captures {
                    return Err(vec![Diagnostic::unsupported(format!(
                        "`--unit cdylib` export `{name}` cannot capture live state across the shared-library boundary (`&capture`)"
                    ))]);
                }
                if !export.summary.retained.is_empty() {
                    return Err(vec![Diagnostic::unsupported(format!(
                        "`--unit cdylib` export `{name}` cannot retain shared mutable aliases across calls (`&^mut`)"
                    ))]);
                }
                if export
                    .parameter_modes
                    .contains(&lang_access::iface::ExportMode::Shared)
                {
                    return Err(vec![Diagnostic::unsupported(format!(
                        "`--unit cdylib` export `{name}` cannot accept `^mut` parameters across the C ABI boundary"
                    ))]);
                }
            }
        }
        let lower_opts = self.lower_options_for(package.no, &analysis);
        let compiled = mir::lower_library_with_options(&typed, lower_opts).map_err(|e| vec![e])?;
        let use_core_rt = cranelift::program_uses_core_runtime(&compiled);
        let triple = package.triple.as_deref();
        let target_os = target_os_for_triple(triple);
        let is_musl = is_musl_triple(triple);
        let clif_obj_bytes =
            cranelift::library_object_with_opt(&compiled, self.options().opt_level.to_backend())
                .map_err(|e| vec![e])?;

        let c_opts = lang_cgen_c::CEmitOptions {
            is_executable: false,
            emit_header: true,
            inline_runtime: false,
            freestanding: false,
            module_stem: module_stem.to_owned(),
        };
        let (header_opt, shim_c) =
            lang_cgen_c::header::emit_native_export_shim(&compiled, &c_opts, use_core_rt)
                .map_err(|e| vec![e])?;

        let work_dir = tempfile::tempdir().map_err(failure)?;
        let clif_obj = work_dir.path().join(format!("{module_stem}_clif.o"));
        fs::write(&clif_obj, &clif_obj_bytes).map_err(failure)?;
        let full_rt = lang_cgen_c::full_runtime_header();
        let rt_h = work_dir.path().join("ril_core_rt.h");
        fs::write(&rt_h, &full_rt).map_err(failure)?;
        let shim_c_path = work_dir.path().join(format!("{module_stem}_shim.c"));
        fs::write(&shim_c_path, &shim_c).map_err(failure)?;
        let shim_obj = work_dir.path().join(format!("{module_stem}_shim.o"));

        let (cc_bin, cc_extra) = resolve_cross_cc(triple, link_opts).map_err(failure)?;
        let mut cc_cmd = Command::new(&cc_bin);
        cc_cmd
            .args(&cc_extra)
            .arg("-std=c11")
            .arg(if release { "-O2" } else { "-O0" });
        if let Some(sysroot) = link_opts.sysroot {
            cc_cmd.arg(format!("--sysroot={}", sysroot.display()));
        }
        if target_os != "windows" {
            cc_cmd.arg("-fPIC");
        }
        cc_cmd
            .arg("-I")
            .arg(work_dir.path())
            .arg("-c")
            .arg(&shim_c_path)
            .arg("-o")
            .arg(&shim_obj);
        let cc_out = cc_cmd.output().map_err(failure)?;
        if !cc_out.status.success() {
            return Err(failure(format!(
                "C compiler `{cc_bin}` failed compiling native export shim:\n{}",
                String::from_utf8_lossy(&cc_out.stderr)
            )));
        }

        let mut extra_links: Vec<PathBuf> = links.to_vec();
        let _ffi_tmp = if lang_cgen_c::ffi::has_c_foreign_fns(&compiled) {
            let (tmp, extra_objs) =
                compile_native_decl_c_objects(package, &compiled, use_core_rt, triple, link_opts)?;
            extra_links.extend(extra_objs);
            Some(tmp)
        } else {
            None
        };

        fs::create_dir_all(out_dir).map_err(failure)?;
        let header_path = out_dir.join(format!("{module_stem}.h"));
        if let Some(hdr) = &header_opt {
            fs::write(&header_path, hdr).map_err(failure)?;
        }
        let runtime_header_path = out_dir.join("ril_core_rt.h");
        fs::write(&runtime_header_path, &full_rt).map_err(failure)?;
        let rili_bytes = iface.encode().map_err(failure)?;
        let rili_path = out_dir.join(format!("{module_stem}.rili"));
        fs::write(&rili_path, &rili_bytes).map_err(failure)?;

        let out_lib = match output_override {
            Some(p) => {
                if let Some(parent) = p.parent()
                    && !parent.as_os_str().is_empty()
                {
                    fs::create_dir_all(parent).map_err(failure)?;
                }
                p.to_path_buf()
            }
            None => {
                if package.unit == lang_session::Unit::Cdylib {
                    out_dir.join(crate::c::default_cdylib_filename_for_os(
                        module_stem,
                        target_os,
                    ))
                } else {
                    out_dir.join(format!("lib{module_stem}.a"))
                }
            }
        };

        let runtime = if use_core_rt {
            runtime_core_archive_for_with_opts(triple, link_opts)?
        } else {
            runtime_archive_for_with_opts(triple, link_opts)?
        };

        if package.unit == lang_session::Unit::Cdylib {
            let mut link_cmd = Command::new(&cc_bin);
            link_cmd.args(&cc_extra);
            if let Some(sysroot) = link_opts.sysroot {
                link_cmd.arg(format!("--sysroot={}", sysroot.display()));
            }
            if target_os == "macos" {
                link_cmd.arg("-dynamiclib");
            } else {
                link_cmd.arg("-shared");
            }
            link_cmd
                .arg(&clif_obj)
                .arg(&shim_obj)
                .args(&extra_links)
                .arg(&runtime);
            if target_os == "linux" {
                if is_musl {
                    link_cmd.args(["-lpthread", "-lm"]);
                } else {
                    link_cmd.args(["-ldl", "-lpthread", "-lm"]);
                }
            }
            link_cmd.args(link_opts.ldflags);
            link_cmd.arg("-o").arg(&out_lib);
            let link_out = link_cmd.output().map_err(failure)?;
            if !link_out.status.success() {
                return Err(failure(format!(
                    "linker `{cc_bin}` failed building native cdylib:\n{}",
                    String::from_utf8_lossy(&link_out.stderr)
                )));
            }
        } else {
            let (ar_bin, ar_extra) = resolve_cross_ar(triple).map_err(failure)?;
            let rt_dir = work_dir.path().join("rt_objs");
            fs::create_dir_all(&rt_dir).map_err(failure)?;
            let extract_out = Command::new(&ar_bin)
                .args(&ar_extra)
                .current_dir(&rt_dir)
                .arg("x")
                .arg(&runtime)
                .output()
                .map_err(failure)?;
            if !extract_out.status.success() {
                return Err(failure(format!(
                    "archiver `{ar_bin} x` failed extracting runtime `{}`:\n{}",
                    runtime.display(),
                    String::from_utf8_lossy(&extract_out.stderr)
                )));
            }
            let mut rt_objs: Vec<PathBuf> = fs::read_dir(&rt_dir)
                .map_err(failure)?
                .filter_map(|e| e.ok().map(|e| e.path()))
                .filter(|p| p.extension().and_then(OsStr::to_str) == Some("o"))
                .collect();
            rt_objs.sort();
            let mut ar_cmd = Command::new(&ar_bin);
            ar_cmd
                .args(&ar_extra)
                .arg("rcs")
                .arg(&out_lib)
                .arg(&clif_obj)
                .arg(&shim_obj)
                .args(&extra_links)
                .args(&rt_objs);
            let ar_out = ar_cmd.output().map_err(failure)?;
            if !ar_out.status.success() {
                return Err(failure(format!(
                    "archiver `{ar_bin}` failed building native static lib:\n{}",
                    String::from_utf8_lossy(&ar_out.stderr)
                )));
            }
        }

        Ok(crate::c::CdylibArtifacts {
            dylib_path: out_lib,
            header_path,
            rili_path,
            runtime_header_path: Some(runtime_header_path),
        })
    }

    /// Compile and execute a package directly in the current process via Cranelift JIT
    /// without spawning a worker subprocess. Returns the program's integer exit status.
    pub fn execute_jit_in_process(&self, package: &VirtualPackage) -> Result<i32> {
        let compiled = self.lower_arc(package)?;
        cranelift::jit_with_opt(&compiled, self.options().opt_level.to_backend())
            .map_err(|err| vec![err])
    }

    pub fn execute_jit(&self, package: &VirtualPackage) -> Result<ExecOutput> {
        self.execute_jit_with_args(package, None)
    }

    pub fn execute_jit_with_args(
        &self,
        package: &VirtualPackage,
        argv: Option<&[String]>,
    ) -> Result<ExecOutput> {
        let full_argv = argv.map(|extra| {
            let mut list = Vec::with_capacity(extra.len() + 1);
            list.push(package.entry.display().to_string());
            list.extend(extra.iter().cloned());
            list
        });
        if std::env::var_os("RIL_TEST_ISOLATE").is_none() && package_safe_in_process(package) {
            let compiled = self.lower_arc(package)?;
            if lang_cgen_c::ffi::has_c_foreign_fns(&compiled) {
                return self.execute_aot_decl_c(package, argv);
            }
            let gc_stress = std::env::var_os("RIL_GC_STRESS").is_some();
            let (code, stdout, stderr) = cranelift::jit_captured_with_opt_and_args(
                &compiled,
                self.options().opt_level.to_backend(),
                gc_stress,
                full_argv,
            )
            .map_err(|err| vec![err])?;
            return Ok(ExecOutput {
                stdout,
                stderr,
                status: exit_status_from_code(code),
            });
        }
        self.execute_jit_isolated_with_args(package, full_argv)
    }

    pub fn execute_jit_isolated(&self, package: &VirtualPackage) -> Result<ExecOutput> {
        self.execute_jit_isolated_with_args(package, None)
    }

    fn execute_jit_isolated_with_args(
        &self,
        package: &VirtualPackage,
        argv: Option<Vec<String>>,
    ) -> Result<ExecOutput> {
        // Compile to MIR once in the parent so compile-time diagnostics are returned as
        // structured `Diagnostic` values and the worker executes MIR directly with zero
        // duplicate frontend/type/access/lowering work.
        let compiled = self.lower_arc(package)?;
        if lang_cgen_c::ffi::has_c_foreign_fns(&compiled) {
            let slice_args: Option<Vec<String>> = argv.map(|a| a.into_iter().skip(1).collect());
            return self.execute_aot_decl_c(package, slice_args.as_deref());
        }
        let executable = std::env::current_exe().map_err(failure)?;
        let temporary = tempfile::NamedTempFile::new().map_err(failure)?;
        let wire = WorkerMirWireRef {
            program: &compiled,
            opt_level: self.options().opt_level,
            argv,
        };
        {
            let mut writer = BufWriter::new(temporary.as_file());
            serde_json::to_writer(&mut writer, &wire).map_err(failure)?;
            writer.flush().map_err(failure)?;
        }
        run_worker(
            Command::new(executable)
                .arg("--__worker")
                .arg(temporary.path()),
        )
        .map_err(failure)
    }

    fn execute_aot_decl_c(
        &self,
        package: &VirtualPackage,
        argv: Option<&[String]>,
    ) -> Result<ExecOutput> {
        let dir = tempfile::tempdir().map_err(failure)?;
        let bin = dir
            .path()
            .join(format!("ril_decl_c{}", std::env::consts::EXE_SUFFIX));
        self.compile_aot(package, &bin)?;
        let mut cmd = Command::new(&bin);
        if let Some(args) = argv {
            cmd.args(args);
        }
        let out = cmd.output().map_err(failure)?;
        Ok(ExecOutput {
            stdout: out.stdout,
            stderr: out.stderr,
            status: out.status,
        })
    }
}

fn target_os_for_triple(triple: Option<&str>) -> &'static str {
    triple
        .and_then(|t| {
            lang_source::target::parse_triple_os_arch(t)
                .ok()
                .map(|(os, _)| os)
        })
        .unwrap_or(std::env::consts::OS)
}

fn is_musl_triple(triple: Option<&str>) -> bool {
    match triple {
        Some(t) => t.ends_with("-musl") || t.contains("-musl"),
        None => cfg!(target_env = "musl"),
    }
}

fn is_msvc_triple(triple: Option<&str>) -> bool {
    match triple {
        Some(t) => t.contains("msvc"),
        None => cfg!(target_env = "msvc"),
    }
}

fn is_cross_triple(triple: Option<&str>) -> bool {
    let Some(t) = triple else {
        return false;
    };
    let Ok((os, arch)) = lang_source::target::parse_triple_os_arch(t) else {
        return true;
    };
    if os != std::env::consts::OS || arch != std::env::consts::ARCH {
        return true;
    }
    let host_env = if cfg!(target_env = "musl") {
        "musl"
    } else if cfg!(target_env = "gnu") {
        "gnu"
    } else if cfg!(target_env = "msvc") {
        "msvc"
    } else {
        ""
    };
    if let Some(triple_env) = t.split('-').nth(3)
        && !triple_env.is_empty()
        && !host_env.is_empty()
        && triple_env != host_env
    {
        return true;
    }
    false
}

fn zig_target_for_triple(triple: &str) -> Option<String> {
    let exact = match triple {
        "aarch64-unknown-linux-gnu" => Some("aarch64-linux-gnu"),
        "aarch64-unknown-linux-musl" => Some("aarch64-linux-musl"),
        "x86_64-unknown-linux-gnu" => Some("x86_64-linux-gnu"),
        "x86_64-unknown-linux-musl" => Some("x86_64-linux-musl"),
        "riscv64gc-unknown-linux-gnu" | "riscv64-unknown-linux-gnu" => Some("riscv64-linux-gnu"),
        "riscv64gc-unknown-linux-musl" | "riscv64-unknown-linux-musl" => Some("riscv64-linux-musl"),
        "aarch64-apple-darwin" => Some("aarch64-macos"),
        "x86_64-apple-darwin" => Some("x86_64-macos"),
        "x86_64-pc-windows-gnu" => Some("x86_64-windows-gnu"),
        "aarch64-pc-windows-gnullvm" => Some("aarch64-windows-gnu"),
        _ => None,
    };
    if let Some(mapped) = exact {
        return Some(mapped.to_owned());
    }
    let (os, arch) = lang_source::target::parse_triple_os_arch(triple).ok()?;
    match os {
        "linux" => {
            let env = if is_musl_triple(Some(triple)) {
                "musl"
            } else {
                "gnu"
            };
            Some(format!("{arch}-linux-{env}"))
        }
        "macos" => Some(format!("{arch}-macos")),
        "windows" if !is_msvc_triple(Some(triple)) => Some(format!("{arch}-windows-gnu")),
        _ => None,
    }
}

fn split_tool_spec(spec: &str) -> Option<(String, Vec<String>)> {
    let trimmed = spec.trim();
    if trimmed.is_empty() {
        return None;
    }
    if Path::new(trimmed).is_file() {
        return Some((trimmed.to_owned(), Vec::new()));
    }
    let mut parts = trimmed.split_whitespace();
    let bin = parts.next()?.to_owned();
    let args = parts.map(str::to_owned).collect();
    Some((bin, args))
}

fn command_available(bin: &str, probe_arg: &str) -> bool {
    Command::new(bin)
        .arg(probe_arg)
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .status()
        .is_ok_and(|s| s.success())
}

fn env_var_for_triple(prefix: &str, triple: &str) -> Option<String> {
    let underscored = triple.replace('-', "_");
    let exact = format!("{prefix}_{underscored}");
    if let Some(val) = std::env::var_os(&exact).and_then(|v| v.into_string().ok())
        && !val.trim().is_empty()
    {
        return Some(val);
    }
    let upper = format!("{prefix}_{}", underscored.to_ascii_uppercase());
    if upper != exact
        && let Some(val) = std::env::var_os(&upper).and_then(|v| v.into_string().ok())
        && !val.trim().is_empty()
    {
        return Some(val);
    }
    None
}

fn augment_explicit_cross_tool(
    triple: Option<&str>,
    bin: String,
    mut extra: Vec<String>,
) -> (String, Vec<String>) {
    let Some(t) = triple.filter(|_| is_cross_triple(triple)) else {
        return (bin, extra);
    };
    let has_target_flag = extra
        .iter()
        .any(|a| a == "-target" || a.starts_with("--target"));
    if !has_target_flag {
        let base = Path::new(&bin)
            .file_stem()
            .and_then(OsStr::to_str)
            .unwrap_or(&bin);
        if base == "clang" {
            extra.push(format!("--target={t}"));
        } else if base == "zig"
            && extra.first().map(String::as_str) == Some("cc")
            && let Some(zt) = zig_target_for_triple(t)
        {
            extra.push("-target".to_owned());
            extra.push(zt);
        }
    }
    (bin, extra)
}

fn cross_gcc_candidates(triple: &str) -> &'static [&'static str] {
    match triple {
        "aarch64-unknown-linux-gnu" => &["aarch64-linux-gnu-gcc", "aarch64-unknown-linux-gnu-gcc"],
        "aarch64-unknown-linux-musl" => {
            &["aarch64-linux-musl-gcc", "aarch64-unknown-linux-musl-gcc"]
        }
        "riscv64gc-unknown-linux-gnu" | "riscv64-unknown-linux-gnu" => {
            &["riscv64-linux-gnu-gcc", "riscv64-unknown-linux-gnu-gcc"]
        }
        "riscv64gc-unknown-linux-musl" | "riscv64-unknown-linux-musl" => {
            &["riscv64-linux-musl-gcc", "riscv64-unknown-linux-musl-gcc"]
        }
        "x86_64-unknown-linux-gnu" => &["x86_64-linux-gnu-gcc", "x86_64-unknown-linux-gnu-gcc"],
        "x86_64-unknown-linux-musl" => &["x86_64-linux-musl-gcc", "musl-gcc"],
        "x86_64-pc-windows-gnu" => &["x86_64-w64-mingw32-gcc"],
        "aarch64-pc-windows-gnullvm" => &["aarch64-w64-mingw32-clang"],
        _ => &[],
    }
}

fn resolve_cross_cc(
    triple: Option<&str>,
    opts: &NativeLinkOptions<'_>,
) -> std::result::Result<(String, Vec<String>), String> {
    resolve_cross_cc_with_probe(triple, opts, command_available)
}

fn resolve_cross_cc_with_probe<F>(
    triple: Option<&str>,
    opts: &NativeLinkOptions<'_>,
    mut probe: F,
) -> std::result::Result<(String, Vec<String>), String>
where
    F: FnMut(&str, &str) -> bool,
{
    // 1. Explicit CLI `--linker` / `--cc` or manifest `[target.native].linker`.
    if let Some(explicit) = opts.linker
        && let Some((bin, extra)) = split_tool_spec(explicit)
    {
        return Ok(augment_explicit_cross_tool(triple, bin, extra));
    }
    // 2. Per-triple environment variable `CC_<triple_underscored>`.
    if let Some(t) = triple
        && let Some(env_cc) = env_var_for_triple("CC", t)
        && let Some((bin, extra)) = split_tool_spec(&env_cc)
    {
        return Ok(augment_explicit_cross_tool(triple, bin, extra));
    }
    // 3. Cross-target auto-discovery (NEVER fall back to host `gcc`/`cc`/`$CC`!).
    if let Some(t) = triple
        && is_cross_triple(triple)
    {
        for &cand in cross_gcc_candidates(t) {
            if probe(cand, "--version") {
                return Ok((cand.to_owned(), Vec::new()));
            }
        }
        if opts.sysroot.is_some() && probe("clang", "--version") {
            return Ok(("clang".to_owned(), vec![format!("--target={t}")]));
        }
        if let Some(zt) = zig_target_for_triple(t)
            && probe("zig", "version")
        {
            return Ok((
                "zig".to_owned(),
                vec!["cc".to_owned(), "-target".to_owned(), zt],
            ));
        }
        if probe("clang", "--version") {
            return Ok(("clang".to_owned(), vec![format!("--target={t}")]));
        }
        let suggested = cross_gcc_candidates(t).first().copied().unwrap_or("clang");
        let env_name = format!("CC_{}", t.replace('-', "_"));
        return Err(format!(
            "no cross-linker found for target triple `{t}`; install `{suggested}` or `zig`, set `{env_name}`, or pass `--linker <TOOL>` (and `--sysroot <DIR>` if needed)"
        ));
    }
    // 4. Native host compiler/linker (`$CC`, then `cc`/`gcc`/`clang`).
    if let Some(env_cc) = std::env::var_os("CC").and_then(|v| v.into_string().ok())
        && let Some((bin, extra)) = split_tool_spec(&env_cc)
    {
        return Ok((bin, extra));
    }
    for cand in ["cc", "gcc", "clang"] {
        if probe(cand, "--version") {
            return Ok((cand.to_owned(), Vec::new()));
        }
    }
    Err("a C11 compiler/linker (`cc`, `gcc`, or `clang`) is required for native linking".to_owned())
}

fn cross_ar_candidates(triple: &str) -> &'static [&'static str] {
    match triple {
        "aarch64-unknown-linux-gnu" => &["aarch64-linux-gnu-ar", "aarch64-unknown-linux-gnu-ar"],
        "aarch64-unknown-linux-musl" => &["aarch64-linux-musl-ar", "aarch64-unknown-linux-musl-ar"],
        "riscv64gc-unknown-linux-gnu" | "riscv64-unknown-linux-gnu" => {
            &["riscv64-linux-gnu-ar", "riscv64-unknown-linux-gnu-ar"]
        }
        "riscv64gc-unknown-linux-musl" | "riscv64-unknown-linux-musl" => {
            &["riscv64-linux-musl-ar", "riscv64-unknown-linux-musl-ar"]
        }
        "x86_64-unknown-linux-gnu" => &["x86_64-linux-gnu-ar", "x86_64-unknown-linux-gnu-ar"],
        "x86_64-unknown-linux-musl" => &["x86_64-linux-musl-ar"],
        "x86_64-pc-windows-gnu" => &["x86_64-w64-mingw32-ar"],
        _ => &[],
    }
}

fn resolve_cross_ar(triple: Option<&str>) -> std::result::Result<(String, Vec<String>), String> {
    resolve_cross_ar_with_probe(triple, command_available)
}

fn resolve_cross_ar_with_probe<F>(
    triple: Option<&str>,
    mut probe: F,
) -> std::result::Result<(String, Vec<String>), String>
where
    F: FnMut(&str, &str) -> bool,
{
    if let Some(t) = triple
        && let Some(env_ar) = env_var_for_triple("AR", t)
        && let Some((bin, extra)) = split_tool_spec(&env_ar)
    {
        return Ok((bin, extra));
    }
    if let Some(t) = triple
        && is_cross_triple(triple)
    {
        for &cand in cross_ar_candidates(t) {
            if probe(cand, "--version") {
                return Ok((cand.to_owned(), Vec::new()));
            }
        }
        if probe("llvm-ar", "--version") {
            return Ok(("llvm-ar".to_owned(), Vec::new()));
        }
        if probe("zig", "version") {
            return Ok(("zig".to_owned(), vec!["ar".to_owned()]));
        }
        let target_os = target_os_for_triple(triple);
        if cfg!(target_os = "linux")
            && matches!(
                target_os,
                "linux" | "freebsd" | "netbsd" | "openbsd" | "none"
            )
            && probe("ar", "--version")
        {
            return Ok(("ar".to_owned(), Vec::new()));
        }
        let env_name = format!("AR_{}", t.replace('-', "_"));
        return Err(format!(
            "no cross-archiver found for target triple `{t}`; install `llvm-ar` or `zig`, or set `{env_name}`"
        ));
    }
    if let Some(env_ar) = std::env::var_os("AR").and_then(|v| v.into_string().ok())
        && let Some((bin, extra)) = split_tool_spec(&env_ar)
    {
        return Ok((bin, extra));
    }
    for cand in ["ar", "llvm-ar"] {
        if probe(cand, "--version") {
            return Ok((cand.to_owned(), Vec::new()));
        }
    }
    if probe("zig", "version") {
        return Ok(("zig".to_owned(), vec!["ar".to_owned()]));
    }
    Err(
        "an archive tool (`ar`, `llvm-ar`, or `zig ar`) is required to build static libraries"
            .to_owned(),
    )
}

fn compile_native_decl_c_objects(
    package: &VirtualPackage,
    compiled: &mir::Program,
    use_core_rt: bool,
    triple: Option<&str>,
    link_opts: &NativeLinkOptions<'_>,
) -> Result<(tempfile::TempDir, Vec<PathBuf>)> {
    let (cc, cc_extra_args) = resolve_cross_cc(triple, link_opts).map_err(failure)?;
    let (decl_headers, thunk_src) =
        lang_cgen_c::ffi::emit_native_decl_c_artifacts(compiled, use_core_rt)
            .map_err(|e| vec![e])?;
    let tmp = tempfile::tempdir().map_err(failure)?;
    for (name, content) in &decl_headers {
        fs::write(tmp.path().join(name), content).map_err(failure)?;
    }
    let thunk_c = tmp.path().join("__ril_decl_thunk.c");
    fs::write(&thunk_c, &thunk_src).map_err(failure)?;

    // Collect companion `*.ffi.c` files from entry dir and all source file dirs.
    let mut search_dirs: Vec<PathBuf> = Vec::new();
    if let Some(p) = package.entry.parent()
        && !p.as_os_str().is_empty()
    {
        search_dirs.push(p.to_path_buf());
    }
    for path in package.files.keys() {
        if let Some(p) = path.parent()
            && !p.as_os_str().is_empty()
            && !search_dirs.contains(&p.to_path_buf())
        {
            search_dirs.push(p.to_path_buf());
        }
    }
    for ffn in &compiled.foreign_fns {
        if ffn.decl_target == "c"
            && let Some(p) = Path::new(&ffn.source_file).parent()
            && !p.as_os_str().is_empty()
            && !search_dirs.contains(&p.to_path_buf())
        {
            search_dirs.push(p.to_path_buf());
        }
    }
    let mut needed_stems: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    for (name, _) in &decl_headers {
        if let Some(stem) = name.strip_suffix(".decl.h") {
            needed_stems.insert(format!("{stem}.ffi.c"));
        }
    }
    let mut c_sources: Vec<PathBuf> = vec![thunk_c];
    let mut ffi_files: Vec<PathBuf> = Vec::new();
    for dir in &search_dirs {
        if let Ok(entries) = fs::read_dir(dir) {
            for entry in entries.flatten() {
                let p = entry.path();
                if let Some(fname) = p.file_name().and_then(|n| n.to_str())
                    && needed_stems.contains(fname)
                    && !ffi_files.contains(&p)
                {
                    ffi_files.push(p);
                }
            }
        }
    }
    ffi_files.sort();
    c_sources.extend(ffi_files);

    let mut obj_paths = Vec::with_capacity(c_sources.len());
    for (idx, c_src) in c_sources.iter().enumerate() {
        let obj = tmp.path().join(format!("decl_c_{idx}.o"));
        let mut cmd = Command::new(&cc);
        cmd.args(&cc_extra_args)
            .arg("-std=c11")
            .arg("-O2")
            .arg("-c");
        if let Some(sysroot) = link_opts.sysroot {
            cmd.arg(format!("--sysroot={}", sysroot.display()));
        }
        cmd.arg("-I").arg(tmp.path());
        for dir in &search_dirs {
            cmd.arg("-I").arg(dir);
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
    Ok((tmp, obj_paths))
}

impl Driver {
    pub fn lower(&self, package: &VirtualPackage) -> Result<mir::Program> {
        self.with_options(CompileOptions::default()).lower(package)
    }

    pub fn clif(&self, package: &VirtualPackage) -> Result<String> {
        self.with_options(CompileOptions::default()).clif(package)
    }

    pub fn horn_json(&self, package: &VirtualPackage) -> Result<String> {
        self.with_options(CompileOptions::default())
            .horn_json(package)
    }

    pub fn compile_aot(&self, package: &VirtualPackage, output: &Path) -> Result<()> {
        self.compile_aot_with_links(package, output, &[])
    }

    pub fn compile_aot_with_links(
        &self,
        package: &VirtualPackage,
        output: &Path,
        links: &[PathBuf],
    ) -> Result<()> {
        self.with_options(CompileOptions::default())
            .compile_aot_with_links(package, output, links)
    }

    pub fn execute_jit(&self, package: &VirtualPackage) -> Result<ExecOutput> {
        self.with_options(CompileOptions::default())
            .execute_jit(package)
    }

    fn worker(&self, path: &Path) -> Result<i32> {
        let file = fs::File::open(path).map_err(failure)?;
        let wire: WorkerMirWire = serde_json::from_reader(BufReader::new(file)).map_err(failure)?;
        cranelift::jit_with_opt_and_args(&wire.program, wire.opt_level.to_backend(), wire.argv)
            .map_err(|err| vec![err])
    }
}

pub(crate) fn link_objects(
    objects: &[Vec<u8>],
    links: &[PathBuf],
    output: &Path,
    use_core_rt: bool,
    triple: Option<&str>,
    cc_override: Option<&str>,
) -> Result<()> {
    let link_opts = NativeLinkOptions {
        linker: cc_override,
        ..NativeLinkOptions::default()
    };
    link_objects_with_options(objects, links, output, use_core_rt, triple, &link_opts)
}

pub(crate) fn link_objects_with_options(
    objects: &[Vec<u8>],
    links: &[PathBuf],
    output: &Path,
    use_core_rt: bool,
    triple: Option<&str>,
    link_opts: &NativeLinkOptions<'_>,
) -> Result<()> {
    let tmp = tempfile::tempdir().map_err(failure)?;
    let mut object_paths = Vec::with_capacity(objects.len());
    for (idx, bytes) in objects.iter().enumerate() {
        let object_path = tmp.path().join(format!("cgu_{idx}.o"));
        fs::write(&object_path, bytes).map_err(failure)?;
        object_paths.push(object_path);
    }
    let runtime = if use_core_rt {
        runtime_core_archive_for_with_opts(triple, link_opts)?
    } else {
        runtime_archive_for_with_opts(triple, link_opts)?
    };
    let target_os = target_os_for_triple(triple);
    let is_msvc_target = is_msvc_triple(triple);
    let is_musl_target = is_musl_triple(triple);
    let mut command =
        if is_msvc_target && link_opts.linker.is_none() && std::env::var_os("CC").is_none() {
            let mut cmd = Command::new("link.exe");
            cmd.arg("/NOLOGO")
                .arg("/OPT:REF")
                .args(&object_paths)
                .args(links)
                .arg(&runtime)
                .args([
                    "ws2_32.lib",
                    "userenv.lib",
                    "bcrypt.lib",
                    "ntdll.lib",
                    "advapi32.lib",
                ])
                .args(link_opts.ldflags)
                .arg(format!("/OUT:{}", output.display()));
            cmd
        } else {
            let (linker, extra_args) = resolve_cross_cc(triple, link_opts).map_err(failure)?;
            let mut cmd = Command::new(&linker);
            cmd.args(&extra_args);
            if let Some(sysroot) = link_opts.sysroot {
                cmd.arg(format!("--sysroot={}", sysroot.display()));
            }
            cmd.args(&object_paths).args(links).arg(&runtime);
            if target_os == "linux" {
                cmd.arg("-Wl,--gc-sections");
                if is_musl_target {
                    cmd.args(["-static", "-lpthread", "-lm"]);
                } else {
                    cmd.args(["-ldl", "-lpthread", "-lm"]);
                }
            } else if target_os == "macos" {
                cmd.arg("-Wl,-dead_strip");
            }
            cmd.args(link_opts.ldflags);
            cmd.arg("-o").arg(output);
            cmd
        };
    let link = command.output().map_err(failure)?;
    if link.status.success() {
        Ok(())
    } else {
        Err(failure(format!(
            "linker failed ({})\n{}",
            link.status,
            String::from_utf8_lossy(&link.stderr)
        )))
    }
}

pub fn worker_entry() -> Option<i32> {
    let mut args = std::env::args_os().skip(1);
    let first = args.next()?;
    if first == OsStr::new("--__test_worker") {
        return Some(crate::test_runner::test_worker_entry(args));
    }
    if first != OsStr::new("--__worker") {
        return None;
    }
    let result = args
        .next()
        .ok_or_else(|| failure("missing worker package"))
        .and_then(|path| Driver.worker(Path::new(&path)));
    Some(match result {
        Ok(status) => status,
        Err(diagnostics) => {
            for diagnostic in diagnostics {
                eprintln!("{diagnostic}");
            }
            125
        }
    })
}

fn package_safe_in_process(package: &VirtualPackage) -> bool {
    // Isolate OS-facing modules (filesystem, process, env, stdin) and explicit aborts in a worker
    // subprocess; pure/stdout/effect/GC/BigInt tests run directly in-process with captured stdio.
    for file in package.files.values() {
        let Ok(text) = std::str::from_utf8(&file.bytes) else {
            return false;
        };
        if text.contains("std/fs")
            || text.contains("std/net")
            || text.contains("std/os")
            || text.contains("std/process")
            || text.contains("std/env")
            || text.contains("std/platform")
            || text.contains("Io::read")
            || text.contains("Console::read_stdin")
            || text.contains("Fs::")
            || text.contains("Net::")
            || text.contains("Os::")
            || text.contains("Process::")
            || text.contains("Env::")
            || text.contains("Panic::abort")
        {
            return false;
        }
    }
    true
}

#[cfg(unix)]
fn exit_status_from_code(code: i32) -> std::process::ExitStatus {
    use std::os::unix::process::ExitStatusExt as _;
    std::process::ExitStatus::from_raw((code & 0xff) << 8)
}

#[cfg(windows)]
fn exit_status_from_code(code: i32) -> std::process::ExitStatus {
    use std::os::windows::process::ExitStatusExt as _;
    std::process::ExitStatus::from_raw(code.cast_unsigned())
}

fn runtime_archive_filename(triple: Option<&str>, core: bool) -> &'static str {
    let is_msvc = is_msvc_triple(triple);
    match (core, is_msvc) {
        (true, true) => "lrt_core.lib",
        (true, false) => "liblrt_core.a",
        (false, true) => "lrt.lib",
        (false, false) => "liblrt.a",
    }
}

fn find_archive_in_dir(dir: &Path, triple: Option<&str>, archive_name: &str) -> Option<PathBuf> {
    let host;
    let effective = match triple {
        Some(t) => t,
        None => {
            host = host_target_triple();
            host.as_str()
        }
    };
    let per_triple = dir.join(effective).join(archive_name);
    if per_triple.is_file() {
        return Some(per_triple);
    }
    let direct = dir.join(archive_name);
    if direct.is_file() {
        return Some(direct);
    }
    None
}

fn find_prebuilt_runtime_archive(
    triple: Option<&str>,
    core: bool,
    rt_dir: Option<&Path>,
) -> Option<PathBuf> {
    let env_var = if core {
        "RIL_RUNTIME_CORE_ARCHIVE"
    } else {
        "RIL_RUNTIME_ARCHIVE"
    };
    let archive_name = runtime_archive_filename(triple, core);
    // 1. Direct archive override env var.
    if let Some(path) = std::env::var_os(env_var)
        && !path.is_empty()
    {
        return Some(PathBuf::from(path));
    }
    // 2. Explicit `--rt-dir` / `[target.native].rt_dir`.
    if let Some(dir) = rt_dir
        && let Some(found) = find_archive_in_dir(dir, triple, archive_name)
    {
        return Some(found);
    }
    // 3. `RIL_RT_DIR` environment directory.
    if let Some(env_dir) = std::env::var_os("RIL_RT_DIR")
        && !env_dir.is_empty()
        && let Some(found) = find_archive_in_dir(Path::new(&env_dir), triple, archive_name)
    {
        return Some(found);
    }
    // 4. Standalone distribution paths relative to the `ril` binary.
    if let Ok(exe) = std::env::current_exe()
        && let Some(exe_dir) = exe.parent()
    {
        if let Some(t) = triple {
            let sibling = exe_dir.join(t).join(archive_name);
            if sibling.is_file() {
                return Some(sibling);
            }
            let lib_rt = exe_dir.join("../lib/ril/rt").join(t).join(archive_name);
            if lib_rt.is_file() {
                return Some(lib_rt);
            }
        } else {
            let sibling = exe_dir.join(archive_name);
            if sibling.is_file() {
                return Some(sibling);
            }
            let lib_rt = exe_dir.join("../lib/ril/rt").join(archive_name);
            if lib_rt.is_file() {
                return Some(lib_rt);
            }
        }
    }
    None
}

fn locate_existing_runtime_archive(
    triple: Option<&str>,
    core: bool,
    rt_dir: Option<&Path>,
) -> Option<PathBuf> {
    if let Some(found) = find_prebuilt_runtime_archive(triple, core, rt_dir) {
        return Some(found);
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let archive_name = runtime_archive_filename(triple, core);
    let digest = if core {
        runtime_core_source_digest(&root, triple).ok()?
    } else {
        runtime_source_digest(&root, triple).ok()?
    };
    let cached = root
        .join("target/rt-cache")
        .join(format!("{digest}-{archive_name}"));
    cached.is_file().then_some(cached)
}

fn configure_cross_cargo_env(
    cmd: &mut Command,
    triple: Option<&str>,
    opts: &NativeLinkOptions<'_>,
) {
    if let Some(t) = triple
        && is_cross_triple(triple)
        && env_var_for_triple("CC", t).is_none()
        && let Ok((cc_bin, cc_extra)) = resolve_cross_cc(triple, opts)
    {
        let underscored = t.replace('-', "_");
        let full = if cc_extra.is_empty() {
            cc_bin
        } else {
            format!("{cc_bin} {}", cc_extra.join(" "))
        };
        cmd.env(format!("CC_{underscored}"), full);
    }
}

fn runtime_core_archive_for_with_opts(
    triple: Option<&str>,
    opts: &NativeLinkOptions<'_>,
) -> Result<PathBuf> {
    if let Some(found) = find_prebuilt_runtime_archive(triple, true, opts.rt_dir) {
        return Ok(found);
    }
    if triple.is_none() && opts.rt_dir.is_none() && std::env::var_os("RIL_RT_DIR").is_none() {
        static CACHED_CORE_ARCHIVE: OnceLock<PathBuf> = OnceLock::new();
        if let Some(path) = CACHED_CORE_ARCHIVE.get() {
            return Ok(path.clone());
        }
        let resolved = build_core_runtime_archive(None, opts)?;
        let _ = CACHED_CORE_ARCHIVE.set(resolved.clone());
        return Ok(resolved);
    }
    build_core_runtime_archive(triple, opts)
}

fn build_core_runtime_archive(
    triple: Option<&str>,
    opts: &NativeLinkOptions<'_>,
) -> Result<PathBuf> {
    let archive_name = runtime_archive_filename(triple, true);
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let manifest = root.join("runtime/lang-rt-core-static/Cargo.toml");
    if !manifest.is_file() {
        let target_label = triple.map_or_else(host_target_triple, str::to_owned);
        return Err(failure(format!(
            "prebuilt core runtime archive `{archive_name}` for `{target_label}` not found; pass `--rt-dir <DIR>` or set `RIL_RT_DIR` / `RIL_RUNTIME_CORE_ARCHIVE`"
        )));
    }
    let digest = runtime_core_source_digest(&root, triple)?;
    let cache_dir = root.join("target/rt-cache");
    let cached = cache_dir.join(format!("{digest}-{archive_name}"));
    if cached.is_file() {
        return Ok(cached);
    }
    fs::create_dir_all(&cache_dir).map_err(failure)?;
    let lock_path = cache_dir.join(format!("{digest}.core.lock"));
    let _lock = crate::file_lock::FileLock::acquire(&lock_path).map_err(failure)?;
    if cached.is_file() {
        return Ok(cached);
    }
    let target = root.join("target/rt-core-build");
    let cargo = find_cargo();
    let mut cmd = Command::new(cargo);
    cmd.args(["build", "--release", "--locked", "--manifest-path"])
        .arg(&manifest)
        .arg("--target-dir")
        .arg(&target);
    if let Some(t) = triple {
        cmd.arg("--target").arg(t);
    }
    configure_cross_cargo_env(&mut cmd, triple, opts);
    let build = cmd.output().map_err(failure)?;
    if !build.status.success() {
        let hint = triple
            .map(|t| {
                format!(
                    "\n(hint: ensure `rustup target add {t}` is installed, run `ril target build-rt --triple {t} --core-only`, or set `--rt-dir` / `RIL_RUNTIME_CORE_ARCHIVE`)"
                )
            })
            .unwrap_or_default();
        return Err(failure(format!(
            "core runtime archive build failed{hint}\n{}",
            String::from_utf8_lossy(&build.stderr)
        )));
    }
    let built = if let Some(t) = triple {
        target.join(t).join("release").join(archive_name)
    } else {
        target.join("release").join(archive_name)
    };
    let seq = ARCHIVE_TMP_SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let tmp = cache_dir.join(format!("{digest}.core.tmp.{}.{seq}", std::process::id()));
    fs::copy(&built, &tmp).map_err(failure)?;
    fs::rename(&tmp, &cached).map_err(failure)?;
    Ok(cached)
}

fn runtime_core_source_digest(root: &Path, triple: Option<&str>) -> Result<String> {
    use sha2::{Digest as _, Sha256};

    let mut hasher = Sha256::new();
    hasher.update(b"core-");
    if let Some(t) = triple {
        hasher.update(t.as_bytes());
    } else {
        hasher.update(std::env::consts::ARCH.as_bytes());
        hasher.update(b"-");
        hasher.update(std::env::consts::OS.as_bytes());
    }
    if let Ok(out) = Command::new(std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into()))
        .arg("-vV")
        .output()
    {
        hasher.update(&out.stdout);
    }
    let mut files = Vec::new();
    collect_files(&root.join("crates/lang-abi"), &mut files);
    collect_files(&root.join("crates/lang-rt-core"), &mut files);
    collect_files(&root.join("runtime/lang-rt-core-static"), &mut files);
    files.sort();
    for path in files {
        if let Ok(bytes) = fs::read(&path) {
            hasher.update(path.to_string_lossy().as_bytes());
            hasher.update(b"\0");
            hasher.update(&bytes);
        }
    }
    let hex = format!("{:x}", hasher.finalize());
    Ok(hex.chars().take(16).collect())
}

fn runtime_archive_for_with_opts(
    triple: Option<&str>,
    opts: &NativeLinkOptions<'_>,
) -> Result<PathBuf> {
    if let Some(found) = find_prebuilt_runtime_archive(triple, false, opts.rt_dir) {
        return Ok(found);
    }
    if triple.is_none() && opts.rt_dir.is_none() && std::env::var_os("RIL_RT_DIR").is_none() {
        static CACHED_ARCHIVE: OnceLock<PathBuf> = OnceLock::new();
        if let Some(path) = CACHED_ARCHIVE.get() {
            return Ok(path.clone());
        }
        let resolved = build_managed_runtime_archive(None, opts)?;
        let _ = CACHED_ARCHIVE.set(resolved.clone());
        return Ok(resolved);
    }
    build_managed_runtime_archive(triple, opts)
}

fn build_managed_runtime_archive(
    triple: Option<&str>,
    opts: &NativeLinkOptions<'_>,
) -> Result<PathBuf> {
    let archive_name = runtime_archive_filename(triple, false);
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let manifest = root.join("runtime/lang-rt-static/Cargo.toml");
    if !manifest.is_file() {
        let target_label = triple.map_or_else(host_target_triple, str::to_owned);
        return Err(failure(format!(
            "prebuilt runtime archive `{archive_name}` for `{target_label}` not found; pass `--rt-dir <DIR>` or set `RIL_RT_DIR` / `RIL_RUNTIME_ARCHIVE`"
        )));
    }
    // Content-addressed cached build keyed on runtime sources + rustc version + target triple.
    let digest = runtime_source_digest(&root, triple)?;
    let cache_dir = root.join("target/rt-cache");
    let cached = cache_dir.join(format!("{digest}-{archive_name}"));
    if cached.is_file() {
        return Ok(cached);
    }

    // Serialize first-time build across parallel processes with a lock file + atomic rename.
    fs::create_dir_all(&cache_dir).map_err(failure)?;
    let lock_path = cache_dir.join(format!("{digest}.lock"));
    let _lock = crate::file_lock::FileLock::acquire(&lock_path).map_err(failure)?;
    if cached.is_file() {
        return Ok(cached);
    }

    let target = root.join("target/rt-build");
    let cargo = find_cargo();
    let mut cmd = Command::new(cargo);
    cmd.args(["build", "--release", "--locked", "--manifest-path"])
        .arg(&manifest)
        .arg("--target-dir")
        .arg(&target);
    if let Some(t) = triple {
        cmd.arg("--target").arg(t);
    }
    configure_cross_cargo_env(&mut cmd, triple, opts);
    let build = cmd.output().map_err(failure)?;
    if !build.status.success() {
        let hint = triple
            .map(|t| {
                format!(
                    "\n(hint: ensure `rustup target add {t}` is installed, run `ril target build-rt --triple {t}`, or set `--rt-dir` / `RIL_RUNTIME_ARCHIVE`)"
                )
            })
            .unwrap_or_default();
        return Err(failure(format!(
            "runtime archive build failed{hint}\n{}",
            String::from_utf8_lossy(&build.stderr)
        )));
    }
    let built = if let Some(t) = triple {
        target.join(t).join("release").join(archive_name)
    } else {
        target.join("release").join(archive_name)
    };
    let seq = ARCHIVE_TMP_SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let tmp = cache_dir.join(format!("{digest}.tmp.{}.{seq}", std::process::id()));
    fs::copy(&built, &tmp).map_err(failure)?;
    fs::rename(&tmp, &cached).map_err(failure)?;
    Ok(cached)
}

fn find_cargo() -> std::ffi::OsString {
    if let Some(cargo) = std::env::var_os("CARGO") {
        return cargo;
    }
    if Command::new("cargo")
        .arg("--version")
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .status()
        .is_ok_and(|s| s.success())
    {
        return "cargo".into();
    }
    if let Some(home) = std::env::var_os("HOME") {
        let candidate = PathBuf::from(home).join(".cargo/bin/cargo");
        if candidate.is_file() {
            return candidate.into_os_string();
        }
    }
    "cargo".into()
}

static ARCHIVE_TMP_SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

fn runtime_source_digest(root: &Path, triple: Option<&str>) -> Result<String> {
    use sha2::{Digest as _, Sha256};

    let mut hasher = Sha256::new();
    if let Some(t) = triple {
        hasher.update(t.as_bytes());
    } else {
        hasher.update(std::env::consts::ARCH.as_bytes());
        hasher.update(b"-");
        hasher.update(std::env::consts::OS.as_bytes());
    }
    if let Ok(out) = Command::new(std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into()))
        .arg("-vV")
        .output()
    {
        hasher.update(&out.stdout);
    }
    let mut files = Vec::new();
    collect_files(&root.join("crates/lang-abi"), &mut files);
    collect_files(&root.join("crates/lang-rt-core"), &mut files);
    collect_files(&root.join("crates/lang-rt"), &mut files);
    collect_files(&root.join("runtime/lang-rt-static"), &mut files);
    files.sort();
    for path in files {
        if let Ok(bytes) = fs::read(&path) {
            hasher.update(path.to_string_lossy().as_bytes());
            hasher.update(b"\0");
            hasher.update(&bytes);
        }
    }
    let hex = format!("{:x}", hasher.finalize());
    Ok(hex.chars().take(16).collect())
}

fn collect_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            if path.file_name().is_some_and(|n| n == "target") {
                continue;
            }
            collect_files(&path, out);
        } else if path
            .extension()
            .is_some_and(|ext| ext == "rs" || ext == "toml" || ext == "lock")
        {
            out.push(path);
        }
    }
}

#[derive(Serialize)]
struct WorkerMirWireRef<'a> {
    program: &'a mir::Program,
    opt_level: crate::OptLevel,
    argv: Option<Vec<String>>,
}

#[derive(Deserialize)]
struct WorkerMirWire {
    program: mir::Program,
    opt_level: crate::OptLevel,
    argv: Option<Vec<String>>,
}

#[cfg(test)]
mod tests {
    use super::*;

    fn pkg_with(src: &str) -> VirtualPackage {
        let mut pkg = VirtualPackage::new(lang_session::Unit::Bin);
        pkg.insert(PathBuf::from("pkg/main.ril"), src.as_bytes().to_vec());
        pkg
    }

    #[test]
    fn package_safe_in_process_isolates_fs_os_and_stdin() {
        assert!(package_safe_in_process(&pkg_with("fn main() -> () { () }")));
        assert!(!package_safe_in_process(&pkg_with(
            "use std/fs\nfn main() -> () { () }"
        )));
        assert!(!package_safe_in_process(&pkg_with(
            "use std/os\nfn main() -> () { () }"
        )));
        assert!(!package_safe_in_process(&pkg_with(
            "fn main() @Io::Console -> () { let _ = Console::read_stdin_bytes() }"
        )));
    }

    #[test]
    fn cross_compile_emits_aarch64_elf_object_and_binds_platform_constants() {
        // 1. GC program inspecting Platform::OS / Platform::ARCH at compile time via `meta if`.
        let gc_src = r#"
use std/io
use std/platform

fn arch_tag() -> str {
    meta if Platform::ARCH == "aarch64" && Platform::OS == "linux" {
        "arm64_linux"
    } else {
        "other"
    }
}

fn main() @io -> () {
    Io::with_host(\ -> {
        let xs = [1, 2, 3]
        Io::println("{arch_tag()}:{len(xs)}")
    })
}
"#;
        let mut gc_pkg = pkg_with(gc_src);
        gc_pkg.triple = Some("aarch64-unknown-linux-gnu".to_owned());
        let obj = Compiler::default()
            .compile_object(&gc_pkg)
            .expect("aarch64 GC object emission should succeed on any 64-bit host");
        // Verify ELF64 little-endian header with e_machine == 183 (EM_AARCH64).
        assert!(obj.len() >= 20, "object too small: {}", obj.len());
        assert_eq!(&obj[0..4], b"\x7fELF", "expected ELF magic");
        assert_eq!(obj[4], 2, "expected ELFCLASS64");
        assert_eq!(obj[5], 1, "expected ELFDATA2LSB");
        let e_machine = u16::from_le_bytes([obj[18], obj[19]]);
        assert_eq!(e_machine, 183, "expected EM_AARCH64 (183), got {e_machine}");
        assert!(
            obj.windows(b"arm64_linux".len())
                .any(|w| w == b"arm64_linux"),
            "expected meta-if branch for aarch64/linux to be selected"
        );
        assert!(
            !obj.windows(b"other".len()).any(|w| w == b"other"),
            "inactive meta-if branch should be pruned"
        );

        // 2. NoGc program targeting aarch64-unknown-linux-musl.
        let nogc_src = r#"
use std/crypto
use std/platform
use std/sys

fn main() @no(gc) -> () {
    meta if Platform::ARCH == "aarch64" {
        match Sys::Buf::alloc<U8>(4, 42) {
            Ok(buf) -> {
                defer Sys::Buf::free(buf)
                let _ = Crypto::crc32(ref buf)
            }
            Err(_) -> ()
        }
    } else {
        ()
    }
}
"#;
        let mut nogc_pkg = pkg_with(nogc_src);
        nogc_pkg.no = lang_source::target::NoProfile::NOGC;
        nogc_pkg.triple = Some("aarch64-unknown-linux-musl".to_owned());
        let nogc_obj = Compiler::default()
            .compile_object(&nogc_pkg)
            .expect("aarch64 musl NoGc object emission should succeed");
        assert_eq!(&nogc_obj[0..4], b"\x7fELF");
        assert_eq!(u16::from_le_bytes([nogc_obj[18], nogc_obj[19]]), 183);

        // 3. 32-bit MCU triples are cleanly rejected for Cranelift native ABI.
        for bad in [
            "thumbv6m-none-eabi",
            "riscv32imac-unknown-none-elf",
            "i686-unknown-linux-gnu",
        ] {
            let err = lang_source::target::parse_triple_os_arch(bad)
                .expect_err("32-bit triple must be rejected for native ABI");
            assert!(
                err.contains("--target c --freestanding"),
                "expected freestanding guidance, got: {err}"
            );
            let mut bad_pkg = pkg_with("fn main() -> () { () }");
            bad_pkg.triple = Some(bad.to_owned());
            assert!(
                Compiler::default().compile_object(&bad_pkg).is_err(),
                "compile_object must reject 32-bit triple {bad}"
            );
        }
    }

    #[test]
    fn cross_linker_archiver_precedence_no_host_fallback_and_rt_lookup() {
        let empty = NativeLinkOptions::default();

        // 1. Explicit linker always wins and auto-augments plain `clang` / `zig cc` for cross triples.
        let explicit_clang = NativeLinkOptions {
            linker: Some("clang"),
            ..NativeLinkOptions::default()
        };
        let (bin, args) = resolve_cross_cc_with_probe(
            Some("aarch64-unknown-linux-gnu"),
            &explicit_clang,
            |_, _| false,
        )
        .expect("explicit clang");
        assert_eq!(bin, "clang");
        assert_eq!(args, vec!["--target=aarch64-unknown-linux-gnu"]);

        let explicit_zig = NativeLinkOptions {
            linker: Some("zig cc"),
            ..NativeLinkOptions::default()
        };
        let (bin, args) = resolve_cross_cc_with_probe(
            Some("aarch64-unknown-linux-musl"),
            &explicit_zig,
            |_, _| false,
        )
        .expect("explicit zig cc");
        assert_eq!(bin, "zig");
        assert_eq!(args, vec!["cc", "-target", "aarch64-linux-musl"]);

        // 2. Triple-prefixed GCC beats zig and clang.
        let (bin, args) =
            resolve_cross_cc_with_probe(Some("aarch64-unknown-linux-gnu"), &empty, |tool, _| {
                matches!(tool, "aarch64-linux-gnu-gcc" | "zig" | "clang")
            })
            .expect("triple gcc");
        assert_eq!(bin, "aarch64-linux-gnu-gcc");
        assert!(args.is_empty());

        // 3. With sysroot and no triple GCC, clang beats zig.
        let with_sysroot = NativeLinkOptions {
            sysroot: Some(Path::new("/opt/arm64-sysroot")),
            ..NativeLinkOptions::default()
        };
        let (bin, args) = resolve_cross_cc_with_probe(
            Some("aarch64-unknown-linux-gnu"),
            &with_sysroot,
            |tool, _| matches!(tool, "zig" | "clang"),
        )
        .expect("clang with sysroot");
        assert_eq!(bin, "clang");
        assert_eq!(args, vec!["--target=aarch64-unknown-linux-gnu"]);

        // 4. Without sysroot and without triple GCC, zig cc beats plain clang.
        let (bin, args) =
            resolve_cross_cc_with_probe(Some("aarch64-unknown-linux-gnu"), &empty, |tool, _| {
                matches!(tool, "zig" | "clang")
            })
            .expect("zig cc");
        assert_eq!(bin, "zig");
        assert_eq!(args, vec!["cc", "-target", "aarch64-linux-gnu"]);

        // 5. Cross-linking NEVER falls back to host `cc`/`gcc`!
        let err =
            resolve_cross_cc_with_probe(Some("aarch64-unknown-linux-gnu"), &empty, |tool, _| {
                matches!(tool, "cc" | "gcc")
            })
            .expect_err("must not fall back to host gcc for aarch64");
        assert!(
            err.contains("aarch64-linux-gnu-gcc") && err.contains("--linker"),
            "unexpected error: {err}"
        );

        // Same-arch different-libc (musl on gnu host) is treated as cross too.
        if cfg!(all(
            target_os = "linux",
            target_arch = "x86_64",
            target_env = "gnu"
        )) {
            assert!(is_cross_triple(Some("x86_64-unknown-linux-musl")));
            assert!(!is_cross_triple(Some("x86_64-unknown-linux-gnu")));
            assert!(
                resolve_cross_cc_with_probe(
                    Some("x86_64-unknown-linux-musl"),
                    &empty,
                    |tool, _| matches!(tool, "cc" | "gcc"),
                )
                .is_err()
            );
        }

        // 6. Native host lookup falls back to host `cc`.
        if std::env::var_os("CC").is_none() {
            let (bin, args) =
                resolve_cross_cc_with_probe(None, &empty, |tool, _| tool == "cc").expect("host cc");
            assert_eq!(bin, "cc");
            assert!(args.is_empty());
        }

        // 7. Cross archiver precedence: triple ar > llvm-ar > zig ar.
        let (ar, ar_args) =
            resolve_cross_ar_with_probe(Some("aarch64-unknown-linux-gnu"), |tool, _| {
                matches!(tool, "aarch64-linux-gnu-ar" | "llvm-ar" | "zig")
            })
            .expect("triple ar");
        assert_eq!(ar, "aarch64-linux-gnu-ar");
        assert!(ar_args.is_empty());

        let (ar, ar_args) =
            resolve_cross_ar_with_probe(Some("aarch64-unknown-linux-gnu"), |tool, _| {
                matches!(tool, "llvm-ar" | "zig")
            })
            .expect("llvm-ar");
        assert_eq!(ar, "llvm-ar");
        assert!(ar_args.is_empty());

        let (ar, ar_args) =
            resolve_cross_ar_with_probe(Some("aarch64-unknown-linux-gnu"), |tool, _| tool == "zig")
                .expect("zig ar");
        assert_eq!(ar, "zig");
        assert_eq!(ar_args, vec!["ar"]);

        // 8. Archive & cdylib naming fixes.
        assert_eq!(
            runtime_archive_filename(Some("x86_64-pc-windows-msvc"), false),
            "lrt.lib"
        );
        assert_eq!(
            runtime_archive_filename(Some("x86_64-pc-windows-msvc"), true),
            "lrt_core.lib"
        );
        assert_eq!(
            runtime_archive_filename(Some("aarch64-unknown-linux-gnu"), false),
            "liblrt.a"
        );
        assert_eq!(
            runtime_archive_filename(Some("aarch64-unknown-linux-gnu"), true),
            "liblrt_core.a"
        );
        assert_eq!(
            crate::c::default_cdylib_filename_for_os("foo", "linux"),
            "libfoo.so"
        );
        assert_eq!(
            crate::c::default_cdylib_filename_for_os("foo", "macos"),
            "libfoo.dylib"
        );
        assert_eq!(
            crate::c::default_cdylib_filename_for_os("foo", "windows"),
            "foo.dll"
        );

        // 9. `--rt-dir` lookup prefers `<rt_dir>/<triple>/<archive>` over flat `<rt_dir>/<archive>`.
        let tmp = tempfile::tempdir().expect("tempdir");
        let flat = tmp.path().join("liblrt_core.a");
        let per_triple = tmp.path().join("aarch64-unknown-linux-gnu/liblrt_core.a");
        fs::write(&flat, b"flat").expect("write flat");
        assert_eq!(
            find_archive_in_dir(
                tmp.path(),
                Some("aarch64-unknown-linux-gnu"),
                "liblrt_core.a"
            ),
            Some(flat)
        );
        fs::create_dir_all(per_triple.parent().expect("parent")).expect("mkdir");
        fs::write(&per_triple, b"arm64").expect("write per-triple");
        assert_eq!(
            find_archive_in_dir(
                tmp.path(),
                Some("aarch64-unknown-linux-gnu"),
                "liblrt_core.a"
            ),
            Some(per_triple)
        );
    }
}
