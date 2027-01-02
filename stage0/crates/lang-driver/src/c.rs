//! Portable C11 zero-GC target compilation, artifact emission, C compiler invocation, and execution.

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

use lang_cgen_c::{CEmitOptions, COutput, emit};
use lang_mir as mir;
use lang_session::{ExecOutput, Unit, VirtualPackage};
use lang_source::diag::Diagnostic;

use crate::Compiler;

/// Paths written to disk by `Compiler::build_c_to_dir`.
#[derive(Clone, Debug)]
pub struct CBuildArtifacts {
    pub c_path: PathBuf,
    pub header_path: Option<PathBuf>,
    pub runtime_header_path: Option<PathBuf>,
    pub decl_header_paths: Vec<PathBuf>,
    pub ffi_c_paths: Vec<PathBuf>,
    pub build_manifest_path: Option<PathBuf>,
    pub(crate) staged_vendor: Vec<crate::ffi_c::StagedVendorUnit>,
    pub(crate) ffi_libs: Vec<String>,
}

/// Paths written to disk by `Compiler::compile_c_cdylib`.
#[derive(Clone, Debug)]
pub struct CdylibArtifacts {
    pub dylib_path: PathBuf,
    pub header_path: PathBuf,
    pub rili_path: PathBuf,
    pub runtime_header_path: Option<PathBuf>,
}

/// Default platform shared library filename (`lib<stem>.so` / `lib<stem>.dylib` / `<stem>.dll`)
/// for a specific target OS string (`"macos"`, `"windows"`, `"linux"`, ...).
pub fn default_cdylib_filename_for_os(stem: &str, target_os: &str) -> String {
    if target_os == "macos" {
        format!("lib{stem}.dylib")
    } else if target_os == "windows" {
        format!("{stem}.dll")
    } else {
        format!("lib{stem}.so")
    }
}

/// Default platform shared library filename (`lib<stem>.so` / `lib<stem>.dylib` / `<stem>.dll`).
pub fn default_cdylib_filename(stem: &str) -> String {
    default_cdylib_filename_for_os(stem, std::env::consts::OS)
}

/// Locates a C11 compiler (`cc_override`, `$CC`, `cc`, `gcc`, or `clang`).
pub fn find_c_compiler(cc_override: Option<&str>) -> Option<String> {
    if let Some(cc) = cc_override {
        return Some(cc.to_owned());
    }
    if let Ok(cc) = std::env::var("CC")
        && !cc.trim().is_empty()
    {
        return Some(cc);
    }
    for candidate in ["cc", "gcc", "clang"] {
        if Command::new(candidate)
            .arg("--version")
            .output()
            .is_ok_and(|o| o.status.success())
        {
            return Some(candidate.to_owned());
        }
    }
    None
}

impl Compiler {
    fn compile_c_with_mir(
        &self,
        package: &VirtualPackage,
        options: &CEmitOptions,
    ) -> Result<(mir::Program, COutput), Vec<Diagnostic>> {
        if let Err(msg) = package.target.validate_no(package.no) {
            return Err(vec![Diagnostic::unsupported(msg)]);
        }
        let (typed, analysis, _, _) = self.analyze_arc(package)?;
        if package.unit == Unit::Cdylib {
            let iface = self.interface_arc(package)?;
            for (name, export) in &iface.functions {
                if !export.public || export.compile_time {
                    continue;
                }
                if export.summary.captures {
                    return Err(vec![Diagnostic::unsupported(format!(
                        "`--unit cdylib` export `{name}` cannot capture live state across the shared-library boundary"
                    ))]);
                }
                if !export.summary.retained.is_empty() {
                    return Err(vec![Diagnostic::unsupported(format!(
                        "`--unit cdylib` export `{name}` cannot retain shared mutable aliases across calls"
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
        let mir_prog = match package.unit {
            Unit::Lib | Unit::Cdylib => {
                mir::lower_library_with_options(&typed, lower_opts).map_err(|e| vec![e])?
            }
            Unit::Bin | Unit::Snippet => {
                mir::lower_with_options(&typed, lower_opts).map_err(|e| vec![e])?
            }
        };
        let output = emit(&mir_prog, options).map_err(|e| vec![e])?;
        Ok((mir_prog, output))
    }

    /// Compiles a zero-GC `VirtualPackage` (targeting `c`) to C11 source and optional headers in memory.
    pub fn compile_c(
        &self,
        package: &VirtualPackage,
        options: &CEmitOptions,
    ) -> Result<COutput, Vec<Diagnostic>> {
        self.compile_c_with_mir(package, options)
            .map(|(_, out)| out)
    }

    /// Emits generated C11 `.c`, `.h`, `ril_core_rt.h`, `*.decl.h`, and staged `[[ffi.c]]` files into `out_dir`.
    pub fn build_c_to_dir(
        &self,
        package: &VirtualPackage,
        out_dir: &Path,
        source_dir: Option<&Path>,
        options: &CEmitOptions,
    ) -> Result<CBuildArtifacts, Vec<Diagnostic>> {
        let mut c_pkg = package.clone();
        c_pkg.target = lang_source::target::CompileTarget::C;
        c_pkg.no = c_pkg.no.union(lang_source::target::NoProfile::NOGC);
        if options.freestanding {
            c_pkg.no = c_pkg.no.union(lang_source::target::NoProfile::NOALLOC);
        }
        let (mir_prog, output) = self.compile_c_with_mir(&c_pkg, options)?;
        fs::create_dir_all(out_dir)
            .map_err(|e| vec![Diagnostic::unsupported(format!("create out_dir: {e}"))])?;

        let c_path = out_dir.join(format!("{}.c", options.module_stem));
        fs::write(&c_path, &output.c_source)
            .map_err(|e| vec![Diagnostic::unsupported(format!("write C source: {e}"))])?;

        let header_path = if let Some(hdr) = &output.header {
            let p = out_dir.join(format!("{}.h", options.module_stem));
            fs::write(&p, hdr)
                .map_err(|e| vec![Diagnostic::unsupported(format!("write C header: {e}"))])?;
            Some(p)
        } else {
            None
        };

        let runtime_header_path = if let Some(rt_h) = &output.runtime_header {
            let p = out_dir.join("ril_core_rt.h");
            fs::write(&p, rt_h)
                .map_err(|e| vec![Diagnostic::unsupported(format!("write ril_core_rt.h: {e}"))])?;
            Some(p)
        } else {
            None
        };

        let mut decl_header_paths = Vec::with_capacity(output.decl_headers.len());
        for (name, content) in &output.decl_headers {
            let p = out_dir.join(name);
            fs::write(&p, content).map_err(|e| {
                vec![Diagnostic::unsupported(format!(
                    "write C decl header `{name}`: {e}"
                ))]
            })?;
            decl_header_paths.push(p);
        }

        let staged = crate::ffi_c::stage_c_plan(
            &c_pkg,
            &mir_prog,
            out_dir,
            source_dir,
            &output.decl_headers,
            &options.module_stem,
        )?;
        if options.freestanding && !staged.libs.is_empty() {
            return Err(vec![Diagnostic::unsupported(
                "`ffi.c.libs` cannot be non-empty when building `--freestanding`",
            )]);
        }

        Ok(CBuildArtifacts {
            c_path,
            header_path,
            runtime_header_path,
            decl_header_paths,
            ffi_c_paths: staged.companion_files,
            build_manifest_path: staged.build_manifest_path,
            staged_vendor: staged.vendor_units,
            ffi_libs: staged.libs,
        })
    }

    /// Emits C11 artifacts into a temporary directory and invokes the host C11 compiler to build
    /// a native executable at `output_bin`.
    #[allow(clippy::too_many_arguments)]
    pub fn compile_c_binary(
        &self,
        package: &VirtualPackage,
        output_bin: &Path,
        source_dir: Option<&Path>,
        options: &CEmitOptions,
        cc_override: Option<&str>,
        extra_cflags: &[String],
        extra_ldflags: &[String],
        release: bool,
    ) -> Result<PathBuf, Vec<Diagnostic>> {
        let Some(cc) = find_c_compiler(cc_override) else {
            return Err(vec![Diagnostic::unsupported(
                "C11 compiler (`cc`, `gcc`, or `clang`) is required for `--target c --emit-bin` / `ril run --target c`",
            )]);
        };
        let work_dir = tempfile::tempdir()
            .map_err(|e| vec![Diagnostic::unsupported(format!("tempdir: {e}"))])?;
        let artifacts = self.build_c_to_dir(package, work_dir.path(), source_dir, options)?;

        if let Some(parent) = output_bin.parent()
            && !parent.as_os_str().is_empty()
        {
            fs::create_dir_all(parent)
                .map_err(|e| vec![Diagnostic::unsupported(format!("create output dir: {e}"))])?;
        }

        let mut vendor_objs = Vec::with_capacity(artifacts.staged_vendor.len());
        for (idx, unit) in artifacts.staged_vendor.iter().enumerate() {
            let obj = work_dir.path().join(format!("vendor_{idx}.o"));
            let mut vcmd = Command::new(&cc);
            vcmd.arg(if release { "-O2" } else { "-O0" })
                .arg("-c")
                .arg("-I")
                .arg(work_dir.path());
            if !cfg!(target_os = "windows") {
                vcmd.arg("-fPIC");
            }
            for inc in &unit.include_dirs {
                vcmd.arg("-I").arg(inc);
            }
            for def in &unit.defines {
                vcmd.arg(format!("-D{def}"));
            }
            vcmd.args(&unit.cflags);
            vcmd.arg(&unit.source).arg("-o").arg(&obj);
            let vout = vcmd.output().map_err(|e| {
                vec![Diagnostic::unsupported(format!(
                    "failed to spawn C compiler `{cc}`: {e}"
                ))]
            })?;
            if !vout.status.success() {
                return Err(vec![Diagnostic::unsupported(format!(
                    "C compiler `{cc}` failed compiling vendor `{}`:\n{}",
                    unit.source.display(),
                    String::from_utf8_lossy(&vout.stderr)
                ))]);
            }
            vendor_objs.push(obj);
        }

        let mut cmd = Command::new(&cc);
        cmd.arg("-std=c11")
            .arg(if release { "-O2" } else { "-O0" })
            .arg("-I")
            .arg(work_dir.path());
        if let Some(src_dir) = source_dir {
            cmd.arg("-I").arg(src_dir);
        }
        for unit in &artifacts.staged_vendor {
            for inc in &unit.include_dirs {
                cmd.arg("-I").arg(inc);
            }
        }
        cmd.args(extra_cflags);
        cmd.arg(&artifacts.c_path);
        for ffi_c in &artifacts.ffi_c_paths {
            cmd.arg(ffi_c);
        }
        for obj in &vendor_objs {
            cmd.arg(obj);
        }
        cmd.arg("-o").arg(output_bin);
        if !cfg!(target_os = "windows") {
            cmd.arg("-lm");
            if !options.freestanding {
                cmd.arg("-lpthread");
            }
        }
        for lib in &artifacts.ffi_libs {
            cmd.arg(format!("-l{lib}"));
        }
        cmd.args(extra_ldflags);

        let out = cmd.output().map_err(|e| {
            vec![Diagnostic::unsupported(format!(
                "failed to spawn C compiler `{cc}`: {e}"
            ))]
        })?;
        if !out.status.success() {
            let stderr = String::from_utf8_lossy(&out.stderr);
            return Err(vec![Diagnostic::unsupported(format!(
                "C compiler `{cc}` failed:\n{stderr}"
            ))]);
        }
        Ok(output_bin.to_path_buf())
    }

    /// Compiles a zero-GC `--unit cdylib` package into a hot-reloadable native shared library
    /// (`.so`/`.dylib`/`.dll`), its unified C11 contract header `<stem>.h`, and its binary `.rili`
    /// interface `<stem>.rili` (for `verify_rili_compat`).
    #[allow(clippy::too_many_arguments)]
    pub fn compile_c_cdylib(
        &self,
        package: &VirtualPackage,
        out_dir: &Path,
        output_dylib: Option<&Path>,
        source_dir: Option<&Path>,
        options: &CEmitOptions,
        cc_override: Option<&str>,
        extra_cflags: &[String],
        extra_ldflags: &[String],
        release: bool,
    ) -> Result<CdylibArtifacts, Vec<Diagnostic>> {
        if package.unit != Unit::Cdylib {
            return Err(vec![Diagnostic::unsupported(
                "compile_c_cdylib requires Unit::Cdylib",
            )]);
        }
        if options.freestanding {
            return Err(vec![Diagnostic::unsupported(
                "`--unit cdylib` produces a host-loadable shared library and cannot be combined with `--freestanding`",
            )]);
        }
        let Some(cc) = find_c_compiler(cc_override) else {
            return Err(vec![Diagnostic::unsupported(
                "C11 compiler (`cc`, `gcc`, or `clang`) is required for `--unit cdylib`",
            )]);
        };

        let mut lib_opts = options.clone();
        lib_opts.is_executable = false;
        lib_opts.emit_header = true;

        let work_dir = tempfile::tempdir()
            .map_err(|e| vec![Diagnostic::unsupported(format!("tempdir: {e}"))])?;
        let artifacts = self.build_c_to_dir(package, work_dir.path(), source_dir, &lib_opts)?;
        let iface = self.interface_arc(package)?;
        let rili_bytes = iface
            .encode()
            .map_err(|e| vec![Diagnostic::unsupported(format!("encode .rili: {e}"))])?;

        fs::create_dir_all(out_dir)
            .map_err(|e| vec![Diagnostic::unsupported(format!("create out_dir: {e}"))])?;

        let dylib_path = match output_dylib {
            Some(p) => {
                if let Some(parent) = p.parent()
                    && !parent.as_os_str().is_empty()
                {
                    fs::create_dir_all(parent).map_err(|e| {
                        vec![Diagnostic::unsupported(format!("create output dir: {e}"))]
                    })?;
                }
                p.to_path_buf()
            }
            None => out_dir.join(default_cdylib_filename(&lib_opts.module_stem)),
        };

        let header_src = artifacts.header_path.as_ref().ok_or_else(|| {
            vec![Diagnostic::unsupported(
                "`--unit cdylib` failed to generate contract header",
            )]
        })?;
        let header_path = out_dir.join(format!("{}.h", lib_opts.module_stem));
        fs::copy(header_src, &header_path)
            .map_err(|e| vec![Diagnostic::unsupported(format!("write cdylib header: {e}"))])?;

        let runtime_header_path = if let Some(rt_src) = &artifacts.runtime_header_path {
            let dst = out_dir.join("ril_core_rt.h");
            fs::copy(rt_src, &dst)
                .map_err(|e| vec![Diagnostic::unsupported(format!("write ril_core_rt.h: {e}"))])?;
            Some(dst)
        } else {
            None
        };

        let rili_path = out_dir.join(format!("{}.rili", lib_opts.module_stem));
        fs::write(&rili_path, &rili_bytes)
            .map_err(|e| vec![Diagnostic::unsupported(format!("write cdylib .rili: {e}"))])?;

        let mut vendor_objs = Vec::with_capacity(artifacts.staged_vendor.len());
        for (idx, unit) in artifacts.staged_vendor.iter().enumerate() {
            let obj = work_dir.path().join(format!("vendor_{idx}.o"));
            let mut vcmd = Command::new(&cc);
            vcmd.arg(if release { "-O2" } else { "-O0" })
                .arg("-c")
                .arg("-I")
                .arg(work_dir.path());
            if !cfg!(target_os = "windows") {
                vcmd.arg("-fPIC").arg("-fvisibility=hidden");
            }
            for inc in &unit.include_dirs {
                vcmd.arg("-I").arg(inc);
            }
            for def in &unit.defines {
                vcmd.arg(format!("-D{def}"));
            }
            vcmd.args(&unit.cflags);
            vcmd.arg(&unit.source).arg("-o").arg(&obj);
            let vout = vcmd.output().map_err(|e| {
                vec![Diagnostic::unsupported(format!(
                    "failed to spawn C compiler `{cc}`: {e}"
                ))]
            })?;
            if !vout.status.success() {
                return Err(vec![Diagnostic::unsupported(format!(
                    "C compiler `{cc}` failed compiling vendor `{}`:\n{}",
                    unit.source.display(),
                    String::from_utf8_lossy(&vout.stderr)
                ))]);
            }
            vendor_objs.push(obj);
        }

        let mut cmd = Command::new(&cc);
        cmd.arg("-std=c11").arg(if release { "-O2" } else { "-O0" });
        if !cfg!(target_os = "windows") {
            cmd.arg("-fPIC");
        }
        if cfg!(target_os = "macos") {
            cmd.arg("-dynamiclib");
        } else {
            cmd.arg("-shared");
        }
        cmd.arg("-I").arg(work_dir.path());
        if let Some(src_dir) = source_dir {
            cmd.arg("-I").arg(src_dir);
        }
        for unit in &artifacts.staged_vendor {
            for inc in &unit.include_dirs {
                cmd.arg("-I").arg(inc);
            }
        }
        cmd.args(extra_cflags);
        cmd.arg(&artifacts.c_path);
        for ffi_c in &artifacts.ffi_c_paths {
            cmd.arg(ffi_c);
        }
        for obj in &vendor_objs {
            cmd.arg(obj);
        }
        cmd.arg("-o").arg(&dylib_path);
        if !cfg!(target_os = "windows") {
            cmd.arg("-lm");
            if !options.freestanding {
                cmd.arg("-lpthread");
            }
        }
        for lib in &artifacts.ffi_libs {
            cmd.arg(format!("-l{lib}"));
        }
        cmd.args(extra_ldflags);

        let out = cmd.output().map_err(|e| {
            vec![Diagnostic::unsupported(format!(
                "failed to spawn C compiler `{cc}`: {e}"
            ))]
        })?;
        if !out.status.success() {
            let stderr = String::from_utf8_lossy(&out.stderr);
            return Err(vec![Diagnostic::unsupported(format!(
                "C compiler `{cc}` failed building cdylib:\n{stderr}"
            ))]);
        }

        Ok(CdylibArtifacts {
            dylib_path,
            header_path,
            rili_path,
            runtime_header_path,
        })
    }

    /// Compiles a `--target c` executable to a temporary binary via the host C11 compiler and runs it.
    pub fn execute_c(
        &self,
        package: &VirtualPackage,
        source_dir: Option<&Path>,
        cc_override: Option<&str>,
        args: &[String],
        release: bool,
    ) -> Result<ExecOutput, Vec<Diagnostic>> {
        let dir = tempfile::tempdir()
            .map_err(|e| vec![Diagnostic::unsupported(format!("tempdir: {e}"))])?;
        let bin = dir
            .path()
            .join(format!("ril_c_prog{}", std::env::consts::EXE_SUFFIX));
        let opts = CEmitOptions {
            is_executable: true,
            emit_header: false,
            inline_runtime: true,
            freestanding: false,
            module_stem: "main".to_owned(),
        };
        self.compile_c_binary(
            package,
            &bin,
            source_dir,
            &opts,
            cc_override,
            &[],
            &[],
            release,
        )?;
        let out = Command::new(&bin).args(args).output().map_err(|e| {
            vec![Diagnostic::unsupported(format!(
                "run compiled C binary: {e}"
            ))]
        })?;
        Ok(ExecOutput {
            status: out.status,
            stdout: out.stdout,
            stderr: out.stderr,
        })
    }
}
