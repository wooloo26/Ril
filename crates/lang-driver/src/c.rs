//! Portable C11 zero-GC target compilation, artifact emission, C compiler invocation, and execution.

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

use lang_cgen_c::{CEmitOptions, COutput, emit};
use lang_mir as mir;
use lang_pkg::{ExecOutput, Unit, VirtualPackage};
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
    /// Compiles a zero-GC `VirtualPackage` (targeting `c`) to C11 source and optional headers in memory.
    pub fn compile_c(
        &self,
        package: &VirtualPackage,
        options: &CEmitOptions,
    ) -> Result<COutput, Vec<Diagnostic>> {
        if let Err(msg) = package.target.validate_runtime(package.runtime) {
            return Err(vec![Diagnostic::unsupported(msg)]);
        }
        let (typed, _, _, _) = self.analyze_arc(package)?;
        let mut mir_prog = match package.unit {
            Unit::Lib => mir::lower_library_with_options(&typed, self.options().lower_options())
                .map_err(|e| vec![e])?,
            Unit::Bin | Unit::Snippet => {
                mir::lower_with_options(&typed, self.options().lower_options())
                    .map_err(|e| vec![e])?
            }
        };
        mir_prog.runtime = package.runtime;
        emit(&mir_prog, options).map_err(|e| vec![e])
    }

    /// Emits generated C11 `.c`, `.h`, `ril_nogc_rt.h`, and `*.decl.h` files into `out_dir`.
    pub fn build_c_to_dir(
        &self,
        package: &VirtualPackage,
        out_dir: &Path,
        source_dir: Option<&Path>,
        options: &CEmitOptions,
    ) -> Result<CBuildArtifacts, Vec<Diagnostic>> {
        let output = self.compile_c(package, options)?;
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
            let p = out_dir.join("ril_nogc_rt.h");
            fs::write(&p, rt_h)
                .map_err(|e| vec![Diagnostic::unsupported(format!("write ril_nogc_rt.h: {e}"))])?;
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

        let needed_ffi_names: std::collections::BTreeSet<String> = output
            .decl_headers
            .iter()
            .filter_map(|(name, _)| name.strip_suffix(".decl.h").map(|s| format!("{s}.ffi.c")))
            .collect();
        let mut ffi_c_paths = Vec::new();
        if !needed_ffi_names.is_empty()
            && let Some(src_dir) = source_dir
            && let Ok(entries) = fs::read_dir(src_dir)
        {
            for entry in entries.flatten() {
                let p = entry.path();
                if let Some(fname) = p.file_name().and_then(|n| n.to_str())
                    && needed_ffi_names.contains(fname)
                {
                    let dst = out_dir.join(fname);
                    if dst != p {
                        let _ = fs::copy(&p, &dst);
                    }
                    ffi_c_paths.push(dst);
                }
            }
        }
        ffi_c_paths.sort();

        Ok(CBuildArtifacts {
            c_path,
            header_path,
            runtime_header_path,
            decl_header_paths,
            ffi_c_paths,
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

        let mut cmd = Command::new(&cc);
        cmd.arg("-std=c11")
            .arg(if release { "-O2" } else { "-O0" })
            .arg("-I")
            .arg(work_dir.path());
        if let Some(src_dir) = source_dir {
            cmd.arg("-I").arg(src_dir);
        }
        cmd.args(extra_cflags);
        cmd.arg(&artifacts.c_path);
        for ffi_c in &artifacts.ffi_c_paths {
            cmd.arg(ffi_c);
        }
        cmd.arg("-o").arg(output_bin);
        if !cfg!(target_os = "windows") {
            cmd.arg("-lm");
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
