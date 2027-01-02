//! Python 3 target compilation, artifact emission, and `python3` execution helpers.

use std::{
    collections::BTreeSet,
    fs,
    path::{Path, PathBuf},
    process::Command,
};

use lang_cgen_py::{PyEmitOptions, PyOutput, emit};
use lang_mir as mir;
use lang_session::{ExecOutput, Unit, VirtualPackage};
use lang_source::diag::Diagnostic;

use crate::Compiler;

/// Paths written to disk by `Compiler::build_py_to_dir`.
#[derive(Clone, Debug)]
pub struct PyBuildArtifacts {
    pub py_path: PathBuf,
    pub pyi_path: Option<PathBuf>,
    pub contract_paths: Vec<PathBuf>,
}

pub(crate) fn find_python() -> Option<String> {
    for bin in ["python3", "python"] {
        if Command::new(bin)
            .arg("--version")
            .output()
            .is_ok_and(|o| o.status.success())
        {
            return Some(bin.to_owned());
        }
    }
    None
}

impl Compiler {
    /// Compiles a `VirtualPackage` targeting `py` to Python 3.12+, optional `.pyi`, and `*.decl.pyi`.
    pub fn compile_py(
        &self,
        package: &VirtualPackage,
        options: &PyEmitOptions,
    ) -> Result<PyOutput, Vec<Diagnostic>> {
        let (typed, analysis, _, _) = self.analyze_arc(package)?;
        let lower_opts = self.lower_options_for(package.no, &analysis);
        let mir_prog = match package.unit {
            Unit::Lib => {
                mir::lower_library_with_options(&typed, lower_opts).map_err(|e| vec![e])?
            }
            Unit::Cdylib => {
                return Err(vec![Diagnostic::unsupported(
                    "`--unit cdylib` produces native C11 shared libraries; use `--unit lib` with `--emit-interface` for Python targets",
                )]);
            }
            Unit::Bin | Unit::Snippet => {
                mir::lower_with_options(&typed, lower_opts).map_err(|e| vec![e])?
            }
        };
        emit(&mir_prog, options).map_err(|e| vec![e])
    }

    /// Emits compiled Python artifacts into `out_dir`, creating directories as needed.
    /// Copies active companion `*.ffi.py` files matching lowered `*.decl.pyi` stems from `source_dir`.
    pub fn build_py_to_dir(
        &self,
        package: &VirtualPackage,
        out_dir: &Path,
        source_dir: Option<&Path>,
        options: &PyEmitOptions,
    ) -> Result<PyBuildArtifacts, Vec<Diagnostic>> {
        let output = self.compile_py(package, options)?;
        fs::create_dir_all(out_dir)
            .map_err(|e| vec![Diagnostic::unsupported(format!("create out_dir: {e}"))])?;

        let py_path = out_dir.join(&options.output_file_name);
        fs::write(&py_path, &output.py)
            .map_err(|e| vec![Diagnostic::unsupported(format!("write py: {e}"))])?;

        let pyi_path = if let Some(pyi) = &output.pyi {
            let stem = Path::new(&options.output_file_name)
                .file_stem()
                .and_then(|s| s.to_str())
                .unwrap_or("main");
            let p = out_dir.join(format!("{stem}.pyi"));
            fs::write(&p, pyi)
                .map_err(|e| vec![Diagnostic::unsupported(format!("write pyi: {e}"))])?;
            Some(p)
        } else {
            None
        };

        let mut contract_paths = Vec::with_capacity(output.ffi_contracts.len());
        let mut needed_ffi_files: BTreeSet<String> = BTreeSet::new();
        for (name, content) in &output.ffi_contracts {
            let p = out_dir.join(name);
            fs::write(&p, content)
                .map_err(|e| vec![Diagnostic::unsupported(format!("write pyi contract: {e}"))])?;
            contract_paths.push(p);
            if let Some(stem) = name.strip_suffix(".decl.pyi") {
                needed_ffi_files.insert(format!("{stem}.ffi.py"));
            }
        }

        if let Some(src_dir) = source_dir
            && !needed_ffi_files.is_empty()
            && let Ok(entries) = fs::read_dir(src_dir)
        {
            for entry in entries.flatten() {
                let p = entry.path();
                if let Some(fname) = p.file_name().and_then(|n| n.to_str())
                    && needed_ffi_files.contains(fname)
                {
                    let dst = out_dir.join(fname);
                    if dst != p {
                        let _ = fs::copy(&p, &dst);
                    }
                }
            }
        }

        Ok(PyBuildArtifacts {
            py_path,
            pyi_path,
            contract_paths,
        })
    }

    /// Compiles a `py`-targeted executable package and executes it with `python3`.
    pub fn execute_py(
        &self,
        package: &VirtualPackage,
        source_dir: Option<&Path>,
        args: &[String],
    ) -> Result<ExecOutput, Vec<Diagnostic>> {
        let Some(py_bin) = find_python() else {
            return Err(vec![Diagnostic::unsupported(
                "Python 3 runtime (`python3`) is required to run `--target py`",
            )]);
        };
        let dir = tempfile::tempdir()
            .map_err(|e| vec![Diagnostic::unsupported(format!("tempdir: {e}"))])?;
        let opts = PyEmitOptions {
            emit_pyi: false,
            is_executable: true,
            output_file_name: "main.py".to_owned(),
            test_batch: false,
        };
        let built = self.build_py_to_dir(package, dir.path(), source_dir, &opts)?;
        let out = Command::new(py_bin)
            .arg(&built.py_path)
            .args(args)
            .output()
            .map_err(|e| vec![Diagnostic::unsupported(format!("spawn python3: {e}"))])?;
        Ok(ExecOutput {
            status: out.status,
            stdout: out.stdout,
            stderr: out.stderr,
        })
    }
}
