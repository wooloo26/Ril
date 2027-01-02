//! JavaScript target compilation, artifact emission, and Node.js execution helpers.

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

use lang_cgen_js::{JsEmitOptions, JsOutput, emit};
use lang_mir as mir;
use lang_session::{ExecOutput, Unit, VirtualPackage};
use lang_source::diag::Diagnostic;

use crate::Compiler;

/// Paths written to disk by `Compiler::build_js_to_dir`.
#[derive(Clone, Debug)]
pub struct JsBuildArtifacts {
    pub js_path: PathBuf,
    pub map_path: Option<PathBuf>,
    pub dts_path: Option<PathBuf>,
    pub contract_paths: Vec<PathBuf>,
}

pub(crate) fn find_node() -> Option<(String, bool)> {
    if Command::new("node")
        .arg("-v")
        .output()
        .is_ok_and(|o| o.status.success())
    {
        return Some(("node".to_owned(), false));
    }
    let wsl_node = "/mnt/c/nvm4w/nodejs/node.exe";
    if Path::new(wsl_node).exists() {
        return Some((wsl_node.to_owned(), true));
    }
    None
}

pub(crate) fn to_node_path(path: &Path, use_wslpath: bool) -> String {
    if !use_wslpath {
        return path.to_string_lossy().into_owned();
    }
    Command::new("wslpath")
        .arg("-w")
        .arg(path)
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_owned())
        .unwrap_or_else(|| path.to_string_lossy().into_owned())
}

impl Compiler {
    /// Compiles a `VirtualPackage` (targeting `js/node` or `js/browser`) to JS ESM, Source Map,
    /// `.d.ts`, and `*.decl.d.ts` in memory.
    pub fn compile_js(
        &self,
        package: &VirtualPackage,
        options: &JsEmitOptions,
    ) -> Result<JsOutput, Vec<Diagnostic>> {
        let (typed, analysis, _, _) = self.analyze_arc(package)?;
        let lower_opts = self.lower_options_for(package.no, &analysis);
        let mir_prog = match package.unit {
            Unit::Lib => {
                mir::lower_library_with_options(&typed, lower_opts).map_err(|e| vec![e])?
            }
            Unit::Cdylib => {
                return Err(vec![Diagnostic::unsupported(
                    "`--unit cdylib` produces native C11 shared libraries; use `--unit lib` with `--emit-interface` for JS targets",
                )]);
            }
            Unit::Bin | Unit::Snippet => {
                mir::lower_with_options(&typed, lower_opts).map_err(|e| vec![e])?
            }
        };
        emit(&mir_prog, options).map_err(|e| vec![e])
    }

    /// Emits compiled JS artifacts into `out_dir`, creating directories as needed.
    /// Also copies companion `*.ffi.js` / `*.ffi.mjs` files from `source_dir` if present.
    pub fn build_js_to_dir(
        &self,
        package: &VirtualPackage,
        out_dir: &Path,
        source_dir: Option<&Path>,
        options: &JsEmitOptions,
    ) -> Result<JsBuildArtifacts, Vec<Diagnostic>> {
        let output = self.compile_js(package, options)?;
        fs::create_dir_all(out_dir)
            .map_err(|e| vec![Diagnostic::unsupported(format!("create out_dir: {e}"))])?;

        let js_path = out_dir.join(&options.output_file_name);
        fs::write(&js_path, &output.js)
            .map_err(|e| vec![Diagnostic::unsupported(format!("write js: {e}"))])?;

        let map_path = if let Some(map_json) = &output.source_map {
            let p = out_dir.join(format!("{}.map", options.output_file_name));
            fs::write(&p, map_json)
                .map_err(|e| vec![Diagnostic::unsupported(format!("write source map: {e}"))])?;
            Some(p)
        } else {
            None
        };

        let dts_path = if let Some(dts) = &output.dts {
            let stem = Path::new(&options.output_file_name)
                .file_stem()
                .and_then(|s| s.to_str())
                .unwrap_or("index");
            let p = out_dir.join(format!("{stem}.d.ts"));
            fs::write(&p, dts)
                .map_err(|e| vec![Diagnostic::unsupported(format!("write d.ts: {e}"))])?;
            Some(p)
        } else {
            None
        };

        let mut contract_paths = Vec::with_capacity(output.ffi_contracts.len());
        for (name, content) in &output.ffi_contracts {
            let p = out_dir.join(name);
            fs::write(&p, content)
                .map_err(|e| vec![Diagnostic::unsupported(format!("write contract: {e}"))])?;
            contract_paths.push(p);
        }

        // Copy companion `*.ffi.js` / `*.ffi.mjs` files alongside emitted JS when present
        if let Some(src_dir) = source_dir
            && let Ok(entries) = fs::read_dir(src_dir)
        {
            for entry in entries.flatten() {
                let p = entry.path();
                if let Some(fname) = p.file_name().and_then(|n| n.to_str())
                    && (fname.ends_with(".ffi.js") || fname.ends_with(".ffi.mjs"))
                {
                    let dst = out_dir.join(fname);
                    if dst != p {
                        let _ = fs::copy(&p, &dst);
                    }
                }
            }
        }

        Ok(JsBuildArtifacts {
            js_path,
            map_path,
            dts_path,
            contract_paths,
        })
    }

    /// Compiles a JS-targeted executable package with inlined runtime and executes it on Node.js.
    pub fn execute_js(
        &self,
        package: &VirtualPackage,
        source_dir: Option<&Path>,
        args: &[String],
    ) -> Result<ExecOutput, Vec<Diagnostic>> {
        let Some((node_bin, use_wslpath)) = find_node() else {
            return Err(vec![Diagnostic::unsupported(
                "Node.js runtime (`node`) is required to run JS targets",
            )]);
        };
        let dir = tempfile::tempdir()
            .map_err(|e| vec![Diagnostic::unsupported(format!("tempdir: {e}"))])?;
        let opts = JsEmitOptions {
            emit_source_map: true,
            emit_dts: false,
            inline_runtime: true,
            is_executable: true,
            output_file_name: "main.mjs".to_owned(),
            ffi_module_base: None,
            test_batch: false,
        };
        let built = self.build_js_to_dir(package, dir.path(), source_dir, &opts)?;
        let node_entry = to_node_path(&built.js_path, use_wslpath);
        let out = Command::new(node_bin)
            .arg(node_entry)
            .args(args)
            .output()
            .map_err(|e| vec![Diagnostic::unsupported(format!("spawn node: {e}"))])?;
        Ok(ExecOutput {
            status: out.status,
            stdout: out.stdout,
            stderr: out.stderr,
        })
    }
}
