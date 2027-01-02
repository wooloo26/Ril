use std::{
    io::Write as _,
    path::{Path, PathBuf},
    process::{Command, ExitCode},
    time::Instant,
};

use clap::Args;
use lang_driver::{
    CEmitOptions, JsEmitOptions, NativeLinkOptions, PyEmitOptions, find_manifest_for, infer_unit,
    load_package,
};
use lang_session::Unit;
use lang_source::target::{CompileTarget, NoProfile};

use crate::common::{
    Backend, IrFormat, MessageFormat, WorkspaceFlags, compiler_for, exit, parse_opt_level,
    render_compile_errors, resolve_incremental_dir, resolve_package_targets, run_watch_loop,
    same_file,
};

const BUILD_AFTER_LONG_HELP: &str = "\
Targets & outputs:
  native                  Cranelift AOT binary, object, static lib, or cdylib (`.h` + `.rili`)
  c                       Strict C11 + `ril_core_rt.h` (excludes `gc` by default; `--freestanding` for embedded)
  js/node, js/browser     ESM `.mjs`, source maps, and `.d.ts`
  py                      Python 3.12+ modules and `.pyi` stubs

See `ril help targets` for FFI companion files and shared export rules,
`ril target --help` for `--triple` cross-compilation tool search order,
and `ril help manifest` for `[target.*]` settings in `ril.toml`.";

#[derive(Args)]
#[command(after_long_help = BUILD_AFTER_LONG_HELP)]
pub(crate) struct BuildArgs {
    /// Package directory or `.ril` entry file (defaults to `.`)
    pub(crate) path: Option<PathBuf>,
    /// Build all workspace members defined in `ril.toml`
    #[arg(long)]
    pub(crate) workspace: bool,
    /// Build specific workspace member package(s) by name
    #[arg(short = 'p', long = "package", value_name = "PKG")]
    pub(crate) packages: Vec<String>,
    /// Output binary or artifact path
    #[arg(short, long)]
    pub(crate) output: Option<PathBuf>,
    /// Compilation target backend
    #[arg(long, value_name = "native|c|js/node|js/browser|py")]
    pub(crate) target: Option<String>,
    /// Enforce forbidden behavior/effect atoms on entry points or exports
    #[arg(long = "no", value_name = super::NO_ATOMS)]
    pub(crate) no: Vec<String>,
    /// 64-bit native cross-compilation target triple (see `ril target --help`)
    #[arg(long, value_name = "TRIPLE")]
    pub(crate) triple: Option<String>,
    /// Compilation unit kind (`bin`, `lib`, `cdylib`)
    #[arg(long)]
    pub(crate) unit: Option<Unit>,
    /// Directory for emitted build artifacts
    #[arg(long, value_name = "DIR")]
    pub(crate) out_dir: Option<PathBuf>,
    /// Also compile emitted C11 output into a host executable
    #[arg(long)]
    pub(crate) emit_bin: bool,
    /// Emit an object file instead of linking an executable
    #[arg(long)]
    pub(crate) emit_obj: bool,
    /// Override C compiler for `--target c` or C FFI bundles
    #[arg(long, value_name = "CC")]
    pub(crate) cc: Option<String>,
    /// Override linker for native linking
    #[arg(long, value_name = "LINKER")]
    pub(crate) linker: Option<String>,
    /// Target sysroot directory for native cross-linking
    #[arg(long, value_name = "DIR")]
    pub(crate) sysroot: Option<PathBuf>,
    /// Directory containing prebuilt native runtime archives (`liblrt.a`, `liblrt_core.a`)
    #[arg(long, value_name = "DIR")]
    pub(crate) rt_dir: Option<PathBuf>,
    /// Omit JS source maps when building for JS targets
    #[arg(long)]
    pub(crate) no_source_map: bool,
    /// Omit `.d.ts` type declarations when building for JS targets
    #[arg(long)]
    pub(crate) no_emit_dts: bool,
    /// Inline runtime support into emitted C/JS/Python output
    #[arg(long)]
    pub(crate) inline_runtime: bool,
    /// Emit freestanding C11 without OS headers (for embedded targets)
    #[arg(long)]
    pub(crate) freestanding: bool,
    /// Check and lower through codegen without writing output files
    #[arg(long)]
    pub(crate) no_emit: bool,
    /// Extra object file or library to link into native outputs
    #[arg(long, value_name = "OBJECT_OR_LIBRARY")]
    pub(crate) link: Vec<PathBuf>,
    /// Enable stack-promotion optimization pass
    #[arg(long)]
    pub(crate) opt_stack_promote: bool,
    /// Build with speed optimizations (`-O 2` + stack promotion)
    #[arg(long)]
    pub(crate) release: bool,
    /// Optimization level (`0` none, `1`/`2` speed, `s` size)
    #[arg(short = 'O', value_name = "0|1|2|s")]
    pub(crate) opt: Option<String>,
    /// Number of parallel codegen units for native builds
    #[arg(long, default_value_t = 1)]
    pub(crate) cgus: usize,
    /// Enable or override the incremental cache directory (defaults to `target/ril-cache`)
    #[arg(long, num_args = 0..=1, default_missing_value = ".ril-cache", value_name = "CACHE_DIR")]
    pub(crate) incremental: Option<PathBuf>,
    /// Bypass the incremental analysis cache
    #[arg(long, conflicts_with = "incremental")]
    pub(crate) no_incremental: bool,
    /// Print build stage timings
    #[arg(long)]
    pub(crate) timings: bool,
    /// Rebuild automatically when source files change
    #[arg(long)]
    pub(crate) watch: bool,
}

#[derive(Args)]
pub(crate) struct RunArgs {
    /// Package directory or `.ril` entry file to execute
    pub(crate) path: PathBuf,
    /// Target backend to run on
    #[arg(long, value_name = "native|c|js/node|js/browser|py")]
    pub(crate) target: Option<String>,
    /// Enforce forbidden behavior/effect atoms on entry points
    #[arg(long = "no", value_name = super::NO_ATOMS)]
    pub(crate) no: Vec<String>,
    /// Override C compiler when running with `--target c` or C FFI
    #[arg(long, value_name = "CC")]
    pub(crate) cc: Option<String>,
    /// Override linker for native AOT execution
    #[arg(long, value_name = "LINKER")]
    pub(crate) linker: Option<String>,
    /// Target sysroot directory for native AOT linking
    #[arg(long, value_name = "DIR")]
    pub(crate) sysroot: Option<PathBuf>,
    /// Directory containing prebuilt native runtime archives
    #[arg(long, value_name = "DIR")]
    pub(crate) rt_dir: Option<PathBuf>,
    /// Native execution backend (`jit` or `aot`)
    #[arg(long, value_enum, default_value = "jit")]
    pub(crate) backend: Backend,
    /// Extra object file or library to link
    #[arg(long, value_name = "OBJECT_OR_LIBRARY")]
    pub(crate) link: Vec<PathBuf>,
    /// Enable stack-promotion optimization pass
    #[arg(long)]
    pub(crate) opt_stack_promote: bool,
    /// Run with speed optimizations (`-O 2` + stack promotion)
    #[arg(long)]
    pub(crate) release: bool,
    /// Optimization level (`0` none, `1`/`2` speed, `s` size)
    #[arg(short = 'O', value_name = "0|1|2|s")]
    pub(crate) opt: Option<String>,
    /// Enable or override the incremental cache directory
    #[arg(long, num_args = 0..=1, default_missing_value = ".ril-cache", value_name = "CACHE_DIR")]
    pub(crate) incremental: Option<PathBuf>,
    /// Bypass the incremental analysis cache
    #[arg(long, conflicts_with = "incremental")]
    pub(crate) no_incremental: bool,
    /// Arguments passed through to the executed Ril program after `--`
    #[arg(last = true)]
    pub(crate) args: Vec<String>,
}

#[derive(Args)]
pub(crate) struct EmitIrArgs {
    /// Package directory or `.ril` source file
    pub(crate) path: PathBuf,
    /// Compilation unit kind (`bin`, `lib`, `cdylib`)
    #[arg(long)]
    pub(crate) unit: Option<Unit>,
    /// IR format to print (`mir`, `clif`, or `horn`)
    #[arg(long, value_enum, default_value = "mir")]
    pub(crate) format: IrFormat,
    /// Enable stack-promotion optimization before emitting IR
    #[arg(long)]
    pub(crate) opt_stack_promote: bool,
    /// Optimize with speed settings before emitting IR
    #[arg(long)]
    pub(crate) release: bool,
    /// Optimization level (`0` none, `1`/`2` speed, `s` size)
    #[arg(short = 'O', value_name = "0|1|2|s")]
    pub(crate) opt: Option<String>,
    /// Enable or override the incremental cache directory
    #[arg(long, num_args = 0..=1, default_missing_value = ".ril-cache", value_name = "CACHE_DIR")]
    pub(crate) incremental: Option<PathBuf>,
    /// Bypass the incremental analysis cache
    #[arg(long, conflicts_with = "incremental")]
    pub(crate) no_incremental: bool,
}

fn parse_target_flag(raw: Option<&str>) -> Result<Option<CompileTarget>, String> {
    raw.map(str::parse::<CompileTarget>).transpose()
}

fn parse_no_flags(raw: &[String]) -> Result<NoProfile, String> {
    let mut out = NoProfile::NONE;
    for entry in raw {
        out = out.union(NoProfile::parse_csv(entry)?);
    }
    Ok(out)
}

pub(crate) fn run_build(args: BuildArgs) -> Result<ExitCode, String> {
    let target_override = parse_target_flag(args.target.as_deref())?;
    let no_override = parse_no_flags(&args.no)?;
    let (opt_level, default_promote) = parse_opt_level(args.release, args.opt.as_deref())?;
    let targets = resolve_package_targets(
        args.path.clone(),
        WorkspaceFlags {
            workspace: args.workspace,
            packages: args.packages.clone(),
        },
    )?;
    let multi_member = targets.len() > 1;
    if multi_member {
        if args.output.is_some() {
            return Err(
                "`--output` cannot be used when building multiple workspace members".into(),
            );
        }
        if args.unit.is_some() {
            return Err("`--unit` cannot be used when building multiple workspace members".into());
        }
    }
    let cache_anchor = targets
        .first()
        .map_or_else(|| Path::new("."), PathBuf::as_path);
    let cache_dir =
        resolve_incremental_dir(args.incremental.clone(), args.no_incremental, cache_anchor);
    let compiler = compiler_for(
        args.opt_stack_promote || default_promote,
        opt_level,
        cache_dir,
    );
    let build_one = |target_path: &Path| -> Result<ExitCode, String> {
        let t0 = Instant::now();
        let unit = args.unit.unwrap_or_else(|| infer_unit(target_path));
        let mut package = load_package(target_path, unit)?;
        if let Some(t) = target_override {
            package.target = t;
            package.no = package.no.union(t.default_no());
        } else if unit == Unit::Cdylib {
            package.target = CompileTarget::C;
            package.no = package.no.union(NoProfile::NOGC);
        }
        package.no = package.no.union(no_override);
        if let Some(ref triple) = args.triple {
            lang_source::target::parse_triple_os_arch(triple)?;
            package.triple = Some(triple.clone());
        }
        package.target.validate_no(package.no)?;
        if unit == Unit::Cdylib && !package.target.is_c() && package.target != CompileTarget::Native
        {
            return Err(
                "`--unit cdylib` emits a C11 ABI shared library; use `--target c` or `--target native`. For JS/Python modules, use `--unit lib` with `ril check --emit-interface`."
                    .into(),
            );
        }
        let manifest_info = find_manifest_for(target_path);
        let manifest_dir = manifest_info.as_ref().map(|(d, _)| d.clone());
        let manifest_ref = manifest_info.as_ref().map(|(_, m)| m);
        let pkg_stem = args
            .output
            .as_ref()
            .and_then(|p| p.file_stem())
            .and_then(|s| s.to_str())
            .map(str::to_owned)
            .or_else(|| {
                if target_path.is_dir() {
                    manifest_ref.and_then(|m| m.name.clone())
                } else {
                    None
                }
            })
            .or_else(|| {
                target_path
                    .file_stem()
                    .and_then(|s| s.to_str())
                    .map(str::to_owned)
            })
            .unwrap_or_else(|| "main".to_owned());

        let resolve_out_dir = |manifest_out: Option<PathBuf>| -> PathBuf {
            if let Some(ref cli_dir) = args.out_dir {
                return if multi_member {
                    cli_dir.join(&pkg_stem)
                } else {
                    cli_dir.clone()
                };
            }
            if let Some(rel) = manifest_out {
                return if rel.is_absolute() {
                    rel
                } else if let Some(ref mdir) = manifest_dir {
                    mdir.join(rel)
                } else {
                    rel
                };
            }
            if let Some(parent) = args
                .output
                .as_ref()
                .and_then(|p| p.parent().map(Path::to_path_buf))
                .filter(|p| !p.as_os_str().is_empty())
            {
                return parent;
            }
            if target_path.is_dir() {
                target_path.join("dist")
            } else {
                PathBuf::from("dist")
            }
        };

        let t_load = t0.elapsed();
        let t1 = Instant::now();

        if package.target.is_c() {
            if args.no_emit {
                let checked = compiler.check(&package, lang_session::Stage::Access);
                if !checked.result.diagnostics.is_empty() {
                    return render_compile_errors(
                        &checked.result.diagnostics,
                        &compiler,
                        &package,
                        MessageFormat::Human,
                    );
                }
                return Ok(ExitCode::SUCCESS);
            }
            let manifest_cfg = manifest_ref
                .and_then(|m| m.c_target.clone())
                .unwrap_or_default();
            let opts = CEmitOptions {
                is_executable: !package.unit.is_library(),
                emit_header: manifest_cfg.emit_header.unwrap_or(true),
                inline_runtime: args.inline_runtime || manifest_cfg.inline_runtime.unwrap_or(false),
                freestanding: args.freestanding || manifest_cfg.freestanding.unwrap_or(false),
                module_stem: pkg_stem.clone(),
            };
            let source_dir = if target_path.is_file() {
                target_path.parent()
            } else {
                Some(target_path)
            };
            let emit_bin = args.emit_bin || manifest_cfg.emit_bin.unwrap_or(false);
            let out_dir = resolve_out_dir(manifest_cfg.out_dir);
            if package.unit == Unit::Cdylib {
                if let Some(ref out_p) = args.output
                    && same_file(target_path, out_p)
                {
                    return Err("output would overwrite the source file".into());
                }
                let cc = args.cc.as_deref().or(manifest_cfg.cc.as_deref());
                let is_opt = args.release || !matches!(opt_level, lang_driver::OptLevel::None);
                if let Err(diags) = compiler.compile_c_cdylib(
                    &package,
                    &out_dir,
                    args.output.as_deref(),
                    source_dir,
                    &opts,
                    cc,
                    &manifest_cfg.cflags,
                    &manifest_cfg.ldflags,
                    is_opt,
                ) {
                    return render_compile_errors(
                        &diags,
                        &compiler,
                        &package,
                        MessageFormat::Human,
                    );
                }
            } else if emit_bin {
                let output_bin = if let Some(ref explicit) = args.output {
                    explicit.clone()
                } else if target_path.is_dir() {
                    std::fs::create_dir_all(&out_dir)
                        .map_err(|err| format!("{}: {err}", out_dir.display()))?;
                    out_dir.join(format!("{pkg_stem}{}", std::env::consts::EXE_SUFFIX))
                } else {
                    target_path.with_extension(std::env::consts::EXE_EXTENSION)
                };
                if same_file(target_path, &output_bin) {
                    return Err("output would overwrite the source file".into());
                }
                let cc = args.cc.as_deref().or(manifest_cfg.cc.as_deref());
                let is_opt = args.release || !matches!(opt_level, lang_driver::OptLevel::None);
                if let Err(diags) = compiler.compile_c_binary(
                    &package,
                    &output_bin,
                    source_dir,
                    &opts,
                    cc,
                    &manifest_cfg.cflags,
                    &manifest_cfg.ldflags,
                    is_opt,
                ) {
                    return render_compile_errors(
                        &diags,
                        &compiler,
                        &package,
                        MessageFormat::Human,
                    );
                }
            } else if let Err(diags) =
                compiler.build_c_to_dir(&package, &out_dir, source_dir, &opts)
            {
                return render_compile_errors(&diags, &compiler, &package, MessageFormat::Human);
            }
            if args.timings {
                eprintln!(
                    "timings: load={:.2}ms build_c={:.2}ms total={:.2}ms (target=c)",
                    t_load.as_secs_f64() * 1000.0,
                    t1.elapsed().as_secs_f64() * 1000.0,
                    t0.elapsed().as_secs_f64() * 1000.0,
                );
            }
            return Ok(ExitCode::SUCCESS);
        }

        if package.target.is_py() {
            if args.no_emit {
                let checked = compiler.check(&package, lang_session::Stage::Access);
                if !checked.result.diagnostics.is_empty() {
                    return render_compile_errors(
                        &checked.result.diagnostics,
                        &compiler,
                        &package,
                        MessageFormat::Human,
                    );
                }
                return Ok(ExitCode::SUCCESS);
            }
            let manifest_out = manifest_ref
                .and_then(|m| m.js_targets.get("py"))
                .and_then(|c| c.out_dir.clone());
            let out_dir = resolve_out_dir(manifest_out);
            let output_file_name = args
                .output
                .as_ref()
                .and_then(|p| p.file_name())
                .and_then(|n| n.to_str())
                .map(str::to_owned)
                .unwrap_or_else(|| format!("{pkg_stem}.py"));
            let opts = PyEmitOptions {
                emit_pyi: !args.no_emit_dts,
                is_executable: !package.unit.is_library(),
                output_file_name,
            };
            let source_dir = if target_path.is_file() {
                target_path.parent()
            } else {
                Some(target_path)
            };
            if let Err(diags) = compiler.build_py_to_dir(&package, &out_dir, source_dir, &opts) {
                return render_compile_errors(&diags, &compiler, &package, MessageFormat::Human);
            }
            if args.timings {
                eprintln!(
                    "timings: load={:.2}ms build_py={:.2}ms total={:.2}ms (target=py)",
                    t_load.as_secs_f64() * 1000.0,
                    t1.elapsed().as_secs_f64() * 1000.0,
                    t0.elapsed().as_secs_f64() * 1000.0,
                );
            }
            return Ok(ExitCode::SUCCESS);
        }

        if package.target.is_js() {
            if args.no_emit {
                let checked = compiler.check(&package, lang_session::Stage::Access);
                if !checked.result.diagnostics.is_empty() {
                    return render_compile_errors(
                        &checked.result.diagnostics,
                        &compiler,
                        &package,
                        MessageFormat::Human,
                    );
                }
                return Ok(ExitCode::SUCCESS);
            }
            let manifest_cfg = manifest_ref
                .and_then(|m| m.js_targets.get(package.target.as_str()).cloned())
                .unwrap_or_default();
            let out_dir = resolve_out_dir(manifest_cfg.out_dir);
            let output_file_name = args
                .output
                .as_ref()
                .and_then(|p| p.file_name())
                .and_then(|n| n.to_str())
                .map(str::to_owned)
                .unwrap_or_else(|| {
                    let stem = if target_path.is_dir() {
                        pkg_stem.as_str()
                    } else {
                        target_path
                            .file_stem()
                            .and_then(|s| s.to_str())
                            .unwrap_or("index")
                    };
                    format!("{stem}.mjs")
                });
            let opts = JsEmitOptions {
                emit_source_map: !args.no_source_map && manifest_cfg.source_map.unwrap_or(true),
                emit_dts: !args.no_emit_dts && manifest_cfg.emit_dts.unwrap_or(true),
                inline_runtime: args.inline_runtime || manifest_cfg.inline_runtime.unwrap_or(false),
                is_executable: !package.unit.is_library(),
                output_file_name,
                ffi_module_base: None,
            };
            let source_dir = if target_path.is_file() {
                target_path.parent()
            } else {
                Some(target_path)
            };
            if let Err(diags) = compiler.build_js_to_dir(&package, &out_dir, source_dir, &opts) {
                return render_compile_errors(&diags, &compiler, &package, MessageFormat::Human);
            }
            if args.timings {
                eprintln!(
                    "timings: load={:.2}ms build_js={:.2}ms total={:.2}ms (target={})",
                    t_load.as_secs_f64() * 1000.0,
                    t1.elapsed().as_secs_f64() * 1000.0,
                    t0.elapsed().as_secs_f64() * 1000.0,
                    package.target.as_str(),
                );
            }
            return Ok(ExitCode::SUCCESS);
        }

        let native_cfg = manifest_ref
            .and_then(|m| m.native_target.clone())
            .unwrap_or_default();
        let resolve_manifest_rel = |raw: Option<PathBuf>| -> Option<PathBuf> {
            raw.map(|p| {
                if p.is_absolute() {
                    p
                } else if let Some(ref mdir) = manifest_dir {
                    mdir.join(p)
                } else {
                    p
                }
            })
        };
        let effective_linker = args
            .linker
            .as_deref()
            .or(args.cc.as_deref())
            .or(native_cfg.linker.as_deref());
        let effective_sysroot = args
            .sysroot
            .clone()
            .or_else(|| resolve_manifest_rel(native_cfg.sysroot.clone()));
        let effective_rt_dir = args
            .rt_dir
            .clone()
            .or_else(|| resolve_manifest_rel(native_cfg.rt_dir.clone()));
        let native_link_opts = NativeLinkOptions {
            linker: effective_linker,
            sysroot: effective_sysroot.as_deref(),
            rt_dir: effective_rt_dir.as_deref(),
            ldflags: &native_cfg.ldflags,
        };

        if package.unit.is_library() && !args.emit_obj {
            if args.no_emit {
                let checked = compiler.check(&package, lang_session::Stage::Access);
                if !checked.result.diagnostics.is_empty() {
                    return render_compile_errors(
                        &checked.result.diagnostics,
                        &compiler,
                        &package,
                        MessageFormat::Human,
                    );
                }
                return Ok(ExitCode::SUCCESS);
            }
            let out_dir = resolve_out_dir(None);
            if let Some(ref out_p) = args.output
                && same_file(target_path, out_p)
            {
                return Err("output would overwrite the source file".into());
            }
            let is_opt = args.release || !matches!(opt_level, lang_driver::OptLevel::None);
            if let Err(diags) = compiler.compile_native_library_with_options(
                &package,
                &out_dir,
                args.output.as_deref(),
                &pkg_stem,
                &args.link,
                &native_link_opts,
                is_opt,
            ) {
                return render_compile_errors(&diags, &compiler, &package, MessageFormat::Human);
            }
            return Ok(ExitCode::SUCCESS);
        }

        if args.no_emit {
            let checked = compiler.check(&package, lang_session::Stage::Access);
            if !checked.result.diagnostics.is_empty() {
                return render_compile_errors(
                    &checked.result.diagnostics,
                    &compiler,
                    &package,
                    MessageFormat::Human,
                );
            }
            return Ok(ExitCode::SUCCESS);
        }
        if args.emit_obj {
            let obj_out = if let Some(ref explicit) = args.output {
                explicit.clone()
            } else if target_path.is_dir() {
                let out_dir = resolve_out_dir(None);
                std::fs::create_dir_all(&out_dir)
                    .map_err(|err| format!("{}: {err}", out_dir.display()))?;
                out_dir.join(format!("{pkg_stem}.o"))
            } else {
                target_path.with_extension("o")
            };
            if same_file(target_path, &obj_out) {
                return Err("output would overwrite the source file".into());
            }
            match compiler.compile_object(&package) {
                Ok(bytes) => {
                    std::fs::write(&obj_out, &*bytes)
                        .map_err(|err| format!("{}: {err}", obj_out.display()))?;
                }
                Err(diags) => {
                    return render_compile_errors(
                        &diags,
                        &compiler,
                        &package,
                        MessageFormat::Human,
                    );
                }
            }
            return Ok(ExitCode::SUCCESS);
        }
        let output = if let Some(ref explicit) = args.output {
            explicit.clone()
        } else if target_path.is_dir() {
            let out_dir = resolve_out_dir(None);
            std::fs::create_dir_all(&out_dir)
                .map_err(|err| format!("{}: {err}", out_dir.display()))?;
            out_dir.join(format!("{pkg_stem}{}", std::env::consts::EXE_SUFFIX))
        } else {
            target_path.with_extension(std::env::consts::EXE_EXTENSION)
        };
        if same_file(target_path, &output) {
            return Err("output would overwrite the source file".into());
        }
        if let Err(diags) = compiler.compile_aot_with_options(
            &package,
            &output,
            &args.link,
            args.cgus,
            &native_link_opts,
        ) {
            return render_compile_errors(&diags, &compiler, &package, MessageFormat::Human);
        }
        if args.timings {
            eprintln!(
                "timings: load={:.2}ms build={:.2}ms total={:.2}ms (cgus={})",
                t_load.as_secs_f64() * 1000.0,
                t1.elapsed().as_secs_f64() * 1000.0,
                t0.elapsed().as_secs_f64() * 1000.0,
                args.cgus.max(1),
            );
        }
        Ok(ExitCode::SUCCESS)
    };
    let run_once = || -> Result<ExitCode, String> {
        let mut any_failed = false;
        for target_path in &targets {
            if build_one(target_path)? != ExitCode::SUCCESS {
                any_failed = true;
            }
        }
        Ok(if any_failed {
            ExitCode::FAILURE
        } else {
            ExitCode::SUCCESS
        })
    };
    if args.watch {
        let label = match targets.as_slice() {
            [single] => format!("build {}", single.display()),
            _ => format!("build ({} targets)", targets.len()),
        };
        run_watch_loop(&targets, &label, run_once)
    } else {
        run_once()
    }
}

pub(crate) fn run_exec(args: RunArgs) -> Result<ExitCode, String> {
    let target_override = parse_target_flag(args.target.as_deref())?;
    let no_override = parse_no_flags(&args.no)?;
    let (opt_level, default_promote) = parse_opt_level(args.release, args.opt.as_deref())?;
    let cache_dir = resolve_incremental_dir(args.incremental, args.no_incremental, &args.path);
    let compiler = compiler_for(
        args.opt_stack_promote || default_promote,
        opt_level,
        cache_dir,
    );
    let mut package = load_package(&args.path, Unit::Bin)?;
    if let Some(t) = target_override {
        package.target = t;
        package.no = package.no.union(t.default_no());
    }
    package.no = package.no.union(no_override);
    package.target.validate_no(package.no)?;
    if package.target.is_py() {
        let source_dir = if args.path.is_file() {
            args.path.parent()
        } else {
            Some(args.path.as_path())
        };
        let output = match compiler.execute_py(&package, source_dir, &args.args) {
            Ok(out) => out,
            Err(diags) => {
                return render_compile_errors(&diags, &compiler, &package, MessageFormat::Human);
            }
        };
        std::io::stdout()
            .write_all(&output.stdout)
            .map_err(|err| err.to_string())?;
        std::io::stderr()
            .write_all(&output.stderr)
            .map_err(|err| err.to_string())?;
        return Ok(exit(output.status));
    }
    if package.target.is_c() {
        let source_dir = if args.path.is_file() {
            args.path.parent()
        } else {
            Some(args.path.as_path())
        };
        let manifest_cc = find_manifest_for(&args.path).and_then(|(_, m)| m.c_target?.cc);
        let cc = args.cc.as_deref().or(manifest_cc.as_deref());
        let is_opt = args.release || !matches!(opt_level, lang_driver::OptLevel::None);
        let output = match compiler.execute_c(&package, source_dir, cc, &args.args, is_opt) {
            Ok(out) => out,
            Err(diags) => {
                return render_compile_errors(&diags, &compiler, &package, MessageFormat::Human);
            }
        };
        std::io::stdout()
            .write_all(&output.stdout)
            .map_err(|err| err.to_string())?;
        std::io::stderr()
            .write_all(&output.stderr)
            .map_err(|err| err.to_string())?;
        return Ok(exit(output.status));
    }
    if package.target.is_js() {
        let source_dir = if args.path.is_file() {
            args.path.parent()
        } else {
            Some(args.path.as_path())
        };
        let output = match compiler.execute_js(&package, source_dir, &args.args) {
            Ok(out) => out,
            Err(diags) => {
                return render_compile_errors(&diags, &compiler, &package, MessageFormat::Human);
            }
        };
        std::io::stdout()
            .write_all(&output.stdout)
            .map_err(|err| err.to_string())?;
        std::io::stderr()
            .write_all(&output.stderr)
            .map_err(|err| err.to_string())?;
        return Ok(exit(output.status));
    }
    if matches!(args.backend, Backend::Jit) && !args.link.is_empty() {
        return Err("select --backend aot to use --link".into());
    }
    match args.backend {
        Backend::Jit => {
            let argv = (!args.args.is_empty()).then_some(args.args.as_slice());
            let output = match compiler.execute_jit_with_args(&package, argv) {
                Ok(out) => out,
                Err(diags) => {
                    return render_compile_errors(
                        &diags,
                        &compiler,
                        &package,
                        MessageFormat::Human,
                    );
                }
            };
            std::io::stdout()
                .write_all(&output.stdout)
                .map_err(|err| err.to_string())?;
            std::io::stderr()
                .write_all(&output.stderr)
                .map_err(|err| err.to_string())?;
            Ok(exit(output.status))
        }
        Backend::Aot => {
            let dir = tempfile::tempdir().map_err(|err| err.to_string())?;
            let output = dir
                .path()
                .join(format!("program{}", std::env::consts::EXE_SUFFIX));
            if let Err(diags) = compiler.compile_aot_with_links(&package, &output, &args.link) {
                return render_compile_errors(&diags, &compiler, &package, MessageFormat::Human);
            }
            let status = Command::new(output)
                .args(&args.args)
                .status()
                .map_err(|err| err.to_string())?;
            Ok(exit(status))
        }
    }
}

pub(crate) fn run_emit_ir(args: EmitIrArgs) -> Result<ExitCode, String> {
    let (opt_level, default_promote) = parse_opt_level(args.release, args.opt.as_deref())?;
    let cache_dir = if args.no_incremental {
        None
    } else {
        args.incremental
    };
    let compiler = compiler_for(
        args.opt_stack_promote || default_promote,
        opt_level,
        cache_dir,
    );
    let unit = args.unit.unwrap_or_else(|| {
        if matches!(args.format, IrFormat::Horn) {
            Unit::Lib
        } else {
            infer_unit(&args.path)
        }
    });
    let package = load_package(&args.path, unit)?;
    let text = match args.format {
        IrFormat::Mir => match compiler.lower_arc(&package) {
            Ok(mir) => mir.format_pretty(),
            Err(diags) => {
                return render_compile_errors(&diags, &compiler, &package, MessageFormat::Human);
            }
        },
        IrFormat::Clif => match compiler.clif(&package) {
            Ok(clif) => clif,
            Err(diags) => {
                return render_compile_errors(&diags, &compiler, &package, MessageFormat::Human);
            }
        },
        IrFormat::Horn => match compiler.horn_json(&package) {
            Ok(horn) => horn,
            Err(diags) => {
                return render_compile_errors(&diags, &compiler, &package, MessageFormat::Human);
            }
        },
    };
    println!("{text}");
    Ok(ExitCode::SUCCESS)
}
