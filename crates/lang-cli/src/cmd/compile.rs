use std::{
    io::Write as _,
    path::PathBuf,
    process::{Command, ExitCode},
    time::Instant,
};

use clap::Args;
use lang_driver::{
    CEmitOptions, JsEmitOptions, PyEmitOptions, find_manifest_for, infer_unit, load_package,
};
use lang_session::Unit;
use lang_source::target::{CompileTarget, NoProfile};

use crate::common::{
    Backend, IrFormat, MessageFormat, compiler_for, exit, parse_opt_level, render_compile_errors,
    resolve_incremental_dir, run_watch_loop, same_file,
};

#[derive(Args)]
pub(crate) struct BuildArgs {
    pub(crate) path: PathBuf,
    #[arg(short, long)]
    pub(crate) output: Option<PathBuf>,
    #[arg(long, value_name = "native|c|js/node|js/browser|py")]
    pub(crate) target: Option<String>,
    #[arg(long = "no", value_name = "gc,io,panic,abort,diverge,all")]
    pub(crate) no: Vec<String>,
    #[arg(long, value_name = "TRIPLE")]
    pub(crate) triple: Option<String>,
    #[arg(long)]
    pub(crate) unit: Option<Unit>,
    #[arg(long, value_name = "DIR")]
    pub(crate) out_dir: Option<PathBuf>,
    #[arg(long)]
    pub(crate) emit_bin: bool,
    #[arg(long)]
    pub(crate) emit_obj: bool,
    #[arg(long, value_name = "CC")]
    pub(crate) cc: Option<String>,
    #[arg(long)]
    pub(crate) no_source_map: bool,
    #[arg(long)]
    pub(crate) no_emit_dts: bool,
    #[arg(long)]
    pub(crate) inline_runtime: bool,
    #[arg(long)]
    pub(crate) freestanding: bool,
    #[arg(long)]
    pub(crate) no_emit: bool,
    #[arg(long, value_name = "OBJECT_OR_LIBRARY")]
    pub(crate) link: Vec<PathBuf>,
    #[arg(long)]
    pub(crate) opt_stack_promote: bool,
    #[arg(long)]
    pub(crate) release: bool,
    #[arg(short = 'O', value_name = "0|1|2|s")]
    pub(crate) opt: Option<String>,
    #[arg(long, default_value_t = 1)]
    pub(crate) cgus: usize,
    #[arg(long, num_args = 0..=1, default_missing_value = ".ril-cache", value_name = "CACHE_DIR")]
    pub(crate) incremental: Option<PathBuf>,
    #[arg(long, conflicts_with = "incremental")]
    pub(crate) no_incremental: bool,
    #[arg(long)]
    pub(crate) timings: bool,
    #[arg(long)]
    pub(crate) watch: bool,
}

#[derive(Args)]
pub(crate) struct RunArgs {
    pub(crate) path: PathBuf,
    #[arg(long, value_name = "native|c|js/node|js/browser|py")]
    pub(crate) target: Option<String>,
    #[arg(long = "no", value_name = "gc,io,panic,abort,diverge,all")]
    pub(crate) no: Vec<String>,
    #[arg(long, value_name = "CC")]
    pub(crate) cc: Option<String>,
    #[arg(long, value_enum, default_value = "jit")]
    pub(crate) backend: Backend,
    #[arg(long, value_name = "OBJECT_OR_LIBRARY")]
    pub(crate) link: Vec<PathBuf>,
    #[arg(long)]
    pub(crate) opt_stack_promote: bool,
    #[arg(long)]
    pub(crate) release: bool,
    #[arg(short = 'O', value_name = "0|1|2|s")]
    pub(crate) opt: Option<String>,
    #[arg(long, num_args = 0..=1, default_missing_value = ".ril-cache", value_name = "CACHE_DIR")]
    pub(crate) incremental: Option<PathBuf>,
    #[arg(long, conflicts_with = "incremental")]
    pub(crate) no_incremental: bool,
    #[arg(last = true)]
    pub(crate) args: Vec<String>,
}

#[derive(Args)]
pub(crate) struct EmitIrArgs {
    pub(crate) path: PathBuf,
    #[arg(long)]
    pub(crate) unit: Option<Unit>,
    #[arg(long, value_enum, default_value = "mir")]
    pub(crate) format: IrFormat,
    #[arg(long)]
    pub(crate) opt_stack_promote: bool,
    #[arg(long)]
    pub(crate) release: bool,
    #[arg(short = 'O', value_name = "0|1|2|s")]
    pub(crate) opt: Option<String>,
    #[arg(long, num_args = 0..=1, default_missing_value = ".ril-cache", value_name = "CACHE_DIR")]
    pub(crate) incremental: Option<PathBuf>,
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
    let cache_dir = resolve_incremental_dir(args.incremental, args.no_incremental, &args.path);
    let compiler = compiler_for(
        args.opt_stack_promote || default_promote,
        opt_level,
        cache_dir,
    );
    let run_once = || -> Result<ExitCode, String> {
        let t0 = Instant::now();
        let unit = args.unit.unwrap_or_else(|| infer_unit(&args.path));
        let mut package = load_package(&args.path, unit)?;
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
            let manifest_cfg = find_manifest_for(&args.path)
                .and_then(|(_, m)| m.c_target)
                .unwrap_or_default();
            let module_stem = args
                .output
                .as_ref()
                .and_then(|p| p.file_stem())
                .and_then(|s| s.to_str())
                .or_else(|| args.path.file_stem().and_then(|s| s.to_str()))
                .unwrap_or("main")
                .to_owned();
            let opts = CEmitOptions {
                is_executable: !package.unit.is_library(),
                emit_header: manifest_cfg.emit_header.unwrap_or(true),
                inline_runtime: args.inline_runtime || manifest_cfg.inline_runtime.unwrap_or(false),
                freestanding: args.freestanding || manifest_cfg.freestanding.unwrap_or(false),
                module_stem,
            };
            let source_dir = if args.path.is_file() {
                args.path.parent()
            } else {
                Some(args.path.as_path())
            };
            let emit_bin = args.emit_bin || manifest_cfg.emit_bin.unwrap_or(false);
            if package.unit == Unit::Cdylib {
                let out_dir = args
                    .out_dir
                    .clone()
                    .or(manifest_cfg.out_dir)
                    .or_else(|| {
                        args.output
                            .as_ref()
                            .and_then(|p| p.parent().map(std::path::Path::to_path_buf))
                            .filter(|p| !p.as_os_str().is_empty())
                    })
                    .unwrap_or_else(|| PathBuf::from("dist"));
                if let Some(ref out_p) = args.output
                    && same_file(&args.path, out_p)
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
                let output_bin = args
                    .output
                    .clone()
                    .unwrap_or_else(|| args.path.with_extension(std::env::consts::EXE_EXTENSION));
                if same_file(&args.path, &output_bin) {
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
            } else {
                let out_dir = args
                    .out_dir
                    .clone()
                    .or(manifest_cfg.out_dir)
                    .or_else(|| {
                        args.output
                            .as_ref()
                            .and_then(|p| p.parent().map(std::path::Path::to_path_buf))
                            .filter(|p| !p.as_os_str().is_empty())
                    })
                    .unwrap_or_else(|| PathBuf::from("dist"));
                if let Err(diags) = compiler.build_c_to_dir(&package, &out_dir, source_dir, &opts) {
                    return render_compile_errors(
                        &diags,
                        &compiler,
                        &package,
                        MessageFormat::Human,
                    );
                }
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
            let out_dir = args
                .out_dir
                .clone()
                .or_else(|| {
                    args.output
                        .as_ref()
                        .and_then(|p| p.parent().map(std::path::Path::to_path_buf))
                        .filter(|p| !p.as_os_str().is_empty())
                })
                .unwrap_or_else(|| PathBuf::from("dist"));
            let output_file_name = args
                .output
                .as_ref()
                .and_then(|p| p.file_name())
                .and_then(|n| n.to_str())
                .map(str::to_owned)
                .unwrap_or_else(|| {
                    let stem = args
                        .path
                        .file_stem()
                        .and_then(|s| s.to_str())
                        .unwrap_or("main");
                    format!("{stem}.py")
                });
            let opts = PyEmitOptions {
                emit_pyi: !args.no_emit_dts,
                is_executable: !package.unit.is_library(),
                output_file_name,
            };
            let source_dir = if args.path.is_file() {
                args.path.parent()
            } else {
                Some(args.path.as_path())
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
            let manifest_cfg = find_manifest_for(&args.path)
                .and_then(|(_, m)| m.js_targets.get(package.target.as_str()).cloned())
                .unwrap_or_default();
            let out_dir = args
                .out_dir
                .clone()
                .or(manifest_cfg.out_dir)
                .or_else(|| {
                    args.output
                        .as_ref()
                        .and_then(|p| p.parent().map(std::path::Path::to_path_buf))
                })
                .unwrap_or_else(|| PathBuf::from("dist"));
            let output_file_name = args
                .output
                .as_ref()
                .and_then(|p| p.file_name())
                .and_then(|n| n.to_str())
                .map(str::to_owned)
                .unwrap_or_else(|| {
                    let stem = args
                        .path
                        .file_stem()
                        .and_then(|s| s.to_str())
                        .unwrap_or("index");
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
            let source_dir = if args.path.is_file() {
                args.path.parent()
            } else {
                Some(args.path.as_path())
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
            let out_dir = args
                .out_dir
                .clone()
                .or_else(|| {
                    args.output
                        .as_ref()
                        .and_then(|p| p.parent().map(std::path::Path::to_path_buf))
                        .filter(|p| !p.as_os_str().is_empty())
                })
                .unwrap_or_else(|| PathBuf::from("dist"));
            let module_stem = args
                .output
                .as_ref()
                .and_then(|p| p.file_stem())
                .and_then(|s| s.to_str())
                .or_else(|| args.path.file_stem().and_then(|s| s.to_str()))
                .unwrap_or("main")
                .to_owned();
            if let Some(ref out_p) = args.output
                && same_file(&args.path, out_p)
            {
                return Err("output would overwrite the source file".into());
            }
            let is_opt = args.release || !matches!(opt_level, lang_driver::OptLevel::None);
            if let Err(diags) = compiler.compile_native_library(
                &package,
                &out_dir,
                args.output.as_deref(),
                &module_stem,
                &args.link,
                args.cc.as_deref(),
                is_opt,
            ) {
                return render_compile_errors(&diags, &compiler, &package, MessageFormat::Human);
            }
            return Ok(ExitCode::SUCCESS);
        }

        let output = args
            .output
            .clone()
            .unwrap_or_else(|| args.path.with_extension(std::env::consts::EXE_EXTENSION));
        if same_file(&args.path, &output) {
            return Err("output would overwrite the source file".into());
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
            let obj_out = args
                .output
                .clone()
                .unwrap_or_else(|| args.path.with_extension("o"));
            if same_file(&args.path, &obj_out) {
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
        if let Err(diags) = compiler.compile_aot_with_cgus_and_cc(
            &package,
            &output,
            &args.link,
            args.cgus,
            args.cc.as_deref(),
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
    if args.watch {
        let label = format!("build {}", args.path.display());
        run_watch_loop(std::slice::from_ref(&args.path), &label, run_once)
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
