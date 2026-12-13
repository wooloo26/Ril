use std::{
    io::Write as _,
    path::PathBuf,
    process::{Command, ExitCode},
    time::Instant,
};

use clap::Args;
use lang_driver::{infer_unit, load_package};
use lang_test::Unit;

use crate::common::{
    Backend, IrFormat, MessageFormat, compiler_for, exit, parse_opt_level, render_compile_errors,
    resolve_incremental_dir, same_file,
};

#[derive(Args)]
pub(crate) struct BuildArgs {
    pub(crate) path: PathBuf,
    #[arg(short, long)]
    pub(crate) output: Option<PathBuf>,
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
}

#[derive(Args)]
pub(crate) struct RunArgs {
    pub(crate) path: PathBuf,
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

pub(crate) fn run_build(args: BuildArgs) -> Result<ExitCode, String> {
    let t0 = Instant::now();
    let (opt_level, default_promote) = parse_opt_level(args.release, args.opt.as_deref())?;
    let cache_dir = if args.cgus <= 1 {
        resolve_incremental_dir(args.incremental, args.no_incremental, &args.path)
    } else if args.no_incremental {
        None
    } else {
        args.incremental
    };
    let compiler = compiler_for(
        args.opt_stack_promote || default_promote,
        opt_level,
        cache_dir,
    );
    let package = load_package(&args.path, Unit::Bin)?;
    let t_load = t0.elapsed();
    let output = args
        .output
        .unwrap_or_else(|| args.path.with_extension(std::env::consts::EXE_EXTENSION));
    if same_file(&args.path, &output) {
        return Err("output would overwrite the source file".into());
    }
    let t1 = Instant::now();
    if let Err(diags) = compiler.compile_aot_with_cgus(&package, &output, &args.link, args.cgus) {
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
}

pub(crate) fn run_exec(args: RunArgs) -> Result<ExitCode, String> {
    if matches!(args.backend, Backend::Jit) && !args.link.is_empty() {
        return Err("select --backend aot to use --link".into());
    }
    if matches!(args.backend, Backend::Jit) && !args.args.is_empty() {
        return Err("select --backend aot to forward program arguments".into());
    }
    let (opt_level, default_promote) = parse_opt_level(args.release, args.opt.as_deref())?;
    let cache_dir = match args.backend {
        Backend::Aot => resolve_incremental_dir(args.incremental, args.no_incremental, &args.path),
        Backend::Jit => {
            if args.no_incremental {
                None
            } else {
                args.incremental
            }
        }
    };
    let compiler = compiler_for(
        args.opt_stack_promote || default_promote,
        opt_level,
        cache_dir,
    );
    let package = load_package(&args.path, Unit::Bin)?;
    match args.backend {
        Backend::Jit => {
            let output = match compiler.execute_jit(&package) {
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
            Ok(mir) => format!("{mir:#?}"),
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
