use std::{
    io::IsTerminal as _,
    path::PathBuf,
    process::ExitCode,
    time::{Duration, Instant},
};

use clap::Args;
use lang_driver::{OptLevel, infer_unit, load_package};
use lang_source::diag::Severity;
use lang_test::{Stage, Unit};

use crate::common::{
    MessageFormat, compiler_for, display, render_diagnostic, resolve_incremental_dir,
    watch_fingerprint,
};

#[derive(Args)]
pub(crate) struct CheckArgs {
    pub(crate) path: PathBuf,
    #[arg(long, default_value = "access")]
    pub(crate) stage: Stage,
    #[arg(long)]
    pub(crate) unit: Option<Unit>,
    #[arg(long)]
    pub(crate) emit_interface: Option<PathBuf>,
    #[arg(long)]
    pub(crate) emit_interface_json: Option<PathBuf>,
    #[arg(long)]
    pub(crate) opt_stack_promote: bool,
    #[arg(long, num_args = 0..=1, default_missing_value = ".ril-cache", value_name = "CACHE_DIR")]
    pub(crate) incremental: Option<PathBuf>,
    #[arg(long, conflicts_with = "incremental")]
    pub(crate) no_incremental: bool,
    #[arg(long, value_enum, default_value = "human")]
    pub(crate) message_format: MessageFormat,
    #[arg(long)]
    pub(crate) timings: bool,
    #[arg(long)]
    pub(crate) watch: bool,
}

pub(crate) fn run(args: CheckArgs) -> Result<ExitCode, String> {
    let cache_dir = resolve_incremental_dir(args.incremental, args.no_incremental, &args.path);
    let compiler = compiler_for(args.opt_stack_promote, OptLevel::None, cache_dir);
    let run_once = || -> Result<ExitCode, String> {
        let t0 = Instant::now();
        let package = load_package(
            &args.path,
            args.unit.unwrap_or_else(|| infer_unit(&args.path)),
        )?;
        let t_load = t0.elapsed();
        let t1 = Instant::now();
        let checked = compiler.check(&package, args.stage);
        let t_check = t1.elapsed();
        let use_color = std::io::stderr().is_terminal();
        for diagnostic in &checked.result.diagnostics {
            render_diagnostic(diagnostic, &checked.sources, args.message_format, use_color)?;
        }
        if args.timings {
            eprintln!(
                "timings: load={:.2}ms check={:.2}ms total={:.2}ms",
                t_load.as_secs_f64() * 1000.0,
                t_check.as_secs_f64() * 1000.0,
                t0.elapsed().as_secs_f64() * 1000.0,
            );
        }
        if checked
            .result
            .diagnostics
            .iter()
            .any(|diag| diag.severity == Severity::Error)
        {
            return Ok(ExitCode::FAILURE);
        }
        if args.emit_interface.is_some() || args.emit_interface_json.is_some() {
            let interface = compiler.interface_arc(&package).map_err(display)?;
            if let Some(ref out_path) = args.emit_interface {
                let bytes = interface.encode().map_err(|err| err.to_string())?;
                std::fs::write(out_path, bytes).map_err(|err| err.to_string())?;
            }
            if let Some(ref out_path) = args.emit_interface_json {
                let bytes = interface.encode_json().map_err(|err| err.to_string())?;
                std::fs::write(out_path, bytes).map_err(|err| err.to_string())?;
            }
        }
        Ok(ExitCode::SUCCESS)
    };
    if args.watch {
        let mut last_state = watch_fingerprint(&args.path);
        let _ = run_once()?;
        loop {
            std::thread::sleep(Duration::from_millis(250));
            let current = watch_fingerprint(&args.path);
            if current != last_state {
                last_state = current;
                eprintln!(
                    "--- change detected, re-checking {} ---",
                    args.path.display()
                );
                let _ = run_once()?;
            }
        }
    } else {
        run_once()
    }
}
