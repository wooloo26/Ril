use std::{io::IsTerminal as _, path::PathBuf, process::ExitCode, time::Instant};

use clap::Args;
use lang_driver::{OptLevel, infer_unit, load_package};
use lang_pkg::{Stage, Unit};
use lang_source::diag::Severity;

use crate::common::{
    MessageFormat, compiler_for, display, render_diagnostic, resolve_incremental_dir,
    run_watch_loop,
};

#[derive(Args)]
pub(crate) struct CheckArgs {
    pub(crate) path: PathBuf,
    #[arg(long, default_value = "access")]
    pub(crate) stage: Stage,
    #[arg(long)]
    pub(crate) unit: Option<Unit>,
    #[arg(long, value_name = "native|c|js/node|js/browser|py")]
    pub(crate) target: Option<String>,
    #[arg(long, value_name = "gc|nogc")]
    pub(crate) runtime: Option<String>,
    #[arg(long, value_name = "TRIPLE")]
    pub(crate) triple: Option<String>,
    #[arg(long)]
    pub(crate) emit_interface: Option<PathBuf>,
    #[arg(long)]
    pub(crate) emit_interface_json: Option<PathBuf>,
    #[arg(long, value_name = "BASELINE_RILI")]
    pub(crate) verify_compat: Option<PathBuf>,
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
    let target_override = match args.target.as_deref() {
        Some(raw) => Some(raw.parse::<lang_source::target::CompileTarget>()?),
        None => None,
    };
    let runtime_override = match args.runtime.as_deref() {
        Some(raw) => Some(raw.parse::<lang_source::target::RuntimeProfile>()?),
        None => None,
    };
    let cache_dir = resolve_incremental_dir(args.incremental, args.no_incremental, &args.path);
    let compiler = compiler_for(args.opt_stack_promote, OptLevel::None, cache_dir);
    let run_once = || -> Result<ExitCode, String> {
        let use_color = std::io::stderr().is_terminal();
        if let Some(ref baseline_path) = args.verify_compat
            && args.path.extension().and_then(|e| e.to_str()) == Some("rili")
        {
            let baseline_bytes = std::fs::read(baseline_path)
                .map_err(|err| format!("read {}: {err}", baseline_path.display()))?;
            let revision_bytes = std::fs::read(&args.path)
                .map_err(|err| format!("read {}: {err}", args.path.display()))?;
            return match lang_driver::verify_rili_compat(&baseline_bytes, &revision_bytes) {
                Ok(()) => Ok(ExitCode::SUCCESS),
                Err(diags) => {
                    let empty_sources = lang_source::span::SourceMap::default();
                    for diag in &diags {
                        render_diagnostic(diag, &empty_sources, args.message_format, use_color)?;
                    }
                    Ok(ExitCode::FAILURE)
                }
            };
        }
        let t0 = Instant::now();
        let unit = args.unit.unwrap_or_else(|| infer_unit(&args.path));
        let mut package = load_package(&args.path, unit)?;
        if let Some(t) = target_override {
            package.target = t;
            if runtime_override.is_none() {
                package.runtime = t.default_runtime();
            }
        } else if unit == Unit::Cdylib {
            package.target = lang_source::target::CompileTarget::C;
            if runtime_override.is_none() {
                package.runtime = lang_source::target::RuntimeProfile::NoGc;
            }
        }
        if let Some(rt) = runtime_override {
            package.runtime = rt;
        }
        if let Some(ref triple) = args.triple {
            lang_source::target::parse_triple_os_arch(triple)?;
            package.triple = Some(triple.clone());
        }
        package.target.validate_runtime(package.runtime)?;
        let t_load = t0.elapsed();
        let t1 = Instant::now();
        let checked = compiler.check(&package, args.stage);
        let t_check = t1.elapsed();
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
        if args.emit_interface.is_some()
            || args.emit_interface_json.is_some()
            || args.verify_compat.is_some()
        {
            let interface = compiler.interface_arc(&package).map_err(display)?;
            if let Some(ref baseline_path) = args.verify_compat {
                let baseline_bytes = std::fs::read(baseline_path)
                    .map_err(|err| format!("read {}: {err}", baseline_path.display()))?;
                let revision_bytes = interface.encode().map_err(|err| err.to_string())?;
                if let Err(diags) =
                    lang_driver::verify_rili_compat(&baseline_bytes, &revision_bytes)
                {
                    for diag in &diags {
                        render_diagnostic(diag, &checked.sources, args.message_format, use_color)?;
                    }
                    return Ok(ExitCode::FAILURE);
                }
            }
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
        let label = format!("check {}", args.path.display());
        run_watch_loop(std::slice::from_ref(&args.path), &label, run_once)
    } else {
        run_once()
    }
}
