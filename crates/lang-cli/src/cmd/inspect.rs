use std::{path::PathBuf, process::ExitCode};

use clap::Args;
use lang_driver::{OptLevel, infer_unit, load_package};
use lang_test::Unit;

use crate::common::{compiler_for, load_explicit_config};

#[derive(Args)]
pub(crate) struct InspectArgs {
    pub(crate) path: PathBuf,
    #[arg(long)]
    pub(crate) unit: Option<Unit>,
    #[arg(long, value_name = "TOML")]
    pub(crate) config: Option<PathBuf>,
    #[arg(long = "file", value_name = "PATH")]
    pub(crate) files: Vec<String>,
    #[arg(long = "symbol", value_name = "NAME")]
    pub(crate) symbols: Vec<String>,
    #[arg(long = "at", value_name = "LOC")]
    pub(crate) at: Vec<String>,
    #[arg(long)]
    pub(crate) symbols_only: bool,
    #[arg(long = "include", value_name = "SECTION")]
    pub(crate) includes: Vec<String>,
    #[arg(long, num_args = 0..=1, default_missing_value = ".ril-cache", value_name = "CACHE_DIR")]
    pub(crate) incremental: Option<PathBuf>,
    #[arg(long, conflicts_with = "incremental")]
    pub(crate) no_incremental: bool,
    #[arg(long)]
    pub(crate) pretty: bool,
    #[arg(long)]
    pub(crate) fail_on_error: bool,
}

fn emit_fatal(err: &str, pretty: bool) -> ExitCode {
    println!(
        "{}",
        lang_driver::inspect::InspectReport::fatal_json(err, pretty)
    );
    ExitCode::from(2)
}

pub(crate) fn run(args: InspectArgs) -> Result<ExitCode, String> {
    let mut parsed_at = Vec::with_capacity(args.at.len());
    for raw in &args.at {
        match lang_driver::inspect::AtQuery::parse(raw) {
            Ok(loc) => parsed_at.push(loc),
            Err(err) => return Ok(emit_fatal(&err, args.pretty)),
        }
    }
    let lint_config = match load_explicit_config(args.config.as_deref()) {
        Ok(Some((_, _, manifest))) => Some(manifest.lint),
        Ok(None) => match lang_driver::resolve_lint_config_for(&args.path) {
            Ok(cfg) => Some(cfg),
            Err(err) => return Ok(emit_fatal(&err, args.pretty)),
        },
        Err(err) => return Ok(emit_fatal(&err, args.pretty)),
    };
    let query = lang_driver::inspect::InspectQuery {
        files: args.files,
        symbols: args.symbols,
        at: parsed_at,
        symbols_only: args.symbols_only,
        includes: args.includes,
        lint_config,
    };
    if let Err(err) = query.validate() {
        return Ok(emit_fatal(&err, args.pretty));
    }
    let package = match load_package(
        &args.path,
        args.unit.unwrap_or_else(|| infer_unit(&args.path)),
    ) {
        Ok(pkg) => pkg,
        Err(err) => return Ok(emit_fatal(&err, args.pretty)),
    };
    let cache_dir = if args.no_incremental {
        None
    } else {
        args.incremental
    };
    let compiler = compiler_for(false, OptLevel::None, cache_dir);
    let report = compiler.inspect_package(&package, &query);
    println!("{}", report.to_json(args.pretty));
    if args.fail_on_error && !report.ok {
        return Ok(ExitCode::FAILURE);
    }
    Ok(ExitCode::SUCCESS)
}
