use std::{path::PathBuf, process::ExitCode};

use clap::Args;
use lang_driver::{OptLevel, infer_unit, load_package};
use lang_session::Unit;

use crate::common::{compiler_for, load_explicit_config};

const INSPECT_AFTER_LONG_HELP: &str = "\
Conditional behaviors:
  `ril inspect` reports conditional behavior summaries per symbol. Positions start at zero.
  An empty `kinds` array still records invocation. `when` lists alternative sets of required
  facts. An omitted `phase` means a full call. A missing `suspension.cleanup` keeps the
  producer's upper bound, while an empty object rules out implicit cleanup behaviors.
  See `effect_conditions` for named effects.

Macro calls (`macros` array):
  Present whenever a file expands macros. Each entry records the call location, referenced
  name, definition when available, and any enclosing expansion frames. Inputs follow source
  order; only strict inputs receive an `evaluation_order` (starting at 1). A `quote` input
  carries syntax without running host code. Each `quote[part]` places a fragment into the
  generated program under ordinary control flow. Transparent forwarding preserves the
  original expression's source and position.

  Pass `--include expansions` to include generated code (may contain source literals).
  Narrow output with `--symbol`, `--file`, or `--at`. Locations always refer to authored files.";

#[derive(Args)]
#[command(after_long_help = INSPECT_AFTER_LONG_HELP)]
pub(crate) struct InspectArgs {
    /// Target to inspect: `std`, `std/<module>`, or a local `.ril` file/package directory
    pub(crate) path: PathBuf,
    /// Compilation unit kind (`bin`, `lib`, `cdylib`)
    #[arg(long)]
    pub(crate) unit: Option<Unit>,
    /// Explicit `ril.toml` configuration file for lint/fix hints
    #[arg(long, value_name = "TOML")]
    pub(crate) config: Option<PathBuf>,
    /// Filter report to matching source file path(s)
    #[arg(long = "file", value_name = "PATH")]
    pub(crate) files: Vec<String>,
    /// Filter report to exact or suffix-matching symbol name(s)
    #[arg(long = "symbol", value_name = "NAME")]
    pub(crate) symbols: Vec<String>,
    /// Filter report to source location(s) (`<line>`, `<file>:<line>[:<col>]`, `<file>:<start>-<end>`)
    #[arg(long = "at", value_name = "LOC")]
    pub(crate) at: Vec<String>,
    /// Emit symbol summaries only (omit diagnostics)
    #[arg(long)]
    pub(crate) symbols_only: bool,
    /// Add fix_hints, proofs, effect_tiers or expansions. The expansions section includes generated source text.
    #[arg(long = "include", value_name = "SECTION")]
    pub(crate) includes: Vec<String>,
    /// Enable or override the incremental cache directory
    #[arg(long, num_args = 0..=1, default_missing_value = ".ril-cache", value_name = "CACHE_DIR")]
    pub(crate) incremental: Option<PathBuf>,
    /// Bypass the incremental analysis cache
    #[arg(long, conflicts_with = "incremental")]
    pub(crate) no_incremental: bool,
    /// Filter functions compatible with `@no(...)` (e.g. `--no gc`)
    #[arg(long = "no", value_name = super::NO_ATOMS)]
    pub(crate) no: Vec<String>,
    /// Pretty-print JSON output
    #[arg(long)]
    pub(crate) pretty: bool,
    /// Exit non-zero when diagnostics contain errors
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
    let mut no_filter = lang_source::target::NoProfile::NONE;
    for raw in &args.no {
        match lang_source::target::NoProfile::parse_csv(raw) {
            Ok(parsed) => no_filter = no_filter.union(parsed),
            Err(err) => return Ok(emit_fatal(&err, args.pretty)),
        }
    }
    let path_str = args.path.to_string_lossy().replace('\\', "/");
    let stdlib_target = if path_str == "std" {
        Some(None)
    } else if let Some(stem) = path_str.strip_prefix("std/")
        && !stem.is_empty()
        && !stem.ends_with(".ril")
        && !stem.contains('/')
    {
        Some(Some(stem.to_owned()))
    } else {
        None
    };
    if let Some(module) = stdlib_target {
        let cache_dir = if args.no_incremental {
            None
        } else {
            args.incremental
        };
        let compiler = compiler_for(false, OptLevel::None, cache_dir);
        return match compiler.inspect_stdlib(module.as_deref(), no_filter, &args.symbols) {
            Ok(report) => {
                println!("{}", report.to_json(args.pretty));
                Ok(ExitCode::SUCCESS)
            }
            Err(err) => Ok(emit_fatal(&err, args.pretty)),
        };
    }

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
        no_filter,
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
