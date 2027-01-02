use std::{
    path::{Path, PathBuf},
    process::ExitCode,
};

use clap::{Args, ValueEnum};
use lang_driver::OptLevel;

use crate::common::{compiler_for, resolve_incremental_dir};

#[derive(Clone, Copy, ValueEnum)]
pub(crate) enum DocFormat {
    Text,
    Json,
}

const DOC_AFTER_LONG_HELP: &str = "\
Examples:
  ril doc std                           Overview of all embedded stdlib modules
  ril doc std/prelude --expand          All names automatically in scope
  ril doc std/array --signatures-only   Compact signatures without doc prose
  ril doc std --search fold             Search across all stdlib modules
  ril doc std/sys --no gc               Filter `@no(gc)`-compatible APIs
  ril doc . --expand                    Document a local package and its re-exports";

#[derive(Args)]
#[command(after_long_help = DOC_AFTER_LONG_HELP)]
pub(crate) struct DocArgs {
    /// Target to document: `std`, `std/<module>`, or a local `.ril` file/package directory.
    #[arg(default_value = "std")]
    pub(crate) target: PathBuf,
    /// Case-insensitive substring search across symbol names, signatures, and doc comments.
    #[arg(long, value_name = "QUERY")]
    pub(crate) search: Option<String>,
    /// Filter to exact or suffix-matching symbols (repeatable, e.g. `--symbol Array::map`).
    #[arg(long = "symbol", value_name = "NAME")]
    pub(crate) symbols: Vec<String>,
    /// Filter functions compatible with `@no(...)` (e.g. `--no gc`).
    #[arg(
        long = "no",
        value_name = super::NO_ATOMS
    )]
    pub(crate) no: Vec<String>,
    /// Include private and package-visible declarations.
    #[arg(long)]
    pub(crate) include_private: bool,
    /// Compact signature-only text output (omits doc comments and blank lines).
    #[arg(long)]
    pub(crate) signatures_only: bool,
    /// Expand public re-exports from the standard library and the local package.
    #[arg(long)]
    pub(crate) expand: bool,
    /// Output format (`text` or `json`).
    #[arg(long, value_enum, default_value = "text")]
    pub(crate) format: DocFormat,
    /// Pretty-print JSON output (when `--format json`).
    #[arg(long)]
    pub(crate) pretty: bool,
    /// Enable or override the incremental cache directory.
    #[arg(long, num_args = 0..=1, default_missing_value = ".ril-cache", value_name = "CACHE_DIR")]
    pub(crate) incremental: Option<PathBuf>,
    /// Bypass the incremental analysis cache.
    #[arg(long, conflicts_with = "incremental")]
    pub(crate) no_incremental: bool,
}

pub(crate) fn run(args: DocArgs) -> Result<ExitCode, String> {
    let mut no_filter = lang_source::target::NoProfile::NONE;
    for raw in &args.no {
        no_filter = no_filter.union(lang_source::target::NoProfile::parse_csv(raw)?);
    }
    let query = lang_driver::doc::DocQuery {
        search: args.search,
        symbols: args.symbols,
        include_private: args.include_private,
        no_filter,
        signatures_only: args.signatures_only,
        expand: args.expand,
    };

    let raw_target = args.target.to_string_lossy().replace('\\', "/");
    let stdlib_target = if raw_target == "std" {
        Some(None)
    } else if let Some(stem) = raw_target.strip_prefix("std/")
        && !stem.is_empty()
        && !stem.ends_with(".ril")
        && !stem.contains('/')
    {
        Some(Some(stem.to_owned()))
    } else {
        None
    };

    let root = if stdlib_target.is_some() {
        Path::new(".")
    } else {
        &args.target
    };
    let cache_dir = resolve_incremental_dir(args.incremental, args.no_incremental, root);
    let compiler = compiler_for(false, OptLevel::None, cache_dir);
    let report = if let Some(module) = stdlib_target {
        lang_driver::doc::build_stdlib_doc(&compiler, module.as_deref(), &query)?
    } else {
        lang_driver::doc::build_path_doc(&compiler, &args.target, &query)?
    };

    let is_overview = raw_target == "std"
        && query.search.is_none()
        && query.symbols.is_empty()
        && query.no_filter.is_empty()
        && !query.signatures_only
        && !query.expand;

    match args.format {
        DocFormat::Text => print!("{}", report.to_text(is_overview, query.signatures_only)),
        DocFormat::Json => println!("{}", report.to_json(args.pretty)),
    }
    Ok(ExitCode::SUCCESS)
}
