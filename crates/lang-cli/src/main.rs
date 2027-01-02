#![forbid(unsafe_code)]

mod cmd;
mod common;

use std::process::ExitCode;

use clap::{Parser, Subcommand};

const ROOT_AFTER_HELP: &str = "\
Topics: `ril help manifest` (ril.toml), `ril help targets` (targets & FFI), or `ril <command> --help`.";

const ROOT_AFTER_LONG_HELP: &str = "\
Common workflow:
  ril doc std                         List all embedded stdlib modules
  ril doc std/array --signatures-only Compact public signatures for a module
  ril check --with-lint .             Check types, proofs, access modes, and lints
  ril fix --diff .                    Preview safe auto-fixes (apply with `ril fix --fmt .`)
  ril test .                          Run `meta[Test::Case]` tests (`--doc` for stdlib doctests)

Workspaces & caching:
  Use `--workspace` for all members or `-p NAME` for one.
  Incremental analysis caches results in `target/ril-cache`; pass `--no-incremental` to bypass it.

Help topics:
  ril help manifest                   `ril.toml` schema, dependencies, lint options, and `no` atoms
  ril help targets                    Compilation targets, FFI companions, and `.rili` interfaces";

const LSP_LONG_ABOUT: &str = "\
Start the Ril Language Server Protocol server over stdio.

Hover on a template or generator name shows its signature and input modes.
Completion, go to definition, and find references resolve the macro namespace.
Rename edits source identifiers while preserving explicit aliases, ordinary functions
with the same spelling, and literal text inside domain bodies.";

#[derive(Parser)]
#[command(
    version,
    about = "Ril compiler and toolchain",
    disable_help_subcommand = true,
    after_help = ROOT_AFTER_HELP,
    after_long_help = ROOT_AFTER_LONG_HELP
)]
pub(crate) struct Cli {
    #[command(subcommand)]
    command: Action,
}

#[derive(Subcommand)]
enum Action {
    /// Type-check, prove bounds, verify access/effects, and optionally lint Ril code
    Check(cmd::check::CheckArgs),
    /// Compile a Ril package or file for native, C11, JS ESM, or Python 3
    Build(cmd::compile::BuildArgs),
    /// Query API docs for embedded `std` modules or local Ril packages
    Doc(cmd::doc::DocArgs),
    /// Format Ril source files
    Fmt(cmd::fmt::FmtArgs),
    /// Run static lints or list available lint rules
    Lint(cmd::lint::LintArgs),
    /// Automatically apply safe compiler, signature, import, and lint fixes
    Fix(cmd::fix::FixArgs),
    /// Emit structured JSON analysis (symbols, proofs, effects, fix hints, macro expansions)
    Inspect(cmd::inspect::InspectArgs),
    /// Start the Ril Language Server over stdio
    #[command(long_about = LSP_LONG_ABOUT)]
    Lsp,
    /// Compile and run a Ril program
    Run(cmd::compile::RunArgs),
    /// Emit lowered compiler IR (MIR, Cranelift CLIF, or Horn clauses)
    EmitIr(cmd::compile::EmitIrArgs),
    /// Inspect or prebuild native cross-compilation runtime archives
    Target(cmd::target::TargetArgs),
    /// Run Ril unit tests, stdlib doctests, or compiler test suites
    Test(cmd::test::TestArgs),
    /// Print help for a command or topic (`manifest`, `targets`)
    Help(cmd::help::HelpArgs),
}

fn main() -> ExitCode {
    if let Some(status) = lang_driver::worker_entry() {
        std::process::exit(status);
    }
    let matches = <Cli as clap::CommandFactory>::command().get_matches();
    let cli =
        <Cli as clap::FromArgMatches>::from_arg_matches(&matches).unwrap_or_else(|e| e.exit());
    let lint_cli_overrides = matches
        .subcommand_matches("lint")
        .or_else(|| matches.subcommand_matches("fix"))
        .map(common::ordered_lint_overrides)
        .unwrap_or_default();
    match run(cli.command, lint_cli_overrides) {
        Ok(status) => status,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}

fn run(
    action: Action,
    lint_cli_overrides: Vec<(lang_lint::LintLevel, String)>,
) -> Result<ExitCode, String> {
    match action {
        Action::Check(args) => cmd::check::run(args),
        Action::Build(args) => cmd::compile::run_build(args),
        Action::Doc(args) => cmd::doc::run(args),
        Action::Fmt(args) => cmd::fmt::run(args),
        Action::Lint(args) => cmd::lint::run(args, lint_cli_overrides),
        Action::Fix(args) => cmd::fix::run(args, lint_cli_overrides),
        Action::Inspect(args) => cmd::inspect::run(args),
        Action::Lsp => {
            lang_lsp::serve_stdio()?;
            Ok(ExitCode::SUCCESS)
        }
        Action::Run(args) => cmd::compile::run_exec(args),
        Action::EmitIr(args) => cmd::compile::run_emit_ir(args),
        Action::Target(args) => cmd::target::run(args),
        Action::Test(args) => cmd::test::run(args),
        Action::Help(args) => cmd::help::run(args),
    }
}
