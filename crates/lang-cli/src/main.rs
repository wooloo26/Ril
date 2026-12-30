#![forbid(unsafe_code)]

mod cmd;
mod common;

use std::process::ExitCode;

use clap::{Parser, Subcommand};

#[derive(Parser)]
#[command(version, about = "Ril compiler")]
struct Cli {
    #[command(subcommand)]
    command: Action,
}

#[derive(Subcommand)]
enum Action {
    Check(cmd::check::CheckArgs),
    Build(cmd::compile::BuildArgs),
    Doc(cmd::doc::DocArgs),
    Fmt(cmd::fmt::FmtArgs),
    Lint(cmd::lint::LintArgs),
    Fix(cmd::fix::FixArgs),
    Inspect(cmd::inspect::InspectArgs),
    Lsp,
    Run(cmd::compile::RunArgs),
    EmitIr(cmd::compile::EmitIrArgs),
    Target(cmd::target::TargetArgs),
    Test(cmd::test::TestArgs),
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
    }
}
