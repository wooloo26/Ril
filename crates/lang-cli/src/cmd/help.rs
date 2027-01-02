use std::process::ExitCode;

use clap::{Args, CommandFactory as _};
use lang_driver::help_text;

use crate::Cli;

#[derive(Args)]
#[command(after_long_help = help_text::HELP_AFTER_LONG)]
pub(crate) struct HelpArgs {
    /// Subcommand path (e.g. `check`, `target check-rt`) or topic (`guide`, `manifest`, `targets`).
    pub(crate) topic: Vec<String>,
}

pub(crate) fn run(args: HelpArgs) -> Result<ExitCode, String> {
    if args.topic.is_empty() {
        let mut cmd = Cli::command().bin_name("ril");
        cmd.print_long_help().map_err(|e| e.to_string())?;
        return Ok(ExitCode::SUCCESS);
    }

    if let [single] = args.topic.as_slice() {
        match single.as_str() {
            "guide" | "syntax" | "lang" => {
                println!("{}", help_text::render_guide_topic());
                return Ok(ExitCode::SUCCESS);
            }
            "manifest" | "ril.toml" => {
                println!("{}", help_text::render_manifest_topic());
                return Ok(ExitCode::SUCCESS);
            }
            "targets" | "ffi" => {
                println!("{}", help_text::render_targets_topic());
                return Ok(ExitCode::SUCCESS);
            }
            _ => {}
        }
    }

    let mut root = Cli::command().bin_name("ril");
    let mut current = &mut root;
    for seg in &args.topic {
        let Some(next) = current.find_subcommand_mut(seg) else {
            return Err(format!(
                "unknown command or help topic `{}` (run `ril --help`, `ril help guide`, `ril help manifest`, or `ril help targets`)",
                args.topic.join(" ")
            ));
        };
        current = next;
    }
    current.print_long_help().map_err(|e| e.to_string())?;
    Ok(ExitCode::SUCCESS)
}
