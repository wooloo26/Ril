mod commit_msg;
mod doc_check;
mod formal_check;
mod spec_audit;

use std::process::ExitCode;

fn usage() -> &'static str {
    "Usage: xtask <subcommand> [args...]\n\
     \n\
     Subcommands:\n\
       commit-msg <COMMIT_MSG_FILE>          Validate Git commit message\n\
       doc-check [--root DIR] [PATH...]      Validate Markdown structure, links, and EBNF\n\
       spec-audit [--root DIR] [--json] [--no-std-docs]\n\
                                             Audit SPEC.md, codes.rs parity, E0xxx coverage, and std docs\n\
       formal-check [--formal-dir DIR]       Build Lean 4 AccessModel and run audit + negative probes"
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let Some((cmd, rest)) = args.split_first() else {
        eprintln!("{}", usage());
        return ExitCode::from(2);
    };
    let code = match cmd.as_str() {
        "commit-msg" => commit_msg::run(rest),
        "doc-check" => doc_check::run(rest),
        "spec-audit" => spec_audit::run(rest),
        "formal-check" => formal_check::run(rest),
        "-h" | "--help" | "help" => {
            println!("{}", usage());
            0
        }
        other => {
            eprintln!("xtask: unknown subcommand `{other}`\n\n{}", usage());
            2
        }
    };
    ExitCode::from(code)
}
