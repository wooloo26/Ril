use std::{
    io::{IsTerminal as _, Write as _},
    path::PathBuf,
    process::ExitCode,
};

use clap::Args;

use crate::common::{
    MessageFormat, WorkspaceFlags, render_diagnostic, resolve_cli_roots, unified_diff,
};

#[derive(Args)]
pub(crate) struct FmtArgs {
    /// Files or directories to format (defaults to `[targets]` in `ril.toml` or `.`)
    #[arg(conflicts_with = "stdin")]
    pub(crate) paths: Vec<PathBuf>,
    /// Format all workspace members defined in `ril.toml`
    #[arg(long, conflicts_with = "stdin")]
    pub(crate) workspace: bool,
    /// Format specific workspace member package(s) by name
    #[arg(
        short = 'p',
        long = "package",
        value_name = "PKG",
        conflicts_with = "stdin"
    )]
    pub(crate) packages: Vec<String>,
    /// Exit non-zero if any file needs formatting without modifying files
    #[arg(long)]
    pub(crate) check: bool,
    /// Print unified formatting diffs without modifying files
    #[arg(long)]
    pub(crate) diff: bool,
    /// Read a single source file from stdin and write formatted output to stdout
    #[arg(long)]
    pub(crate) stdin: bool,
    /// Output format for diagnostics and check reports
    #[arg(long, value_enum, default_value = "human")]
    pub(crate) message_format: MessageFormat,
}

fn format_buffer(
    logical: PathBuf,
    bytes: &[u8],
    message_format: MessageFormat,
    use_color: bool,
) -> Result<Option<String>, String> {
    let mut sources = lang_source::span::SourceMap::default();
    let file_id = match sources.add(logical, bytes) {
        Ok(id) => id,
        Err(diag) => {
            render_diagnostic(&diag, &sources, message_format, use_color)?;
            return Ok(None);
        }
    };
    let Some(source) = sources.get(file_id) else {
        return Ok(None);
    };
    match lang_driver::fmt_tool::format_source_auto(source) {
        Ok(formatted) => Ok(Some(formatted)),
        Err(diags) => {
            for diag in &diags {
                render_diagnostic(diag, &sources, message_format, use_color)?;
            }
            Ok(None)
        }
    }
}

fn report_unformatted(label: &str, message_format: MessageFormat) {
    match message_format {
        MessageFormat::Human | MessageFormat::Compact => {
            eprintln!("would reformat {label}");
        }
        MessageFormat::Json => {
            let escaped = serde_json::to_string(label).unwrap_or_else(|_| "\"\"".to_owned());
            println!("{{\"kind\":\"unformatted\",\"path\":{escaped}}}");
        }
    }
}

pub(crate) fn run(args: FmtArgs) -> Result<ExitCode, String> {
    let use_color = std::io::stderr().is_terminal();
    if args.stdin {
        let mut buf = Vec::new();
        std::io::Read::read_to_end(&mut std::io::stdin().lock(), &mut buf)
            .map_err(|e| format!("<stdin>: {e}"))?;
        let original = String::from_utf8(buf).map_err(|e| format!("<stdin>: {e}"))?;
        if lang_syntax::directive::is_suite_file(&original) {
            std::io::stdout()
                .write_all(original.as_bytes())
                .map_err(|e| e.to_string())?;
            return Ok(ExitCode::SUCCESS);
        }
        let Some(formatted) = format_buffer(
            PathBuf::from("<stdin>"),
            original.as_bytes(),
            args.message_format,
            use_color,
        )?
        else {
            return Ok(ExitCode::from(2));
        };
        if args.diff {
            print!("{}", unified_diff("<stdin>", &original, &formatted));
        } else if !args.check {
            std::io::stdout()
                .write_all(formatted.as_bytes())
                .map_err(|e| e.to_string())?;
        }
        if (args.check || args.diff) && formatted != original {
            if args.check {
                report_unformatted("<stdin>", args.message_format);
            }
            return Ok(ExitCode::FAILURE);
        }
        return Ok(ExitCode::SUCCESS);
    }

    let resolved = match resolve_cli_roots(
        args.paths,
        None,
        WorkspaceFlags {
            workspace: args.workspace,
            packages: args.packages,
        },
    ) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("{e}");
            return Ok(ExitCode::from(2));
        }
    };
    let files = match lang_driver::collect_ril_files_checked(&resolved.roots, &resolved.excludes) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("{e}");
            return Ok(ExitCode::from(2));
        }
    };
    let mut needs_formatting = false;
    let mut had_error = false;
    let mut sources = lang_source::span::SourceMap::default();
    let mut batch_items: Vec<(PathBuf, lang_source::span::FileId, String)> = Vec::new();
    for path in files {
        let bytes = match std::fs::read(&path) {
            Ok(b) => b,
            Err(e) => {
                eprintln!("{}: {e}", path.display());
                had_error = true;
                continue;
            }
        };
        let original = match String::from_utf8(bytes.clone()) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("{}: {e}", path.display());
                had_error = true;
                continue;
            }
        };
        if lang_syntax::directive::is_suite_file(&original) {
            continue;
        }
        match sources.add(path.clone(), &bytes) {
            Ok(file_id) => batch_items.push((path, file_id, original)),
            Err(diag) => {
                render_diagnostic(&diag, &sources, args.message_format, use_color)?;
                had_error = true;
            }
        }
    }
    let source_refs: Vec<&lang_source::span::SourceFile> = batch_items
        .iter()
        .filter_map(|(_, id, _)| sources.get(*id))
        .collect();
    let formatted_results = lang_driver::fmt_tool::format_batch_auto(&source_refs);
    for ((path, _, original), result) in batch_items.into_iter().zip(formatted_results) {
        let formatted = match result {
            Ok(text) => text,
            Err(diags) => {
                for diag in &diags {
                    render_diagnostic(diag, &sources, args.message_format, use_color)?;
                }
                had_error = true;
                continue;
            }
        };
        if formatted != original {
            if args.diff {
                let label = path.display().to_string();
                print!("{}", unified_diff(&label, &original, &formatted));
                needs_formatting = true;
            } else if args.check {
                report_unformatted(&path.display().to_string(), args.message_format);
                needs_formatting = true;
            } else {
                std::fs::write(&path, formatted).map_err(|e| format!("{}: {e}", path.display()))?;
            }
        }
    }
    if had_error {
        return Ok(ExitCode::from(2));
    }
    if (args.check || args.diff) && needs_formatting {
        return Ok(ExitCode::FAILURE);
    }
    Ok(ExitCode::SUCCESS)
}
