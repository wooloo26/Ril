mod bounds;
mod complexity_and_pedantic;
mod control_and_idioms;
mod directives_and_core;
mod effects_and_safety;

use std::path::PathBuf;

use lang_lint::{LintConfig, lint_source};
use lang_source::span::{FileId, SourceFile};
use lang_syntax::parser::FileKind;

pub(crate) fn run(src: &str, config: &LintConfig) -> Result<lang_lint::LintReport, String> {
    let source = SourceFile::from_bytes(FileId(1), PathBuf::from("pkg/test.ril"), src.as_bytes())
        .map_err(|d| d.message)?;
    Ok(lint_source(&source, FileKind::Module, config))
}

pub(crate) fn run_exec(src: &str, config: &LintConfig) -> Result<lang_lint::LintReport, String> {
    let source = SourceFile::from_bytes(FileId(1), PathBuf::from("pkg/main.ril"), src.as_bytes())
        .map_err(|d| d.message)?;
    Ok(lint_source(&source, FileKind::Executable, config))
}

pub(crate) fn apply_safe_fixes(src: &str, report: &lang_lint::LintReport) -> String {
    let mut edits: Vec<(usize, usize, String)> = report
        .diagnostics
        .iter()
        .flat_map(|d| d.fixes.iter())
        .filter(|f| f.safety == lang_source::fix::FixSafety::Safe)
        .flat_map(|f| f.edits.iter())
        .map(|e| (e.span.start, e.span.end, e.replacement.clone()))
        .collect();
    edits.sort_by_key(|b| std::cmp::Reverse(b.0));
    let mut out = src.to_owned();
    for (start, end, repl) in edits {
        out.replace_range(start..end, &repl);
    }
    out
}
