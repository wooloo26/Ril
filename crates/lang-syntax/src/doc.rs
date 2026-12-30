//! Leading `--` doc-comment extraction shared by `lang-lsp` and `ril doc`.

use crate::directive::is_lint_directive_comment;

/// Extracts contiguous leading `--` doc comments immediately above `decl_offset`.
///
/// Lint directives (`-- lint: ...`, `--! lint: ...`) immediately adjacent to the
/// declaration are skipped without breaking the comment block.
/// If `normalize_doctest_fences` is `true`, fenced tags such as `` ```ril,no_run ``
/// are normalized to `` ```ril `` for editor hover Markdown rendering.
pub fn extract_doc_comment(
    text: &str,
    decl_offset: usize,
    normalize_doctest_fences: bool,
) -> Option<String> {
    let clamped = decl_offset.min(text.len());
    let decl_line = text
        .as_bytes()
        .get(..clamped)
        .map_or(0, |slice| slice.iter().filter(|&&b| b == b'\n').count());
    if decl_line == 0 {
        return None;
    }
    let lines: Vec<&str> = text.lines().collect();
    let mut collected = Vec::new();
    let mut line_idx = decl_line;
    while line_idx > 0 {
        line_idx -= 1;
        let trimmed = lines.get(line_idx).map(|s| s.trim()).unwrap_or("");
        if is_lint_directive_comment(trimmed) {
            continue;
        }
        if let Some(rest) = trimmed.strip_prefix("--") {
            let cleaned = rest.strip_prefix(' ').unwrap_or(rest);
            let normalized = if normalize_doctest_fences && cleaned.starts_with("```ril,") {
                "```ril"
            } else {
                cleaned
            };
            collected.push(normalized);
        } else {
            break;
        }
    }
    if collected.is_empty() {
        return None;
    }
    collected.reverse();
    let doc = collected.join("\n").trim().to_owned();
    (!doc.is_empty()).then_some(doc)
}

/// Extracts the leading file-level module doc comment (contiguous `--` lines at
/// the top of a file, skipping leading `--! lint:` directives and stopping at the
/// first blank line or non-comment line).
pub fn extract_module_doc(text: &str) -> Option<String> {
    let mut lines = Vec::new();
    for raw in text.lines() {
        let trimmed = raw.trim();
        if is_lint_directive_comment(trimmed) {
            continue;
        }
        if let Some(rest) = trimmed.strip_prefix("--") {
            let cleaned = rest.strip_prefix(' ').unwrap_or(rest);
            lines.push(cleaned);
        } else if trimmed.is_empty() && lines.is_empty() {
            continue;
        } else {
            break;
        }
    }
    let doc = lines.join("\n").trim().to_owned();
    (!doc.is_empty()).then_some(doc)
}
