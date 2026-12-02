//! Shared helpers for comment-based tool directives (`-- lint:`, `--! lint:`, `-- @suite`).

/// Returns `true` if `trimmed_line` is a lint directive comment (`-- lint:` or `--! lint:`).
///
/// Used by `lang-syntax::fmt`, `lang-lint`, `lang-lsp::protocol::extract_doc_comment`, and
/// doc-comment checks so directive lines never break or pollute `--` documentation comments.
pub fn is_lint_directive_comment(trimmed_line: &str) -> bool {
    let rest = if let Some(after) = trimmed_line.strip_prefix("--!") {
        after
    } else if let Some(after) = trimmed_line.strip_prefix("--") {
        after
    } else {
        return false;
    };
    rest.trim_start().starts_with("lint:")
}

/// Returns `true` if `text` is a conformance test suite file (`-- @suite` on first non-empty line).
pub fn is_suite_file(text: &str) -> bool {
    text.lines()
        .find(|line| !line.trim().is_empty())
        .is_some_and(|first| first.trim_start().starts_with("-- @suite"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn recognizes_lint_directives_and_suite_headers() {
        assert!(is_lint_directive_comment("-- lint: allow(unused_binding)"));
        assert!(is_lint_directive_comment(
            "--! lint: allow(missing_doc_comment)"
        ));
        assert!(is_lint_directive_comment(
            "--   lint: expect(redundant_clone) -- reason"
        ));
        assert!(!is_lint_directive_comment("-- lint is a tool"));
        assert!(!is_lint_directive_comment("-- @suite foo"));
        assert!(is_suite_file("\n  -- @suite syntax\n"));
        assert!(!is_suite_file("-- normal doc\nfn main() -> () {}\n"));
    }
}
