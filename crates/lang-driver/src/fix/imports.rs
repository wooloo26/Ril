//! Stdlib symbol lookup and CST-safe `use ...` import insertion offset computation.

use std::path::Path;

use lang_hir::Program;
use lang_source::span::{FileId, SourceFile};
use lang_syntax::syntax::StmtKind;

use crate::PartialAnalysis;

/// Maps a standard library module identifier (e.g., `"Math"`) to its `(stem, pascal_name)` pair
/// (e.g., `("math", "Math")`), excluding `prelude`.
pub fn stdlib_module_for_symbol(ident: &str) -> Option<(&'static str, &'static str)> {
    lang_hir::stdlib_module_specs()
        .find(|&(stem, module_name)| stem != "prelude" && module_name == ident)
}

pub(super) fn file_has_import(partial: &PartialAnalysis, file_id: FileId, module: &str) -> bool {
    let Some(sf) = partial.sources.get(file_id) else {
        return false;
    };
    let needle = format!("use {module}");
    sf.text()
        .lines()
        .any(|line| line.trim_start().starts_with(&needle))
}

/// Computes a CST-safe byte offset for inserting a new `use ...` import line,
/// never splitting a doc comment from its following declaration.
pub fn import_insert_offset(sf: &SourceFile, hir: Option<&Program>) -> usize {
    let text = sf.text();
    if let Some(hir) = hir
        && let Some(file) = hir.files().find(|f| f.id == sf.id())
    {
        let file = file.original();
        let mut last_import_end: Option<usize> = None;
        for &stmt_id in &file.ast.items {
            let node = file.ast.stmt(stmt_id);
            if matches!(node.value.kind, StmtKind::Import(_)) {
                last_import_end = Some(node.span.end);
            }
        }
        if let Some(end) = last_import_end {
            if let Some(nl) = text.get(end..).and_then(|s| s.find('\n')) {
                return end + nl + 1;
            }
            return text.len();
        }
        if let Some(&first_item) = file.ast.items.first() {
            let item_start = file.ast.stmt(first_item).span.start;
            let prefix = text.get(..item_start).unwrap_or("");
            // Walk backward over consecutive `--` doc comment lines immediately preceding `first_item`.
            let mut cut = item_start;
            let mut offset = 0usize;
            let mut lines: Vec<(usize, &str)> = Vec::new();
            for line in prefix.split_inclusive('\n') {
                lines.push((offset, line));
                offset += line.len();
            }
            while let Some(&(line_start, line_text)) = lines.last() {
                let trimmed = line_text.trim();
                if trimmed.starts_with("--")
                    && !lang_syntax::directive::is_lint_directive_comment(trimmed)
                    && !trimmed.starts_with("-- @")
                {
                    cut = line_start;
                    lines.pop();
                } else {
                    break;
                }
            }
            return cut;
        }
    }
    // Fallback: skip leading `-- @` / `-- lint:` directives.
    let mut offset = 0usize;
    for line in text.split_inclusive('\n') {
        let trimmed = line.trim();
        if trimmed.starts_with("-- @") || lang_syntax::directive::is_lint_directive_comment(trimmed)
        {
            offset += line.len();
        } else {
            break;
        }
    }
    offset
}

pub(super) fn module_import_path(hir: &lang_hir::Program, path: &Path) -> Option<String> {
    let raw = path.to_string_lossy();
    if !raw.ends_with(".ril") {
        return None;
    }
    let key = hir.module_key_for(path);
    let norm = key.to_string_lossy().replace('\\', "/");
    if norm == "pkg" {
        let alias = hir.package_name("pkg").map(pascal_case)?;
        Some(format!("pkg as {alias}"))
    } else if norm.starts_with("pkg/") || norm.starts_with("std/") || !norm.is_empty() {
        Some(norm)
    } else {
        None
    }
}

pub(super) fn pascal_case(raw: &str) -> String {
    let mut out = String::new();
    let mut cap = true;
    for ch in raw.chars() {
        if ch == '_' || ch == '-' {
            cap = true;
        } else if cap {
            out.extend(ch.to_uppercase());
            cap = false;
        } else {
            out.push(ch);
        }
    }
    out
}
