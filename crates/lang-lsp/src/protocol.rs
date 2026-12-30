use std::{
    io::{BufRead, Write},
    path::{Path, PathBuf},
};

use lang_source::span::{SourceFile, SourceMap, Span};
use serde_json::{Value, json};

pub(crate) fn read_message<R: BufRead>(reader: &mut R) -> Result<Option<Value>, String> {
    let mut content_length: Option<usize> = None;
    let mut line = String::new();
    loop {
        line.clear();
        let read = reader.read_line(&mut line).map_err(|e| e.to_string())?;
        if read == 0 {
            return Ok(None);
        }
        let trimmed = line.trim();
        if trimmed.is_empty() {
            break;
        }
        if let Some(rest) = trimmed
            .strip_prefix("Content-Length:")
            .or_else(|| trimmed.strip_prefix("content-length:"))
        {
            content_length = Some(
                rest.trim()
                    .parse::<usize>()
                    .map_err(|e| format!("invalid Content-Length: {e}"))?,
            );
        }
    }
    let len = content_length.ok_or_else(|| "missing Content-Length header".to_owned())?;
    let mut buf = vec![0u8; len];
    reader.read_exact(&mut buf).map_err(|e| e.to_string())?;
    let value: Value = serde_json::from_slice(&buf).map_err(|e| e.to_string())?;
    Ok(Some(value))
}

pub(crate) fn write_message<W: Write>(writer: &mut W, value: &Value) -> Result<(), String> {
    let body = serde_json::to_vec(value).map_err(|e| e.to_string())?;
    write!(writer, "Content-Length: {}\r\n\r\n", body.len()).map_err(|e| e.to_string())?;
    writer.write_all(&body).map_err(|e| e.to_string())?;
    writer.flush().map_err(|e| e.to_string())
}

pub(crate) fn percent_decode(raw: &str) -> String {
    let bytes = raw.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes.get(i) == Some(&b'%')
            && let (Some(&hi), Some(&lo)) = (bytes.get(i + 1), bytes.get(i + 2))
            && let (Some(h), Some(l)) = (hex_val(hi), hex_val(lo))
        {
            out.push((h << 4) | l);
            i += 3;
            continue;
        }
        if let Some(&b) = bytes.get(i) {
            out.push(b);
        }
        i += 1;
    }
    String::from_utf8(out).unwrap_or_else(|_| raw.to_owned())
}

const fn hex_val(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

pub(crate) fn uri_to_fs_path(uri: &str) -> Option<PathBuf> {
    let rest = uri.strip_prefix("file://")?;
    let path_str = rest.strip_prefix("localhost").unwrap_or(rest);
    if path_str.is_empty() {
        None
    } else {
        Some(PathBuf::from(percent_decode(path_str)))
    }
}

pub(crate) fn fs_path_to_uri(path: &Path) -> String {
    let normalized = path.to_string_lossy().replace('\\', "/");
    if normalized.starts_with('/') {
        format!("file://{normalized}")
    } else {
        format!("file:///{normalized}")
    }
}

pub(crate) fn uri_to_logical_path(uri: &str) -> PathBuf {
    let stripped = uri.strip_prefix("file://").unwrap_or(uri);
    let file_name = Path::new(stripped)
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("main.ril");
    Path::new("pkg").join(file_name)
}

/// Converts a 0-based LSP `(line, utf16_col)` position to a byte offset in `text`.
pub(crate) fn line_col_to_offset(
    text: &str,
    target_line: usize,
    target_col: usize,
) -> Option<usize> {
    let mut line = 0usize;
    let mut col = 0usize;
    for (idx, ch) in text.char_indices() {
        if line == target_line && col >= target_col {
            return Some(idx);
        }
        if ch == '\n' {
            if line == target_line {
                return Some(idx);
            }
            line += 1;
            col = 0;
        } else {
            col += ch.len_utf16();
        }
    }
    (line == target_line).then_some(text.len())
}

/// Applies an LSP `textDocument/didChange` `contentChanges` array in order, supporting both
/// incremental UTF-16 ranged edits (`textDocumentSync: 2`) and full-document replacement
/// when `range` is omitted.
pub(crate) fn apply_content_changes(doc: &mut String, changes: &[Value]) -> bool {
    let mut applied = false;
    for change in changes {
        let Some(raw_text) = change.get("text").and_then(Value::as_str) else {
            continue;
        };
        let normalized = if raw_text.contains("\r\n") {
            raw_text.replace("\r\n", "\n")
        } else {
            raw_text.to_owned()
        };
        if let Some(range) = change.get("range")
            && let (Some(sl), Some(sc), Some(el), Some(ec)) = (
                range.pointer("/start/line").and_then(Value::as_u64),
                range.pointer("/start/character").and_then(Value::as_u64),
                range.pointer("/end/line").and_then(Value::as_u64),
                range.pointer("/end/character").and_then(Value::as_u64),
            )
            && let (Ok(sl), Ok(sc), Ok(el), Ok(ec)) = (
                usize::try_from(sl),
                usize::try_from(sc),
                usize::try_from(el),
                usize::try_from(ec),
            )
            && let (Some(start), Some(end)) = (
                line_col_to_offset(doc, sl, sc),
                line_col_to_offset(doc, el, ec),
            )
            && start <= end
            && end <= doc.len()
            && doc.is_char_boundary(start)
            && doc.is_char_boundary(end)
        {
            doc.replace_range(start..end, &normalized);
            applied = true;
        } else {
            *doc = normalized;
            applied = true;
        }
    }
    applied
}

/// Converts a byte offset in `text` to 0-based LSP `(line, utf16_col)`.
pub(crate) fn offset_to_line_col(text: &str, offset: usize) -> (usize, usize) {
    let clamped = offset.min(text.len());
    let mut line = 0usize;
    let mut col = 0usize;
    for (idx, ch) in text.char_indices() {
        if idx >= clamped {
            break;
        }
        if ch == '\n' {
            line += 1;
            col = 0;
        } else {
            col += ch.len_utf16();
        }
    }
    (line, col)
}

pub(crate) fn span_to_lsp_range(sources: &SourceMap, span: Span) -> Option<Value> {
    let file = sources.get(span.file)?;
    span_to_file_range(file, span)
}

pub(crate) fn span_to_file_range(file: &SourceFile, span: Span) -> Option<Value> {
    let text = file.text();
    let (start_line, start_col) = offset_to_line_col(text, span.start);
    let (end_line, end_col) = offset_to_line_col(text, span.end.max(span.start));
    Some(json!({
        "start": { "line": start_line, "character": start_col },
        "end": { "line": end_line, "character": end_col }
    }))
}

pub(crate) fn zero_range() -> Value {
    json!({
        "start": { "line": 0, "character": 0 },
        "end": { "line": 0, "character": 0 }
    })
}

pub(crate) fn extract_position(params: &Value) -> Option<(&str, usize, usize)> {
    let uri = params.pointer("/textDocument/uri")?.as_str()?;
    let line = usize::try_from(params.pointer("/position/line")?.as_u64()?).ok()?;
    let character = usize::try_from(params.pointer("/position/character")?.as_u64()?).ok()?;
    Some((uri, line, character))
}

/// Static hover and completion metadata for built-in symbols (`FileId::BUILTIN`).
pub(crate) struct BuiltinDoc {
    pub signature: &'static str,
    pub detail: &'static str,
    pub kind: u32,
    pub doc: &'static str,
}

/// Returns hover/completion documentation for built-in language primitives.
pub(crate) fn builtin_doc(name: &str) -> Option<BuiltinDoc> {
    Some(match name {
        "bool" => BuiltinDoc {
            signature: "primitive type bool",
            detail: "built-in value type",
            kind: 7,
            doc: "Copy-by-value boolean type (`true` / `false`). Forbids `ref`, `mut`, and `^mut` access modes.",
        },
        "int" => BuiltinDoc {
            signature: "primitive type int",
            detail: "built-in value type",
            kind: 7,
            doc: "Copy-by-value arbitrary-precision signed integer. Overflow cannot wrap; division or shift defects panic (or fail static evaluation with `E0831`). Forbids `ref`, `mut`, and `^mut` access modes.",
        },
        "f32" => BuiltinDoc {
            signature: "primitive type f32",
            detail: "built-in value type",
            kind: 7,
            doc: "Copy-by-value IEEE 754 binary32 floating-point number (4-byte flat scalar, immediate tagged value with zero heap allocation). Float literals infer `f32` contextually. Convert explicitly with `Int::to_float<f32>`, `Float::to_f64`, or `Float::to_f32`. Not eligible as a `Map` key or `Set` element (`E0328`).",
        },
        "f64" => BuiltinDoc {
            signature: "primitive type f64",
            detail: "built-in value type",
            kind: 7,
            doc: "Copy-by-value IEEE 754 binary64 floating-point number. Convert explicitly with `Int::to_float<f64>`, `Float::to_int_truncating`, or `Float::to_f32`. Not eligible as a `Map` key or `Set` element (`E0328`).",
        },
        "str" => BuiltinDoc {
            signature: "primitive type str",
            detail: "built-in value type",
            kind: 7,
            doc: "Copy-by-value immutable UTF-8 string. `len(s)` counts Unicode scalar values; helpers live in `std/string`.",
        },
        "bytes" => BuiltinDoc {
            signature: "primitive type bytes",
            detail: "built-in value type",
            kind: 7,
            doc: "Copy-by-value immutable byte sequence (`bytes\"...\"`). `len(b)` counts bytes; helpers live in `std/bytes`.",
        },
        "never" => BuiltinDoc {
            signature: "primitive type never",
            detail: "built-in bottom type",
            kind: 7,
            doc: "Uninhabited bottom type for expressions that never complete normally (`panic`, `Meta::compile_error`, `return`, `break`, `continue`, `recur(...)`, or non-terminating `loop` expressions). Coerces to any expected type.",
        },
        "type" => BuiltinDoc {
            signature: "primitive type type<T>",
            detail: "static type-value kind / type<T>",
            kind: 7,
            doc: "Static-only type value. Bare `type` is the return form of a transparent `type fn`; `type<T>` is the exact type of quoted `<T>`. Unquote in type position with `<tv>`. Forbidden in runtime storage (`E0816`).",
        },
        _ => return None,
    })
}

/// Extracts contiguous leading `--` doc comments immediately above `decl_offset`.
pub(crate) fn extract_doc_comment(text: &str, decl_offset: usize) -> Option<String> {
    let (decl_line, _) = offset_to_line_col(text, decl_offset);
    if decl_line == 0 {
        return None;
    }
    let lines: Vec<&str> = text.lines().collect();
    let mut collected = Vec::new();
    let mut line_idx = decl_line;
    while line_idx > 0 {
        line_idx -= 1;
        let trimmed = lines.get(line_idx).map(|s| s.trim()).unwrap_or("");
        if lang_syntax::directive::is_lint_directive_comment(trimmed) {
            continue;
        }
        if let Some(rest) = trimmed.strip_prefix("--") {
            let cleaned = rest.strip_prefix(' ').unwrap_or(rest);
            // Normalize doctest fence tags (`ril,no_run`, `ril,ignore`) so VS Code Markdown renders Ril highlighting.
            let normalized = if cleaned.starts_with("```ril,") {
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

/// Returns the 0-based line index at which a new `use ...` import line should be inserted.
///
/// Places imports immediately after the last top-level `use` statement, or—when a file has no
/// imports yet—after any leading `--! lint:` file directives / header comments and *before* the
/// first declaration's attached doc comments and `meta(...)` attributes.
pub(crate) fn import_insert_line(text: &str) -> usize {
    let lines: Vec<&str> = text.lines().collect();
    let mut last_use_line: Option<usize> = None;
    let mut first_code_line: Option<usize> = None;
    for (idx, raw) in lines.iter().enumerate() {
        let trimmed = raw.trim();
        if trimmed.is_empty() || trimmed.starts_with("--") {
            continue;
        }
        if first_code_line.is_none() {
            first_code_line = Some(idx);
        }
        let is_import = (trimmed.starts_with("use ")
            || trimmed.starts_with("pub use ")
            || trimmed.starts_with("pkg use "))
            && !trimmed.contains('"');
        if is_import && trimmed.contains('/') {
            last_use_line = Some(idx);
        } else if last_use_line.is_some() {
            break;
        }
    }
    if let Some(line) = last_use_line {
        return line + 1;
    }
    let Some(mut anchor) = first_code_line else {
        return 0;
    };
    // Walk back across contiguous leading doc comments / directives directly attached to the first
    // declaration, stopping before any blank line or `--! lint:` file-wide directive.
    while anchor > 0 {
        let prev = lines.get(anchor - 1).map_or("", |l| l.trim());
        if prev.starts_with("--!") || !prev.starts_with("--") {
            break;
        }
        anchor -= 1;
    }
    anchor
}

#[cfg(test)]
mod tests {
    use super::{builtin_doc, extract_doc_comment};

    #[test]
    fn extract_doc_comment_preserves_blank_paragraphs_and_fenced_examples() {
        let src = "-- Module header\n\n-- Computes length.\n--\n-- ```ril\n--     let n = len([1, 2])\n-- ```\npub fn len() -> int\n";
        let decl_offset = src.find("pub fn len").unwrap();
        let doc = extract_doc_comment(src, decl_offset).unwrap();
        assert_eq!(
            doc,
            "Computes length.\n\n```ril\n    let n = len([1, 2])\n```"
        );
    }

    #[test]
    fn builtin_doc_covers_all_language_primitives() {
        for name in ["bool", "int", "f32", "f64", "str", "bytes", "never", "type"] {
            let info =
                builtin_doc(name).unwrap_or_else(|| panic!("missing builtin_doc for {name}"));
            assert!(!info.signature.is_empty());
            assert!(!info.detail.is_empty());
            assert!(!info.doc.is_empty());
        }
    }
}
