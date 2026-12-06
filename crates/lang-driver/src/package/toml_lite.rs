//! Zero-dependency TOML subset parser used by `ril.toml` manifest loading.
//!
//! Supports section headers, `#` comments, basic/literal strings, multi-line arrays and
//! inline tables, booleans, and underscore-separated integers.

/// Strips a trailing `# ...` comment outside single- or double-quoted strings.
pub(super) fn strip_comment(raw: &str) -> &str {
    let mut in_double = false;
    let mut in_single = false;
    let mut escaped = false;
    for (idx, ch) in raw.char_indices() {
        if in_double {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_double = false;
            }
        } else if in_single {
            if ch == '\'' {
                in_single = false;
            }
        } else {
            match ch {
                '"' => in_double = true,
                '\'' => in_single = true,
                '#' => return raw.get(..idx).unwrap_or(raw),
                _ => {}
            }
        }
    }
    raw
}

/// Unquotes a TOML basic (`"..."`) or literal (`'...'`) string.
pub(super) fn unquote_string(raw: &str) -> Option<String> {
    let trimmed = raw.trim();
    if let Some(inner) = trimmed.strip_prefix('"').and_then(|s| s.strip_suffix('"')) {
        let mut out = String::with_capacity(inner.len());
        let mut chars = inner.chars();
        while let Some(ch) = chars.next() {
            if ch == '\\' {
                match chars.next()? {
                    '"' => out.push('"'),
                    '\\' => out.push('\\'),
                    'n' => out.push('\n'),
                    'r' => out.push('\r'),
                    't' => out.push('\t'),
                    other => {
                        out.push('\\');
                        out.push(other);
                    }
                }
            } else {
                out.push(ch);
            }
        }
        Some(out)
    } else {
        trimmed
            .strip_prefix('\'')
            .and_then(|s| s.strip_suffix('\''))
            .map(str::to_owned)
    }
}

/// Net nesting delta for `[`/`]` and `{`/`}` delimiters outside string literals.
fn delimiter_depth_delta(line: &str) -> isize {
    let mut in_double = false;
    let mut in_single = false;
    let mut escaped = false;
    let mut delta = 0isize;
    for ch in line.chars() {
        if in_double {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_double = false;
            }
        } else if in_single {
            if ch == '\'' {
                in_single = false;
            }
        } else {
            match ch {
                '"' => in_double = true,
                '\'' => in_single = true,
                '[' | '{' => delta += 1,
                ']' | '}' => delta -= 1,
                _ => {}
            }
        }
    }
    delta
}

/// Strips comments and joins multi-line `[...]` arrays and `{...}` inline tables into
/// `(start_line_no, logical_line)` pairs.
pub(super) fn collect_logical_entries(text: &str) -> Result<Vec<(usize, String)>, String> {
    let mut pending: Option<(usize, String)> = None;
    let mut depth = 0isize;
    let mut entries: Vec<(usize, String)> = Vec::new();

    for (idx, raw_line) in text.lines().enumerate() {
        let line_no = idx + 1;
        let line = strip_comment(raw_line).trim();
        if line.is_empty() {
            continue;
        }
        if let Some((start_line, mut buf)) = pending.take() {
            buf.push(' ');
            buf.push_str(line);
            depth += delimiter_depth_delta(line);
            if depth < 0 {
                return Err(format!("ril.toml:{line_no}: unexpected closing delimiter"));
            }
            if depth == 0 {
                entries.push((start_line, buf));
            } else {
                pending = Some((start_line, buf));
            }
            continue;
        }
        if line.starts_with('[') && line.ends_with(']') && !line.contains('=') {
            entries.push((line_no, line.to_owned()));
            continue;
        }
        let delta = delimiter_depth_delta(line);
        if delta < 0 {
            return Err(format!("ril.toml:{line_no}: unexpected closing delimiter"));
        }
        if delta > 0 {
            depth = delta;
            pending = Some((line_no, line.to_owned()));
        } else {
            entries.push((line_no, line.to_owned()));
        }
    }

    if let Some((start_line, _)) = pending {
        return Err(format!(
            "ril.toml:{start_line}: unclosed `[` or `{{` delimiter"
        ));
    }

    Ok(entries)
}

/// Parses a TOML string array (`["a", "b"]`, allowing trailing comma).
pub(super) fn parse_string_array(
    raw: &str,
    line_no: usize,
    key: &str,
) -> Result<Vec<String>, String> {
    let trimmed = raw.trim();
    let Some(inner) = trimmed.strip_prefix('[').and_then(|s| s.strip_suffix(']')) else {
        return Err(format!(
            "ril.toml:{line_no}: expected string array `[...]` for `{key}`"
        ));
    };
    let mut items = Vec::new();
    let bytes = inner.as_bytes();
    let mut i = 0usize;
    let skip_ws = |idx: &mut usize| {
        while bytes.get(*idx).is_some_and(u8::is_ascii_whitespace) {
            *idx += 1;
        }
    };
    skip_ws(&mut i);
    while let Some(&quote) = bytes.get(i) {
        let start = i;
        if quote != b'"' && quote != b'\'' {
            return Err(format!(
                "ril.toml:{line_no}: expected quoted string element in `{key}` array"
            ));
        }
        i += 1;
        let mut escaped = false;
        let mut closed = false;
        while let Some(&b) = bytes.get(i) {
            if quote == b'"' {
                if escaped {
                    escaped = false;
                } else if b == b'\\' {
                    escaped = true;
                } else if b == b'"' {
                    i += 1;
                    closed = true;
                    break;
                }
            } else if b == b'\'' {
                i += 1;
                closed = true;
                break;
            }
            i += 1;
        }
        if !closed {
            return Err(format!(
                "ril.toml:{line_no}: unterminated string in `{key}` array"
            ));
        }
        let token = inner
            .get(start..i)
            .ok_or_else(|| format!("ril.toml:{line_no}: invalid string slice in `{key}` array"))?;
        let val = unquote_string(token).ok_or_else(|| {
            format!("ril.toml:{line_no}: invalid string literal `{token}` in `{key}`")
        })?;
        items.push(val);
        skip_ws(&mut i);
        if let Some(&next) = bytes.get(i) {
            if next == b',' {
                i += 1;
                skip_ws(&mut i);
            } else {
                return Err(format!(
                    "ril.toml:{line_no}: expected `,` between elements in `{key}` array"
                ));
            }
        }
    }
    Ok(items)
}

/// Splits a TOML inline table `{ k1 = v1, k2 = v2 }` into `(key, raw_value)` entries using
/// quote- and delimiter-aware comma splitting.
pub(super) fn parse_inline_table(raw: &str) -> Option<Vec<(&str, &str)>> {
    let inner = raw
        .trim()
        .strip_prefix('{')
        .and_then(|s| s.strip_suffix('}'))?;
    let mut entries = Vec::new();
    for segment in split_top_level_commas(inner) {
        let segment = segment.trim();
        if segment.is_empty() {
            continue;
        }
        let (k, v) = segment.split_once('=')?;
        entries.push((k.trim(), v.trim()));
    }
    Some(entries)
}

fn split_top_level_commas(input: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut start = 0usize;
    let mut in_double = false;
    let mut in_single = false;
    let mut escaped = false;
    let mut depth = 0usize;

    for (idx, ch) in input.char_indices() {
        if in_double {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_double = false;
            }
        } else if in_single {
            if ch == '\'' {
                in_single = false;
            }
        } else {
            match ch {
                '"' => in_double = true,
                '\'' => in_single = true,
                '[' | '{' => depth += 1,
                ']' | '}' => depth = depth.saturating_sub(1),
                ',' if depth == 0 => {
                    if let Some(slice) = input.get(start..idx) {
                        parts.push(slice);
                    }
                    start = idx + 1;
                }
                _ => {}
            }
        }
    }
    if let Some(tail) = input.get(start..) {
        parts.push(tail);
    }
    parts
}

/// Parses a TOML unsigned integer literal, permitting `_` digit separators.
pub(super) fn parse_u64(raw: &str) -> Result<u64, std::num::ParseIntError> {
    if raw.contains('_') {
        raw.replace('_', "").parse::<u64>()
    } else {
        raw.parse::<u64>()
    }
}

/// Parses a TOML `usize` integer literal, permitting `_` digit separators.
pub(super) fn parse_usize(raw: &str) -> Result<usize, std::num::ParseIntError> {
    if raw.contains('_') {
        raw.replace('_', "").parse::<usize>()
    } else {
        raw.parse::<usize>()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn strip_comment_preserves_hashes_inside_quotes() {
        assert_eq!(
            strip_comment("name = \"a#b\" # trailing"),
            "name = \"a#b\" "
        );
        assert_eq!(strip_comment("name = 'a#b' # trailing"), "name = 'a#b' ");
    }

    #[test]
    fn multiline_array_and_inline_table() {
        let src = r#"
[targets]
paths = [
    "src", # comment
    "tools",
]
[dependencies]
my_dep = {
    path = "../dir,with,commas/pkg",
}
"#;
        let entries = collect_logical_entries(src).expect("valid toml");
        assert_eq!(entries.len(), 4);
        let (_, paths_line) = &entries[1];
        let (_, val) = paths_line.split_once('=').expect("kv");
        let arr = parse_string_array(val, 3, "targets.paths").expect("array");
        assert_eq!(arr, vec!["src", "tools"]);

        let (_, dep_line) = &entries[3];
        let (_, dep_val) = dep_line.split_once('=').expect("kv");
        let tbl = parse_inline_table(dep_val).expect("inline table");
        assert_eq!(tbl, vec![("path", "\"../dir,with,commas/pkg\"")]);
        assert_eq!(
            unquote_string(tbl[0].1).as_deref(),
            Some("../dir,with,commas/pkg")
        );
    }

    #[test]
    fn parse_integer_with_underscores() {
        assert_eq!(parse_u64("5_000"), Ok(5000));
        assert_eq!(parse_usize("1_024"), Ok(1024));
    }
}
