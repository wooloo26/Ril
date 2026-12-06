use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
    path::{Component, Path, PathBuf},
};

#[derive(Clone, Debug)]
struct Diag {
    path: PathBuf,
    line: usize,
    col: usize,
    code: &'static str,
    message: String,
}

#[derive(Clone, Debug)]
struct CodeBlock {
    path: PathBuf,
    line: usize,
    language: String,
    content: String,
    sections: Vec<String>,
}

#[derive(Clone, Debug)]
struct Link {
    target: String,
    line: usize,
}

#[derive(Clone, Debug)]
struct Document {
    anchors: BTreeSet<String>,
    links: Vec<Link>,
    blocks: Vec<CodeBlock>,
    diagnostics: Vec<Diag>,
}

struct RefUse {
    name: String,
    line: usize,
    col: usize,
}

struct Production {
    name: String,
    path: PathBuf,
    line: usize,
    refs: Vec<RefUse>,
}

enum TokKind {
    Name(String),
    StrLit,
    CharClass,
    Pipe,
    Star,
    Plus,
    LeftBracket,
    RightBracket,
    LeftBrace,
    RightBrace,
    LeftParen,
    RightParen,
    Eof,
}

struct Tok {
    kind: TokKind,
    line: usize,
    col: usize,
}

fn slice_utf8(data: &[u8], lo: usize, hi: usize) -> &str {
    data.get(lo..hi)
        .and_then(|s| std::str::from_utf8(s).ok())
        .unwrap_or("")
}

fn find_byte(data: &[u8], start: usize, target: u8) -> usize {
    let mut cur = start;
    while let Some(&b) = data.get(cur) {
        if b == target {
            break;
        }
        cur += 1;
    }
    cur
}

fn count_byte_run(data: &[u8], start: usize, target: u8) -> (usize, usize) {
    let mut cur = start;
    let mut count = 0;
    while data.get(cur) == Some(&target) {
        cur += 1;
        count += 1;
    }
    (cur, count)
}

fn strip_heading_inline(text: &str) -> String {
    let data = text.as_bytes();
    let mut out = String::new();
    let mut i = 0;
    while let Some(&c) = data.get(i) {
        if c == b'`' || c == b'*' {
            i += 1;
            continue;
        }
        if c == b'[' {
            let j = find_byte(data, i + 1, b']');
            if data.get(j) == Some(&b']') && data.get(j + 1) == Some(&b'(') {
                let k = find_byte(data, j + 2, b')');
                if data.get(k) == Some(&b')') {
                    out.push_str(&strip_heading_inline(slice_utf8(data, i + 1, j)));
                    i = k + 1;
                    continue;
                }
            }
        }
        if let Some(ch) = text.get(i..).and_then(|s| s.chars().next()) {
            out.push(ch);
            i += ch.len_utf8();
        } else {
            i += 1;
        }
    }
    out
}

fn heading_anchor(raw_heading: &str, used: &mut BTreeSet<String>) -> String {
    let plain = strip_heading_inline(raw_heading).to_ascii_lowercase();
    let mut base = String::new();
    for ch in plain.chars() {
        if ch == ' ' {
            base.push('-');
        } else if ch.is_ascii_lowercase()
            || ch.is_ascii_digit()
            || ch == '-'
            || ch == '_'
            || !ch.is_ascii()
        {
            base.push(ch);
        }
    }
    let mut anchor = base.clone();
    let mut suffix = 0usize;
    while used.contains(&anchor) {
        suffix += 1;
        anchor = format!("{base}-{suffix}");
    }
    used.insert(anchor.clone());
    anchor
}

fn scan_html_anchors(line: &str, anchors: &mut BTreeSet<String>) {
    let data = line.as_bytes();
    let mut i = 0;
    while i + 5 < data.len() {
        if data.get(i..i + 4) == Some(b"id=\"") {
            let start = i + 4;
            let end = find_byte(data, start, b'"');
            if end < data.len() {
                anchors.insert(slice_utf8(data, start, end).to_owned());
                i = end + 1;
                continue;
            }
        }
        if data.get(i..i + 6) == Some(b"name=\"") {
            let start = i + 6;
            let end = find_byte(data, start, b'"');
            if end < data.len() {
                anchors.insert(slice_utf8(data, start, end).to_owned());
                i = end + 1;
                continue;
            }
        }
        i += 1;
    }
}

fn skip_inline_code(data: &[u8], start: usize) -> usize {
    let (mut cur, ticks) = count_byte_run(data, start, b'`');
    while let Some(&b) = data.get(cur) {
        if b != b'`' {
            cur += 1;
            continue;
        }
        let (after_close, close) = count_byte_run(data, cur, b'`');
        if close == ticks {
            return after_close;
        }
        cur = after_close.max(cur + 1);
    }
    cur
}

fn scan_link_target(data: &[u8], start_pos: usize) -> (usize, String) {
    let mut start = start_pos;
    while matches!(data.get(start), Some(b' ' | b'\t')) {
        start += 1;
    }
    let mut end = start;
    let mut depth = 0usize;
    loop {
        let Some(&ch) = data.get(end) else {
            return (end, String::new());
        };
        match ch {
            b'(' => {
                depth += 1;
                end += 1;
            }
            b')' => {
                if depth == 0 {
                    break;
                }
                depth -= 1;
                end += 1;
            }
            b' ' | b'\t' if depth == 0 => break,
            _ => end += 1,
        }
    }
    let raw = slice_utf8(data, start, end);
    let target = raw
        .strip_prefix('<')
        .and_then(|s| s.strip_suffix('>'))
        .unwrap_or(raw);
    (end, target.to_owned())
}

fn scan_links(line: &str, line_no: usize, links: &mut Vec<Link>) {
    let data = line.as_bytes();
    let mut i = 0;
    while let Some(&c) = data.get(i) {
        if c == b'`' {
            let after = skip_inline_code(data, i);
            i = after.max(i + 1);
            continue;
        }
        if c == b']' && data.get(i + 1) == Some(&b'(') {
            let (end, target) = scan_link_target(data, i + 2);
            if !target.is_empty() {
                links.push(Link {
                    target,
                    line: line_no,
                });
            }
            i = (end + 1).max(i + 1);
            continue;
        }
        i += 1;
    }
}

fn percent_decode(s: &str) -> String {
    let data = s.as_bytes();
    let mut out = String::new();
    let mut i = 0;
    while let Some(&b) = data.get(i) {
        if b == b'%'
            && let Some(hex) = data
                .get(i + 1..i + 3)
                .and_then(|h| std::str::from_utf8(h).ok())
            && let Ok(code) = u32::from_str_radix(hex, 16)
            && let Some(ch) = char::from_u32(code)
        {
            out.push(ch);
            i += 3;
            continue;
        }
        if let Some(ch) = s.get(i..).and_then(|rest| rest.chars().next()) {
            out.push(ch);
            i += ch.len_utf8();
        } else {
            i += 1;
        }
    }
    out
}

fn has_url_scheme(target: &str) -> bool {
    let mut bytes = target.bytes();
    let Some(first) = bytes.next() else {
        return false;
    };
    if !first.is_ascii_alphabetic() {
        return false;
    }
    for c in bytes {
        if c == b':' {
            return true;
        }
        if !c.is_ascii_alphanumeric() && !matches!(c, b'+' | b'-' | b'.') {
            return false;
        }
    }
    false
}

fn normalize_path(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for comp in path.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                if !out.pop() {
                    out.push(comp.as_os_str());
                }
            }
            other => out.push(other.as_os_str()),
        }
    }
    out
}

fn parse_document(path: &Path, text: &str) -> Document {
    let mut anchors = BTreeSet::new();
    let mut links = Vec::new();
    let mut blocks = Vec::new();
    let mut diagnostics = Vec::new();
    let mut sec_levels: Vec<usize> = Vec::new();
    let mut sec_titles: Vec<String> = Vec::new();

    let mut prev_level = 0usize;
    let mut in_fence = false;
    let mut fence_char = 0u8;
    let mut fence_len = 0usize;
    let mut fence_line = 0usize;
    let mut fence_lang = String::new();
    let mut fence_body = String::new();

    for (idx, raw) in text.lines().enumerate() {
        let line_no = idx + 1;
        let trimmed = raw.trim_start();
        let tdata = trimmed.as_bytes();

        let fence_info = match tdata.first().copied() {
            Some(c0 @ (b'`' | b'~')) => {
                let run = tdata.iter().take_while(|&&b| b == c0).count();
                (run >= 3).then_some((c0, run))
            }
            _ => None,
        };

        if let Some((ch, run)) = fence_info {
            let info = slice_utf8(tdata, run, tdata.len()).trim();
            if !in_fence {
                let next_lang = info.split_once(' ').map_or(info, |(first, _)| first);
                if next_lang.is_empty() {
                    diagnostics.push(Diag {
                        path: path.to_path_buf(),
                        line: line_no,
                        col: 1,
                        code: "MD003",
                        message: "code fence needs a language tag".to_owned(),
                    });
                }
                fence_body.clear();
                in_fence = true;
                fence_char = ch;
                fence_len = run;
                fence_line = line_no;
                fence_lang = next_lang.to_owned();
                continue;
            } else if ch == fence_char && run >= fence_len && info.is_empty() {
                blocks.push(CodeBlock {
                    path: path.to_path_buf(),
                    line: fence_line + 1,
                    language: std::mem::take(&mut fence_lang),
                    content: std::mem::take(&mut fence_body),
                    sections: sec_titles.clone(),
                });
                in_fence = false;
                fence_char = 0;
                fence_len = 0;
                continue;
            }
        }

        if in_fence {
            fence_body.push_str(raw);
            fence_body.push('\n');
            continue;
        }

        if tdata.first() == Some(&b'#') {
            let level = tdata.iter().take(7).take_while(|&&b| b == b'#').count();
            if (1..=6).contains(&level)
                && (level == tdata.len() || matches!(tdata.get(level), Some(b' ' | b'\t')))
            {
                let heading = slice_utf8(tdata, level, tdata.len()).trim().to_owned();
                let _ = heading_anchor(&heading, &mut anchors);
                if level > prev_level + 1 {
                    diagnostics.push(Diag {
                        path: path.to_path_buf(),
                        line: line_no,
                        col: 1,
                        code: "MD001",
                        message: format!("heading skips to level {level}"),
                    });
                }
                while sec_levels.last().is_some_and(|&l| l >= level) {
                    let _ = sec_levels.pop();
                    let _ = sec_titles.pop();
                }
                sec_levels.push(level);
                sec_titles.push(heading);
                prev_level = level;
            }
        }

        scan_html_anchors(raw, &mut anchors);
        scan_links(raw, line_no, &mut links);
    }

    if in_fence {
        diagnostics.push(Diag {
            path: path.to_path_buf(),
            line: fence_line,
            col: 1,
            code: "MD002",
            message: "unclosed code fence".to_owned(),
        });
    }

    Document {
        anchors,
        links,
        blocks,
        diagnostics,
    }
}

fn doc_has_anchor(
    resolved: &Path,
    frag: &str,
    docs: &BTreeMap<PathBuf, Document>,
    extra_anchors: &mut BTreeMap<PathBuf, BTreeSet<String>>,
) -> bool {
    if let Some(doc) = docs.get(resolved) {
        return doc.anchors.contains(frag);
    }
    let anchors = extra_anchors
        .entry(resolved.to_path_buf())
        .or_insert_with(|| {
            fs::read_to_string(resolved)
                .map(|text| parse_document(resolved, &text).anchors)
                .unwrap_or_default()
        });
    anchors.contains(frag)
}

fn check_links(docs: &BTreeMap<PathBuf, Document>, root: &Path) -> Vec<Diag> {
    let mut diags = Vec::new();
    let mut extra_anchors: BTreeMap<PathBuf, BTreeSet<String>> = BTreeMap::new();

    for (doc_path, doc) in docs {
        let doc_dir = doc_path.parent().unwrap_or_else(|| Path::new("."));
        for link in &doc.links {
            let target = &link.target;
            if has_url_scheme(target) || target.starts_with("//") {
                continue;
            }
            let (raw_path_part, fragment) = match target.split_once('#') {
                Some((p, f)) => (p, Some(percent_decode(f))),
                None => (target.as_str(), None),
            };
            let clean_path_part = match raw_path_part.split_once('?') {
                Some((p, _)) => percent_decode(p),
                None => percent_decode(raw_path_part),
            };
            let resolved_raw = if clean_path_part.is_empty() {
                doc_path.clone()
            } else if let Some(rel) = clean_path_part.strip_prefix('/') {
                root.join(rel)
            } else {
                doc_dir.join(&clean_path_part)
            };
            let resolved =
                fs::canonicalize(&resolved_raw).unwrap_or_else(|_| normalize_path(&resolved_raw));
            if !resolved.exists() {
                diags.push(Diag {
                    path: doc_path.clone(),
                    line: link.line,
                    col: 1,
                    code: "MD004",
                    message: format!("missing local link target: {target}"),
                });
                continue;
            }
            if let Some(frag) = fragment
                && !frag.is_empty()
                && resolved.extension().and_then(|e| e.to_str()) == Some("md")
                && !doc_has_anchor(&resolved, &frag, docs, &mut extra_anchors)
            {
                diags.push(Diag {
                    path: doc_path.clone(),
                    line: link.line,
                    col: 1,
                    code: "MD004",
                    message: format!("missing heading or HTML anchor: {target}"),
                });
            }
        }
    }
    diags
}

fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

fn is_ident_cont(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn is_ws(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | b'\r')
}

fn scan_char_class(data: &[u8], pos: usize) -> Option<usize> {
    let mut cur = pos + 1;
    let mut has_meta = false;
    let mut count = 0usize;
    while let Some(&b) = data.get(cur) {
        if b == b']' && count > 0 {
            return has_meta.then_some(cur + 1);
        }
        if is_ws(b) {
            return None;
        }
        if b == b'\\' {
            let next = cur + 1;
            let &escaped = data.get(next)?;
            if escaped == b'\n' || escaped == b'\r' {
                return None;
            }
            has_meta = true;
            count += 1;
            cur = next + 1;
        } else {
            if b == b'-' || b == b'^' {
                has_meta = true;
            }
            count += 1;
            cur += 1;
        }
    }
    None
}

fn tokenize_body(
    body: &str,
    start_line: usize,
    start_col: usize,
    path: &Path,
    prod_name: &str,
) -> Result<Vec<Tok>, Diag> {
    let data = body.as_bytes();
    let mut toks = Vec::new();
    let mut i = 0usize;
    let mut line = start_line;
    let mut col = start_col;

    while let Some(&b) = data.get(i) {
        match b {
            b'\n' => {
                i += 1;
                line += 1;
                col = 1;
            }
            b' ' | b'\t' | b'\r' => {
                i += 1;
                col += 1;
            }
            b'|' => {
                toks.push(Tok {
                    kind: TokKind::Pipe,
                    line,
                    col,
                });
                i += 1;
                col += 1;
            }
            b'*' => {
                toks.push(Tok {
                    kind: TokKind::Star,
                    line,
                    col,
                });
                i += 1;
                col += 1;
            }
            b'+' => {
                toks.push(Tok {
                    kind: TokKind::Plus,
                    line,
                    col,
                });
                i += 1;
                col += 1;
            }
            b'(' => {
                toks.push(Tok {
                    kind: TokKind::LeftParen,
                    line,
                    col,
                });
                i += 1;
                col += 1;
            }
            b')' => {
                toks.push(Tok {
                    kind: TokKind::RightParen,
                    line,
                    col,
                });
                i += 1;
                col += 1;
            }
            b'{' => {
                toks.push(Tok {
                    kind: TokKind::LeftBrace,
                    line,
                    col,
                });
                i += 1;
                col += 1;
            }
            b'}' => {
                toks.push(Tok {
                    kind: TokKind::RightBrace,
                    line,
                    col,
                });
                i += 1;
                col += 1;
            }
            b']' => {
                toks.push(Tok {
                    kind: TokKind::RightBracket,
                    line,
                    col,
                });
                i += 1;
                col += 1;
            }
            b'[' => {
                if let Some(cc_end) = scan_char_class(data, i) {
                    toks.push(Tok {
                        kind: TokKind::CharClass,
                        line,
                        col,
                    });
                    col += cc_end - i;
                    i = cc_end;
                } else {
                    toks.push(Tok {
                        kind: TokKind::LeftBracket,
                        line,
                        col,
                    });
                    i += 1;
                    col += 1;
                }
            }
            b'"' | b'\'' => {
                let mut cur = i + 1;
                while let Some(&ch) = data.get(cur) {
                    if ch == b || ch == b'\n' || ch == b'\r' {
                        break;
                    }
                    cur += 1;
                }
                if data.get(cur) != Some(&b) {
                    return Err(Diag {
                        path: path.to_path_buf(),
                        line,
                        col,
                        code: "EBNF001",
                        message: format!(
                            "invalid EBNF in {prod_name}: unterminated string literal"
                        ),
                    });
                }
                toks.push(Tok {
                    kind: TokKind::StrLit,
                    line,
                    col,
                });
                col += cur + 1 - i;
                i = cur + 1;
            }
            c if is_ident_start(c) => {
                let mut cur = i + 1;
                while data.get(cur).is_some_and(|&ch| is_ident_cont(ch)) {
                    cur += 1;
                }
                let name = slice_utf8(data, i, cur).to_owned();
                toks.push(Tok {
                    kind: TokKind::Name(name),
                    line,
                    col,
                });
                col += cur - i;
                i = cur;
            }
            _ => {
                return Err(Diag {
                    path: path.to_path_buf(),
                    line,
                    col,
                    code: "EBNF001",
                    message: format!(
                        "invalid EBNF in {prod_name}: expected a valid expression or delimiter"
                    ),
                });
            }
        }
    }
    toks.push(Tok {
        kind: TokKind::Eof,
        line,
        col,
    });
    Ok(toks)
}

fn validate_tokens(toks: &[Tok], path: &Path, prod_name: &str) -> Result<Vec<RefUse>, Diag> {
    let mut closers: Vec<u8> = Vec::new();
    let mut refs = Vec::new();
    let mut expect_atom = true;

    for tok in toks {
        match &tok.kind {
            TokKind::Eof => {
                if expect_atom || !closers.is_empty() {
                    return Err(Diag {
                        path: path.to_path_buf(),
                        line: tok.line,
                        col: tok.col,
                        code: "EBNF001",
                        message: format!(
                            "invalid EBNF in {prod_name}: expected a valid expression or delimiter"
                        ),
                    });
                }
            }
            TokKind::Name(name) => {
                refs.push(RefUse {
                    name: name.clone(),
                    line: tok.line,
                    col: tok.col,
                });
                expect_atom = false;
            }
            TokKind::StrLit | TokKind::CharClass => {
                expect_atom = false;
            }
            TokKind::LeftBracket => {
                closers.push(b']');
                expect_atom = true;
            }
            TokKind::LeftBrace => {
                closers.push(b'}');
                expect_atom = true;
            }
            TokKind::LeftParen => {
                closers.push(b')');
                expect_atom = true;
            }
            TokKind::RightBracket => {
                if expect_atom || closers.pop() != Some(b']') {
                    return Err(Diag {
                        path: path.to_path_buf(),
                        line: tok.line,
                        col: tok.col,
                        code: "EBNF001",
                        message: format!("invalid EBNF in {prod_name}: unexpected ']'"),
                    });
                }
                expect_atom = false;
            }
            TokKind::RightBrace => {
                if expect_atom || closers.pop() != Some(b'}') {
                    return Err(Diag {
                        path: path.to_path_buf(),
                        line: tok.line,
                        col: tok.col,
                        code: "EBNF001",
                        message: format!("invalid EBNF in {prod_name}: unexpected '}}'"),
                    });
                }
                expect_atom = false;
            }
            TokKind::RightParen => {
                if expect_atom || closers.pop() != Some(b')') {
                    return Err(Diag {
                        path: path.to_path_buf(),
                        line: tok.line,
                        col: tok.col,
                        code: "EBNF001",
                        message: format!("invalid EBNF in {prod_name}: unexpected ')'"),
                    });
                }
                expect_atom = false;
            }
            TokKind::Pipe => {
                if expect_atom {
                    return Err(Diag {
                        path: path.to_path_buf(),
                        line: tok.line,
                        col: tok.col,
                        code: "EBNF001",
                        message: format!("invalid EBNF in {prod_name}: unexpected '|'"),
                    });
                }
                expect_atom = true;
            }
            TokKind::Star => {
                if expect_atom {
                    return Err(Diag {
                        path: path.to_path_buf(),
                        line: tok.line,
                        col: tok.col,
                        code: "EBNF001",
                        message: format!("invalid EBNF in {prod_name}: unexpected '*'"),
                    });
                }
            }
            TokKind::Plus => {
                if expect_atom {
                    return Err(Diag {
                        path: path.to_path_buf(),
                        line: tok.line,
                        col: tok.col,
                        code: "EBNF001",
                        message: format!("invalid EBNF in {prod_name}: unexpected '+'"),
                    });
                }
            }
        }
    }
    Ok(refs)
}

fn match_production_header(line: &str) -> Option<(String, &str, usize)> {
    let data = line.as_bytes();
    let &first = data.first()?;
    if !is_ident_start(first) {
        return None;
    }
    let mut name_end = 1usize;
    while data.get(name_end).is_some_and(|&b| is_ident_cont(b)) {
        name_end += 1;
    }
    let name = slice_utf8(data, 0, name_end).to_owned();
    let mut cur = name_end;
    while matches!(data.get(cur), Some(b' ' | b'\t')) {
        cur += 1;
    }
    if data.get(cur..cur + 3) == Some(b"::=") {
        let rest = slice_utf8(data, cur + 3, data.len());
        return Some((name, rest, cur + 4));
    }
    None
}

fn finish_production(
    path: &Path,
    body: &str,
    line: usize,
    col: usize,
    name: String,
    prods: &mut Vec<Production>,
    diags: &mut Vec<Diag>,
) {
    let toks = match tokenize_body(body, line, col, path, &name) {
        Ok(t) => t,
        Err(d) => {
            diags.push(d);
            return;
        }
    };
    match validate_tokens(&toks, path, &name) {
        Ok(refs) => prods.push(Production {
            name,
            path: path.to_path_buf(),
            line,
            refs,
        }),
        Err(d) => diags.push(d),
    }
}

fn parse_ebnf_block(block: &CodeBlock, prods: &mut Vec<Production>, diags: &mut Vec<Diag>) {
    let mut has_any = false;
    let mut saw_prefix_content = false;
    let mut cur_name = String::new();
    let mut cur_line = 0usize;
    let mut cur_col = 1usize;
    let mut cur_body = String::new();
    let mut active = false;

    for (i, line) in block.content.lines().enumerate() {
        let line_no = block.line + i;
        if let Some((name, rest, start_col)) = match_production_header(line) {
            if active {
                finish_production(
                    &block.path,
                    &cur_body,
                    cur_line,
                    cur_col,
                    std::mem::take(&mut cur_name),
                    prods,
                    diags,
                );
            }
            cur_body.clear();
            cur_body.push_str(rest);
            cur_name = name;
            cur_line = line_no;
            cur_col = start_col;
            has_any = true;
            active = true;
        } else if active {
            cur_body.push('\n');
            cur_body.push_str(line);
        } else if !line.trim().is_empty() {
            saw_prefix_content = true;
        }
    }

    if !has_any || saw_prefix_content {
        diags.push(Diag {
            path: block.path.clone(),
            line: block.line,
            col: 1,
            code: "EBNF001",
            message: "expected a Name ::= expression production".to_owned(),
        });
    }
    if active {
        finish_production(
            &block.path,
            &cur_body,
            cur_line,
            cur_col,
            cur_name,
            prods,
            diags,
        );
    }
}

fn check_grammar(
    blocks: &[CodeBlock],
    externals: &BTreeSet<String>,
    notation_sections: &BTreeSet<String>,
) -> Vec<Diag> {
    let mut diags = Vec::new();
    let mut all_prods = Vec::new();
    let mut defs: BTreeMap<String, (PathBuf, usize)> = BTreeMap::new();

    for block in blocks {
        if block.language != "ebnf" {
            continue;
        }
        let mut parsed = Vec::new();
        parse_ebnf_block(block, &mut parsed, &mut diags);
        if block
            .sections
            .iter()
            .any(|s| notation_sections.contains(s.as_str()))
        {
            continue;
        }
        for prod in parsed {
            if let Some((prev_path, prev_line)) = defs.get(&prod.name) {
                diags.push(Diag {
                    path: block.path.clone(),
                    line: prod.line,
                    col: 1,
                    code: "EBNF002",
                    message: format!(
                        "duplicate production {} (first at {}:{prev_line})",
                        prod.name,
                        prev_path.display()
                    ),
                });
            }
            defs.insert(prod.name.clone(), (block.path.clone(), prod.line));
            all_prods.push(prod);
        }
    }

    for prod in &all_prods {
        for r in &prod.refs {
            if !defs.contains_key(&r.name) && !externals.contains(&r.name) {
                diags.push(Diag {
                    path: prod.path.clone(),
                    line: r.line,
                    col: r.col,
                    code: "EBNF003",
                    message: format!("undefined nonterminal {} in {}", r.name, prod.name),
                });
            }
        }
    }
    diags
}

fn load_doc_check_config(root: &Path) -> Result<(BTreeSet<String>, BTreeSet<String>), String> {
    let cfg_path = root.join("doc/doc_check.toml");
    let text = fs::read_to_string(&cfg_path)
        .map_err(|e| format!("cannot read {}: {e}", cfg_path.display()))?;
    let mut externals = BTreeSet::new();
    let mut notation = BTreeSet::new();
    let mut section = "";

    for raw in text.lines() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        if let Some(sec) = line.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
            section = sec.trim();
            continue;
        }
        let Some((lhs, rhs)) = line.split_once('=') else {
            continue;
        };
        let key = lhs.trim();
        let val = rhs.trim();
        if section.is_empty() && key == "notation-sections" {
            let inner = val
                .strip_prefix('[')
                .and_then(|s| s.strip_suffix(']'))
                .ok_or_else(|| {
                    format!("invalid notation-sections array in {}", cfg_path.display())
                })?;
            for item in inner.split(',') {
                let s = item.trim();
                if let Some(unquoted) = s.strip_prefix('"').and_then(|x| x.strip_suffix('"'))
                    && !unquoted.is_empty()
                {
                    notation.insert(unquoted.to_owned());
                }
            }
        } else if section == "externals" && !key.is_empty() {
            externals.insert(key.to_owned());
        }
    }

    Ok((externals, notation))
}

fn should_skip_dir(name: &str) -> bool {
    name.starts_with('.')
        || matches!(
            name,
            "node_modules" | "target" | "dist" | "build" | "__pycache__"
        )
}

fn find_root(start: &Path) -> PathBuf {
    let initial = fs::canonicalize(start).unwrap_or_else(|_| start.to_path_buf());
    let mut cur = initial.as_path();
    for _ in 0..16 {
        if cur.join("doc/SPEC.md").is_file() {
            return cur.to_path_buf();
        }
        let Some(parent) = cur.parent() else {
            break;
        };
        if parent == cur {
            break;
        }
        cur = parent;
    }
    start.to_path_buf()
}

fn add_unique_path(path: &Path, seen: &mut BTreeSet<PathBuf>, out: &mut Vec<PathBuf>) {
    let canon = fs::canonicalize(path).unwrap_or_else(|_| normalize_path(path));
    if seen.insert(canon.clone()) {
        out.push(canon);
    }
}

fn walk_md(dir: &Path, seen: &mut BTreeSet<PathBuf>, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries = fs::read_dir(dir).map_err(|e| format!("cannot walk {}: {e}", dir.display()))?;
    let mut paths: Vec<PathBuf> = entries.filter_map(|e| e.ok().map(|d| d.path())).collect();
    paths.sort();
    for path in paths {
        let name = path
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or_default();
        if path.is_dir() {
            if !should_skip_dir(name) {
                walk_md(&path, seen, out)?;
            }
        } else if path.extension().and_then(|e| e.to_str()) == Some("md") {
            add_unique_path(&path, seen, out);
        }
    }
    Ok(())
}

fn collect_markdown_files(inputs: &[PathBuf]) -> Result<Vec<PathBuf>, String> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for raw in inputs {
        if !raw.exists() {
            return Err(format!("input does not exist: {}", raw.display()));
        }
        if raw.is_file() {
            if raw.extension().and_then(|e| e.to_str()) != Some("md") {
                return Err(format!(
                    "input must be a Markdown file or directory: {}",
                    raw.display()
                ));
            }
            add_unique_path(raw, &mut seen, &mut out);
        } else {
            walk_md(raw, &mut seen, &mut out)?;
        }
    }
    Ok(out)
}

fn render_diag(d: &Diag, root: &Path) -> String {
    let display = d
        .path
        .strip_prefix(root)
        .unwrap_or(&d.path)
        .to_string_lossy()
        .replace('\\', "/");
    format!("{display}:{}:{}: {}: {}", d.line, d.col, d.code, d.message)
}

pub(crate) fn run(args: &[String]) -> u8 {
    let mut root_opt: Option<PathBuf> = None;
    let mut positionals: Vec<PathBuf> = Vec::new();
    let mut i = 0;
    while let Some(arg) = args.get(i) {
        match arg.as_str() {
            "-h" | "--help" => {
                println!("Usage: xtask doc-check [--root DIR] [PATH...]");
                return 0;
            }
            "--root" => {
                let Some(val) = args.get(i + 1) else {
                    eprintln!("doc-check: missing value for --root");
                    return 2;
                };
                root_opt = Some(PathBuf::from(val));
                i += 2;
            }
            other if other.starts_with('-') => {
                eprintln!("doc-check: unknown flag `{other}`");
                return 2;
            }
            path => {
                positionals.push(PathBuf::from(path));
                i += 1;
            }
        }
    }

    let cwd = env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let root = match root_opt {
        Some(r) => fs::canonicalize(&r).unwrap_or(r),
        None => find_root(&cwd),
    };
    let inputs = if positionals.is_empty() {
        vec![root.clone()]
    } else {
        positionals
    };

    let selected = match collect_markdown_files(&inputs) {
        Ok(xs) => xs,
        Err(e) => {
            eprintln!("doc-check: {e}");
            return 2;
        }
    };
    if selected.is_empty() {
        eprintln!("doc-check: no Markdown files selected");
        return 2;
    }

    let (externals, notation) = match load_doc_check_config(&root) {
        Ok(pair) => pair,
        Err(e) => {
            eprintln!("doc-check: {e}");
            return 2;
        }
    };

    let mut all_diags = Vec::new();
    let mut docs = BTreeMap::new();
    let mut all_blocks = Vec::new();
    for path in &selected {
        match fs::read_to_string(path) {
            Ok(text) => {
                let doc = parse_document(path, &text);
                all_diags.extend(doc.diagnostics.clone());
                all_blocks.extend(doc.blocks.clone());
                docs.insert(path.clone(), doc);
            }
            Err(err) => all_diags.push(Diag {
                path: path.clone(),
                line: 1,
                col: 1,
                code: "IO001",
                message: format!("cannot read UTF-8 document: {err}"),
            }),
        }
    }

    all_diags.extend(check_links(&docs, &root));
    all_diags.extend(check_grammar(&all_blocks, &externals, &notation));

    let ebnf_count = all_blocks.iter().filter(|b| b.language == "ebnf").count();
    for d in &all_diags {
        println!("{}", render_diag(d, &root));
    }
    println!(
        "Checked {} Markdown files and {ebnf_count} EBNF blocks; {} errors.",
        selected.len(),
        all_diags.len()
    );
    if all_diags.is_empty() { 0 } else { 1 }
}

#[cfg(test)]
mod tests {
    use super::{check_grammar, parse_document};
    use std::{collections::BTreeSet, path::Path};

    #[test]
    fn detects_heading_skip_and_unlabeled_fence() {
        let doc = parse_document(
            Path::new("test.md"),
            "# Title\n### Skipped\n```\ncode\n```\n",
        );
        let codes: Vec<&str> = doc.diagnostics.iter().map(|d| d.code).collect();
        assert_eq!(codes, vec!["MD001", "MD003"]);
        assert!(doc.anchors.contains("title"));
        assert!(doc.anchors.contains("skipped"));
    }

    #[test]
    fn validates_ebnf_and_detects_duplicates_and_undefined() {
        let doc = parse_document(
            Path::new("spec.md"),
            "# Grammar\n```ebnf\nA ::= \"x\" B\nA ::= \"y\"\n```\n",
        );
        let diags = check_grammar(&doc.blocks, &BTreeSet::new(), &BTreeSet::new());
        let codes: Vec<&str> = diags.iter().map(|d| d.code).collect();
        assert_eq!(codes, vec!["EBNF002", "EBNF003"]);
    }
}
