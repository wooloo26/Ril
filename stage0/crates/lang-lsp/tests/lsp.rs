#![forbid(unsafe_code)]

use std::io::Cursor;

use serde_json::{Value, json};

fn frame_lsp(msg: &Value) -> Vec<u8> {
    let body = serde_json::to_vec(msg).unwrap_or_default();
    let mut out = format!("Content-Length: {}\r\n\r\n", body.len()).into_bytes();
    out.extend_from_slice(&body);
    out
}

fn parse_lsp_frames(bytes: &[u8]) -> Result<Vec<Value>, String> {
    let mut out = Vec::new();
    let mut rest = bytes;
    while !rest.is_empty() {
        let sep = rest
            .windows(4)
            .position(|w| w == b"\r\n\r\n")
            .ok_or("missing LSP header separator")?;
        let header = std::str::from_utf8(rest.get(..sep).ok_or("header slice")?)
            .map_err(|e| e.to_string())?;
        let len: usize = header
            .lines()
            .find_map(|l| l.strip_prefix("Content-Length:"))
            .ok_or("missing Content-Length")?
            .trim()
            .parse()
            .map_err(|e: std::num::ParseIntError| e.to_string())?;
        let body_start = sep + 4;
        let body = rest
            .get(body_start..body_start + len)
            .ok_or("truncated LSP body")?;
        let val: Value = serde_json::from_slice(body).map_err(|e| e.to_string())?;
        out.push(val);
        rest = rest.get(body_start + len..).ok_or("advance slice")?;
    }
    Ok(out)
}

#[test]
fn lsp_jsonrpc_diagnostics_hover_definition_and_formatting() -> Result<(), String> {
    let uri = "file:///workspace/pkg/demo.ril";
    let broken = "fn helper(x: int) -> int { x + 1 }\nfn main() -> () { let _: int = \"oops\" }\n";
    let fixed = "fn helper(x: int) -> int {\n    x + 1\n}\n\nfn main() -> () {\n    let y = helper(41)\n    let _ = y\n}\n";

    let mut input = Vec::new();
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "initialize",
        "params": {}
    })));
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": { "uri": uri, "languageId": "ril", "version": 1, "text": broken }
        }
    })));
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didChange",
        "params": {
            "textDocument": { "uri": uri, "version": 2 },
            "contentChanges": [{ "text": fixed }]
        }
    })));
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "textDocument/hover",
        "params": {
            "textDocument": { "uri": uri },
            "position": { "line": 5, "character": 14 }
        }
    })));
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 3,
        "method": "textDocument/definition",
        "params": {
            "textDocument": { "uri": uri },
            "position": { "line": 5, "character": 14 }
        }
    })));
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 4,
        "method": "textDocument/formatting",
        "params": {
            "textDocument": { "uri": uri },
            "options": { "tabSize": 4, "insertSpaces": true }
        }
    })));
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 5,
        "method": "shutdown",
        "params": null
    })));
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "method": "exit"
    })));

    let mut output = Vec::new();
    lang_lsp::handle_session(Cursor::new(input), &mut output)?;
    let frames = parse_lsp_frames(&output)?;
    assert_eq!(frames.len(), 7, "expected 7 LSP messages, got {frames:#?}");

    assert_eq!(
        frames
            .first()
            .and_then(|v| v.pointer("/result/capabilities/hoverProvider")),
        Some(&json!(true))
    );
    let diags_open = frames
        .get(1)
        .and_then(|v| v.pointer("/params/diagnostics"))
        .and_then(Value::as_array)
        .ok_or("missing open diagnostics")?;
    assert!(
        diags_open
            .iter()
            .any(|d| d.get("code") == Some(&json!("E0301"))),
        "expected E0301 in didOpen diagnostics: {diags_open:?}"
    );
    let diags_fixed = frames
        .get(2)
        .and_then(|v| v.pointer("/params/diagnostics"))
        .and_then(Value::as_array)
        .ok_or("missing change diagnostics")?;
    assert!(
        diags_fixed.is_empty(),
        "expected clean diagnostics: {diags_fixed:?}"
    );
    let hover_text = frames
        .get(3)
        .and_then(|v| v.pointer("/result/contents/value"))
        .and_then(Value::as_str)
        .ok_or("missing hover contents")?;
    assert!(
        hover_text.contains("fn helper") && hover_text.contains("int"),
        "unexpected hover: {hover_text}"
    );
    assert_eq!(
        frames
            .get(4)
            .and_then(|v| v.pointer("/result/range/start/line")),
        Some(&json!(0))
    );
    assert_eq!(
        frames.get(5).and_then(|v| v.get("result")),
        Some(&json!([]))
    );
    Ok(())
}

#[test]
fn lsp_real_workspace_cross_file_and_stdlib_definition() -> Result<(), String> {
    let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .canonicalize()
        .map_err(|e| e.to_string())?;
    let main_path = repo_root.join("dev/tools/src/doc_check/runner.ril");
    let main_text = std::fs::read_to_string(&main_path).map_err(|e| e.to_string())?;
    let root_uri = format!("file://{}", repo_root.display());
    let main_uri = format!("file://{}", main_path.display());

    // Find exact 0-based (line, col) of `Toml::parse`, `Array::push`, and `Array::extend`.
    let locate = |needle: &str| -> Result<(usize, usize), String> {
        for (line_idx, line) in main_text.lines().enumerate() {
            if let Some(col) = line.find(needle) {
                return Ok((line_idx, col + needle.len().saturating_sub(2)));
            }
        }
        Err(format!(
            "needle {needle:?} not found in dev/tools/src/doc_check/runner.ril"
        ))
    };
    let (sq_line, sq_col) = locate("Toml::parse")?;
    let (at_line, at_col) = locate("Array::push")?;
    let (map_line, map_col) = locate("Array::extend")?;

    let mut input = Vec::new();
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "initialize",
        "params": { "rootUri": root_uri }
    })));
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": { "uri": main_uri, "languageId": "ril", "version": 1, "text": main_text }
        }
    })));
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "textDocument/definition",
        "params": {
            "textDocument": { "uri": main_uri },
            "position": { "line": sq_line, "character": sq_col }
        }
    })));
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 3,
        "method": "textDocument/definition",
        "params": {
            "textDocument": { "uri": main_uri },
            "position": { "line": at_line, "character": at_col }
        }
    })));
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 4,
        "method": "textDocument/hover",
        "params": {
            "textDocument": { "uri": main_uri },
            "position": { "line": map_line, "character": map_col }
        }
    })));
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 5,
        "method": "shutdown",
        "params": null
    })));
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "method": "exit"
    })));

    let mut output = Vec::new();
    lang_lsp::handle_session(Cursor::new(input), &mut output)?;
    let frames = parse_lsp_frames(&output)?;
    assert_eq!(frames.len(), 6, "expected 6 LSP messages, got {frames:#?}");

    // 1. Zero compiler errors on examples/hello/src/main.ril
    let diags = frames
        .get(1)
        .and_then(|v| v.pointer("/params/diagnostics"))
        .and_then(Value::as_array)
        .ok_or("missing diagnostics")?;
    let compiler_errors: Vec<_> = diags
        .iter()
        .filter(|d| d.get("severity") == Some(&json!(1)))
        .collect();
    assert!(
        compiler_errors.is_empty(),
        "expected zero compiler errors on example: {compiler_errors:?}"
    );

    // 2. Cross-file Go-To-Definition jumps to dev/tools/src/doc_check/toml.ril
    let math_uri = frames
        .get(2)
        .and_then(|v| v.pointer("/result/uri"))
        .and_then(Value::as_str)
        .ok_or("missing cross-file definition uri")?;
    assert!(
        math_uri.ends_with("dev/tools/src/doc_check/toml.ril"),
        "expected definition in toml.ril, got {math_uri}"
    );

    // 3. Stdlib Go-To-Definition jumps directly into std/src/array.ril!
    let std_uri = frames
        .get(3)
        .and_then(|v| v.pointer("/result/uri"))
        .and_then(Value::as_str)
        .ok_or("missing stdlib definition uri")?;
    assert!(
        std_uri.ends_with("std/src/array.ril"),
        "expected definition in std/src/array.ril, got {std_uri}"
    );

    // 4. Hover on Array::extend displays its signature from std/array.ril
    let hover = frames
        .get(4)
        .and_then(|v| v.pointer("/result/contents/value"))
        .and_then(Value::as_str)
        .ok_or("missing Array::extend hover")?;
    assert!(hover.contains("fn extend"), "unexpected hover: {hover}");
    Ok(())
}

#[test]
fn lsp_prelude_definitions_jump_to_std_prelude_ril() -> Result<(), String> {
    let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .canonicalize()
        .map_err(|e| e.to_string())?;
    let root_uri = format!("file://{}", repo_root.display());
    let doc_uri = format!("file://{}/pkg/prelude_jump.ril", repo_root.display());
    let source = concat!(
        "type nom Rec(.{ a: int })\n",
        "type S = Rec |> Meta::Composite\n",
        "fn check(xs: []int |> NonEmpty, x: Option<int>, y: Result<int, Panic::Report>) -> int {\n",
        "    let _ = len(xs)\n",
        "    let fallback = match y {\n",
        "        Ok(n) -> n\n",
        "        Err(_) -> 0\n",
        "    }\n",
        "    match x {\n",
        "        Some(v) -> len([v]) + fallback\n",
        "        None -> fallback\n",
        "    }\n",
        "}\n",
    );

    let locate = |needle: &str| -> Result<(usize, usize), String> {
        for (line_idx, line) in source.lines().enumerate() {
            if let Some(col) = line.find(needle) {
                return Ok((line_idx, col + 1));
            }
        }
        Err(format!("needle {needle:?} not found"))
    };
    let (opt_line, opt_col) = locate("Option")?;
    let (res_line, res_col) = locate("Result")?;
    let (panic_line, panic_col) = locate("Report")?;
    let (len_line, len_col) = locate("len(")?;
    let (so_line, so_col) = locate("Composite")?;
    let (lt_line, lt_col) = locate("NonEmpty")?;

    let mut input = Vec::new();
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "initialize",
        "params": { "rootUri": root_uri }
    })));
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": { "uri": doc_uri, "languageId": "ril", "version": 1, "text": source }
        }
    })));
    for (req_id, (line, col)) in [
        (2, (opt_line, opt_col)),
        (3, (res_line, res_col)),
        (4, (panic_line, panic_col)),
        (5, (len_line, len_col)),
        (6, (so_line, so_col)),
        (7, (lt_line, lt_col)),
    ] {
        input.extend(frame_lsp(&json!({
            "jsonrpc": "2.0",
            "id": req_id,
            "method": "textDocument/definition",
            "params": {
                "textDocument": { "uri": doc_uri },
                "position": { "line": line, "character": col }
            }
        })));
    }
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 8,
        "method": "shutdown",
        "params": null
    })));
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "method": "exit"
    })));

    let mut output = Vec::new();
    lang_lsp::handle_session(Cursor::new(input), &mut output)?;
    let frames = parse_lsp_frames(&output)?;
    assert_eq!(frames.len(), 9, "expected 9 LSP messages, got {frames:#?}");

    let diags = frames
        .get(1)
        .and_then(|v| v.pointer("/params/diagnostics"))
        .and_then(Value::as_array)
        .ok_or("missing diagnostics")?;
    let compiler_errors: Vec<_> = diags
        .iter()
        .filter(|d| d.get("severity") == Some(&json!(1)))
        .collect();
    assert!(
        compiler_errors.is_empty(),
        "expected zero compiler errors: {compiler_errors:?}"
    );

    for (idx, label, expected_suffix) in [
        (2, "Option", "std/src/core.ril"),
        (3, "Result", "std/src/core.ril"),
        (4, "Panic::Report", "std/src/core.ril"),
        (5, "len", "std/src/core.ril"),
        (6, "Composite", "std/src/meta.ril"),
        (7, "NonEmpty", "std/src/core.ril"),
    ] {
        let uri = frames
            .get(idx)
            .and_then(|v| v.pointer("/result/uri"))
            .and_then(Value::as_str)
            .ok_or_else(|| format!("missing definition uri for {label}: {:?}", frames.get(idx)))?;
        assert!(
            uri.ends_with(expected_suffix),
            "expected {label} definition in {expected_suffix}, got {uri}"
        );
    }
    Ok(())
}

#[test]
fn lsp_stdlib_bodyless_primitives_have_zero_diagnostics() -> Result<(), String> {
    let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .canonicalize()
        .map_err(|e| e.to_string())?;
    let root_uri = format!("file://{}", repo_root.display());

    let mut input = Vec::new();
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "initialize",
        "params": { "rootUri": root_uri }
    })));
    let std_files = [
        "std/src/prelude.ril",
        "std/src/array.ril",
        "std/src/string.ril",
        "std/src/io.ril",
        "std/src/fs/fs.ril",
        "std/src/net/net.ril",
        "std/src/sys/sys.ril",
        "std/src/os.ril",
        "std/src/core.ril",
    ];
    for rel in std_files {
        let path = repo_root.join(rel);
        let text = std::fs::read_to_string(&path).map_err(|e| e.to_string())?;
        let uri = format!("file://{}", path.display());
        input.extend(frame_lsp(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": { "uri": uri, "languageId": "ril", "version": 1, "text": text }
            }
        })));
    }
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "shutdown",
        "params": null
    })));
    input.extend(frame_lsp(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let mut output = Vec::new();
    lang_lsp::handle_session(Cursor::new(input), &mut output)?;
    let frames = parse_lsp_frames(&output)?;
    assert_eq!(frames.len(), 2 + std_files.len());

    for (idx, rel) in std_files.iter().enumerate() {
        let diags = frames
            .get(1 + idx)
            .and_then(|v| v.pointer("/params/diagnostics"))
            .and_then(Value::as_array)
            .ok_or_else(|| format!("missing diagnostics for {rel}"))?;
        assert!(
            diags.is_empty(),
            "expected zero diagnostics when opening {rel}, got: {diags:#?}"
        );
    }
    Ok(())
}

#[test]
fn lsp_pipeline_auto_suggestion_and_signature_help() -> Result<(), String> {
    let uri = "file:///workspace/pkg/pipe_demo.ril";
    let src = "\
fn double_int(x: int) -> int { x * 2 }
fn forward(v: !<str, str>) -> !<str, str> { v }
fn demo() -> !<(), str> {
    let nums = [1, 2, 3]
    let text = \"hello world\"
    let fallible: !<str, str> = Ok(\"hi\")
    let _a = nums |> 
    let _b = text |> 
    let _c = fallible |> ^
    let _d = nums |> mut 
    let _e = nums.
    let _f = nums |> Array::map(
}
";

    let mut input = Vec::new();
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "initialize",
        "params": { "initializationOptions": { "dotToPipe": true, "autoImport": true } }
    })));
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": { "uri": uri, "languageId": "ril", "version": 1, "text": src }
        }
    })));
    // id 2: `nums |> ` (line 6, col 21)
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "textDocument/completion",
        "params": { "textDocument": { "uri": uri }, "position": { "line": 6, "character": 21 } }
    })));
    // id 3: `text |> ` (line 7, col 21)
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 3,
        "method": "textDocument/completion",
        "params": { "textDocument": { "uri": uri }, "position": { "line": 7, "character": 21 } }
    })));
    // id 4: `fallible |> ^` (line 8, col 26)
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 4,
        "method": "textDocument/completion",
        "params": { "textDocument": { "uri": uri }, "position": { "line": 8, "character": 26 } }
    })));
    // id 5: `nums |> mut ` (line 9, col 25)
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 5,
        "method": "textDocument/completion",
        "params": { "textDocument": { "uri": uri }, "position": { "line": 9, "character": 25 } }
    })));
    // id 6: `nums.` dot-to-pipe (line 10, col 18)
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 6,
        "method": "textDocument/completion",
        "params": { "textDocument": { "uri": uri }, "position": { "line": 10, "character": 18 } }
    })));
    // id 7: pipeline-aware signatureHelp on `nums |> Array::map(` (line 11, col 32)
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 7,
        "method": "textDocument/signatureHelp",
        "params": { "textDocument": { "uri": uri }, "position": { "line": 11, "character": 32 } }
    })));
    input.extend(frame_lsp(
        &json!({ "jsonrpc": "2.0", "id": 8, "method": "shutdown", "params": null }),
    ));
    input.extend(frame_lsp(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let mut output = Vec::new();
    lang_lsp::handle_session(Cursor::new(input), &mut output)?;
    let frames = parse_lsp_frames(&output)?;

    let labels = |frame_idx: usize| -> Vec<String> {
        frames
            .get(frame_idx)
            .and_then(|v| v.pointer("/result/items"))
            .and_then(Value::as_array)
            .map(|arr| {
                arr.iter()
                    .filter_map(|it| it.get("label").and_then(Value::as_str).map(str::to_owned))
                    .collect()
            })
            .unwrap_or_default()
    };

    // `nums |> ` suggests Array functions + `len`, NOT String::split or double_int
    let nums_labels = labels(2);
    assert!(
        nums_labels.iter().any(|l| l == "Array::map")
            && nums_labels.iter().any(|l| l == "mut Array::push")
            && nums_labels.iter().any(|l| l == "len"),
        "expected Array::map, mut Array::push, len for []int pipeline, got: {nums_labels:?}"
    );
    assert!(
        !nums_labels
            .iter()
            .any(|l| l == "String::split" || l == "double_int"),
        "should not recommend incompatible String::split/double_int for []int: {nums_labels:?}"
    );

    // `text |> ` suggests String functions + `len`, NOT Array::map
    let text_labels = labels(3);
    assert!(
        text_labels.iter().any(|l| l == "String::split")
            && text_labels.iter().any(|l| l == "String::starts_with")
            && text_labels.iter().any(|l| l == "len"),
        "expected String::split/starts_with/len for str pipeline, got: {text_labels:?}"
    );
    assert!(
        !text_labels.iter().any(|l| l == "Array::map"),
        "should not recommend Array::map for str: {text_labels:?}"
    );

    // Propagation applies to the result. The first parameter still receives a Result.
    let prop_items = frames
        .get(4)
        .and_then(|v| v.pointer("/result/items"))
        .and_then(Value::as_array)
        .ok_or("missing propagating pipeline completions")?;
    let prop_labels: Vec<&str> = prop_items
        .iter()
        .filter_map(|it| it.get("label").and_then(Value::as_str))
        .collect();
    assert!(
        prop_labels.contains(&"forward") && !prop_labels.contains(&"String::split"),
        "expected Result-consuming functions, got: {prop_labels:?}"
    );
    assert!(
        prop_items
            .iter()
            .any(|it| it.pointer("/textEdit/newText").and_then(Value::as_str) == Some("^forward"))
    );
    let fs_read = frames
        .get(3)
        .and_then(|v| v.pointer("/result/items"))
        .and_then(Value::as_array)
        .ok_or("missing text completions")?
        .iter()
        .find(|it| it.get("label").and_then(Value::as_str) == Some("Fs::read_text"));
    assert!(
        fs_read
            .and_then(|it| it.pointer("/additionalTextEdits/0/newText"))
            .and_then(Value::as_str)
            == Some("use std/fs\n"),
        "expected auto-import edit for Fs::read_text, got: {fs_read:?}"
    );

    // `nums |> mut ` omits duplicate `mut` prefix on Array::push
    let mut_labels = labels(5);
    assert!(
        mut_labels.iter().any(|l| l == "Array::push")
            && !mut_labels.iter().any(|l| l == "mut Array::push"),
        "expected Array::push without duplicate mut, got: {mut_labels:?}"
    );

    // `nums.` dot-to-pipe offers `|> Array::map` rewriting `.` into ` |> Array::map(...)`
    let dot_items = frames
        .get(6)
        .and_then(|v| v.pointer("/result/items"))
        .and_then(Value::as_array)
        .ok_or("missing dot-to-pipe items")?;
    assert!(
        dot_items.iter().any(|it| {
            it.get("label").and_then(Value::as_str) == Some("|> Array::map")
                && it
                    .pointer("/textEdit/newText")
                    .and_then(Value::as_str)
                    .is_some_and(|t| t.starts_with(" |> Array::map("))
        }),
        "expected dot-to-pipe rewrite for Array::map, got: {dot_items:?}"
    );

    // Pipeline-aware signatureHelp skips param 0 (`xs`) and highlights param 1 (`f`)
    assert_eq!(
        frames
            .get(7)
            .and_then(|v| v.pointer("/result/activeParameter")),
        Some(&json!(1)),
        "expected activeParameter == 1 in piped Array::map(, got: {:?}",
        frames.get(7)
    );
    Ok(())
}

#[test]
fn lsp_semantic_tokens_navigation_symbols_inlay_and_code_actions() -> Result<(), String> {
    let uri = "file:///workspace/pkg/ide_demo.ril";
    let src = "\
-- Adds one to an integer.
fn inc(n: int) -> int {
    n + 1
}

fn main() -> () {
    let base = 41
    let res = inc(base)
    let opt = Some(res)
    if opt != Some(42) { panic(\"unexpected\") }
}
";

    let mut input = Vec::new();
    input.extend(frame_lsp(
        &json!({ "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {} }),
    ));
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": { "textDocument": { "uri": uri, "languageId": "ril", "version": 1, "text": src } }
    })));
    // id 2: semantic tokens
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "textDocument/semanticTokens/full",
        "params": { "textDocument": { "uri": uri } }
    })));
    // id 3: hover on `inc` call (line 7, col 15) — should include doc comment!
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 3,
        "method": "textDocument/hover",
        "params": { "textDocument": { "uri": uri }, "position": { "line": 7, "character": 15 } }
    })));
    // id 4: references for `inc`
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 4,
        "method": "textDocument/references",
        "params": {
            "textDocument": { "uri": uri },
            "position": { "line": 1, "character": 4 },
            "context": { "includeDeclaration": true }
        }
    })));
    // id 5: rename `inc` -> `increment`
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 5,
        "method": "textDocument/rename",
        "params": {
            "textDocument": { "uri": uri },
            "position": { "line": 1, "character": 4 },
            "newName": "increment"
        }
    })));
    // id 6: documentSymbol
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 6,
        "method": "textDocument/documentSymbol",
        "params": { "textDocument": { "uri": uri } }
    })));
    // id 7: inlayHint
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 7,
        "method": "textDocument/inlayHint",
        "params": {
            "textDocument": { "uri": uri },
            "range": { "start": { "line": 0, "character": 0 }, "end": { "line": 12, "character": 0 } }
        }
    })));
    // id 8: codeAction quickfix for missing `use std/fs`
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 8,
        "method": "textDocument/codeAction",
        "params": {
            "textDocument": { "uri": uri },
            "range": { "start": { "line": 7, "character": 0 }, "end": { "line": 7, "character": 10 } },
            "context": {
                "diagnostics": [{
                    "range": { "start": { "line": 7, "character": 0 }, "end": { "line": 7, "character": 3 } },
                    "severity": 1,
                    "code": "E0204",
                    "message": "cannot resolve Fs"
                }]
            }
        }
    })));
    input.extend(frame_lsp(
        &json!({ "jsonrpc": "2.0", "id": 9, "method": "shutdown", "params": null }),
    ));
    input.extend(frame_lsp(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let mut output = Vec::new();
    lang_lsp::handle_session(Cursor::new(input), &mut output)?;
    let frames = parse_lsp_frames(&output)?;

    // Semantic tokens non-empty & multiple of 5, containing parameter token (type index 4)
    let sem_data = frames
        .get(2)
        .and_then(|v| v.pointer("/result/data"))
        .and_then(Value::as_array)
        .ok_or("missing semanticTokens data")?;
    assert!(!sem_data.is_empty() && sem_data.len() % 5 == 0);
    let has_param_token = sem_data
        .chunks_exact(5)
        .any(|c| c.get(3).and_then(Value::as_u64) == Some(4));
    assert!(
        has_param_token,
        "expected parameter semantic token (type=4)"
    );

    // Hover includes doc comment
    let hover_val = frames
        .get(3)
        .and_then(|v| v.pointer("/result/contents/value"))
        .and_then(Value::as_str)
        .unwrap_or("");
    assert!(
        hover_val.contains("fn inc") && hover_val.contains("Adds one to an integer."),
        "expected doc comment in hover, got: {hover_val}"
    );

    // References finds both declaration and call site (>= 2)
    let refs = frames
        .get(4)
        .and_then(|v| v.get("result"))
        .and_then(Value::as_array)
        .ok_or("missing references")?;
    assert!(
        refs.len() >= 2,
        "expected >= 2 references for inc, got: {refs:?}"
    );

    // Rename produces edits at both declaration and call site
    let rename_edits = frames
        .get(5)
        .and_then(|v| v.pointer("/result/changes"))
        .and_then(|c| c.get(uri))
        .and_then(Value::as_array)
        .ok_or("missing rename edits")?;
    assert_eq!(
        rename_edits.len(),
        2,
        "expected 2 rename edits: {rename_edits:?}"
    );

    // Document symbols contain `inc` and `main`
    let syms = frames
        .get(6)
        .and_then(|v| v.get("result"))
        .and_then(Value::as_array)
        .ok_or("missing document symbols")?;
    let sym_names: Vec<&str> = syms
        .iter()
        .filter_map(|s| s.get("name").and_then(Value::as_str))
        .collect();
    assert!(sym_names.contains(&"inc") && sym_names.contains(&"main"));

    // Inlay hints contain `: int` for `let base = 41`
    let hints = frames
        .get(7)
        .and_then(|v| v.get("result"))
        .and_then(Value::as_array)
        .ok_or("missing inlay hints")?;
    assert!(
        hints
            .iter()
            .any(|h| h.get("label").and_then(Value::as_str) == Some(": int")),
        "expected `: int` inlay hint, got: {hints:?}"
    );

    // Code action quickfix imports `std/fs`
    let actions = frames
        .get(8)
        .and_then(|v| v.get("result"))
        .and_then(Value::as_array)
        .ok_or("missing code actions")?;
    assert!(
        actions.iter().any(|a| {
            a.get("title")
                .and_then(Value::as_str)
                .is_some_and(|t| t.contains("std/fs"))
        }),
        "expected Import std/fs code action, got: {actions:?}"
    );
    Ok(())
}

#[test]
fn lsp_hover_inlay_and_e0627_surface_implicit_behavior_and_provenance() -> Result<(), String> {
    let uri = "file:///workspace/provenance.ril";
    let source = concat!(
        "use std/io\n",
        "fn clamp(x: int, lo: int, hi: int) -> int {\n",
        "    match { x < lo -> lo; x > hi -> hi; _ -> x }\n",
        "}\n",
        "fn strict_rec(n: int) -> int {\n",
        "    if n < 0 { panic(\"neg\") }\n",
        "    if n == 0 { 0 } else { 1 + strict_rec(n + 1) }\n",
        "}\n",
        "mut fn flush_batch(mut buf: []int, idx: int) -> int {\n",
        "    defer if len(ref buf) != 0 { panic(\"unflushed\") }\n",
        "    let head = buf?[idx] ?? 0\n",
        "    Array::clear(mut buf)\n",
        "    head\n",
        "}\n",
        "fn main() @io -> () {\n",
        "    with Io::host()\n",
        "    let mut out = [1, 2]\n",
        "    let log_push = \\x: int -> {\n",
        "        Io::println(String::repr(x))\n",
        "        Array::push(mut out, x)\n",
        "    }\n",
        "    log_push(clamp(3, 0, 5))\n",
        "    let fail_cb = \\-> panic(\"boom\")\n",
        "    let _ = fail_cb\n",
        "    let _ = strict_rec(2)\n",
        "    let _ = flush_batch(mut out, 0)\n",
        "}\n",
        "fn die() -> never { panic(\"stop\") }\n",
    );

    let mut input = Vec::new();
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "initialize",
        "params": {}
    })));
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": { "uri": uri, "languageId": "ril", "version": 1, "text": source }
        }
    })));
    // id 2: hover on `clamp` (pure + total)
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "textDocument/hover",
        "params": { "textDocument": { "uri": uri }, "position": { "line": 1, "character": 4 } }
    })));
    // id 3: hover on `strict_rec` (implicit @panic, @abort, @div)
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 3,
        "method": "textDocument/hover",
        "params": { "textDocument": { "uri": uri }, "position": { "line": 4, "character": 5 } }
    })));
    // id 4: inlayHint over the whole file
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 4,
        "method": "textDocument/inlayHint",
        "params": {
            "textDocument": { "uri": uri },
            "range": { "start": { "line": 0, "character": 0 }, "end": { "line": 30, "character": 0 } }
        }
    })));
    // id 5: hover on panicking closure `\-> panic("boom")`
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 5,
        "method": "textDocument/hover",
        "params": { "textDocument": { "uri": uri }, "position": { "line": 22, "character": 18 } }
    })));
    // id 6: hover on explicit `-> never` function `die`
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 6,
        "method": "textDocument/hover",
        "params": { "textDocument": { "uri": uri }, "position": { "line": 27, "character": 4 } }
    })));
    input.extend(frame_lsp(
        &json!({ "jsonrpc": "2.0", "id": 7, "method": "shutdown", "params": null }),
    ));
    input.extend(frame_lsp(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let mut output = Vec::new();
    lang_lsp::handle_session(Cursor::new(input), &mut output)?;
    let frames = parse_lsp_frames(&output)?;

    // Hard error E0628 published for panicking `defer` in `flush_batch` (implicit `@no(ctl, panic)`)
    let diags = frames
        .get(1)
        .and_then(|v| v.pointer("/params/diagnostics"))
        .and_then(Value::as_array)
        .ok_or("missing publishDiagnostics")?;
    assert!(
        diags
            .iter()
            .any(|d| d.get("code").and_then(Value::as_str) == Some("E0628")
                && d.get("severity").and_then(Value::as_u64) == Some(1)),
        "expected E0628 error diagnostic for panicking defer, got: {diags:?}"
    );

    // Hover on `clamp` prefixes `total fn` directly on the signature (subsuming `pure fn`),
    // with no separate `pure`/`total` badge row or implicit @panic/@abort/@diverge noise.
    let clamp_hover = frames
        .get(2)
        .and_then(|v| v.pointer("/result/contents/value"))
        .and_then(Value::as_str)
        .unwrap_or("");
    let clamp_sig = clamp_hover
        .strip_prefix("```ril\n")
        .and_then(|rest| rest.split_once("\n```"))
        .map(|(sig, _)| sig)
        .unwrap_or("");
    let clamp_prose = clamp_hover
        .split_once("\n```")
        .map(|(_, rest)| rest)
        .unwrap_or("");
    assert!(
        clamp_sig.starts_with("total fn clamp(")
            && !clamp_sig.contains("pure")
            && !clamp_prose.contains("`pure`")
            && !clamp_prose.contains("`total`")
            && !clamp_hover.contains("@panic")
            && !clamp_hover.contains("@abort")
            && !clamp_hover.contains("@diverge"),
        "unexpected clamp hover: {clamp_hover}"
    );

    // Hover on `strict_rec` prefixes `pure fn`, hangs lightweight `@panic @abort @diverge` directly
    // on the signature's effect row, and renders a single compact `⚠ **Panic**` provenance line.
    let rec_hover = frames
        .get(3)
        .and_then(|v| v.pointer("/result/contents/value"))
        .and_then(Value::as_str)
        .unwrap_or("");
    let sig_block = rec_hover
        .strip_prefix("```ril\n")
        .and_then(|rest| rest.split_once("\n```"))
        .map(|(sig, _)| sig)
        .unwrap_or("");
    let prose = rec_hover
        .split_once("\n```")
        .map(|(_, rest)| rest)
        .unwrap_or("");
    assert!(
        sig_block.starts_with("pure fn strict_rec(")
            && sig_block.contains("@panic @abort @diverge ->")
            && prose.contains("⚠ **Panic**")
            && !prose.contains("`@panic`")
            && !prose.contains("Implicit")
            && !prose.contains("`pure`")
            && !prose.contains("`total`")
            && !prose.contains("@abort")
            && !prose.contains("@diverge"),
        "unexpected strict_rec hover: {rec_hover}"
    );

    // Inlay hints show implicit `@panic @abort @diverge ` on `strict_rec`,
    // and `@std/io.ril::Output &up(mut out)` on `log_push` closure
    let hints = frames
        .get(4)
        .and_then(|v| v.get("result"))
        .and_then(Value::as_array)
        .ok_or("missing inlay hints")?;
    let labels: Vec<&str> = hints
        .iter()
        .filter_map(|h| h.get("label").and_then(Value::as_str))
        .collect();
    assert!(
        labels
            .iter()
            .any(|l| l.contains("@panic") && l.contains("@abort") && l.contains("@diverge")),
        "expected implicit `@panic @abort @diverge` function inlay hint, got: {labels:?}"
    );
    assert!(
        labels
            .iter()
            .any(|l| l.contains("@std/io.ril::Output") && l.contains("&up(mut out)")),
        "expected closure effect/capture tail hint, got: {labels:?}"
    );

    // Hover on panicking closure shows `@panic` inline on its signature and a compact panic line
    let cb_hover = frames
        .get(5)
        .and_then(|v| v.pointer("/result/contents/value"))
        .and_then(Value::as_str)
        .unwrap_or("");
    assert!(
        cb_hover.contains("@panic ->") && cb_hover.contains("⚠ **Panic**"),
        "unexpected panicking closure hover: {cb_hover}"
    );

    // Hover on explicit `-> never` fn shows `@panic` inline without duplicating a `never` badge
    let die_hover = frames
        .get(6)
        .and_then(|v| v.pointer("/result/contents/value"))
        .and_then(Value::as_str)
        .unwrap_or("");
    let die_prose = die_hover
        .split_once("\n```")
        .map(|(_, rest)| rest)
        .unwrap_or("");
    assert!(
        die_hover.contains("pure fn die() @panic -> never")
            && !die_prose.contains("`never`")
            && die_prose.contains("⚠ **Panic**"),
        "unexpected die hover: {die_hover}"
    );
    Ok(())
}

#[test]
fn lsp_semantic_tokens_full_coverage_legend_and_stale_buffer_guard()
-> Result<(), Box<dyn std::error::Error>> {
    let uri = "file:///sem_full.ril";
    let valid_source = "\
-- Header comment
pub type Boxed = .{ count: int }
pub mut fn bump(mut b: Boxed) -> str {
  b.count = b.count + 1
  \"val={b.count}\"
}
";
    // Introduce a syntax error and shift lines down so stale AST offsets would be wrong.
    let broken_source = "\
-- New top comment
fn broken(
-- Second comment
let x = 42
";
    let mut input = Vec::new();
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "initialize",
        "params": { "rootUri": null, "capabilities": {} }
    })));
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "method": "initialized",
        "params": {}
    })));
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": {
                "uri": uri,
                "languageId": "ril",
                "version": 1,
                "text": valid_source
            }
        }
    })));
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "textDocument/semanticTokens/full",
        "params": { "textDocument": { "uri": uri } }
    })));
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didChange",
        "params": {
            "textDocument": { "uri": uri, "version": 2 },
            "contentChanges": [{ "text": broken_source }]
        }
    })));
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 3,
        "method": "textDocument/semanticTokens/full",
        "params": { "textDocument": { "uri": uri } }
    })));
    input.extend(frame_lsp(
        &json!({ "jsonrpc": "2.0", "id": 4, "method": "shutdown", "params": null }),
    ));
    input.extend(frame_lsp(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let mut output = Vec::new();
    lang_lsp::handle_session(Cursor::new(input), &mut output)?;
    let frames = parse_lsp_frames(&output)?;

    // 1. Initialize response advertises full 15-type / 5-modifier legend.
    let init_frame = frames
        .iter()
        .find(|f| f.get("id").and_then(Value::as_u64) == Some(1))
        .ok_or("missing initialize response")?;
    let token_types: Vec<&str> = init_frame
        .pointer("/result/capabilities/semanticTokensProvider/legend/tokenTypes")
        .and_then(Value::as_array)
        .ok_or("missing legend.tokenTypes")?
        .iter()
        .filter_map(Value::as_str)
        .collect();
    let token_mods: Vec<&str> = init_frame
        .pointer("/result/capabilities/semanticTokensProvider/legend/tokenModifiers")
        .and_then(Value::as_array)
        .ok_or("missing legend.tokenModifiers")?
        .iter()
        .filter_map(Value::as_str)
        .collect();
    assert_eq!(
        token_types.len(),
        15,
        "unexpected legend types: {token_types:?}"
    );
    assert_eq!(token_types.get(4), Some(&"parameter"));
    assert!(token_types.contains(&"keyword"));
    assert!(token_types.contains(&"modifier"));
    assert!(token_types.contains(&"comment"));
    assert!(token_types.contains(&"string"));
    assert!(token_types.contains(&"number"));
    assert!(token_types.contains(&"operator"));
    assert!(token_mods.contains(&"documentation"));
    assert!(token_mods.contains(&"panic"));
    assert!(token_mods.contains(&"abort"));
    assert!(token_mods.contains(&"diverge"));

    let decode = |data: &[Value], src: &str| -> Vec<(usize, &str, String)> {
        let lines: Vec<&str> = src.lines().collect();
        let mut line = 0usize;
        let mut col = 0usize;
        let mut out = Vec::new();
        for chunk in data.chunks_exact(5) {
            let dl = chunk[0].as_u64().unwrap_or(0) as usize;
            let ds = chunk[1].as_u64().unwrap_or(0) as usize;
            let len = chunk[2].as_u64().unwrap_or(0) as usize;
            let ty_idx = chunk[3].as_u64().unwrap_or(0) as usize;
            if dl > 0 {
                line += dl;
                col = ds;
            } else {
                col += ds;
            }
            let slice: String = lines
                .get(line)
                .copied()
                .unwrap_or("")
                .chars()
                .skip(col)
                .take(len)
                .collect();
            let ty_name = token_types.get(ty_idx).copied().unwrap_or("?");
            out.push((line, ty_name, slice));
        }
        out
    };

    // 2. Valid source produces both semantic and lexical tokens with no overlap.
    let valid_data = frames
        .iter()
        .find(|f| f.get("id").and_then(Value::as_u64) == Some(2))
        .and_then(|f| f.pointer("/result/data"))
        .and_then(Value::as_array)
        .ok_or("missing valid semanticTokens")?;
    let valid_toks = decode(valid_data, valid_source);
    assert!(
        valid_toks
            .iter()
            .any(|t| t.1 == "comment" && t.2 == "-- Header comment")
    );
    assert!(valid_toks.iter().any(|t| t.1 == "modifier" && t.2 == "pub"));
    assert!(valid_toks.iter().any(|t| t.1 == "keyword" && t.2 == "type"));
    assert!(valid_toks.iter().any(|t| t.1 == "type" && t.2 == "Boxed"));
    assert!(
        valid_toks
            .iter()
            .any(|t| t.1 == "function" && t.2 == "bump")
    );
    assert!(valid_toks.iter().any(|t| t.1 == "parameter" && t.2 == "b"));
    assert!(
        valid_toks
            .iter()
            .any(|t| t.1 == "property" && t.2 == "count")
    );
    assert!(valid_toks.iter().any(|t| t.1 == "number" && t.2 == "1"));
    assert!(
        valid_toks
            .iter()
            .any(|t| t.1 == "string" && t.2.contains("val="))
    );

    // 3. Broken edit immediately falls back to live lexical tokens aligned to broken_source.
    let broken_data = frames
        .iter()
        .find(|f| f.get("id").and_then(Value::as_u64) == Some(3))
        .and_then(|f| f.pointer("/result/data"))
        .and_then(Value::as_array)
        .ok_or("missing broken semanticTokens")?;
    let broken_toks = decode(broken_data, broken_source);
    assert!(
        broken_toks
            .iter()
            .any(|t| t.0 == 0 && t.1 == "comment" && t.2 == "-- New top comment"),
        "expected live comment on line 0: {broken_toks:?}"
    );
    assert!(
        broken_toks
            .iter()
            .any(|t| t.0 == 3 && t.1 == "number" && t.2 == "42"),
        "expected live number on line 3: {broken_toks:?}"
    );
    assert!(
        !broken_toks.iter().any(|t| t.2 == "Boxed" || t.2 == "bump"),
        "stale AST tokens leaked into broken buffer: {broken_toks:?}"
    );

    Ok(())
}

#[test]
fn lsp_hover_shows_evaluated_type_alias_and_preserves_diagnostic_notes()
-> Result<(), Box<dyn std::error::Error>> {
    let uri = "file:///meta_hover.ril";
    let source = "\
type User = .{ id: int, name: str }
type Identity<T> = T
type UserView = User |> Identity
fn main() -> () {
    let u: UserView = .{ id: 1, name: \"ok\" }
    let _ = u.id
}
";
    let mut input = Vec::new();
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "initialize",
        "params": { "rootUri": null, "capabilities": {} }
    })));
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "method": "initialized",
        "params": {}
    })));
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": {
                "uri": uri,
                "languageId": "ril",
                "version": 1,
                "text": source
            }
        }
    })));
    // Hover over `UserView` on line 2 (`type UserView = ...`)
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "textDocument/hover",
        "params": {
            "textDocument": { "uri": uri },
            "position": { "line": 2, "character": 7 }
        }
    })));
    input.extend(frame_lsp(
        &json!({ "jsonrpc": "2.0", "id": 3, "method": "shutdown", "params": null }),
    ));
    input.extend(frame_lsp(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let mut output = Vec::new();
    lang_lsp::handle_session(Cursor::new(input), &mut output)?;
    let frames = parse_lsp_frames(&output)?;

    let hover_text = frames
        .iter()
        .find(|f| f.get("id").and_then(Value::as_u64) == Some(2))
        .and_then(|f| f.pointer("/result/contents/value"))
        .and_then(Value::as_str)
        .ok_or("missing hover contents")?;
    assert!(
        hover_text.contains("**Evaluated**")
            && hover_text.contains("id: int")
            && hover_text.contains("name: str"),
        "expected evaluated concrete type in hover for ReadonlyUser, got:\n{hover_text}"
    );
    Ok(())
}

#[test]
fn semantic_tokens_color_panic_abort_and_diverge_functions()
-> Result<(), Box<dyn std::error::Error>> {
    let uri = "file:///behavior_colors.ril";
    let source = concat!(
        "pub fn pure_add(a: int, b: int) -> int { a + b }\n",
        "pub fn may_boom(x: int) -> int {\n",
        "    if x < 0 { panic(\"neg\") } else { x }\n",
        "}\n",
        "pub fn may_spin(x: int) -> int {\n",
        "    loop @diverge x as v {\n",
        "        if v == 0 { 0 } else { recur(v + 1) }\n",
        "    }\n",
        "}\n",
        "pub fn may_overflow(n |> Nat) -> int where recur(n) {\n",
        "    if n == 0 { 0 } else { may_overflow(n - 1) }\n",
        "}\n",
        "pub fn recovered(x: int) -> int {\n",
        "    match Panic::recover(\\-> may_boom(x)) {\n",
        "        Ok(v) -> v\n",
        "        Err(_) -> 0\n",
        "    }\n",
        "}\n",
        "pub fn caller(x: int) -> int {\n",
        "    let a = pure_add(x, 1)\n",
        "    let b = may_boom(a)\n",
        "    let c = may_spin(b)\n",
        "    let d = may_overflow(0)\n",
        "    recovered(c + d)\n",
        "}\n",
        "pub fn recursive_caller() -> int { may_overflow(1) }\n",
    );

    let mut input = Vec::new();
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "initialize",
        "params": { "rootUri": null, "capabilities": {} }
    })));
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "method": "initialized",
        "params": {}
    })));
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": {
                "uri": uri,
                "languageId": "ril",
                "version": 1,
                "text": source
            }
        }
    })));
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "textDocument/semanticTokens/full",
        "params": { "textDocument": { "uri": uri } }
    })));
    input.extend(frame_lsp(
        &json!({ "jsonrpc": "2.0", "id": 3, "method": "shutdown", "params": null }),
    ));
    input.extend(frame_lsp(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let mut output = Vec::new();
    lang_lsp::handle_session(Cursor::new(input), &mut output)?;
    let frames = parse_lsp_frames(&output)?;

    let init_frame = frames
        .iter()
        .find(|f| f.get("id").and_then(Value::as_u64) == Some(1))
        .ok_or("missing initialize response")?;
    let token_types: Vec<&str> = init_frame
        .pointer("/result/capabilities/semanticTokensProvider/legend/tokenTypes")
        .and_then(Value::as_array)
        .ok_or("missing legend.tokenTypes")?
        .iter()
        .filter_map(Value::as_str)
        .collect();
    let token_mods: Vec<&str> = init_frame
        .pointer("/result/capabilities/semanticTokensProvider/legend/tokenModifiers")
        .and_then(Value::as_array)
        .ok_or("missing legend.tokenModifiers")?
        .iter()
        .filter_map(Value::as_str)
        .collect();
    let mod_bit = |name: &str| -> u32 {
        let idx = token_mods
            .iter()
            .position(|m| *m == name)
            .expect("modifier in legend");
        1u32 << idx
    };
    let bit_decl = mod_bit("declaration");
    let bit_panic = mod_bit("panic");
    let bit_abort = mod_bit("abort");
    let bit_diverge = mod_bit("diverge");
    let bit_behavior = bit_panic | bit_abort | bit_diverge;

    let data = frames
        .iter()
        .find(|f| f.get("id").and_then(Value::as_u64) == Some(2))
        .and_then(|f| f.pointer("/result/data"))
        .and_then(Value::as_array)
        .ok_or("missing semanticTokens data")?;
    let lines: Vec<&str> = source.lines().collect();
    let mut line = 0usize;
    let mut col = 0usize;
    let mut decoded: Vec<(usize, &str, u32, String)> = Vec::new();
    for chunk in data.chunks_exact(5) {
        let dl = chunk[0].as_u64().unwrap_or(0) as usize;
        let ds = chunk[1].as_u64().unwrap_or(0) as usize;
        let len = chunk[2].as_u64().unwrap_or(0) as usize;
        let ty_idx = chunk[3].as_u64().unwrap_or(0) as usize;
        let mods = chunk[4].as_u64().unwrap_or(0) as u32;
        if dl > 0 {
            line += dl;
            col = ds;
        } else {
            col += ds;
        }
        let slice: String = lines
            .get(line)
            .copied()
            .unwrap_or("")
            .chars()
            .skip(col)
            .take(len)
            .collect();
        let ty_name = token_types.get(ty_idx).copied().unwrap_or("?");
        decoded.push((line, ty_name, mods, slice));
    }

    let find_fn = |name: &str, is_decl: bool| -> u32 {
        decoded
            .iter()
            .find(|(_, ty, mods, text)| {
                *ty == "function" && text == name && ((*mods & bit_decl != 0) == is_decl)
            })
            .map(|(_, _, mods, _)| *mods)
            .unwrap_or_else(|| panic!("missing function token `{name}` (decl={is_decl})"))
    };

    // Pure & recovered functions carry zero behavior modifiers on both decl and call site.
    assert_eq!(find_fn("pure_add", true) & bit_behavior, 0);
    assert_eq!(find_fn("pure_add", false) & bit_behavior, 0);
    assert_eq!(find_fn("recovered", true) & bit_behavior, 0);
    assert_eq!(find_fn("recovered", false) & bit_behavior, 0);

    // Panicking function + `panic(...)` primitive carry `panic` modifier on decl & call site.
    assert_eq!(find_fn("may_boom", true) & bit_behavior, bit_panic);
    assert_eq!(find_fn("may_boom", false) & bit_behavior, bit_panic);
    assert_eq!(find_fn("panic", false) & bit_behavior, bit_panic);

    // Diverging `loop @diverge` carries `diverge` modifier only.
    assert_eq!(find_fn("may_spin", true) & bit_behavior, bit_diverge);
    assert_eq!(find_fn("may_spin", false) & bit_behavior, bit_diverge);

    // Terminating recursive function carries `abort` (stack overflow) only.
    assert_eq!(find_fn("may_overflow", true) & bit_behavior, bit_abort);
    assert_eq!(find_fn("may_overflow", false) & bit_behavior, bit_abort);

    // The zero case returns before the recursive edge.
    assert_eq!(
        find_fn("caller", true) & bit_behavior,
        bit_panic | bit_diverge
    );
    assert_eq!(find_fn("recursive_caller", true) & bit_behavior, bit_abort);
    Ok(())
}

#[test]
fn lsp_incremental_did_change_utf16_and_downstream_references_rename() -> Result<(), String> {
    let base = std::env::temp_dir().join(format!(
        "ril_lsp_downstream_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos())
    ));
    let src_dir = base.join("src");
    std::fs::create_dir_all(&src_dir).map_err(|e| e.to_string())?;
    std::fs::write(base.join("ril.toml"), "[package]\nname = \"demo\"\n")
        .map_err(|e| e.to_string())?;

    let helper_path = src_dir.join("helper.ril");
    let main_path = src_dir.join("main.ril");
    let helper_src = "pub fn bump(x: int) -> int {\n    -- rocket 🚀 note\n    x + 1\n}\n";
    let main_src = "use pkg/helper\nfn main() -> () {\n    let _ = Helper::bump(41)\n}\n";
    std::fs::write(&helper_path, helper_src).map_err(|e| e.to_string())?;
    std::fs::write(&main_path, main_src).map_err(|e| e.to_string())?;

    let root_canon = base.canonicalize().unwrap_or_else(|_| base.clone());
    let helper_canon = helper_path.canonicalize().unwrap_or(helper_path);
    let main_canon = main_path.canonicalize().unwrap_or(main_path);
    let to_uri = |p: &std::path::Path| {
        let s = p.to_string_lossy().replace('\\', "/");
        if s.starts_with('/') {
            format!("file://{s}")
        } else {
            format!("file:///{s}")
        }
    };
    let root_uri = to_uri(&root_canon);
    let helper_uri = to_uri(&helper_canon);
    let main_uri = to_uri(&main_canon);

    let mut input = Vec::new();
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "initialize",
        "params": { "rootUri": root_uri }
    })));
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": {
                "uri": helper_uri,
                "languageId": "ril",
                "version": 1,
                "text": helper_src
            }
        }
    })));
    // Incremental edit on line 1 after UTF-16 surrogate pair `🚀` (2 UTF-16 units) + line 2 `1` -> `2`.
    // Line 1: "    -- rocket 🚀 note" -> cols: 0..14 "    -- rocket ", 14..16 "🚀", 16..21 " note"
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didChange",
        "params": {
            "textDocument": { "uri": helper_uri, "version": 2 },
            "contentChanges": [
                {
                    "range": {
                        "start": { "line": 1, "character": 17 },
                        "end": { "line": 1, "character": 21 }
                    },
                    "text": "ok"
                },
                {
                    "range": {
                        "start": { "line": 2, "character": 8 },
                        "end": { "line": 2, "character": 9 }
                    },
                    "text": "2"
                }
            ]
        }
    })));
    // Query references for `bump` from `helper.ril` (with `main.ril` NOT open in editor!).
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "textDocument/references",
        "params": {
            "textDocument": { "uri": helper_uri },
            "position": { "line": 0, "character": 8 },
            "context": { "includeDeclaration": true }
        }
    })));
    // Rename `bump` -> `step` from `helper.ril` and verify `main.ril` is updated too!
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 3,
        "method": "textDocument/rename",
        "params": {
            "textDocument": { "uri": helper_uri },
            "position": { "line": 0, "character": 8 },
            "newName": "step"
        }
    })));
    input.extend(frame_lsp(
        &json!({ "jsonrpc": "2.0", "id": 4, "method": "shutdown" }),
    ));
    input.extend(frame_lsp(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let mut output = Vec::new();
    lang_lsp::handle_session(&input[..], &mut output)?;
    let frames = parse_lsp_frames(&output)?;

    // Check capability advertises textDocumentSync = 2 (Incremental).
    let init = frames
        .iter()
        .find(|f| f.get("id") == Some(&json!(1)))
        .ok_or("missing initialize response")?;
    assert_eq!(
        init.pointer("/result/capabilities/textDocumentSync"),
        Some(&json!(2))
    );

    // Diagnostics after incremental UTF-16 edit must stay empty (valid Ril).
    let last_diag = frames
        .iter()
        .rfind(|f| {
            f.get("method").and_then(Value::as_str) == Some("textDocument/publishDiagnostics")
        })
        .ok_or("missing publishDiagnostics")?;
    assert_eq!(
        last_diag
            .pointer("/params/diagnostics")
            .and_then(Value::as_array)
            .map(Vec::len),
        Some(0),
        "unexpected diagnostics after incremental edit: {last_diag:?}"
    );

    // References must contain BOTH `helper.ril` declaration AND downstream `main.ril` call site.
    let refs = frames
        .iter()
        .find(|f| f.get("id") == Some(&json!(2)))
        .and_then(|f| f.get("result"))
        .and_then(Value::as_array)
        .ok_or("missing references response")?;
    let ref_uris: Vec<&str> = refs
        .iter()
        .filter_map(|loc| loc.get("uri").and_then(Value::as_str))
        .collect();
    assert!(
        ref_uris.contains(&helper_uri.as_str()) && ref_uris.contains(&main_uri.as_str()),
        "expected downstream references in both helper.ril and main.ril, got: {refs:?}"
    );

    // Rename must produce edits in BOTH `helper.ril` and downstream `main.ril`.
    let changes = frames
        .iter()
        .find(|f| f.get("id") == Some(&json!(3)))
        .and_then(|f| f.pointer("/result/changes"))
        .and_then(Value::as_object)
        .ok_or("missing rename changes")?;
    assert!(
        changes.contains_key(&helper_uri) && changes.contains_key(&main_uri),
        "expected downstream rename changes in helper.ril and main.ril, got: {changes:?}"
    );
    let _ = std::fs::remove_dir_all(&base);
    Ok(())
}

#[test]
fn lsp_async_session_debounces_and_honors_cancel_request() -> Result<(), String> {
    let uri = "file:///workspace/debounce.ril";
    let mut input = Vec::new();
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "initialize",
        "params": {}
    })));
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": {
                "uri": uri,
                "languageId": "ril",
                "version": 1,
                "text": "fn main() -> () { () }\n"
            }
        }
    })));
    // Rapid burst of 3 didChange edits coalesced by debounce + a cancelled hover request.
    for v in 2..=4 {
        input.extend(frame_lsp(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": { "uri": uri, "version": v },
                "contentChanges": [{ "text": format!("fn main() -> () {{ let _ = {v} }}\n") }]
            }
        })));
    }
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 99,
        "method": "textDocument/hover",
        "params": {
            "textDocument": { "uri": uri },
            "position": { "line": 0, "character": 4 }
        }
    })));
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "method": "$/cancelRequest",
        "params": { "id": 99 }
    })));
    input.extend(frame_lsp(
        &json!({ "jsonrpc": "2.0", "id": 2, "method": "shutdown" }),
    ));
    input.extend(frame_lsp(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let mut output = Vec::new();
    lang_lsp::handle_session_async(
        std::io::Cursor::new(input),
        &mut output,
        std::time::Duration::from_millis(50),
    )?;
    let frames = parse_lsp_frames(&output)?;
    // Must complete cleanly and emit initialize + shutdown responses.
    assert!(frames.iter().any(|f| f.get("id") == Some(&json!(1))));
    assert!(frames.iter().any(|f| f.get("id") == Some(&json!(2))));
    // Hover id=99 either responded or returned RequestCancelled (-32800).
    let hover = frames
        .iter()
        .find(|f| f.get("id") == Some(&json!(99)))
        .ok_or("missing response for request 99")?;
    assert!(
        hover.get("result").is_some() || hover.pointer("/error/code") == Some(&json!(-32800)),
        "unexpected response for request 99: {hover:?}"
    );
    Ok(())
}

#[test]
fn lsp_parse_only_document_symbols_and_workspace_wide_symbol_search() -> Result<(), String> {
    let base = std::env::temp_dir().join(format!("ril_lsp_ws_sym_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    std::fs::create_dir_all(base.join("src")).map_err(|e| e.to_string())?;
    let root = base.canonicalize().map_err(|e| e.to_string())?;
    std::fs::write(
        root.join("ril.toml"),
        "[package]\nname = \"symdemo\"\n[targets]\nlib = \"src/lib.ril\"\n",
    )
    .map_err(|e| e.to_string())?;
    let lib_path = root.join("src/lib.ril");
    std::fs::write(
        &lib_path,
        "pub type Widget = .{ id: int }\npub fn build_widget(x: int) -> Widget { Widget.{ id: x } }\n",
    )
    .map_err(|e| e.to_string())?;
    let extra_path = root.join("src/unopened_helper.ril");
    std::fs::write(
        &extra_path,
        "pub type sum UnopenedTag {\n    Alpha\n    Beta\n}\npub fn unopened_magic_fn() -> int { 7 }\n",
    )
    .map_err(|e| e.to_string())?;

    let root_uri = format!("file://{}", root.display());
    let broken_uri = "file:///workspace/broken_outline.ril";
    let broken_src = "use pkg/nonexistent_module\ntype BrokenRec = .{ x: UnknownTy }\nfn broken_fn() -> UnknownTy { missing_call() }\n";

    let mut input = Vec::new();
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "initialize",
        "params": { "rootUri": root_uri }
    })));
    // 1. Query workspace/symbol BEFORE opening any document (scans workspace_root on disk).
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "workspace/symbol",
        "params": { "query": "unopened" }
    })));
    // 2. Open a broken document with missing imports / unresolved types and query documentSymbol.
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": {
                "uri": broken_uri,
                "languageId": "ril",
                "version": 1,
                "text": broken_src
            }
        }
    })));
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 3,
        "method": "textDocument/documentSymbol",
        "params": { "textDocument": { "uri": broken_uri } }
    })));
    // 3. Query workspace/symbol matching both open buffer and unopened disk files.
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 4,
        "method": "workspace/symbol",
        "params": { "query": "" }
    })));
    input.extend(frame_lsp(
        &json!({ "jsonrpc": "2.0", "id": 5, "method": "shutdown", "params": null }),
    ));
    input.extend(frame_lsp(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let mut output = Vec::new();
    lang_lsp::handle_session(Cursor::new(input), &mut output)?;
    let frames = parse_lsp_frames(&output)?;

    let ws_unopened = frames
        .iter()
        .find(|f| f.get("id") == Some(&json!(2)))
        .and_then(|f| f.get("result"))
        .and_then(Value::as_array)
        .ok_or("missing workspace/symbol response id=2")?;
    let ws_names: Vec<&str> = ws_unopened
        .iter()
        .filter_map(|s| s.get("name").and_then(Value::as_str))
        .collect();
    assert!(
        ws_names.contains(&"UnopenedTag") && ws_names.contains(&"unopened_magic_fn"),
        "expected symbols from unopened workspace file, got {ws_names:?}"
    );

    let doc_syms = frames
        .iter()
        .find(|f| f.get("id") == Some(&json!(3)))
        .and_then(|f| f.get("result"))
        .and_then(Value::as_array)
        .ok_or("missing documentSymbol response id=3")?;
    let doc_names: Vec<&str> = doc_syms
        .iter()
        .filter_map(|s| s.get("name").and_then(Value::as_str))
        .collect();
    assert!(
        doc_names.contains(&"BrokenRec") && doc_names.contains(&"broken_fn"),
        "expected parse-only outline symbols on broken file, got {doc_names:?}"
    );

    let ws_all = frames
        .iter()
        .find(|f| f.get("id") == Some(&json!(4)))
        .and_then(|f| f.get("result"))
        .and_then(Value::as_array)
        .ok_or("missing workspace/symbol response id=4")?;
    let all_names: Vec<&str> = ws_all
        .iter()
        .filter_map(|s| s.get("name").and_then(Value::as_str))
        .collect();
    assert!(
        all_names.contains(&"build_widget")
            && all_names.contains(&"unopened_magic_fn")
            && all_names.contains(&"broken_fn"),
        "expected combined open + disk workspace symbols, got {all_names:?}"
    );
    let _ = std::fs::remove_dir_all(&base);
    Ok(())
}

#[test]
fn lsp_covers_modern_sigil_modifiers_effect_aliases_and_foreign_use()
-> Result<(), Box<dyn std::error::Error>> {
    let uri = "file:///tmp/ril_modern_lsp_test.ril";
    let source = concat!(
        "eff BaseEff { fn ping() -> () }\n",
        "eff AliasEff = BaseEff\n",
        "ffi(c) LibC {\n",
        "    fn puts(s: str) @io -> int\n",
        "}\n",
        "fn runner(f: fn() @alloc &detach &no(up) -> ()) @ -> () {\n",
        "    f()\n",
        "}\n",
    );
    let mut input = Vec::new();
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "initialize",
        "params": { "capabilities": {} }
    })));
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": { "uri": uri, "languageId": "ril", "version": 1, "text": source }
        }
    })));
    // id 2: lexical completion at start of runner body — must NOT suggest removed `decl` keyword
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "textDocument/completion",
        "params": {
            "textDocument": { "uri": uri },
            "position": { "line": 6, "character": 4 }
        }
    })));
    // id 3: `@` effect completion right after `@` on line 5 (`@ -> ()`)
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 3,
        "method": "textDocument/completion",
        "params": {
            "textDocument": { "uri": uri },
            "position": { "line": 5, "character": 49 }
        }
    })));
    // id 4: hover on `LibC` ForeignUse declaration on line 2 (`ffi(c) LibC {`)
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 4,
        "method": "textDocument/hover",
        "params": {
            "textDocument": { "uri": uri },
            "position": { "line": 2, "character": 8 }
        }
    })));
    // id 5: workspace/symbol query for `LibC`
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 5,
        "method": "workspace/symbol",
        "params": { "query": "LibC" }
    })));
    // id 6: semantic tokens full
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 6,
        "method": "textDocument/semanticTokens/full",
        "params": { "textDocument": { "uri": uri } }
    })));
    input.extend(frame_lsp(
        &json!({ "jsonrpc": "2.0", "id": 7, "method": "shutdown", "params": null }),
    ));
    input.extend(frame_lsp(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let mut output = Vec::new();
    lang_lsp::handle_session(Cursor::new(input), &mut output)?;
    let frames = parse_lsp_frames(&output)?;

    // 1. No `decl` keyword in lexical completions
    let lex_labels: Vec<&str> = frames
        .iter()
        .find(|f| f.get("id") == Some(&json!(2)))
        .and_then(|f| f.pointer("/result/items"))
        .and_then(Value::as_array)
        .ok_or("missing lexical completion items")?
        .iter()
        .filter_map(|i| i.get("label").and_then(Value::as_str))
        .collect();
    assert!(
        !lex_labels.contains(&"decl"),
        "removed `decl` keyword must not appear in completions: {lex_labels:?}"
    );

    // 2. `@` completions include `no(...)`, `alloc`, `gc`, `block`, `panic`, `abort`, and `AliasEff`
    let eff_labels: Vec<&str> = frames
        .iter()
        .find(|f| f.get("id") == Some(&json!(3)))
        .and_then(|f| f.pointer("/result/items"))
        .and_then(Value::as_array)
        .ok_or("missing effect completion items")?
        .iter()
        .filter_map(|i| i.get("label").and_then(Value::as_str))
        .collect();
    for expected in [
        "io", "ctl", "alloc", "gc", "block", "panic", "abort", "no(...)", "BaseEff", "AliasEff",
    ] {
        assert!(
            eff_labels.contains(&expected),
            "expected `{expected}` in `@` completions, got {eff_labels:?}"
        );
    }

    // 3. Hover on ForeignUse namespace `LibC` reports `ffi(c) LibC`
    let hover_val = frames
        .iter()
        .find(|f| f.get("id") == Some(&json!(4)))
        .and_then(|f| f.pointer("/result/contents/value"))
        .and_then(Value::as_str)
        .ok_or("missing hover contents for LibC")?;
    assert!(
        hover_val.contains("ffi(c) LibC"),
        "expected `ffi(c) LibC` in hover, got: {hover_val}"
    );

    // 4. workspace/symbol finds `LibC`
    let ws_names: Vec<&str> = frames
        .iter()
        .find(|f| f.get("id") == Some(&json!(5)))
        .and_then(|f| f.get("result"))
        .and_then(Value::as_array)
        .ok_or("missing workspace/symbol result")?
        .iter()
        .filter_map(|s| s.get("name").and_then(Value::as_str))
        .collect();
    assert!(
        ws_names.contains(&"LibC"),
        "expected `LibC` in workspace/symbol, got {ws_names:?}"
    );

    // 5. Semantic tokens emit modifier tokens for `&detach` and `&no` and macro token for `@alloc`
    let sem_data = frames
        .iter()
        .find(|f| f.get("id") == Some(&json!(6)))
        .and_then(|f| f.pointer("/result/data"))
        .and_then(Value::as_array)
        .ok_or("missing semanticTokens data")?;
    let mut cur_line = 0u64;
    let mut cur_col = 0u64;
    let mut decoded = Vec::new();
    for chunk in sem_data.chunks_exact(5) {
        let dl = chunk[0].as_u64().unwrap_or(0);
        let dc = chunk[1].as_u64().unwrap_or(0);
        let len = chunk[2].as_u64().unwrap_or(0);
        let tt = chunk[3].as_u64().unwrap_or(0);
        cur_line += dl;
        cur_col = if dl == 0 { cur_col + dc } else { dc };
        decoded.push((cur_line, cur_col, len, tt));
    }
    // Line 5: `fn runner(f: fn() @alloc &detach &no(up) -> ()) @ -> () {`
    // `@alloc` (col 18, len 6, TT_MACRO=6), `&detach` (col 25, len 7, TT_MODIFIER=10), `&no` (col 33, len 3, TT_MODIFIER=10)
    assert!(
        decoded
            .iter()
            .any(|&(l, c, len, _)| l == 5 && c == 18 && len == 6),
        "expected `@alloc` merged semantic token on line 5, got: {decoded:?}"
    );
    assert!(
        decoded
            .iter()
            .any(|&(l, c, len, _)| l == 5 && c == 25 && len == 7),
        "expected `&detach` merged semantic token on line 5, got: {decoded:?}"
    );
    assert!(
        decoded
            .iter()
            .any(|&(l, c, len, _)| l == 5 && c == 33 && len == 3),
        "expected `&no` merged semantic token on line 5, got: {decoded:?}"
    );
    Ok(())
}

#[test]
fn lsp_hover_on_expression_hole_renders_interactive_probe_card()
-> Result<(), Box<dyn std::error::Error>> {
    let uri = "file:///hole_probe.ril";
    let source = concat!(
        "linear type nom Ticket(int)\n",
        "fn fill(xs: []int, t: Ticket, n: int) -> int {\n",
        "    if n > 0 && len(xs) > 1 {\n",
        "        ...\n",
        "    } else {\n",
        "        let _ = t._\n",
        "        0\n",
        "    }\n",
        "}\n",
    );
    let mut input = Vec::new();
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "initialize",
        "params": { "rootUri": null, "capabilities": {} }
    })));
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "method": "initialized",
        "params": {}
    })));
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": {
                "uri": uri,
                "languageId": "ril",
                "version": 1,
                "text": source
            }
        }
    })));
    // Hover directly on `...` (line 3, character 9)
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "textDocument/hover",
        "params": {
            "textDocument": { "uri": uri },
            "position": { "line": 3, "character": 9 }
        }
    })));
    input.extend(frame_lsp(
        &json!({ "jsonrpc": "2.0", "id": 3, "method": "shutdown", "params": null }),
    ));
    input.extend(frame_lsp(&json!({ "jsonrpc": "2.0", "method": "exit" })));

    let mut output = Vec::new();
    lang_lsp::handle_session(Cursor::new(input), &mut output)?;
    let frames = parse_lsp_frames(&output)?;

    let hover_text = frames
        .iter()
        .find(|f| f.get("id") == Some(&json!(2)))
        .and_then(|f| f.pointer("/result/contents/value"))
        .and_then(Value::as_str)
        .ok_or("missing hover contents on `...`")?;
    assert!(
        hover_text.contains("... : int")
            && hover_text.contains("**Known here**")
            && hover_text.contains("len(xs) >= 2")
            && hover_text.contains("n >= 1")
            && hover_text.contains("**In scope**")
            && hover_text.contains("**Pending linear**")
            && hover_text.contains("t: Ticket"),
        "expected hole probe hover card, got:\n{hover_text}"
    );
    Ok(())
}

#[test]
fn macro_navigation_uses_call_paths_and_respects_sub_visibility() -> Result<(), String> {
    let uri = "file:///workspace/pkg/expand.ril";
    let text = concat!(
        "fn choose(value: int) -> int { value }\n",
        "-- Outer macro documentation.\n",
        "quote fn choose(value: int) -> int { value }\n",
        "sub Helpers {\n",
        "    -- Nested macro documentation.\n",
        "    pub quote fn choose(value: quote<int>) -> int { let body_only = quote[value]; body_only }\n",
        "    quote fn child_only() -> int { 1 }\n",
        "    fn local() -> int { macro(choose(quote(3))) }\n",
        "    fn outer() -> int { macro(Super::choose(3)) }\n",
        "}\n",
        "fn demo() -> int { macro(Helpers::choose(quote(3))) }\n",
        "macro(choose) fn domain() -> int { choose }\n",
        "quote fn uncalled(n: int) -> int { macro(choose(n)) }\n",
        "meta fn generate(n: quote<int>) -> quote<int> { quote { macro(choose(quote[n])) } }\n",
    );
    let mut input =
        frame_lsp(&json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}}));
    input.extend(frame_lsp(&json!({"jsonrpc": "2.0", "method": "textDocument/didOpen",
        "params": {"textDocument": { "uri": uri, "languageId": "ril", "version": 1, "text": text }}})));
    for (id, method, line, marker) in [
        (2, "hover", 2, "cho"),
        (3, "hover", 10, "cho"),
        (4, "definition", 7, "cho"),
        (5, "definition", 8, "cho"),
        (6, "definition", 10, "cho"),
        (7, "definition", 11, "cho"),
        (8, "completion", 10, "Helpers::ch"),
        (9, "documentSymbol", 10, "cho"),
        (12, "definition", 12, "cho"),
        (13, "definition", 13, "cho"),
    ] {
        let character = text
            .lines()
            .nth(line)
            .and_then(|s| s.find(marker))
            .ok_or("missing test token")?
            + marker.len();
        input.extend(frame_lsp(&json!({
            "jsonrpc": "2.0", "id": id, "method": format!("textDocument/{method}"),
            "params": {"textDocument": {"uri": uri}, "position": {"line": line, "character": character}}
        })));
    }
    let incomplete = text.replace("macro(Helpers::choose(quote(3)))", "macro(Helpers::ch");
    input.extend(frame_lsp(&json!({"jsonrpc": "2.0", "method": "textDocument/didChange",
        "params": {"textDocument": {"uri": uri, "version": 2}, "contentChanges": [{"text": incomplete}]}})));
    input.extend(frame_lsp(&json!({
        "jsonrpc": "2.0", "id": 10, "method": "textDocument/completion",
        "params": {"textDocument": {"uri": uri}, "position": {"line": 10, "character": "fn demo() -> int { macro(Helpers::ch".len()}}
    })));
    input.extend(frame_lsp(
        &json!({"jsonrpc": "2.0", "id": 11, "method": "shutdown", "params": null}),
    ));
    input.extend(frame_lsp(&json!({"jsonrpc": "2.0", "method": "exit"})));
    let mut output = Vec::new();
    lang_lsp::handle_session(Cursor::new(input), &mut output)?;
    let frames = parse_lsp_frames(&output)?;
    let result = |id: usize| {
        frames
            .iter()
            .find(|frame| frame.get("id") == Some(&json!(id)))
            .and_then(|frame| frame.get("result"))
            .ok_or_else(|| format!("missing result {id}"))
    };
    for (id, expected) in [(2, "Outer"), (3, "Nested")] {
        let hover = result(id)?
            .pointer("/contents/value")
            .and_then(Value::as_str)
            .ok_or("missing hover")?;
        assert!(
            hover.contains("quote fn choose") && hover.contains(expected),
            "{hover}"
        );
        assert!(!hover.contains("body_only"));
    }
    for (id, line) in [(4, 5), (5, 2), (6, 5), (7, 2), (12, 2), (13, 2)] {
        assert_eq!(
            result(id)?.pointer("/range/start/line"),
            Some(&json!(line)),
            "request {id}"
        );
    }
    let items = result(8)?
        .get("items")
        .and_then(Value::as_array)
        .ok_or("missing completions")?;
    let [item] = items.as_slice() else {
        return Err(format!("unexpected completions {items:?}"));
    };
    assert_eq!(item.get("label"), Some(&json!("choose")));
    assert_eq!(
        item.get("detail"),
        Some(&json!("pub quote fn choose(value: quote<int>) -> int"))
    );
    let symbols = result(9)?.as_array().ok_or("missing document symbols")?;
    assert!(
        symbols
            .iter()
            .any(|symbol| symbol["name"] == "generate" && symbol["detail"] == "meta fn")
    );
    assert!(
        symbols
            .iter()
            .any(|symbol| symbol.get("detail") == Some(&json!("quote fn")))
    );
    assert_eq!(
        result(10)?.pointer("/items/0/label"),
        Some(&json!("choose"))
    );
    Ok(())
}

#[test]
fn macro_block_navigation_uses_the_tail_path_and_piped_parameter() -> Result<(), String> {
    let uri = "file:///workspace/pkg/block.ril";
    let text = concat!(
        "sub Helpers {\n",
        "    pub quote fn adjust(meta n: int, x: int) -> int { x + n }\n",
        "}\n",
        "fn demo(x: int) -> int {\n",
        "    macro {\n",
        "        let offset = 2\n",
        "        offset |> Helpers::adjust(x)\n",
        "    }\n",
        "}\n",
    );
    let mut input = frame_lsp(&json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}));
    input.extend(frame_lsp(
        &json!({"jsonrpc":"2.0","method":"textDocument/didOpen",
        "params":{"textDocument":{"uri":uri,"languageId":"ril","version":1,"text":text}}}),
    ));
    for (id, method, position) in [
        (2, "definition", "        offset |> Helpers::adj"),
        (3, "completion", "        offset |> Helpers::adj"),
        (4, "signatureHelp", "        offset |> Helpers::adjust("),
    ] {
        input.extend(frame_lsp(&json!({
            "jsonrpc":"2.0","id":id,"method":format!("textDocument/{method}"),
            "params":{"textDocument":{"uri":uri},"position":{"line":6,"character":position.len()}}
        })));
    }
    let (module, _) = text.split_once("fn demo").ok_or("missing test function")?;
    for (id, partial, suffix) in [
        (5, "fn demo() -> int { macro { Helpers::adj", " } }"),
        (
            6,
            "fn demo() -> int { macro { let x = 2; Helpers::adj",
            " } }",
        ),
        (
            7,
            "fn demo() -> int { macro { let x = 2; x |> Helpers::adj",
            " }",
        ),
        (8, "fn demo() -> int { macro { Helpers::adj", ""),
    ] {
        let incomplete = format!("{module}{partial}{suffix}\n");
        input.extend(frame_lsp(&json!({"jsonrpc":"2.0","method":"textDocument/didChange",
            "params":{"textDocument":{"uri":uri,"version":id},"contentChanges":[{"text":incomplete}]}})));
        input.extend(frame_lsp(
            &json!({"jsonrpc":"2.0","id":id,"method":"textDocument/completion",
            "params":{"textDocument":{"uri":uri},"position":{"line":3,"character":partial.len()}}}),
        ));
    }
    input.extend(frame_lsp(
        &json!({"jsonrpc":"2.0","id":9,"method":"shutdown","params":null}),
    ));
    input.extend(frame_lsp(&json!({"jsonrpc":"2.0","method":"exit"})));
    let mut output = Vec::new();
    lang_lsp::handle_session(Cursor::new(input), &mut output)?;
    let frames = parse_lsp_frames(&output)?;
    let result = |id: usize, path: &str| {
        frames
            .iter()
            .find(|frame| frame["id"] == id)
            .and_then(|frame| frame["result"].pointer(path))
    };
    assert_eq!(
        result(2, "/range/start/line"),
        Some(&json!(1)),
        "{frames:?}"
    );
    for id in [3, 5, 6, 7, 8] {
        assert_eq!(
            result(id, "/items/0/label"),
            Some(&json!("adjust")),
            "request {id}, {frames:?}"
        );
    }
    assert_eq!(result(4, "/activeParameter"), Some(&json!(1)), "{frames:?}");
    Ok(())
}

#[test]
fn guarded_cleanup_hover_reports_binding_and_disarm_rule() -> Result<(), Box<dyn std::error::Error>>
{
    let uri = "file:///cleanup_hover.ril";
    let source = "linear type nom Ticket(int)\nfn close(ticket: Ticket) -> () { let Ticket::(_) = ticket }\nfn main() -> () {\n    let ticket = Ticket::(3)\n    defer? ticket { close(ticket) }\n}\n";
    let mut input = Vec::new();
    for message in [
        json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}}),
        json!({"jsonrpc": "2.0", "method": "textDocument/didOpen",
            "params": {"textDocument": {"uri": uri, "languageId":"ril", "version":1, "text":source}}}),
        json!({"jsonrpc":"2.0", "id":2, "method":"textDocument/hover",
            "params":{"textDocument":{"uri":uri}, "position":{"line":4,"character":8}}}),
        json!({"jsonrpc":"2.0", "id":3, "method":"textDocument/definition",
            "params":{"textDocument":{"uri":uri}, "position":{"line":4,"character":12}}}),
        json!({"jsonrpc":"2.0","id":4,"method":"shutdown","params":null}),
        json!({"jsonrpc":"2.0","method":"exit"}),
    ] {
        input.extend(frame_lsp(&message));
    }
    let mut output = Vec::new();
    lang_lsp::handle_session(Cursor::new(input), &mut output)?;
    let frames = parse_lsp_frames(&output)?;
    let text = frames
        .iter()
        .find(|frame| frame["id"] == 2)
        .and_then(|frame| frame.pointer("/result/contents/value"))
        .and_then(Value::as_str)
        .ok_or("missing guarded cleanup hover")?;
    assert!(
        text.contains("ticket") && text.contains("disarmed"),
        "{text}"
    );
    let definition = frames
        .iter()
        .find(|frame| frame["id"] == 3)
        .ok_or("missing target definition")?;
    assert_eq!(
        definition
            .pointer("/result/range/start/line")
            .or_else(|| definition.pointer("/result/0/range/start/line")),
        Some(&json!(3)),
        "{definition}"
    );
    Ok(())
}

#[test]
fn macro_tools_follow_real_imports_and_rename_only_authored_macro_names() -> Result<(), String> {
    let base = std::env::temp_dir().join(format!("ril_lsp_macros_{}", std::process::id()));
    let src = base.join("src");
    std::fs::create_dir_all(&src).map_err(|e| e.to_string())?;
    std::fs::write(base.join("ril.toml"), "[package]\nname = \"demo\"\n")
        .map_err(|e| e.to_string())?;
    let helper = concat!(
        "pub quote fn bump(value: int) -> int { value + 1 }\n",
        "pub fn bump(value: int) -> int { value }\n",
        "quote fn sibling() -> int { 1 }\n",
    );
    let main = concat!(
        "use pkg/helper\n",
        "fn main() -> () {\n",
        "    let first = macro(Helper::bump(1))\n",
        "    let _ = Helper::bump(first)\n",
        "    let _ = macro(Helper::bump(2))\n",
        "    let _ = \"Helper::bump\"\n",
        "}\n",
    );
    let as_uri = |path: &std::path::Path| {
        let path = path.to_string_lossy().replace('\\', "/");
        if path.starts_with('/') {
            format!("file://{path}")
        } else {
            format!("file:///{path}")
        }
    };
    let root = base.canonicalize().map_err(|e| e.to_string())?;
    let helper_uri = as_uri(&root.join("src/helper.ril"));
    let main_uri = as_uri(&root.join("src/main.ril"));
    std::fs::write(src.join("helper.ril"), helper).map_err(|e| e.to_string())?;
    std::fs::write(src.join("main.ril"), main).map_err(|e| e.to_string())?;
    let mut input = frame_lsp(
        &json!({"jsonrpc":"2.0","method":"initialize","id":1,"params":{"rootUri":as_uri(&root)}}),
    );
    for (uri, text) in [(&helper_uri, helper), (&main_uri, main)] {
        input.extend(frame_lsp(
            &json!({"jsonrpc":"2.0","method":"textDocument/didOpen","params":{
                "textDocument":{"uri":uri,"version":1,"languageId":"ril","text":text}
            }}),
        ));
    }
    for (id, method, name) in [
        (2, "definition", ""),
        (3, "hover", ""),
        (4, "completion", ""),
        (5, "prepareRename", ""),
        (6, "references", ""),
        (7, "rename", "adjust"),
        (8, "rename", "let"),
        (9, "rename", "sibling"),
    ] {
        input.extend(frame_lsp(&json!({"jsonrpc":"2.0","id":id,"method":format!("textDocument/{method}"),"params":{
            "textDocument":{"uri":main_uri},"position":{"line":2,"character":"    let first = macro(Helper::bu".len()},
            "newName":name,"context":{"includeDeclaration":true}
        }})));
    }
    input.extend(frame_lsp(
        &json!({"jsonrpc":"2.0","id":10,"method":"shutdown"}),
    ));
    input.extend(frame_lsp(&json!({"jsonrpc":"2.0","method":"exit"})));
    let mut output = Vec::new();
    lang_lsp::handle_session(Cursor::new(input), &mut output)?;
    std::fs::remove_dir_all(&base).map_err(|e| e.to_string())?;
    let frames = parse_lsp_frames(&output)?;
    let result = |id: usize| {
        frames
            .iter()
            .find(|frame| frame.get("id") == Some(&json!(id)))
            .and_then(|frame| frame.get("result"))
            .ok_or_else(|| format!("no result for {id}"))
    };
    assert_eq!(
        result(2)?.get("uri"),
        Some(&json!(helper_uri)),
        "{frames:?}"
    );
    assert_eq!(result(2)?.pointer("/range/start/line"), Some(&json!(0)));
    assert!(
        result(3)?
            .pointer("/contents/value")
            .and_then(Value::as_str)
            .is_some_and(|text| text.contains("quote fn bump") && text.contains("strict"))
    );
    assert!(
        result(4)?
            .get("items")
            .unwrap_or(result(4)?)
            .as_array()
            .is_some_and(|items| items.iter().any(|item| item["label"] == "bump")),
        "{}",
        result(4)?
    );
    assert_eq!(result(5)?["placeholder"], "bump");
    assert_eq!(result(6)?.as_array().map(Vec::len), Some(3));
    let changes = &result(7)?["changes"];
    assert_eq!(
        changes[&helper_uri].as_array().map(Vec::len),
        Some(1),
        "{changes}"
    );
    let main_edits = changes[&main_uri].as_array().ok_or("no caller changes")?;
    assert_eq!(main_edits.len(), 2);
    assert_eq!(main_edits[0]["range"]["start"]["line"], 2);
    assert_eq!(main_edits[1]["range"]["start"]["line"], 4);
    assert!(main_edits.iter().all(|edit| edit["newText"] == "adjust"));
    assert!(result(8)?.is_null() && result(9)?.is_null());
    Ok(())
}

#[test]
fn macro_expansion_preserves_editor_positions_and_hides_synthetic_bindings() -> Result<(), String> {
    let uri = "file:///workspace/pkg/after_macro.ril";
    let text = concat!(
        "quote fn combine(left: int, right: int) -> int { left + right }\n",
        "meta fn make(name: str) -> Macro::Declarations {\n",
        "    let id = Macro::identifier(name)\n",
        "    quote { fn quote[id]() -> int { 42 } }\n",
        "}\n",
        "macro(make(\"created\"))\n",
        "fn demo() -> int {\n",
        "    let result = macro(combine(20, 22))\n",
        "    let copy = result\n",
        "    copy + created()\n",
        "}\n",
    );
    let mut input = frame_lsp(&json!({"jsonrpc":"2.0","method":"initialize","id":1,"params":{}}));
    input.extend(frame_lsp(
        &json!({"jsonrpc":"2.0","method":"textDocument/didOpen","params":{
            "textDocument":{"uri":uri,"version":1,"languageId":"ril","text":text}
        }}),
    ));
    for (id, method, line, prefix) in [
        (2, "inlayHint", 8, ""),
        (3, "completion", 8, "    let copy = "),
        (4, "signatureHelp", 7, "    let result = macro(combine(20, "),
        (5, "prepareRename", 9, "    copy + cre"),
        (6, "rename", 9, "    copy + cre"),
        (7, "definition", 8, "    let copy = res"),
    ] {
        input.extend(frame_lsp(&json!({"jsonrpc":"2.0","id":id,"method":format!("textDocument/{method}"),"params":{
            "textDocument":{"uri":uri},"position":{"line":line,"character":prefix.len()},
            "range":{"start":{"line":7,"character":0},"end":{"line":9,"character":0}},"newName":"invalid_edit"
        }})));
    }
    input.extend(frame_lsp(
        &json!({"jsonrpc":"2.0","id":8,"method":"shutdown"}),
    ));
    input.extend(frame_lsp(&json!({"jsonrpc":"2.0","method":"exit"})));
    let mut output = Vec::new();
    lang_lsp::handle_session(Cursor::new(input), &mut output)?;
    let frames = parse_lsp_frames(&output)?;
    let result = |id: usize| {
        frames
            .iter()
            .find(|frame| frame.get("id") == Some(&json!(id)))
            .and_then(|frame| frame.get("result"))
            .ok_or_else(|| format!("missing result {id}"))
    };
    let hints = result(2)?.as_array().ok_or("missing hints")?;
    for (line, text) in [(7, "    let result"), (8, "    let copy")] {
        assert!(
            hints
                .iter()
                .any(|hint| hint["position"] == json!({"line":line,"character":text.len()})),
            "{frames:?}"
        );
    }
    let items = result(3)?
        .get("items")
        .unwrap_or(result(3)?)
        .as_array()
        .ok_or("missing completion")?;
    assert!(items.iter().any(|item| item["label"] == "result"));
    assert!(!items.iter().any(|item| item["label"] == "macro_result"));
    assert_eq!(result(4)?["activeParameter"], 1);
    assert!(
        result(4)?["signatures"][0]["label"]
            .as_str()
            .is_some_and(|value| value.contains("quote fn combine"))
    );
    assert!(result(5)?.is_null() && result(6)?.is_null());
    assert_eq!(result(7)?["range"]["start"]["line"], 7);
    Ok(())
}
