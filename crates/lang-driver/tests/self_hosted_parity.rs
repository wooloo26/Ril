#![allow(clippy::expect_used, clippy::panic)]

use std::{
    io::Write as _,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

use lang_source::span::{FileId, SourceFile};
use lang_syntax::{
    lexer,
    parser::{self, FileKind},
};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root")
        .to_path_buf()
}

fn kind_arg(kind: FileKind) -> &'static str {
    match kind {
        FileKind::Module => "module",
        FileKind::Interface => "interface",
        FileKind::Executable => "executable",
        FileKind::Snippet => "snippet",
    }
}

#[derive(Debug, Eq, PartialEq)]
enum Outcome {
    Ok { tokens: usize, items: usize },
    EncErr(String),
    LexErr(String),
    ParseErr(String),
}

fn run_rust_frontend(label: &str, bytes: &[u8], kind: Option<FileKind>) -> Outcome {
    let source = match SourceFile::from_bytes(
        FileId::from_path(Path::new(label)),
        PathBuf::from(label),
        bytes,
    ) {
        Ok(s) => s,
        Err(diag) => {
            let code = diag
                .code
                .map_or_else(|| "E0104".to_owned(), |c| c.to_string());
            return Outcome::EncErr(code);
        }
    };
    let lexed = lexer::lex_with_recovery(&source);
    if let Some(first) = lexed.diagnostics.first() {
        let code = first
            .code
            .map_or_else(|| "E0101".to_owned(), |c| c.to_string());
        return Outcome::LexErr(code);
    }
    let resolved_kind = kind.unwrap_or_else(|| parser::infer_file_kind(&source, &lexed.tokens));
    match parser::parse(&source, &lexed.tokens, resolved_kind) {
        Ok(ast) => Outcome::Ok {
            tokens: lexed.tokens.len(),
            items: ast.items.len(),
        },
        Err(diag) => {
            let code = diag
                .code
                .map_or_else(|| "E0120".to_owned(), |c| c.to_string());
            Outcome::ParseErr(code)
        }
    }
}

fn run_self_hosted_parity_batch(items: &[(String, Option<FileKind>, Vec<u8>)]) -> Vec<Outcome> {
    let bin = lang_driver::fmt_tool::resolve_fmt_binary().expect("resolve self-hosted compiler");
    let mut payload = Vec::new();
    for (label, kind, bytes) in items {
        let k = kind.map_or("auto", kind_arg);
        let safe_label = label.replace(['\t', '\n', '\r'], " ");
        let _ = writeln!(&mut payload, "{k}\t{safe_label}\t{}", bytes.len());
        payload.extend_from_slice(bytes);
    }
    let mut child = Command::new(&bin)
        .env_remove("RIL_GC_STRESS")
        .arg("parity-check")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn self-hosted compiler parity-check");
    let mut stdin_pipe = child.stdin.take();
    let output = std::thread::scope(|s| {
        let writer = s.spawn(move || {
            if let Some(mut stdin) = stdin_pipe.take() {
                let _ = stdin.write_all(&payload);
            }
        });
        let res = child.wait_with_output();
        let _ = writer.join();
        res
    })
    .expect("wait on self-hosted compiler parity-check");
    assert!(
        output.status.success(),
        "self-hosted parity-check failed:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8(output.stdout).expect("utf-8 parity-check stdout");
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(
        lines.len(),
        items.len(),
        "parity-check output line count mismatch"
    );
    lines
        .into_iter()
        .map(|line| {
            let parts: Vec<&str> = line.split('\t').collect();
            match parts.first().copied() {
                Some("OK") => Outcome::Ok {
                    tokens: parts.get(1).and_then(|s| s.parse().ok()).unwrap_or(0),
                    items: parts.get(2).and_then(|s| s.parse().ok()).unwrap_or(0),
                },
                Some("ENC_ERR") => {
                    Outcome::EncErr(parts.get(1).copied().unwrap_or_default().to_owned())
                }
                Some("LEX_ERR") => {
                    Outcome::LexErr(parts.get(1).copied().unwrap_or_default().to_owned())
                }
                Some("PARSE_ERR") => {
                    Outcome::ParseErr(parts.get(1).copied().unwrap_or_default().to_owned())
                }
                other => panic!("unexpected parity-check line `{line}` ({other:?})"),
            }
        })
        .collect()
}

#[test]
fn rust_and_self_hosted_frontends_match_across_repo_and_syntax_suites() {
    let root = repo_root();
    let mut batch: Vec<(String, Option<FileKind>, Vec<u8>)> = Vec::new();

    // 1. All production/test `.ril` files across std/, compiler/, tools/, examples/.
    let dirs: Vec<PathBuf> = ["std", "compiler", "tools", "examples"]
        .into_iter()
        .map(|d| root.join(d))
        .collect();
    let files = lang_driver::collect_ril_files_checked(&dirs, &[]).expect("collect repo ril files");
    assert!(
        files.len() >= 80,
        "expected >= 80 repo .ril files, got {}",
        files.len()
    );
    for file in files {
        let rel = file
            .strip_prefix(&root)
            .unwrap_or(&file)
            .display()
            .to_string();
        let bytes = std::fs::read(&file).expect("read repo ril file");
        batch.push((rel, None, bytes));
    }

    // 2. All cases from tests/{source,lexer,syntax,patterns}.ril (both valid and error cases).
    for suite_name in ["source.ril", "lexer.ril", "syntax.ril", "patterns.ril"] {
        let suite_path = root.join("tests").join(suite_name);
        let suite = lang_test::discover(&suite_path).expect("discover syntax suite");
        for s in suite {
            for case in s.cases {
                let kind = match case.pkg.unit {
                    lang_test::Unit::Bin => FileKind::Executable,
                    lang_test::Unit::Lib => FileKind::Module,
                    lang_test::Unit::Snippet => FileKind::Snippet,
                };
                if let Some(entry_file) = case.pkg.files.get(&case.pkg.entry) {
                    batch.push((
                        format!("{}::{}", s.name, case.id),
                        Some(kind),
                        entry_file.bytes.clone(),
                    ));
                }
            }
        }
    }

    let sh_outcomes = run_self_hosted_parity_batch(&batch);
    let mut mismatches = Vec::new();
    for ((label, kind, bytes), sh) in batch.iter().zip(sh_outcomes) {
        let rust = run_rust_frontend(label, bytes, *kind);
        if rust != sh {
            mismatches.push(format!("  {label}: rust={rust:?} vs self_hosted={sh:?}"));
        }
    }
    assert!(
        mismatches.is_empty(),
        "found {} Rust <-> self-hosted frontend parity mismatch(es):\n{}",
        mismatches.len(),
        mismatches.join("\n")
    );
}
