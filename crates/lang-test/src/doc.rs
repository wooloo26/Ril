use std::path::{Path, PathBuf};

use crate::{Case, CaseMode, Stage, Suite, Unit, VirtualPackage};

/// Extracts fenced ```` ```ril ```` code examples from contiguous `--` doc comments
/// in a single `.ril` source file and turns them into `Unit::Snippet` test cases.
///
/// Supported info-string modifiers on `ril` fences:
/// - ```` ```ril ```` — compile-check at `stage` (default `Stage::Access`).
/// - ```` ```ril,no_run ```` — compile-check at `stage` (never executed).
/// - ```` ```ril,ignore ```` — skip this example.
pub fn doc_suite(path: &Path, source: &str, stage: Stage) -> Result<Option<Suite>, String> {
    #[derive(Clone, Copy)]
    enum FenceKind {
        Run,
        NoRun,
        Ignore,
        Other,
    }

    let mut open: Option<(usize, usize, FenceKind)> = None;
    let mut snippet: Vec<(usize, String)> = Vec::new();
    let mut cases = Vec::new();

    for (index, raw_line) in source.split_inclusive('\n').enumerate() {
        let current = index + 1;
        let trimmed = raw_line.trim_start();
        if let Some(after_dashes) = trimmed.strip_prefix("--") {
            let content = after_dashes.strip_prefix(' ').unwrap_or(after_dashes);
            let fence_text = content.trim();
            let ticks = fence_text.bytes().take_while(|&b| b == b'`').count();

            if let Some((count, start, kind)) = open {
                if ticks >= count && fence_text.get(ticks..).is_some_and(str::is_empty) {
                    if matches!(kind, FenceKind::Run | FenceKind::NoRun) {
                        let no_run = matches!(kind, FenceKind::NoRun);
                        cases.push(make_doc_case(stage, start, &snippet, no_run));
                    }
                    snippet.clear();
                    open = None;
                } else if matches!(kind, FenceKind::Run | FenceKind::NoRun) {
                    let mut code = content.to_owned();
                    if !code.ends_with('\n') {
                        code.push('\n');
                    }
                    snippet.push((current, code));
                }
            } else if ticks >= 3 {
                let info = fence_text.get(ticks..).unwrap_or("").trim();
                let mut parts = info
                    .split(',')
                    .map(str::trim)
                    .filter(|part| !part.is_empty());
                let kind = match parts.next() {
                    Some("ril") => {
                        let mut ignored = false;
                        let mut no_run = false;
                        for flag in parts {
                            match flag {
                                "ignore" => ignored = true,
                                "no_run" => no_run = true,
                                other => {
                                    return Err(format!(
                                        "{}:{current}: unknown ril doc-test fence modifier {other:?}",
                                        path.display()
                                    ));
                                }
                            }
                        }
                        if ignored {
                            FenceKind::Ignore
                        } else if no_run {
                            FenceKind::NoRun
                        } else {
                            FenceKind::Run
                        }
                    }
                    _ => FenceKind::Other,
                };
                open = Some((ticks, current, kind));
            }
        } else if let Some((_, start, _)) = open {
            return Err(format!(
                "{}:{start}: unclosed doc-comment code fence",
                path.display()
            ));
        }
    }

    if let Some((_, start, _)) = open {
        return Err(format!(
            "{}:{start}: unclosed doc-comment code fence",
            path.display()
        ));
    }

    if cases.is_empty() {
        return Ok(None);
    }

    let name = path
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("doc")
        .to_owned();
    Ok(Some(Suite {
        name: format!("doc/{name}"),
        path: path.to_path_buf(),
        cases,
    }))
}

/// Discovers `.ril` files under `path` (or checks a single `.ril` file) and collects
/// all doc-comment code example suites.
pub fn discover_doc(path: &Path, stage: Stage) -> Result<Vec<Suite>, String> {
    let mut files = Vec::new();
    collect_ril_files(path, &mut files)?;
    files.sort();
    let mut suites = Vec::new();
    for file in files {
        let source =
            std::fs::read_to_string(&file).map_err(|err| format!("{}: {err}", file.display()))?;
        if let Some(suite) = doc_suite(&file, &source, stage)? {
            suites.push(suite);
        }
    }
    Ok(suites)
}

fn collect_ril_files(path: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let mut visited = std::collections::BTreeSet::new();
    collect_ril_files_inner(path, &mut visited, out)
}

fn collect_ril_files_inner(
    path: &Path,
    visited: &mut std::collections::BTreeSet<PathBuf>,
    out: &mut Vec<PathBuf>,
) -> Result<(), String> {
    if path.is_dir() {
        let canon = path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
        if !visited.insert(canon) {
            return Ok(());
        }
        let entries =
            std::fs::read_dir(path).map_err(|err| format!("{}: {err}", path.display()))?;
        for entry in entries {
            let entry = entry.map_err(|err| format!("{}: {err}", path.display()))?;
            let child = entry.path();
            if child.is_dir() {
                if child
                    .file_name()
                    .and_then(|n| n.to_str())
                    .is_some_and(|n| lang_source::is_ignored_dir_name(n) || n == "tests")
                {
                    continue;
                }
                collect_ril_files_inner(&child, visited, out)?;
            } else if child.extension().is_some_and(|ext| ext == "ril")
                && !child
                    .file_name()
                    .and_then(|n| n.to_str())
                    .is_some_and(|n| n.ends_with(".d.ril") || n.ends_with("_test.ril"))
            {
                out.push(child);
            }
        }
    } else {
        out.push(path.to_path_buf());
    }
    Ok(())
}

fn is_top_level_decl_line(trimmed: &str) -> bool {
    trimmed.starts_with("use ")
        || trimmed.starts_with("pub ")
        || trimmed.starts_with("pkg ")
        || trimmed.starts_with("type ")
        || trimmed.starts_with("newtype ")
        || trimmed.starts_with("newtype(")
        || trimmed.starts_with("enum ")
        || trimmed.starts_with("enum(")
        || trimmed.starts_with("extern ")
        || trimmed.starts_with("linear ")
        || trimmed.starts_with("eff ")
        || trimmed.starts_with("eff(")
        || trimmed.starts_with("fn ")
        || trimmed.starts_with("ref fn ")
        || trimmed.starts_with("mut fn ")
        || trimmed.starts_with("^mut fn ")
        || trimmed.starts_with("with fn ")
        || trimmed.starts_with("with ref fn ")
        || trimmed.starts_with("with mut fn ")
        || trimmed.starts_with("with ^mut fn ")
        || trimmed.starts_with("meta ")
        || trimmed.starts_with("attr(")
        || trimmed.starts_with("sub ")
}

fn make_doc_case(stage: Stage, line: usize, snippet: &[(usize, String)], no_run: bool) -> Case {
    if stage == Stage::Run && !no_run {
        let joined: String = snippet.iter().map(|(_, s)| s.as_str()).collect();
        let has_main = snippet
            .iter()
            .any(|(_, s)| s.trim_start().starts_with("fn main("));
        if has_main {
            let mut pkg = VirtualPackage::new(Unit::Bin);
            let file = pkg.files.entry(pkg.entry.clone()).or_default();
            for (number, source) in snippet {
                file.push(source, *number);
            }
            return Case::spec(
                format!("line_{line}"),
                line,
                CaseMode::RunPass,
                Stage::Run,
                pkg,
            );
        }
        // Only wrap snippets that contain executable top-level statements (not declaration-only examples)
        // and avoid wrapping `@io` snippets unless they declare `fn main`.
        let uses_io = ["Io::", "Fs::", "Env::", "Time::", "Process::", "Os::"]
            .iter()
            .any(|tok| joined.contains(tok));
        let mut decls = Vec::new();
        let mut body = Vec::new();
        let mut brace_depth: i32 = 0;
        let mut in_decl = false;
        for (number, source) in snippet {
            let trimmed = source.trim();
            if brace_depth == 0 {
                if trimmed.is_empty() || trimmed.starts_with("--") {
                    if body.is_empty() {
                        decls.push((*number, source.as_str()));
                    } else {
                        body.push((*number, source.as_str()));
                    }
                } else if is_top_level_decl_line(trimmed) {
                    in_decl = true;
                    decls.push((*number, source.as_str()));
                } else {
                    in_decl = false;
                    body.push((*number, source.as_str()));
                }
            } else if in_decl {
                decls.push((*number, source.as_str()));
            } else {
                body.push((*number, source.as_str()));
            }
            for ch in source.chars() {
                match ch {
                    '{' => brace_depth += 1,
                    '}' => brace_depth = (brace_depth - 1).max(0),
                    _ => {}
                }
            }
        }
        let has_exec_stmt = body.iter().any(|(_, s)| {
            let t = s.trim();
            !t.is_empty() && !t.starts_with("--")
        });
        if has_exec_stmt && !uses_io {
            let mut pkg = VirtualPackage::new(Unit::Bin);
            let file = pkg.files.entry(pkg.entry.clone()).or_default();
            for (number, source) in decls {
                file.push(source, number);
            }
            file.push("fn main() -> () {\n", line);
            for (number, source) in body {
                file.push(source, number);
            }
            file.push("}\n", line);
            return Case::spec(
                format!("line_{line}"),
                line,
                CaseMode::RunPass,
                Stage::Run,
                pkg,
            );
        }
    }

    let check_stage = if stage == Stage::Run {
        Stage::Access
    } else {
        stage
    };
    let mut pkg = VirtualPackage::new(Unit::Snippet);
    let file = pkg.files.entry(pkg.entry.clone()).or_default();
    for (number, source) in snippet {
        file.push(source, *number);
    }
    Case::spec(
        format!("line_{line}"),
        line,
        CaseMode::CompilePass,
        check_stage,
        pkg,
    )
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use super::doc_suite;
    use crate::Stage;

    #[test]
    fn extracts_ril_and_no_run_skips_ignore_and_other_languages() {
        let src = "\
-- Example 1
-- ```ril
-- let x = 1 + 2
-- ```
-- ```ril,no_run
-- let y = 3
-- ```
-- ```ril,ignore
-- broken @@@ syntax
-- ```
-- ```json
-- {\"a\": 1}
-- ```
pub fn f() -> () {}
";
        let suite = doc_suite(Path::new("demo.ril"), src, Stage::Access)
            .unwrap()
            .unwrap();
        assert_eq!(suite.name, "doc/demo");
        assert_eq!(suite.cases.len(), 2);
        assert_eq!(suite.cases[0].id, "line_2");
        assert_eq!(suite.cases[1].id, "line_5");
    }

    #[test]
    fn rejects_unclosed_fence_before_code_line() {
        let src = "-- ```ril\n-- let x = 1\npub fn f() -> () {}\n";
        let err = doc_suite(Path::new("bad.ril"), src, Stage::Access).unwrap_err();
        assert!(err.contains("unclosed doc-comment code fence"), "{err}");
    }
}
