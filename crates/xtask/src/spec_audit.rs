use std::{
    collections::BTreeSet,
    fs,
    path::{Path, PathBuf},
    time::Instant,
};

struct SpecReport {
    codes: Vec<String>,
    code_fences: usize,
    ebnf_fences: usize,
    errors: Vec<String>,
}

struct TraceReport {
    spec_code_count: usize,
    rust_code_count: usize,
    covered_code_count: usize,
    suite_files: usize,
    rust_test_files: usize,
    uncovered_codes: Vec<String>,
    unknown_codes: Vec<String>,
    errors: Vec<String>,
}

fn code_at(bytes: &[u8], pos: usize) -> Option<String> {
    let slice = bytes.get(pos..pos + 5)?;
    let [b'E', b'0', d2, d3, d4] = *slice else {
        return None;
    };
    if !d2.is_ascii_digit() || !d3.is_ascii_digit() || !d4.is_ascii_digit() {
        return None;
    }
    if pos > 0
        && let Some(&prev) = bytes.get(pos - 1)
        && (prev.is_ascii_alphanumeric() || prev == b'_')
    {
        return None;
    }
    if let Some(&next) = bytes.get(pos + 5)
        && (next.is_ascii_alphanumeric() || next == b'_')
    {
        return None;
    }
    std::str::from_utf8(slice).ok().map(str::to_owned)
}

fn scan_codes(text: &str) -> Vec<String> {
    let bytes = text.as_bytes();
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    let mut i = 0;
    while i + 5 <= bytes.len() {
        if let Some(code) = code_at(bytes, i) {
            if seen.insert(code.clone()) {
                out.push(code);
            }
            i += 5;
        } else {
            i += 1;
        }
    }
    out
}

fn extract_rust_codes(src: &str) -> Vec<String> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for line in src.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with("(E0")
            && let Some(code) = code_at(trimmed.as_bytes(), 1)
            && seen.insert(code.clone())
        {
            out.push(code);
        }
    }
    out
}

fn fence_language(info: &str) -> &str {
    info.split_once(' ').map_or(info, |(first, _)| first)
}

fn audit_spec(spec_text: &str) -> SpecReport {
    let mut codes = Vec::new();
    let mut code_seen = BTreeSet::new();
    let mut errors = Vec::new();
    let mut in_fence = false;
    let mut fence_ticks = 0usize;
    let mut fence_open_line = 0usize;
    let mut code_fences = 0usize;
    let mut ebnf_fences = 0usize;

    for (idx, raw) in spec_text.lines().enumerate() {
        let line_no = idx + 1;
        let trimmed = raw.trim_start();
        if trimmed.starts_with("```") {
            let ticks = trimmed.bytes().take_while(|&b| b == b'`').count();
            let info = trimmed.get(ticks..).map_or("", str::trim);
            if !in_fence {
                match fence_language(info) {
                    "" => errors.push(format!(
                        "doc/SPEC.md:{line_no}: code fence missing language tag"
                    )),
                    "ril" => code_fences += 1,
                    "ebnf" => ebnf_fences += 1,
                    _ => {}
                }
                in_fence = true;
                fence_ticks = ticks;
                fence_open_line = line_no;
            } else if ticks >= fence_ticks && info.is_empty() {
                in_fence = false;
                fence_ticks = 0;
            }
            continue;
        }
        if in_fence {
            continue;
        }
        if trimmed.starts_with("| **`E0")
            && let Some(code) = code_at(trimmed.as_bytes(), 5)
        {
            if !code_seen.insert(code.clone()) {
                errors.push(format!(
                    "doc/SPEC.md:{line_no}: duplicate diagnostic code {code}"
                ));
            } else {
                codes.push(code);
            }
        }
    }

    if in_fence {
        errors.push(format!(
            "doc/SPEC.md:{fence_open_line}: unclosed code fence"
        ));
    }

    SpecReport {
        codes,
        code_fences,
        ebnf_fences,
        errors,
    }
}

fn audit_std_docs(path: &str, src: &str) -> Vec<String> {
    let mut errors = Vec::new();
    let mut prev_is_doc = false;
    for (idx, raw) in src.lines().enumerate() {
        let line_no = idx + 1;
        let trimmed = raw.trim();
        if trimmed.starts_with("--") {
            prev_is_doc = true;
            continue;
        }
        if trimmed.starts_with('@') {
            continue;
        }
        let is_pub_decl = trimmed.starts_with("pub fn ")
            || trimmed.starts_with("pub meta fn ")
            || trimmed.starts_with("pub proof fn ")
            || trimmed.starts_with("pub proof type ")
            || trimmed.starts_with("pub type ")
            || trimmed.starts_with("pub opaque ")
            || trimmed.starts_with("pub linear ")
            || trimmed.starts_with("pub eff ")
            || trimmed.starts_with("pub let ")
            || trimmed.starts_with("pub meta let ");
        if is_pub_decl && !prev_is_doc {
            errors.push(format!(
                "{path}:{line_no}: public stdlib item missing leading '--' doc comment"
            ));
        }
        prev_is_doc = false;
    }
    errors
}

fn should_skip_dir(name: &str) -> bool {
    name.starts_with('.') || name == "target" || name == "node_modules"
}

fn collect_ext(dir: &Path, ext: &str, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.filter_map(|e| e.ok().map(|d| d.path())).collect();
    paths.sort();
    for path in paths {
        let name = path
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or_default();
        if path.is_dir() {
            if !should_skip_dir(name) {
                collect_ext(&path, ext, out);
            }
        } else if path.extension().and_then(|e| e.to_str()) == Some(ext) {
            out.push(path);
        }
    }
}

fn collect_rust_test_files(crates_dir: &Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    let Ok(entries) = fs::read_dir(crates_dir) else {
        return out;
    };
    let mut crate_dirs: Vec<PathBuf> = entries
        .filter_map(|e| e.ok().map(|d| d.path()))
        .filter(|p| p.is_dir())
        .collect();
    crate_dirs.sort();
    for crate_dir in crate_dirs {
        let tests_dir = crate_dir.join("tests");
        if tests_dir.is_dir() {
            collect_ext(&tests_dir, "rs", &mut out);
        }
    }
    out
}

fn analyze_traceability(
    spec_codes: &[String],
    rust_codes: &[String],
    suite_paths: &[PathBuf],
    rust_test_paths: &[PathBuf],
) -> TraceReport {
    let spec_set: BTreeSet<&str> = spec_codes.iter().map(String::as_str).collect();
    let rust_set: BTreeSet<&str> = rust_codes.iter().map(String::as_str).collect();
    let mut covered = BTreeSet::new();
    let mut unknown_seen = BTreeSet::new();
    let mut unknown_codes = Vec::new();
    let mut errors = Vec::new();

    for rc in rust_codes {
        if !spec_set.contains(rc.as_str()) {
            errors.push(format!(
                "codes.rs defines {rc} which is missing from doc/SPEC.md"
            ));
        }
    }
    for sc in spec_codes {
        if !rust_set.contains(sc.as_str()) {
            errors.push(format!(
                "doc/SPEC.md documents {sc} which is missing from crates/lang-source/src/codes.rs"
            ));
        }
    }

    let mut scan_group = |paths: &[PathBuf], flag_unknown: bool| {
        for path in paths {
            match fs::read_to_string(path) {
                Ok(text) => {
                    for code in scan_codes(&text) {
                        if spec_set.contains(code.as_str()) {
                            covered.insert(code);
                        } else if flag_unknown && unknown_seen.insert(code.clone()) {
                            unknown_codes
                                .push(format!("{code} (referenced in {})", path.display()));
                        }
                    }
                }
                Err(err) => errors.push(format!("could not read {}: {err}", path.display())),
            }
        }
    };

    scan_group(suite_paths, true);
    scan_group(rust_test_paths, false);

    let mut uncovered_codes = Vec::new();
    let mut covered_code_count = 0usize;
    for code in spec_codes {
        if covered.contains(code.as_str()) {
            covered_code_count += 1;
        } else {
            uncovered_codes.push(code.clone());
        }
    }

    TraceReport {
        spec_code_count: spec_codes.len(),
        rust_code_count: rust_codes.len(),
        covered_code_count,
        suite_files: suite_paths.len(),
        rust_test_files: rust_test_paths.len(),
        uncovered_codes,
        unknown_codes,
        errors,
    }
}

fn run_audit(root: &Path, json_mode: bool, check_std_docs: bool) -> Result<bool, String> {
    let spec_path = root.join("doc/SPEC.md");
    let codes_path = root.join("crates/lang-source/src/codes.rs");
    let spec_text = fs::read_to_string(&spec_path)
        .map_err(|e| format!("could not read {}: {e}", spec_path.display()))?;
    let codes_text = fs::read_to_string(&codes_path)
        .map_err(|e| format!("could not read {}: {e}", codes_path.display()))?;

    let spec_report = audit_spec(&spec_text);
    let rust_codes = extract_rust_codes(&codes_text);

    let mut suite_paths = Vec::new();
    collect_ext(&root.join("tests"), "ril", &mut suite_paths);
    let rust_test_paths = collect_rust_test_files(&root.join("crates"));

    let trace = analyze_traceability(
        &spec_report.codes,
        &rust_codes,
        &suite_paths,
        &rust_test_paths,
    );

    let mut all_errors = Vec::new();
    all_errors.extend(spec_report.errors);
    all_errors.extend(trace.errors);
    for u in &trace.unknown_codes {
        all_errors.push(format!("test corpus references unknown SPEC code {u}"));
    }

    let mut std_files_checked = 0usize;
    if check_std_docs {
        let mut std_files = Vec::new();
        collect_ext(&root.join("std"), "ril", &mut std_files);
        for sp in std_files {
            let sp_str = sp.to_string_lossy().replace('\\', "/");
            if sp_str.contains("/tests/") || sp_str.ends_with("_test.ril") {
                continue;
            }
            match fs::read_to_string(&sp) {
                Ok(src) => all_errors.extend(audit_std_docs(&sp_str, &src)),
                Err(err) => all_errors.push(format!("could not read {sp_str}: {err}")),
            }
            std_files_checked += 1;
        }
    }

    if json_mode {
        let obj = serde_json::json!({
            "spec_codes": trace.spec_code_count,
            "rust_codes": trace.rust_code_count,
            "covered_codes": trace.covered_code_count,
            "code_fences": spec_report.code_fences,
            "ebnf_fences": spec_report.ebnf_fences,
            "std_files_checked": std_files_checked,
            "error_count": all_errors.len(),
        });
        if let Ok(pretty) = serde_json::to_string_pretty(&obj) {
            println!("{pretty}");
        }
    } else {
        println!(
            "spec_audit: {} SPEC codes ({} in codes.rs), {} code fences, {} ebnf fences",
            trace.spec_code_count,
            trace.rust_code_count,
            spec_report.code_fences,
            spec_report.ebnf_fences
        );
        println!(
            "traceability: {}/{} E0xxx codes covered across {} suites and {} Rust integration test files",
            trace.covered_code_count,
            trace.spec_code_count,
            trace.suite_files,
            trace.rust_test_files
        );
        if check_std_docs {
            println!("stdlib docs: audited {std_files_checked} std/*.ril files");
        }
        if !trace.uncovered_codes.is_empty() {
            println!(
                "uncovered ({}): {}",
                trace.uncovered_codes.len(),
                trace.uncovered_codes.join(", ")
            );
        }
        for err in &all_errors {
            eprintln!("ERROR: {err}");
        }
    }

    Ok(all_errors.is_empty())
}

pub(crate) fn run(args: &[String]) -> u8 {
    let start = Instant::now();
    let mut root = PathBuf::from(".");
    let mut json_mode = false;
    let mut check_std_docs = true;

    let mut i = 0;
    while let Some(arg) = args.get(i) {
        match arg.as_str() {
            "-h" | "--help" => {
                println!("Usage: xtask spec-audit [--root DIR] [--json] [--no-std-docs]");
                return 0;
            }
            "--json" => {
                json_mode = true;
                i += 1;
            }
            "--no-std-docs" => {
                check_std_docs = false;
                i += 1;
            }
            "--root" => {
                let Some(val) = args.get(i + 1) else {
                    eprintln!("spec-audit: missing value for --root");
                    return 2;
                };
                root = PathBuf::from(val);
                i += 2;
            }
            other => {
                eprintln!("spec-audit: unexpected argument `{other}`");
                return 2;
            }
        }
    }

    match run_audit(&root, json_mode, check_std_docs) {
        Ok(ok) => {
            if !json_mode {
                println!("completed in {} ms", start.elapsed().as_millis());
            }
            if ok { 0 } else { 1 }
        }
        Err(msg) => {
            eprintln!("spec-audit: {msg}");
            2
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{audit_spec, audit_std_docs, extract_rust_codes, scan_codes};

    #[test]
    fn extracts_and_deduplicates_codes() {
        assert_eq!(
            scan_codes("err E0101 and E0101 then E0202X E0303"),
            vec!["E0101", "E0303"]
        );
        assert_eq!(
            extract_rust_codes("    (E0101, \"a\"),\n    (E0202, \"b\"),\n"),
            vec!["E0101", "E0202"]
        );
    }

    #[test]
    fn audits_spec_fences_and_duplicates() {
        let report = audit_spec(
            "| **`E0101`** | first |\n| **`E0101`** | dup |\n```\nno lang\n```\n```ril\nfn f() -> () {}\n```\n",
        );
        assert_eq!(report.codes, vec!["E0101"]);
        assert_eq!(report.code_fences, 1);
        assert_eq!(report.errors.len(), 2);
    }

    #[test]
    fn audits_std_doc_comments() {
        let errs = audit_std_docs(
            "std/sample.ril",
            "-- ok\npub fn a() -> () {}\npub fn b() -> () {}\n",
        );
        assert_eq!(errs.len(), 1);
        assert!(errs.first().is_some_and(|e| e.contains(":3:")));
    }
}
