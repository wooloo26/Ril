//! Zero-deadlock bridge from Rust tooling (`ril fmt`, `ril fix --fmt`, `ril lsp`, tests)
//! to the self-hosted Ril formatter (`compiler/src/fmt/`).
//!
//! Binary resolution order:
//! 1. `RIL_FMT_BIN` environment variable (if set and non-empty).
//! 2. Sibling `<exe_dir>/ril_fmt[.exe]` next to the running binary.
//! 3. Content-addressed AOT cache `<repo_root>/target/tools-cache/<sha256_16>-ril_fmt[.exe]`,
//!    compiled in-process via `Compiler::compile_aot` on cache miss with lock-guarded atomic install.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs::{self, OpenOptions},
    io::Write as _,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    str::FromStr as _,
    sync::OnceLock,
    time::{Duration, Instant, SystemTime},
};

use lang_source::{
    diag::{Code, Diagnostic},
    span::{FileId, SourceFile, Span},
};
use lang_syntax::{lexer::lex, parser::FileKind};
use lang_test::{Unit, VirtualPackage};
use sha2::{Digest as _, Sha256};

use crate::{CompileOptions, Compiler, load_package, package::scan_use_imports};

const CACHE_SCHEMA_TAG: &[u8] = b"ril-fmt-v1\0";
const LOCK_STALE_SECS: u64 = 600;
const LOCK_WAIT_TIMEOUT_SECS: u64 = 600;

static CACHED_BIN: OnceLock<Result<PathBuf, String>> = OnceLock::new();

fn exe_suffix() -> &'static str {
    if cfg!(windows) { ".exe" } else { "" }
}

fn is_compiler_repo_root(dir: &Path) -> bool {
    dir.join("compiler/ril.toml").is_file() && dir.join("compiler/src/main.ril").is_file()
}

fn locate_repo_root() -> Option<PathBuf> {
    if let Ok(cwd) = std::env::current_dir() {
        for anc in cwd.ancestors() {
            if is_compiler_repo_root(anc) {
                return Some(anc.to_path_buf());
            }
        }
    }
    if let Ok(exe) = std::env::current_exe() {
        for anc in exe.ancestors() {
            if is_compiler_repo_root(anc) {
                return Some(anc.to_path_buf());
            }
        }
    }
    let manifest_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent);
    if let Some(root) = manifest_root
        && is_compiler_repo_root(root)
    {
        return Some(root.to_path_buf());
    }
    None
}

fn scan_std_imports(name: &Path, bytes: &[u8], out: &mut Vec<String>) {
    let Ok(source) = SourceFile::from_bytes(FileId(0), name.to_path_buf(), bytes) else {
        return;
    };
    let Ok(tokens) = lex(&source) else {
        return;
    };
    for parts in scan_use_imports(&source, &tokens) {
        if parts.first().map(String::as_str) == Some("std")
            && let Some(stem) = parts.get(1)
        {
            out.push(stem.clone());
        }
    }
}

fn collect_transitive_embedded_std(pkg: &VirtualPackage) -> BTreeMap<String, &'static str> {
    let mut visited = BTreeMap::new();
    let mut work: Vec<String> = vec!["prelude".to_owned()];
    for (path, file) in &pkg.files {
        scan_std_imports(path, &file.bytes, &mut work);
    }
    let mut queued: BTreeSet<String> = work.iter().cloned().collect();
    while let Some(stem) = work.pop() {
        if visited.contains_key(&stem) {
            continue;
        }
        let Some(text) = lang_hir::stdlib_source(&stem) else {
            continue;
        };
        visited.insert(stem.clone(), text);
        let mut next = Vec::new();
        scan_std_imports(
            Path::new(&format!("std/{stem}.ril")),
            text.as_bytes(),
            &mut next,
        );
        for dep in next {
            if queued.insert(dep.clone()) {
                work.push(dep);
            }
        }
    }
    visited
}

fn compute_compiler_digest(root: &Path, pkg: &VirtualPackage) -> Result<String, String> {
    let mut hasher = Sha256::new();
    hasher.update(CACHE_SCHEMA_TAG);
    let manifest = root.join("compiler/ril.toml");
    let manifest_bytes = fs::read(&manifest).map_err(|e| format!("{}: {e}", manifest.display()))?;
    hasher.update(manifest_bytes);
    hasher.update([0]);
    for (rel, file) in &pkg.files {
        hasher.update(rel.to_string_lossy().as_bytes());
        hasher.update([0]);
        hasher.update(&file.bytes);
        hasher.update([0]);
    }
    for (stem, text) in collect_transitive_embedded_std(pkg) {
        hasher.update(b"std/");
        hasher.update(stem.as_bytes());
        hasher.update([0]);
        hasher.update(text.as_bytes());
        hasher.update([0]);
    }
    let digest = hasher.finalize();
    let mut hex = String::with_capacity(16);
    for byte in digest.iter().take(8) {
        use std::fmt::Write as _;
        let _ = write!(&mut hex, "{byte:02x}");
    }
    Ok(hex)
}

struct LockGuard {
    path: PathBuf,
}

impl Drop for LockGuard {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.path);
    }
}

fn is_stale_lock(lock_path: &Path) -> bool {
    let Ok(meta) = fs::metadata(lock_path) else {
        return false;
    };
    let Ok(modified) = meta.modified() else {
        return false;
    };
    SystemTime::now()
        .duration_since(modified)
        .is_ok_and(|age| age.as_secs() >= LOCK_STALE_SECS)
}

fn build_cached_fmt_binary(pkg: &VirtualPackage, cached: &Path) -> Result<PathBuf, String> {
    if cached.is_file() {
        return Ok(cached.to_path_buf());
    }
    let Some(cache_dir) = cached.parent() else {
        return Err(format!("invalid cache path {}", cached.display()));
    };
    fs::create_dir_all(cache_dir).map_err(|e| format!("{}: {e}", cache_dir.display()))?;

    let lock_path = cached.with_extension("lock");
    let deadline = Instant::now() + Duration::from_secs(LOCK_WAIT_TIMEOUT_SECS);
    loop {
        if cached.is_file() {
            return Ok(cached.to_path_buf());
        }
        match OpenOptions::new()
            .create_new(true)
            .write(true)
            .open(&lock_path)
        {
            Ok(mut f) => {
                let _ = writeln!(f, "{}", std::process::id());
                let _guard = LockGuard {
                    path: lock_path.clone(),
                };
                if cached.is_file() {
                    return Ok(cached.to_path_buf());
                }
                let compiler = Compiler::new(CompileOptions::default());
                let tmp_name = format!(
                    "{}.tmp.{}",
                    cached.file_name().map_or_else(
                        || "ril_fmt".to_owned(),
                        |n| n.to_string_lossy().into_owned()
                    ),
                    std::process::id()
                );
                let tmp_path = cache_dir.join(tmp_name);
                if let Err(diags) = compiler.compile_aot(pkg, &tmp_path) {
                    let _ = fs::remove_file(&tmp_path);
                    let rendered = diags
                        .into_iter()
                        .map(|d| d.to_string())
                        .collect::<Vec<_>>()
                        .join("\n");
                    return Err(format!(
                        "failed to build self-hosted formatter:\n{rendered}"
                    ));
                }
                if let Err(err) = fs::rename(&tmp_path, cached) {
                    let _ = fs::remove_file(&tmp_path);
                    if !cached.is_file() {
                        return Err(format!(
                            "failed to install cached formatter {}: {err}",
                            cached.display()
                        ));
                    }
                }
                return Ok(cached.to_path_buf());
            }
            Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => {
                if is_stale_lock(&lock_path) {
                    let _ = fs::remove_file(&lock_path);
                    continue;
                }
                if Instant::now() >= deadline {
                    return Err(format!(
                        "timed out waiting for self-hosted formatter build lock {}",
                        lock_path.display()
                    ));
                }
                std::thread::sleep(Duration::from_millis(100));
            }
            Err(err) => {
                return Err(format!(
                    "failed to acquire formatter cache lock {}: {err}",
                    lock_path.display()
                ));
            }
        }
    }
}

/// Resolves the self-hosted `ril_fmt` executable, compiling and caching it on demand if needed.
pub fn resolve_fmt_binary() -> Result<PathBuf, String> {
    if let Ok(val) = std::env::var("RIL_FMT_BIN")
        && !val.trim().is_empty()
    {
        return Ok(PathBuf::from(val));
    }
    CACHED_BIN
        .get_or_init(|| {
            if let Ok(exe) = std::env::current_exe()
                && let Some(dir) = exe.parent()
            {
                let sibling = dir.join(format!("ril_fmt{}", exe_suffix()));
                if sibling.is_file() {
                    return Ok(sibling);
                }
            }
            let Some(root) = locate_repo_root() else {
                return Err(
                    "could not locate self-hosted formatter (set RIL_FMT_BIN or run inside the Ril repository)"
                        .to_owned(),
                );
            };
            let entry = root.join("compiler/src/main.ril");
            let pkg = load_package(&entry, Unit::Bin)?;
            let digest = compute_compiler_digest(&root, &pkg)?;
            let cached = root
                .join("target/tools-cache")
                .join(format!("{digest}-ril_fmt{}", exe_suffix()));
            build_cached_fmt_binary(&pkg, &cached)
        })
        .clone()
}

fn unescape_diag_msg(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    let mut chars = raw.chars();
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            match chars.next() {
                Some('n') => out.push('\n'),
                Some('t') => out.push('\t'),
                Some(other) => {
                    out.push('\\');
                    out.push(other);
                }
                None => out.push('\\'),
            }
        } else {
            out.push(ch);
        }
    }
    out
}

fn parse_stderr_diagnostics(source: &SourceFile, stderr: &str) -> Vec<Diagnostic> {
    let mut diags = Vec::new();
    for line in stderr.lines() {
        let Some(rest) = line.strip_prefix("DIAG\t") else {
            continue;
        };
        let mut parts = rest.splitn(4, '\t');
        let (Some(code_str), Some(start_str), Some(end_str), Some(msg_raw)) =
            (parts.next(), parts.next(), parts.next(), parts.next())
        else {
            continue;
        };
        let code = Code::from_str(code_str).unwrap_or(Code::E0120);
        let start = start_str.parse::<usize>().unwrap_or(0);
        let end = end_str.parse::<usize>().unwrap_or(start);
        let span = Span::new(source.id(), start, end);
        diags.push(Diagnostic::error(code, span, unescape_diag_msg(msg_raw)));
    }
    if diags.is_empty() {
        let msg = stderr.trim();
        let fallback = if msg.is_empty() {
            "self-hosted formatter failed".to_owned()
        } else {
            msg.to_owned()
        };
        diags.push(Diagnostic::unsupported(fallback));
    }
    diags
}

fn run_self_hosted_fmt(source: &SourceFile, kind_arg: &str) -> Result<String, Vec<Diagnostic>> {
    let bin = resolve_fmt_binary().map_err(|err| vec![Diagnostic::unsupported(err)])?;
    let label = source.path().display().to_string();
    let mut child = Command::new(&bin)
        .arg("fmt")
        .arg("--stdin")
        .arg("--kind")
        .arg(kind_arg)
        .arg("--path")
        .arg(&label)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|err| {
            vec![Diagnostic::unsupported(format!(
                "failed to spawn self-hosted formatter {}: {err}",
                bin.display()
            ))]
        })?;

    let input_bytes = source.text().as_bytes();
    let mut stdin_pipe = child.stdin.take();
    let output = std::thread::scope(|s| {
        let writer = s.spawn(move || {
            if let Some(mut stdin) = stdin_pipe.take() {
                let _ = stdin.write_all(input_bytes);
            }
        });
        let result = child.wait_with_output();
        let _ = writer.join();
        result
    })
    .map_err(|err| {
        vec![Diagnostic::unsupported(format!(
            "failed waiting on self-hosted formatter: {err}"
        ))]
    })?;

    if output.status.success() {
        String::from_utf8(output.stdout).map_err(|err| {
            vec![Diagnostic::unsupported(format!(
                "self-hosted formatter emitted invalid UTF-8: {err}"
            ))]
        })
    } else {
        let stderr = String::from_utf8_lossy(&output.stderr);
        Err(parse_stderr_diagnostics(source, &stderr))
    }
}

/// Formats `source` canonically with an explicit `FileKind` using the self-hosted formatter.
pub fn format_source(source: &SourceFile, kind: FileKind) -> Result<String, Vec<Diagnostic>> {
    let kind_arg = match kind {
        FileKind::Module => "module",
        FileKind::Interface => "interface",
        FileKind::Executable => "executable",
        FileKind::Snippet => "snippet",
    };
    run_self_hosted_fmt(source, kind_arg)
}

/// Formats `source` canonically while inferring `FileKind` from its top-level token stream.
pub fn format_source_auto(source: &SourceFile) -> Result<String, Vec<Diagnostic>> {
    run_self_hosted_fmt(source, "auto")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn formatter_digest_tracks_only_loaded_compiler_files_and_transitive_embedded_std() {
        let root = locate_repo_root().expect("repo root");
        let entry = root.join("compiler/src/main.ril");
        let pkg = load_package(&entry, Unit::Bin).expect("load compiler package");
        assert!(
            pkg.files
                .keys()
                .all(|p| !p.to_string_lossy().ends_with("_test.ril")),
            "loaded compiler package must exclude *_test.ril files"
        );
        let std_deps = collect_transitive_embedded_std(&pkg);
        for expected in ["prelude", "core", "string", "fs", "path", "platform"] {
            assert!(
                std_deps.contains_key(expected),
                "expected transitive std dep `{expected}`"
            );
        }
        for unused in ["toml", "regex", "json", "testing", "diff", "cli"] {
            assert!(
                !std_deps.contains_key(unused),
                "unused std module `{unused}` should not invalidate ril_fmt cache"
            );
        }
    }
}
