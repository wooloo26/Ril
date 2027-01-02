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
    fs,
    io::{BufRead as _, BufReader, BufWriter, Read as _, Write as _},
    path::{Path, PathBuf},
    process::{Child, ChildStdin, ChildStdout, Command, Stdio},
    str::FromStr as _,
    sync::{Mutex, OnceLock},
};

use lang_session::{Unit, VirtualPackage};
use lang_source::{
    diag::{Code, Diagnostic},
    span::{FileId, SourceFile, Span},
};
use lang_syntax::{lexer::lex, parser::FileKind};
use sha2::{Digest as _, Sha256};

#[cfg(feature = "native")]
use crate::{CompileOptions, Compiler, OptLevel, file_lock::FileLock};
use crate::{load_package, package::scan_use_imports};

const CACHE_SCHEMA_TAG: &[u8] = b"ril-fmt-v1\0";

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
        .and_then(Path::parent)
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
            && let Some(tail) = parts.get(1..)
            && !tail.is_empty()
        {
            out.push(tail.join("/"));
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
        let vpath = lang_hir::stdlib_virtual_path(&stem).unwrap_or("std/prelude.ril");
        visited.insert(stem.clone(), text);
        let mut next = Vec::new();
        scan_std_imports(Path::new(vpath), text.as_bytes(), &mut next);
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
    hasher.update(crate::incremental::compiler_fingerprint().as_bytes());
    hasher.update([0]);
    hasher.update(std::env::consts::ARCH.as_bytes());
    hasher.update([0]);
    hasher.update(std::env::consts::OS.as_bytes());
    hasher.update([0]);
    hasher.update(b"speed+promote\0");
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

#[cfg(feature = "native")]
fn build_cached_fmt_binary(pkg: &VirtualPackage, cached: &Path) -> Result<PathBuf, String> {
    if cached.is_file() {
        return Ok(cached.to_path_buf());
    }
    let Some(cache_dir) = cached.parent() else {
        return Err(format!("invalid cache path {}", cached.display()));
    };
    fs::create_dir_all(cache_dir).map_err(|e| format!("{}: {e}", cache_dir.display()))?;

    let lock_path = cached.with_extension("lock");
    let _guard = FileLock::acquire(&lock_path).map_err(|err| {
        format!(
            "failed to acquire formatter cache lock {}: {err}",
            lock_path.display()
        )
    })?;
    if cached.is_file() {
        return Ok(cached.to_path_buf());
    }
    let compiler = Compiler::new(CompileOptions {
        opt_stack_promote: true,
        opt_level: OptLevel::Speed,
    });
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
    prune_tools_cache(cache_dir, cached);
    Ok(cached.to_path_buf())
}

#[cfg(not(feature = "native"))]
fn build_cached_fmt_binary(_pkg: &VirtualPackage, cached: &Path) -> Result<PathBuf, String> {
    if cached.is_file() {
        return Ok(cached.to_path_buf());
    }
    Err(format!(
        "cached self-hosted formatter {} is missing and native codegen is disabled (set RIL_FMT_BIN or run `ril fmt` once to populate it)",
        cached.display()
    ))
}

#[cfg(feature = "native")]
fn prune_tools_cache(cache_dir: &Path, keep_current: &Path) {
    let Ok(read_dir) = fs::read_dir(cache_dir) else {
        return;
    };
    let now = std::time::SystemTime::now();
    let suffix = format!("-ril_fmt{}", exe_suffix());
    let mut bins: Vec<(std::time::SystemTime, PathBuf)> = Vec::new();
    let mut locks: Vec<(std::time::SystemTime, PathBuf)> = Vec::new();
    for entry in read_dir.flatten() {
        let path = entry.path();
        if !path.is_file() {
            continue;
        }
        let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        let modified = entry
            .metadata()
            .ok()
            .and_then(|m| m.modified().ok())
            .unwrap_or(std::time::UNIX_EPOCH);
        if name.ends_with(&suffix) {
            bins.push((modified, path));
        } else if name.ends_with(".lock") {
            locks.push((modified, path));
        }
    }
    bins.sort_by_key(|b| std::cmp::Reverse(b.0));
    let mut kept_stems = BTreeSet::new();
    if let Some(stem) = keep_current.file_stem().and_then(|s| s.to_str()) {
        kept_stems.insert(stem.to_owned());
    }
    let mut kept_count = 0usize;
    for (modified, path) in bins {
        let is_current = path == keep_current;
        if is_current || kept_count < 3 {
            kept_count += 1;
            if let Some(stem) = path.file_stem().and_then(|s| s.to_str()) {
                kept_stems.insert(stem.to_owned());
            }
            continue;
        }
        let too_fresh = now
            .duration_since(modified)
            .is_ok_and(|age| age.as_secs() < 60);
        if !too_fresh {
            let _ = fs::remove_file(&path);
        }
    }
    for (modified, path) in locks {
        let stem = path
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or_default();
        if kept_stems.contains(stem) {
            continue;
        }
        let too_fresh = now
            .duration_since(modified)
            .is_ok_and(|age| age.as_secs() < 60);
        if !too_fresh {
            let _ = fs::remove_file(&path);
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
        .env_remove("RIL_GC_STRESS")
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
    run_self_hosted_fmt(source, file_kind_arg(kind))
}

/// Formats `source` canonically while inferring `FileKind` from its top-level token stream.
pub fn format_source_auto(source: &SourceFile) -> Result<String, Vec<Diagnostic>> {
    run_self_hosted_fmt(source, "auto")
}

/// Formats `source` with an explicit `FileKind` via a persistent `ril_fmt fmt-worker` daemon
/// process (zero process spawn per call after warm-up; auto-restarts on broken pipe).
pub fn format_source_worker(
    source: &SourceFile,
    kind: FileKind,
) -> Result<String, Vec<Diagnostic>> {
    run_self_hosted_fmt_worker(source, file_kind_arg(kind))
}

/// Formats `source` with inferred `FileKind` via a persistent `ril_fmt fmt-worker` daemon process.
pub fn format_source_auto_worker(source: &SourceFile) -> Result<String, Vec<Diagnostic>> {
    run_self_hosted_fmt_worker(source, "auto")
}

const fn file_kind_arg(kind: FileKind) -> &'static str {
    match kind {
        FileKind::Module => "module",
        FileKind::Interface => "interface",
        FileKind::Executable => "executable",
        FileKind::Snippet => "snippet",
    }
}

struct FmtWorkerProcess {
    bin: PathBuf,
    child: Child,
    stdin: Option<BufWriter<ChildStdin>>,
    stdout: BufReader<ChildStdout>,
}

impl Drop for FmtWorkerProcess {
    fn drop(&mut self) {
        // Closing stdin signals clean EOF to `fmt-worker`.
        drop(self.stdin.take());
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

impl FmtWorkerProcess {
    fn spawn(bin: &Path) -> Result<Self, String> {
        let mut child = Command::new(bin)
            .env_remove("RIL_GC_STRESS")
            .arg("fmt-worker")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .map_err(|err| format!("failed to spawn fmt-worker {}: {err}", bin.display()))?;
        let stdin = child
            .stdin
            .take()
            .ok_or_else(|| "fmt-worker missing stdin pipe".to_owned())?;
        let stdout = child
            .stdout
            .take()
            .ok_or_else(|| "fmt-worker missing stdout pipe".to_owned())?;
        Ok(Self {
            bin: bin.to_path_buf(),
            child,
            stdin: Some(BufWriter::new(stdin)),
            stdout: BufReader::new(stdout),
        })
    }

    fn format_one(
        &mut self,
        source: &SourceFile,
        kind_arg: &str,
    ) -> Result<Result<String, Vec<Diagnostic>>, String> {
        let label = source
            .path()
            .display()
            .to_string()
            .replace(['\t', '\n', '\r'], " ");
        let bytes = source.text().as_bytes();
        let stdin = self
            .stdin
            .as_mut()
            .ok_or_else(|| "fmt-worker stdin closed".to_owned())?;
        writeln!(stdin, "{kind_arg}\t{label}\t{}", bytes.len())
            .and_then(|()| stdin.write_all(bytes))
            .and_then(|()| stdin.flush())
            .map_err(|err| format!("fmt-worker write failed: {err}"))?;

        let mut header = String::new();
        let read = self
            .stdout
            .read_line(&mut header)
            .map_err(|err| format!("fmt-worker read header failed: {err}"))?;
        if read == 0 {
            return Err("fmt-worker closed stdout unexpectedly".to_owned());
        }
        let header_trimmed = header.trim_end_matches(['\r', '\n']);
        if let Some(len_str) = header_trimmed.strip_prefix("OK\t")
            && let Ok(byte_len) = len_str.parse::<usize>()
        {
            let mut body = vec![0u8; byte_len];
            self.stdout
                .read_exact(&mut body)
                .map_err(|err| format!("fmt-worker read body failed: {err}"))?;
            return match String::from_utf8(body) {
                Ok(text) => Ok(Ok(text)),
                Err(err) => Ok(Err(vec![Diagnostic::unsupported(format!(
                    "self-hosted formatter emitted invalid UTF-8: {err}"
                ))])),
            };
        }
        if let Some(count_str) = header_trimmed.strip_prefix("ERR\t")
            && let Ok(diag_count) = count_str.parse::<usize>()
        {
            let mut diag_text = String::new();
            for _ in 0..diag_count {
                let mut line = String::new();
                let n = self
                    .stdout
                    .read_line(&mut line)
                    .map_err(|err| format!("fmt-worker read diag failed: {err}"))?;
                if n == 0 {
                    return Err("fmt-worker closed stdout mid-diagnostics".to_owned());
                }
                diag_text.push_str(&line);
            }
            return Ok(Err(parse_stderr_diagnostics(source, &diag_text)));
        }
        Err(format!("unexpected fmt-worker header `{header_trimmed}`"))
    }
}

static PERSISTENT_WORKER: Mutex<Option<FmtWorkerProcess>> = Mutex::new(None);

fn run_self_hosted_fmt_worker(
    source: &SourceFile,
    kind_arg: &str,
) -> Result<String, Vec<Diagnostic>> {
    let bin = resolve_fmt_binary().map_err(|err| vec![Diagnostic::unsupported(err)])?;
    let Ok(mut guard) = PERSISTENT_WORKER.lock() else {
        return run_self_hosted_fmt(source, kind_arg);
    };
    for _attempt in 0..2 {
        let needs_spawn = guard.as_ref().is_none_or(|w| w.bin != bin);
        if needs_spawn {
            *guard = None;
            match FmtWorkerProcess::spawn(&bin) {
                Ok(worker) => *guard = Some(worker),
                Err(_) => break,
            }
        }
        if let Some(worker) = guard.as_mut() {
            match worker.format_one(source, kind_arg) {
                Ok(result) => return result,
                Err(_) => {
                    *guard = None;
                }
            }
        }
    }
    drop(guard);
    run_self_hosted_fmt(source, kind_arg)
}

fn parse_batch_chunk_output(
    chunk: &[&SourceFile],
    stdout: &[u8],
    stderr: &str,
) -> Vec<Result<String, Vec<Diagnostic>>> {
    let mut results = Vec::with_capacity(chunk.len());
    let mut pos = 0usize;
    for source in chunk {
        let Some(rel_nl) = stdout
            .get(pos..)
            .and_then(|s| s.iter().position(|&b| b == b'\n'))
        else {
            results.push(Err(parse_stderr_diagnostics(source, stderr)));
            continue;
        };
        let header = String::from_utf8_lossy(stdout.get(pos..pos + rel_nl).unwrap_or(&[]));
        pos += rel_nl + 1;
        if let Some(len_str) = header.strip_prefix("OK\t")
            && let Ok(byte_len) = len_str.parse::<usize>()
            && let Some(body) = stdout.get(pos..pos + byte_len)
        {
            pos += byte_len;
            match String::from_utf8(body.to_vec()) {
                Ok(text) => results.push(Ok(text)),
                Err(err) => results.push(Err(vec![Diagnostic::unsupported(format!(
                    "self-hosted formatter emitted invalid UTF-8: {err}"
                ))])),
            }
        } else if let Some(count_str) = header.strip_prefix("ERR\t")
            && let Ok(diag_count) = count_str.parse::<usize>()
        {
            let mut diag_text = String::new();
            for _ in 0..diag_count {
                let Some(d_nl) = stdout
                    .get(pos..)
                    .and_then(|s| s.iter().position(|&b| b == b'\n'))
                else {
                    break;
                };
                if let Some(line) = stdout.get(pos..pos + d_nl) {
                    diag_text.push_str(&String::from_utf8_lossy(line));
                    diag_text.push('\n');
                }
                pos += d_nl + 1;
            }
            results.push(Err(parse_stderr_diagnostics(source, &diag_text)));
        } else {
            results.push(Err(parse_stderr_diagnostics(source, stderr)));
            break;
        }
    }
    while results.len() < chunk.len() {
        if let Some(source) = chunk.get(results.len()) {
            results.push(Err(parse_stderr_diagnostics(source, stderr)));
        } else {
            break;
        }
    }
    results
}

fn run_self_hosted_fmt_batch(
    bin: &Path,
    chunk: &[&SourceFile],
) -> Vec<Result<String, Vec<Diagnostic>>> {
    let mut payload = Vec::new();
    for source in chunk {
        let label = source
            .path()
            .display()
            .to_string()
            .replace(['\t', '\n', '\r'], " ");
        let bytes = source.text().as_bytes();
        let _ = writeln!(&mut payload, "auto\t{label}\t{}", bytes.len());
        payload.extend_from_slice(bytes);
    }
    let mut child = match Command::new(bin)
        .env_remove("RIL_GC_STRESS")
        .arg("fmt")
        .arg("--stdin-batch")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
    {
        Ok(c) => c,
        Err(err) => {
            let msg = format!(
                "failed to spawn self-hosted formatter {}: {err}",
                bin.display()
            );
            return chunk
                .iter()
                .map(|_| Err(vec![Diagnostic::unsupported(msg.clone())]))
                .collect();
        }
    };
    let mut stdin_pipe = child.stdin.take();
    let output = std::thread::scope(|s| {
        let writer = s.spawn(move || {
            if let Some(mut stdin) = stdin_pipe.take() {
                let _ = stdin.write_all(&payload);
            }
        });
        let result = child.wait_with_output();
        let _ = writer.join();
        result
    });
    let output = match output {
        Ok(o) => o,
        Err(err) => {
            let msg = format!("failed waiting on self-hosted formatter: {err}");
            return chunk
                .iter()
                .map(|_| Err(vec![Diagnostic::unsupported(msg.clone())]))
                .collect();
        }
    };
    let stderr = String::from_utf8_lossy(&output.stderr);
    if !output.status.success() {
        return chunk
            .iter()
            .map(|src| Err(parse_stderr_diagnostics(src, &stderr)))
            .collect();
    }
    parse_batch_chunk_output(chunk, &output.stdout, &stderr)
}

/// Formats a batch of sources in parallel using `--stdin-batch` worker processes.
pub fn format_batch_auto(sources: &[&SourceFile]) -> Vec<Result<String, Vec<Diagnostic>>> {
    if sources.is_empty() {
        return Vec::new();
    }
    if sources.len() == 1 {
        return vec![sources.first().map_or_else(
            || Err(vec![Diagnostic::unsupported("empty batch")]),
            |s| format_source_auto(s),
        )];
    }
    let bin = match resolve_fmt_binary() {
        Ok(b) => b,
        Err(err) => {
            return sources
                .iter()
                .map(|_| Err(vec![Diagnostic::unsupported(err.clone())]))
                .collect();
        }
    };
    let workers = std::thread::available_parallelism()
        .map(std::num::NonZeroUsize::get)
        .unwrap_or(1)
        .min(sources.len().div_ceil(8))
        .max(1);
    let chunk_size = sources.len().div_ceil(workers);
    let chunks: Vec<&[&SourceFile]> = sources.chunks(chunk_size).collect();
    type BatchSlot = std::sync::Mutex<Option<Vec<Result<String, Vec<Diagnostic>>>>>;
    let results: Vec<BatchSlot> = (0..chunks.len())
        .map(|_| std::sync::Mutex::new(None))
        .collect();
    std::thread::scope(|scope| {
        for (idx, chunk) in chunks.iter().enumerate() {
            let bin_ref = &bin;
            let slot = results.get(idx);
            scope.spawn(move || {
                let res = run_self_hosted_fmt_batch(bin_ref, chunk);
                if let Some(slot) = slot
                    && let Ok(mut guard) = slot.lock()
                {
                    *guard = Some(res);
                }
            });
        }
    });
    let mut flat = Vec::with_capacity(sources.len());
    for slot in results {
        if let Ok(Some(part)) = slot.into_inner() {
            flat.extend(part);
        }
    }
    flat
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
        for unused in ["net", "async_io", "test", "random", "parallel"] {
            assert!(
                !std_deps.contains_key(unused),
                "unused std module `{unused}` should not invalidate ril_fmt cache"
            );
        }
    }

    #[test]
    fn persistent_fmt_worker_formats_multiple_requests_and_reports_diagnostics() {
        let src1 = SourceFile::from_bytes(
            FileId(1),
            PathBuf::from("a.ril"),
            b"fn main()->(){let x=1+2\nlet _=x}\n",
        )
        .expect("src1");
        let out1 = format_source_auto_worker(&src1).expect("format src1 via worker");
        assert!(
            out1.contains("fn main() -> () {\n"),
            "unexpected out1: {out1}"
        );

        let bad = SourceFile::from_bytes(FileId(2), PathBuf::from("bad.ril"), b"fn main( -> ()")
            .expect("bad");
        let err = format_source_auto_worker(&bad).expect_err("expected parse diagnostics");
        assert!(
            !err.is_empty(),
            "expected non-empty diagnostics from worker"
        );

        let src2 = SourceFile::from_bytes(
            FileId(3),
            PathBuf::from("b.ril"),
            b"pub fn add(a:int,b:int)->int{a+b}\n",
        )
        .expect("src2");
        let out2 = format_source_worker(&src2, FileKind::Module).expect("format src2 via worker");
        assert_eq!(out2, "pub fn add(a: int, b: int) -> int {\n    a + b\n}\n");
    }
}
