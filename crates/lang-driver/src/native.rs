use std::{
    ffi::OsStr,
    fs,
    io::{BufReader, BufWriter, Write as _},
    path::{Path, PathBuf},
    process::Command,
    sync::{Arc, OnceLock},
};

use lang_cgen as cranelift;
use lang_mir as mir;
use lang_pkg::{ExecOutput, VirtualPackage, run_worker};
use lang_source::diag::Diagnostic;
use serde::{Deserialize, Serialize};

use crate::{CompileOptions, Compiler, Driver, incremental::MirKey};

type Result<T> = std::result::Result<T, Vec<Diagnostic>>;

fn failure(error: impl ToString) -> Vec<Diagnostic> {
    vec![Diagnostic::unsupported(error.to_string())]
}

impl Compiler {
    pub fn lower(&self, package: &VirtualPackage) -> Result<mir::Program> {
        let (typed, _, _, _) = self.analyze_arc(package)?;
        mir::lower_with_options(&typed, self.options().lower_options()).map_err(|error| vec![error])
    }

    pub fn lower_arc(&self, package: &VirtualPackage) -> Result<Arc<mir::Program>> {
        let prepared = crate::prepare_inputs(package, self.cache());
        let access = crate::incremental::TypeKey {
            package: prepared.package_key.clone(),
            budget: package.budget,
        };
        let key = MirKey {
            access: access.clone(),
            codegen_hashes: prepared.codegen_hashes.clone(),
            options: self.options(),
        };
        if let Some(cache) = self.cache()
            && let Some(hit) = cache.get_mir_disk(&key)
        {
            return hit;
        }
        let (typed, imports) = self.typed_with(package, prepared, access.clone())?;
        let (typed, _analysis) = self.analyze_with(typed, &imports, access)?;
        let result = mir::lower_with_options(&typed, self.options().lower_options())
            .map(Arc::new)
            .map_err(|err| vec![err]);
        if let Some(cache) = self.cache() {
            cache.put_mir_disk(key, result.clone());
        }
        result
    }

    pub fn clif(&self, package: &VirtualPackage) -> Result<String> {
        let prepared = crate::prepare_inputs(package, self.cache());
        let access = crate::incremental::TypeKey {
            package: prepared.package_key.clone(),
            budget: package.budget,
        };
        let key = MirKey {
            access: access.clone(),
            codegen_hashes: prepared.codegen_hashes.clone(),
            options: self.options(),
        };
        if let Some(cache) = self.cache()
            && let Some(hit) = cache.get_clif(&key)
        {
            return hit.map(|text| (*text).clone());
        }
        let (typed, imports) = self.typed_with(package, prepared, access.clone())?;
        let (typed, analysis) = self.analyze_with(typed, &imports, access)?;
        let compiled = self.lower_with(typed, analysis, key.clone())?;
        let result =
            cranelift::emit_clif_with_opt(&compiled, self.options().opt_level.to_backend())
                .map(Arc::new)
                .map_err(|err| vec![err]);
        if let Some(cache) = self.cache() {
            cache.put_clif(key, result.clone());
        }
        result.map(|text| (*text).clone())
    }

    pub fn compile_object(&self, package: &VirtualPackage) -> Result<Arc<Vec<u8>>> {
        let prepared = crate::prepare_inputs(package, self.cache());
        let access = crate::incremental::TypeKey {
            package: prepared.package_key.clone(),
            budget: package.budget,
        };
        let key = MirKey {
            access: access.clone(),
            codegen_hashes: prepared.codegen_hashes.clone(),
            options: self.options(),
        };
        if let Some(cache) = self.cache()
            && let Some(hit) = cache.get_object(&key)
        {
            return hit;
        }
        let result = (|| {
            let (typed, imports) = self.typed_with(package, prepared, access.clone())?;
            let (typed, analysis) = self.analyze_with(typed, &imports, access)?;
            let compiled = self.lower_with(typed, analysis, key.clone())?;
            cranelift::object_with_opt(&compiled, self.options().opt_level.to_backend())
                .map(Arc::new)
                .map_err(|err| vec![err])
        })();
        if let Some(cache) = self.cache() {
            cache.put_object(key, result.clone());
        }
        result
    }

    pub fn compile_objects(
        &self,
        package: &VirtualPackage,
        cgu_count: usize,
    ) -> Result<Vec<Vec<u8>>> {
        if cgu_count <= 1 {
            return Ok(vec![(*self.compile_object(package)?).clone()]);
        }
        let compiled = self.lower_arc(package)?;
        let opt = self.options().opt_level.to_backend();
        let (count, owners) = cranelift::cgu_owners(&compiled, cgu_count);
        if count <= 1 {
            return Ok(vec![(*self.compile_object(package)?).clone()]);
        }
        let Some(cache) = self.cache() else {
            return cranelift::objects_with_opt(&compiled, cgu_count, opt).map_err(|err| vec![err]);
        };
        let digests: Vec<[u8; 32]> = (0..count)
            .map(|cgu| cranelift::cgu_fingerprint(&compiled, &owners, cgu, opt))
            .collect();
        let mut results: Vec<Option<Vec<u8>>> = digests
            .iter()
            .map(|digest| cache.get_cgu_object(digest))
            .collect();
        let misses: Vec<usize> = results
            .iter()
            .enumerate()
            .filter_map(|(cgu, hit)| hit.is_none().then_some(cgu))
            .collect();
        if !misses.is_empty() {
            let workers = std::thread::available_parallelism()
                .map(std::num::NonZeroUsize::get)
                .unwrap_or(1)
                .clamp(1, misses.len());
            let cursor = std::sync::atomic::AtomicUsize::new(0);
            type CguSlot = std::sync::Mutex<Option<std::result::Result<Vec<u8>, Diagnostic>>>;
            let built: Vec<CguSlot> = (0..misses.len())
                .map(|_| std::sync::Mutex::new(None))
                .collect();
            std::thread::scope(|scope| {
                for _ in 0..workers {
                    scope.spawn(|| {
                        loop {
                            let pos = cursor.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                            let Some(&cgu) = misses.get(pos) else {
                                break;
                            };
                            let res = cranelift::compile_cgu_object(&compiled, &owners, cgu, opt);
                            if let Ok(ref bytes) = res
                                && let Some(digest) = digests.get(cgu)
                            {
                                cache.put_cgu_object(digest, bytes);
                            }
                            if let Some(slot) = built.get(pos)
                                && let Ok(mut guard) = slot.lock()
                            {
                                *guard = Some(res);
                            }
                        }
                    });
                }
            });
            for (pos, slot) in built.into_iter().enumerate() {
                let bytes = slot
                    .into_inner()
                    .ok()
                    .flatten()
                    .unwrap_or_else(|| {
                        Err(Diagnostic::unsupported(
                            "missing parallel CGU compilation result",
                        ))
                    })
                    .map_err(|err| vec![err])?;
                if let Some(&cgu) = misses.get(pos)
                    && let Some(dest) = results.get_mut(cgu)
                {
                    *dest = Some(bytes);
                }
            }
        }
        Ok(results.into_iter().flatten().collect())
    }

    pub fn horn_json(&self, package: &VirtualPackage) -> Result<String> {
        serde_json::to_string_pretty(&self.horn_rules(package)?).map_err(failure)
    }

    pub fn compile_aot(&self, package: &VirtualPackage, output: &Path) -> Result<()> {
        self.compile_aot_with_links(package, output, &[])
    }

    pub fn compile_aot_with_links(
        &self,
        package: &VirtualPackage,
        output: &Path,
        links: &[PathBuf],
    ) -> Result<()> {
        self.compile_aot_with_cgus(package, output, links, 1)
    }

    pub fn compile_aot_with_cgus(
        &self,
        package: &VirtualPackage,
        output: &Path,
        links: &[PathBuf],
        cgu_count: usize,
    ) -> Result<()> {
        let mut links = links
            .iter()
            .map(|path| {
                path.canonicalize()
                    .map_err(|err| failure(format!("{}: {err}", path.display())))
            })
            .collect::<Result<Vec<_>>>()?;
        let compiled = self.lower_arc(package)?;
        let use_nogc = cranelift::program_uses_nogc_runtime(&compiled);
        let _ffi_tmp = if lang_cgen_c::ffi::has_c_foreign_fns(&compiled) {
            let (tmp, extra_objs) = compile_native_decl_c_objects(package, &compiled, use_nogc)?;
            links.extend(extra_objs);
            Some(tmp)
        } else {
            None
        };
        if cgu_count <= 1 {
            let object = self.compile_object(package)?;
            link_objects(std::slice::from_ref(&*object), &links, output, use_nogc)
        } else {
            let objects = self.compile_objects(package, cgu_count)?;
            link_objects(&objects, &links, output, use_nogc)
        }
    }

    /// Compile and execute a package directly in the current process via Cranelift JIT
    /// without spawning a worker subprocess. Returns the program's integer exit status.
    pub fn execute_jit_in_process(&self, package: &VirtualPackage) -> Result<i32> {
        let compiled = self.lower_arc(package)?;
        cranelift::jit_with_opt(&compiled, self.options().opt_level.to_backend())
            .map_err(|err| vec![err])
    }

    pub fn execute_jit(&self, package: &VirtualPackage) -> Result<ExecOutput> {
        self.execute_jit_with_args(package, None)
    }

    pub fn execute_jit_with_args(
        &self,
        package: &VirtualPackage,
        argv: Option<&[String]>,
    ) -> Result<ExecOutput> {
        let full_argv = argv.map(|extra| {
            let mut list = Vec::with_capacity(extra.len() + 1);
            list.push(package.entry.display().to_string());
            list.extend(extra.iter().cloned());
            list
        });
        if std::env::var_os("RIL_TEST_ISOLATE").is_none() && package_safe_in_process(package) {
            let compiled = self.lower_arc(package)?;
            if lang_cgen_c::ffi::has_c_foreign_fns(&compiled) {
                return self.execute_aot_decl_c(package, argv);
            }
            let gc_stress = std::env::var_os("RIL_GC_STRESS").is_some();
            let (code, stdout, stderr) = cranelift::jit_captured_with_opt_and_args(
                &compiled,
                self.options().opt_level.to_backend(),
                gc_stress,
                full_argv,
            )
            .map_err(|err| vec![err])?;
            return Ok(ExecOutput {
                stdout,
                stderr,
                status: exit_status_from_code(code),
            });
        }
        self.execute_jit_isolated_with_args(package, full_argv)
    }

    pub fn execute_jit_isolated(&self, package: &VirtualPackage) -> Result<ExecOutput> {
        self.execute_jit_isolated_with_args(package, None)
    }

    fn execute_jit_isolated_with_args(
        &self,
        package: &VirtualPackage,
        argv: Option<Vec<String>>,
    ) -> Result<ExecOutput> {
        // Compile to MIR once in the parent so compile-time diagnostics are returned as
        // structured `Diagnostic` values and the worker executes MIR directly with zero
        // duplicate frontend/type/access/lowering work.
        let compiled = self.lower_arc(package)?;
        if lang_cgen_c::ffi::has_c_foreign_fns(&compiled) {
            let slice_args: Option<Vec<String>> = argv.map(|a| a.into_iter().skip(1).collect());
            return self.execute_aot_decl_c(package, slice_args.as_deref());
        }
        let executable = std::env::current_exe().map_err(failure)?;
        let temporary = tempfile::NamedTempFile::new().map_err(failure)?;
        let wire = WorkerMirWireRef {
            program: &compiled,
            opt_level: self.options().opt_level,
            argv,
        };
        {
            let mut writer = BufWriter::new(temporary.as_file());
            serde_json::to_writer(&mut writer, &wire).map_err(failure)?;
            writer.flush().map_err(failure)?;
        }
        run_worker(
            Command::new(executable)
                .arg("--__worker")
                .arg(temporary.path()),
        )
        .map_err(failure)
    }

    fn execute_aot_decl_c(
        &self,
        package: &VirtualPackage,
        argv: Option<&[String]>,
    ) -> Result<ExecOutput> {
        let dir = tempfile::tempdir().map_err(failure)?;
        let bin = dir
            .path()
            .join(format!("ril_decl_c{}", std::env::consts::EXE_SUFFIX));
        self.compile_aot(package, &bin)?;
        let mut cmd = Command::new(&bin);
        if let Some(args) = argv {
            cmd.args(args);
        }
        let out = cmd.output().map_err(failure)?;
        Ok(ExecOutput {
            stdout: out.stdout,
            stderr: out.stderr,
            status: out.status,
        })
    }
}

fn compile_native_decl_c_objects(
    package: &VirtualPackage,
    compiled: &mir::Program,
    use_nogc: bool,
) -> Result<(tempfile::TempDir, Vec<PathBuf>)> {
    let Some(cc) = crate::c::find_c_compiler(None) else {
        return Err(failure(
            "a C11 compiler (`cc`, `gcc`, or `clang`) is required to compile `decl c` bindings",
        ));
    };
    let (decl_headers, thunk_src) =
        lang_cgen_c::ffi::emit_native_decl_c_artifacts(compiled, use_nogc).map_err(|e| vec![e])?;
    let tmp = tempfile::tempdir().map_err(failure)?;
    for (name, content) in &decl_headers {
        fs::write(tmp.path().join(name), content).map_err(failure)?;
    }
    let thunk_c = tmp.path().join("__ril_decl_thunk.c");
    fs::write(&thunk_c, &thunk_src).map_err(failure)?;

    // Collect companion `*.ffi.c` files from entry dir and all source file dirs.
    let mut search_dirs: Vec<PathBuf> = Vec::new();
    if let Some(p) = package.entry.parent()
        && !p.as_os_str().is_empty()
    {
        search_dirs.push(p.to_path_buf());
    }
    for path in package.files.keys() {
        if let Some(p) = path.parent()
            && !p.as_os_str().is_empty()
            && !search_dirs.contains(&p.to_path_buf())
        {
            search_dirs.push(p.to_path_buf());
        }
    }
    for ffn in &compiled.foreign_fns {
        if ffn.decl_target == "c"
            && let Some(p) = Path::new(&ffn.source_file).parent()
            && !p.as_os_str().is_empty()
            && !search_dirs.contains(&p.to_path_buf())
        {
            search_dirs.push(p.to_path_buf());
        }
    }
    let mut c_sources: Vec<PathBuf> = vec![thunk_c];
    let mut ffi_files: Vec<PathBuf> = Vec::new();
    for dir in &search_dirs {
        if let Ok(entries) = fs::read_dir(dir) {
            for entry in entries.flatten() {
                let p = entry.path();
                if let Some(fname) = p.file_name().and_then(|n| n.to_str())
                    && fname.ends_with(".ffi.c")
                    && !ffi_files.contains(&p)
                {
                    ffi_files.push(p);
                }
            }
        }
    }
    ffi_files.sort();
    c_sources.extend(ffi_files);

    let mut obj_paths = Vec::with_capacity(c_sources.len());
    for (idx, c_src) in c_sources.iter().enumerate() {
        let obj = tmp.path().join(format!("decl_c_{idx}.o"));
        let mut cmd = Command::new(&cc);
        cmd.arg("-std=c11")
            .arg("-O2")
            .arg("-c")
            .arg("-I")
            .arg(tmp.path());
        for dir in &search_dirs {
            cmd.arg("-I").arg(dir);
        }
        cmd.arg(c_src).arg("-o").arg(&obj);
        let out = cmd.output().map_err(failure)?;
        if !out.status.success() {
            return Err(failure(format!(
                "C11 compiler `{cc}` failed compiling {}:\n{}",
                c_src.display(),
                String::from_utf8_lossy(&out.stderr)
            )));
        }
        obj_paths.push(obj);
    }
    Ok((tmp, obj_paths))
}

impl Driver {
    pub fn lower(&self, package: &VirtualPackage) -> Result<mir::Program> {
        self.with_options(CompileOptions::default()).lower(package)
    }

    pub fn clif(&self, package: &VirtualPackage) -> Result<String> {
        self.with_options(CompileOptions::default()).clif(package)
    }

    pub fn horn_json(&self, package: &VirtualPackage) -> Result<String> {
        self.with_options(CompileOptions::default())
            .horn_json(package)
    }

    pub fn compile_aot(&self, package: &VirtualPackage, output: &Path) -> Result<()> {
        self.compile_aot_with_links(package, output, &[])
    }

    pub fn compile_aot_with_links(
        &self,
        package: &VirtualPackage,
        output: &Path,
        links: &[PathBuf],
    ) -> Result<()> {
        self.with_options(CompileOptions::default())
            .compile_aot_with_links(package, output, links)
    }

    pub fn execute_jit(&self, package: &VirtualPackage) -> Result<ExecOutput> {
        self.with_options(CompileOptions::default())
            .execute_jit(package)
    }

    fn worker(&self, path: &Path) -> Result<i32> {
        let file = fs::File::open(path).map_err(failure)?;
        let wire: WorkerMirWire = serde_json::from_reader(BufReader::new(file)).map_err(failure)?;
        cranelift::jit_with_opt_and_args(&wire.program, wire.opt_level.to_backend(), wire.argv)
            .map_err(|err| vec![err])
    }
}

pub(crate) fn link_objects(
    objects: &[Vec<u8>],
    links: &[PathBuf],
    output: &Path,
    use_nogc: bool,
) -> Result<()> {
    let tmp = tempfile::tempdir().map_err(failure)?;
    let mut object_paths = Vec::with_capacity(objects.len());
    for (idx, bytes) in objects.iter().enumerate() {
        let object_path = tmp.path().join(format!("cgu_{idx}.o"));
        fs::write(&object_path, bytes).map_err(failure)?;
        object_paths.push(object_path);
    }
    let runtime = if use_nogc {
        runtime_nogc_archive()?
    } else {
        runtime_archive()?
    };
    let mut command = if cfg!(target_env = "msvc") && std::env::var_os("CC").is_none() {
        let mut cmd = Command::new("link.exe");
        cmd.arg("/NOLOGO")
            .arg("/OPT:REF")
            .args(&object_paths)
            .args(links)
            .arg(&runtime)
            .args([
                "ws2_32.lib",
                "userenv.lib",
                "bcrypt.lib",
                "ntdll.lib",
                "advapi32.lib",
            ])
            .arg(format!("/OUT:{}", output.display()));
        cmd
    } else {
        let mut cmd = Command::new(std::env::var_os("CC").unwrap_or_else(|| "cc".into()));
        cmd.args(&object_paths).args(links).arg(&runtime);
        if cfg!(target_os = "linux") {
            cmd.args(["-Wl,--gc-sections", "-ldl", "-lpthread", "-lm"]);
        } else if cfg!(target_os = "macos") {
            cmd.arg("-Wl,-dead_strip");
        }
        cmd.arg("-o").arg(output);
        cmd
    };
    let link = command.output().map_err(failure)?;
    if link.status.success() {
        Ok(())
    } else {
        Err(failure(format!(
            "linker failed ({})\n{}",
            link.status,
            String::from_utf8_lossy(&link.stderr)
        )))
    }
}

pub fn worker_entry() -> Option<i32> {
    let mut args = std::env::args_os().skip(1);
    let first = args.next()?;
    if first == OsStr::new("--__test_worker") {
        return Some(crate::test_runner::test_worker_entry(args));
    }
    if first != OsStr::new("--__worker") {
        return None;
    }
    let result = args
        .next()
        .ok_or_else(|| failure("missing worker package"))
        .and_then(|path| Driver.worker(Path::new(&path)));
    Some(match result {
        Ok(status) => status,
        Err(diagnostics) => {
            for diagnostic in diagnostics {
                eprintln!("{diagnostic}");
            }
            125
        }
    })
}

fn package_safe_in_process(package: &VirtualPackage) -> bool {
    // Isolate OS-facing modules (filesystem, process, env, stdin) and explicit aborts in a worker
    // subprocess; pure/stdout/effect/GC/BigInt tests run directly in-process with captured stdio.
    for file in package.files.values() {
        let Ok(text) = std::str::from_utf8(&file.bytes) else {
            return false;
        };
        if text.contains("std/fs")
            || text.contains("std/os")
            || text.contains("std/process")
            || text.contains("std/env")
            || text.contains("std/platform")
            || text.contains("Io::read")
            || text.contains("Console::read_stdin")
            || text.contains("Fs::")
            || text.contains("Os::")
            || text.contains("Process::")
            || text.contains("Env::")
            || text.contains("Panic::abort")
        {
            return false;
        }
    }
    true
}

#[cfg(unix)]
fn exit_status_from_code(code: i32) -> std::process::ExitStatus {
    use std::os::unix::process::ExitStatusExt as _;
    std::process::ExitStatus::from_raw((code & 0xff) << 8)
}

#[cfg(windows)]
fn exit_status_from_code(code: i32) -> std::process::ExitStatus {
    use std::os::windows::process::ExitStatusExt as _;
    std::process::ExitStatus::from_raw(code.cast_unsigned())
}

fn runtime_nogc_archive() -> Result<PathBuf> {
    if let Some(path) = std::env::var_os("RIL_RUNTIME_NOGC_ARCHIVE") {
        return Ok(path.into());
    }
    static CACHED_NOGC_ARCHIVE: OnceLock<PathBuf> = OnceLock::new();
    if let Some(path) = CACHED_NOGC_ARCHIVE.get() {
        return Ok(path.clone());
    }
    let resolved = resolve_nogc_runtime_archive()?;
    let _ = CACHED_NOGC_ARCHIVE.set(resolved.clone());
    Ok(resolved)
}

fn resolve_nogc_runtime_archive() -> Result<PathBuf> {
    let archive_name = if cfg!(target_env = "msvc") {
        "lang_rt_nogc.lib"
    } else {
        "liblrt_nogc.a"
    };
    if let Ok(exe) = std::env::current_exe()
        && let Some(dir) = exe.parent()
    {
        let sibling = dir.join(archive_name);
        if sibling.is_file() {
            return Ok(sibling);
        }
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let digest = runtime_nogc_source_digest(&root)?;
    let cache_dir = root.join("target/rt-cache");
    let cached = cache_dir.join(format!("{digest}-{archive_name}"));
    if cached.is_file() {
        return Ok(cached);
    }
    fs::create_dir_all(&cache_dir).map_err(failure)?;
    let lock_path = cache_dir.join(format!("{digest}.nogc.lock"));
    let _lock = crate::file_lock::FileLock::acquire(&lock_path).map_err(failure)?;
    if cached.is_file() {
        return Ok(cached);
    }
    let manifest = root.join("runtime/lang-rt-nogc-static/Cargo.toml");
    let target = root.join("target/rt-nogc-build");
    let cargo = find_cargo();
    let build = Command::new(cargo)
        .args(["build", "--release", "--manifest-path"])
        .arg(manifest)
        .arg("--target-dir")
        .arg(&target)
        .output()
        .map_err(failure)?;
    if !build.status.success() {
        return Err(failure(format!(
            "nogc runtime archive build failed\n{}",
            String::from_utf8_lossy(&build.stderr)
        )));
    }
    let built = target.join("release").join(archive_name);
    let seq = ARCHIVE_TMP_SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let tmp = cache_dir.join(format!("{digest}.nogc.tmp.{}.{seq}", std::process::id()));
    fs::copy(&built, &tmp).map_err(failure)?;
    fs::rename(&tmp, &cached).map_err(failure)?;
    Ok(cached)
}

fn runtime_nogc_source_digest(root: &Path) -> Result<String> {
    use sha2::{Digest as _, Sha256};

    let mut hasher = Sha256::new();
    hasher.update(b"nogc-");
    hasher.update(std::env::consts::ARCH.as_bytes());
    hasher.update(b"-");
    hasher.update(std::env::consts::OS.as_bytes());
    if let Ok(out) = Command::new(std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into()))
        .arg("-vV")
        .output()
    {
        hasher.update(&out.stdout);
    }
    let mut files = Vec::new();
    collect_files(&root.join("crates/lang-abi"), &mut files);
    collect_files(&root.join("crates/lang-rt-nogc"), &mut files);
    collect_files(&root.join("runtime/lang-rt-nogc-static"), &mut files);
    files.sort();
    for path in files {
        if let Ok(bytes) = fs::read(&path) {
            hasher.update(path.to_string_lossy().as_bytes());
            hasher.update(b"\0");
            hasher.update(&bytes);
        }
    }
    let hex = format!("{:x}", hasher.finalize());
    Ok(hex.chars().take(16).collect())
}

fn runtime_archive() -> Result<PathBuf> {
    if let Some(path) = std::env::var_os("RIL_RUNTIME_ARCHIVE") {
        return Ok(path.into());
    }
    static CACHED_ARCHIVE: OnceLock<PathBuf> = OnceLock::new();
    if let Some(path) = CACHED_ARCHIVE.get() {
        return Ok(path.clone());
    }
    let resolved = resolve_default_runtime_archive()?;
    let _ = CACHED_ARCHIVE.set(resolved.clone());
    Ok(resolved)
}

fn resolve_default_runtime_archive() -> Result<PathBuf> {
    let archive_name = if cfg!(target_env = "msvc") {
        "lang_rt.lib"
    } else {
        "liblrt.a"
    };
    // 1. Check alongside the running `ril` executable (standalone distribution).
    if let Ok(exe) = std::env::current_exe()
        && let Some(dir) = exe.parent()
    {
        let sibling = dir.join(archive_name);
        if sibling.is_file() {
            return Ok(sibling);
        }
    }
    // 2. Content-addressed cached build keyed on runtime sources + rustc version.
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let digest = runtime_source_digest(&root)?;
    let cache_dir = root.join("target/rt-cache");
    let cached = cache_dir.join(format!("{digest}-{archive_name}"));
    if cached.is_file() {
        return Ok(cached);
    }

    // Serialize first-time build across parallel processes with a lock file + atomic rename.
    fs::create_dir_all(&cache_dir).map_err(failure)?;
    let lock_path = cache_dir.join(format!("{digest}.lock"));
    let _lock = crate::file_lock::FileLock::acquire(&lock_path).map_err(failure)?;
    if cached.is_file() {
        return Ok(cached);
    }

    let manifest = root.join("runtime/lang-rt-static/Cargo.toml");
    let target = root.join("target/rt-build");
    let cargo = find_cargo();
    let build = Command::new(cargo)
        .args(["build", "--release", "--locked", "--manifest-path"])
        .arg(manifest)
        .arg("--target-dir")
        .arg(&target)
        .output()
        .map_err(failure)?;
    if !build.status.success() {
        return Err(failure(format!(
            "runtime archive build failed\n{}",
            String::from_utf8_lossy(&build.stderr)
        )));
    }
    let built = target.join("release").join(archive_name);
    let seq = ARCHIVE_TMP_SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let tmp = cache_dir.join(format!("{digest}.tmp.{}.{seq}", std::process::id()));
    fs::copy(&built, &tmp).map_err(failure)?;
    fs::rename(&tmp, &cached).map_err(failure)?;
    Ok(cached)
}

fn find_cargo() -> std::ffi::OsString {
    if let Some(cargo) = std::env::var_os("CARGO") {
        return cargo;
    }
    if Command::new("cargo")
        .arg("--version")
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .status()
        .is_ok_and(|s| s.success())
    {
        return "cargo".into();
    }
    if let Some(home) = std::env::var_os("HOME") {
        let candidate = PathBuf::from(home).join(".cargo/bin/cargo");
        if candidate.is_file() {
            return candidate.into_os_string();
        }
    }
    "cargo".into()
}

static ARCHIVE_TMP_SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

fn runtime_source_digest(root: &Path) -> Result<String> {
    use sha2::{Digest as _, Sha256};

    let mut hasher = Sha256::new();
    hasher.update(std::env::consts::ARCH.as_bytes());
    hasher.update(b"-");
    hasher.update(std::env::consts::OS.as_bytes());
    if let Ok(out) = Command::new(std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into()))
        .arg("-vV")
        .output()
    {
        hasher.update(&out.stdout);
    }
    let mut files = Vec::new();
    collect_files(&root.join("crates/lang-rt"), &mut files);
    collect_files(&root.join("runtime/lang-rt-static"), &mut files);
    files.sort();
    for path in files {
        if let Ok(bytes) = fs::read(&path) {
            hasher.update(path.to_string_lossy().as_bytes());
            hasher.update(b"\0");
            hasher.update(&bytes);
        }
    }
    let hex = format!("{:x}", hasher.finalize());
    Ok(hex.chars().take(16).collect())
}

fn collect_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            if path.file_name().is_some_and(|n| n == "target") {
                continue;
            }
            collect_files(&path, out);
        } else if path
            .extension()
            .is_some_and(|ext| ext == "rs" || ext == "toml" || ext == "lock")
        {
            out.push(path);
        }
    }
}

#[derive(Serialize)]
struct WorkerMirWireRef<'a> {
    program: &'a mir::Program,
    opt_level: crate::OptLevel,
    argv: Option<Vec<String>>,
}

#[derive(Deserialize)]
struct WorkerMirWire {
    program: mir::Program,
    opt_level: crate::OptLevel,
    argv: Option<Vec<String>>,
}

#[cfg(test)]
mod tests {
    use super::*;

    fn pkg_with(src: &str) -> VirtualPackage {
        let mut pkg = VirtualPackage::new(lang_pkg::Unit::Bin);
        pkg.insert(PathBuf::from("pkg/main.ril"), src.as_bytes().to_vec());
        pkg
    }

    #[test]
    fn package_safe_in_process_isolates_fs_os_and_stdin() {
        assert!(package_safe_in_process(&pkg_with("fn main() -> () { () }")));
        assert!(!package_safe_in_process(&pkg_with(
            "use std/fs\nfn main() -> () { () }"
        )));
        assert!(!package_safe_in_process(&pkg_with(
            "use std/os\nfn main() -> () { () }"
        )));
        assert!(!package_safe_in_process(&pkg_with(
            "fn main() @Io::Console -> () { let _ = Console::read_stdin_bytes() }"
        )));
    }
}
