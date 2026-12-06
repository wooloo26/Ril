use std::{
    collections::BTreeSet,
    env, fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(prefix: &str) -> Result<Self, String> {
        let seq = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = env::temp_dir().join(format!("{prefix}{}_{seq}", std::process::id()));
        fs::create_dir_all(&dir)
            .map_err(|e| format!("cannot create temp dir `{}`: {e}", dir.display()))?;
        Ok(Self(dir))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

struct DirCleanupGuard(PathBuf);

impl Drop for DirCleanupGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn find_formal_dir(start: &Path) -> PathBuf {
    let initial = fs::canonicalize(start).unwrap_or_else(|_| start.to_path_buf());
    let mut cur = initial.as_path();
    for _ in 0..16 {
        if cur.join("Cargo.toml").is_file() && cur.join("formal").is_dir() {
            return cur.join("formal");
        }
        let Some(parent) = cur.parent() else {
            break;
        };
        if parent == cur {
            break;
        }
        cur = parent;
    }
    start.join("formal")
}

fn run_lake_unchecked(formal_dir: &Path, args: &[&str]) -> Result<(i32, String), String> {
    let output = Command::new("lake")
        .args(args)
        .current_dir(formal_dir)
        .output()
        .map_err(|e| format!("failed to run `lake`: {e}"))?;
    let mut combined = String::from_utf8_lossy(&output.stdout).into_owned();
    combined.push_str(&String::from_utf8_lossy(&output.stderr));
    let code = output.status.code().unwrap_or(1);
    Ok((code, combined))
}

fn run_lake(formal_dir: &Path, args: &[&str]) -> Result<String, String> {
    let (status, combined) = run_lake_unchecked(formal_dir, args)?;
    if status != 0 {
        return Err(format!("lake command failed (exit {status}):\n{combined}"));
    }
    Ok(combined)
}

fn extract_audited_modules(output: &str) -> BTreeSet<String> {
    let mut mods = BTreeSet::new();
    for line in output.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("Audit module: ") {
            let name = rest.split_once(' ').map_or(rest, |(first, _)| first);
            if !name.is_empty() {
                mods.insert(name.to_owned());
            }
        }
    }
    mods
}

fn walk_lean_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries = fs::read_dir(dir).map_err(|e| format!("cannot read `{}`: {e}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("cannot read dir entry: {e}"))?;
        let name = entry.file_name();
        if name.to_string_lossy().starts_with('.') {
            continue;
        }
        let path = entry.path();
        if path.is_dir() {
            walk_lean_files(&path, out)?;
        } else if path.extension().and_then(|e| e.to_str()) == Some("lean") {
            out.push(path);
        }
    }
    Ok(())
}

fn verify_imports(output: &str, root: &Path) -> Result<(), String> {
    let actual = extract_audited_modules(output);
    let mut expected = BTreeSet::new();
    expected.insert("AccessModel".to_owned());

    let pkg_dir = root.join("AccessModel");
    if pkg_dir.is_dir() {
        let mut files = Vec::new();
        walk_lean_files(&pkg_dir, &mut files)?;
        for file in files {
            let rel = file.strip_prefix(root).unwrap_or(&file);
            let rel_posix = rel.to_string_lossy().replace('\\', "/");
            let no_ext = rel_posix.strip_suffix(".lean").unwrap_or(&rel_posix);
            let mod_name = no_ext.replace('/', ".");
            expected.insert(mod_name);
        }
    }

    let missing: Vec<String> = expected
        .into_iter()
        .filter(|m| !actual.contains(m))
        .collect();
    if !missing.is_empty() {
        return Err(format!("Unaudited project modules: {}", missing.join(", ")));
    }
    Ok(())
}

fn audit_entrypoint(formal_dir: &Path, module_name: &str) -> Result<String, String> {
    let td = TempDirGuard::new("formal_entry_")?;
    let probe = td.path().join("Entry.lean");
    fs::write(
        &probe,
        format!("import {module_name}\nimport AuditSupport\naudit_access\n"),
    )
    .map_err(|e| format!("cannot write `{}`: {e}", probe.display()))?;
    let probe_str = probe.to_string_lossy();
    let output = run_lake(formal_dir, &["env", "lean", probe_str.as_ref()])?;
    print!("{output}");
    verify_imports(&output, formal_dir)?;
    let mods = extract_audited_modules(&output);
    if !mods.contains(module_name) {
        return Err(format!("Unaudited entrypoint module: {module_name}"));
    }
    Ok(output)
}

fn audit_rejection(
    formal_dir: &Path,
    body: &str,
    expected: &str,
    namespace: &str,
) -> Result<(), String> {
    let td = TempDirGuard::new("formal_probe_")?;
    let probe = td.path().join("Probe.lean");
    let src = format!(
        "import AccessModel\nimport AuditSupport\nnamespace {namespace}\n{body}\nend {namespace}\naudit_access\n"
    );
    fs::write(&probe, src).map_err(|e| format!("cannot write `{}`: {e}", probe.display()))?;
    let probe_str = probe.to_string_lossy();
    let (status, output) = run_lake_unchecked(formal_dir, &["env", "lean", probe_str.as_ref()])?;
    if status == 0 || !output.contains(expected) {
        return Err(format!(
            "Audit self-test did not reject as expected ({expected}):\n{output}"
        ));
    }
    println!("PASS audit rejects {expected} ({namespace})");
    Ok(())
}

fn trailing_declaration_rejection(formal_dir: &Path) -> Result<(), String> {
    let library = formal_dir.join(".lake/build/lib/lean");
    let probe_dir = library.join("AccessModel/AuditTailProbe");
    fs::create_dir_all(&probe_dir)
        .map_err(|e| format!("cannot create `{}`: {e}", probe_dir.display()))?;
    let _cleanup = DirCleanupGuard(probe_dir.clone());

    let source = probe_dir.join("Probe.lean");
    let olean = probe_dir.join("Probe.olean");
    fs::write(
        &source,
        "import Audit\naudit_access\nnamespace OutsideModel\naxiom afterAudit : False\nend OutsideModel\n",
    )
    .map_err(|e| format!("cannot write `{}`: {e}", source.display()))?;
    let root_arg = format!("--root={}", library.display());
    let olean_str = olean.to_string_lossy();
    let source_str = source.to_string_lossy();
    let compiled = run_lake(
        formal_dir,
        &[
            "env",
            "lean",
            root_arg.as_str(),
            "-o",
            olean_str.as_ref(),
            source_str.as_ref(),
        ],
    )?;
    if !compiled.contains("Audit passed:") {
        return Err("Trailing-declaration probe did not reach its source-local audit".to_owned());
    }
    match audit_entrypoint(formal_dir, "AccessModel.AuditTailProbe.Probe") {
        Ok(_) => return Err("Completed-module audit missed a trailing declaration".to_owned()),
        Err(err_out) => {
            if !err_out.contains("Unproved project axiom: OutsideModel.afterAudit") {
                return Err(format!(
                    "Unexpected trailing-declaration audit failure:\n{err_out}"
                ));
            }
        }
    }
    println!("PASS audit rejects declaration after source-local audit");
    Ok(())
}

fn orphan_rejection(output: &str) -> Result<(), String> {
    let td = TempDirGuard::new("formal_orphan_")?;
    let pkg_dir = td.path().join("AccessModel");
    fs::create_dir_all(&pkg_dir)
        .map_err(|e| format!("cannot create `{}`: {e}", pkg_dir.display()))?;
    fs::write(pkg_dir.join("OrphanProbe.lean"), "def orphan : Nat := 0\n")
        .map_err(|e| format!("cannot write orphan probe: {e}"))?;
    match verify_imports(output, td.path()) {
        Ok(()) => return Err("Import audit failed to reject an orphan source module".to_owned()),
        Err(msg) => {
            if !msg.contains("AccessModel.OrphanProbe") {
                return Err(format!("Unexpected orphan audit error: {msg}"));
            }
        }
    }
    println!("PASS audit rejects unaudited source module");
    Ok(())
}

fn run_all(formal_dir: &Path) -> Result<(), String> {
    let build_out = run_lake(formal_dir, &["build"])?;
    if !build_out.is_empty() {
        print!("{build_out}");
    }
    let exe_out = run_lake(formal_dir, &["exe", "access-check"])?;
    if !exe_out.is_empty() {
        print!("{exe_out}");
    }
    let output = audit_entrypoint(formal_dir, "Audit")?;
    let _ = audit_entrypoint(formal_dir, "Main")?;

    audit_rejection(
        formal_dir,
        "axiom auditProbe : False",
        "Unproved project axiom",
        "AccessModel",
    )?;
    audit_rejection(
        formal_dir,
        "theorem auditProbe : False := by sorry",
        "Forbidden axiom sorryAx",
        "AccessModel",
    )?;
    audit_rejection(
        formal_dir,
        "unsafe def auditProbe : Nat := 0",
        "Unsafe project declaration",
        "AccessModel",
    )?;
    audit_rejection(
        formal_dir,
        "theorem auditProbe : (0 : Nat) = 0 := by native_decide",
        "Forbidden axiom",
        "AccessModel",
    )?;
    audit_rejection(
        formal_dir,
        "axiom auditProbe : False",
        "Unproved project axiom",
        "OutsideModel",
    )?;
    audit_rejection(
        formal_dir,
        "axiom inherited : False\ntheorem auditProbe : False := inherited",
        "axiom",
        "OutsideModel",
    )?;
    audit_rejection(
        formal_dir,
        "def replacement (n : Nat) : Nat := n + 1\n@[implemented_by replacement] def auditProbe (n : Nat) : Nat := n",
        "Native implementation replacement",
        "OutsideModel",
    )?;
    audit_rejection(
        formal_dir,
        "@[extern \"lean_nat_add\"] def auditProbe (a b : Nat) : Nat := a",
        "Native implementation replacement",
        "OutsideModel",
    )?;
    trailing_declaration_rejection(formal_dir)?;
    orphan_rejection(&output)?;
    Ok(())
}

pub(crate) fn run(args: &[String]) -> u8 {
    let mut formal_dir: Option<PathBuf> = None;
    let mut i = 0;
    while let Some(arg) = args.get(i) {
        match arg.as_str() {
            "-h" | "--help" => {
                println!("Usage: xtask formal-check [--formal-dir DIR]");
                return 0;
            }
            "--formal-dir" => {
                let Some(val) = args.get(i + 1) else {
                    eprintln!("formal-check: missing value for --formal-dir");
                    return 2;
                };
                formal_dir = Some(PathBuf::from(val));
                i += 2;
            }
            other => {
                eprintln!("formal-check: unexpected argument `{other}`");
                return 2;
            }
        }
    }

    let cwd = env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let formal_dir = formal_dir.unwrap_or_else(|| find_formal_dir(&cwd));
    match run_all(&formal_dir) {
        Ok(()) => 0,
        Err(msg) => {
            eprintln!("formal-check: {msg}");
            1
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{extract_audited_modules, orphan_rejection};

    #[test]
    fn parses_audited_modules_and_rejects_orphan_source() {
        let sample = "Audit module: AccessModel (ok)\nAudit module: Audit\n";
        let mods = extract_audited_modules(sample);
        assert!(mods.contains("AccessModel"));
        assert!(mods.contains("Audit"));
        assert_eq!(orphan_rejection(sample), Ok(()));
    }
}
