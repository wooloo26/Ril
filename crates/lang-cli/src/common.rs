use std::{
    io::{IsTerminal as _, Write as _},
    path::{Path, PathBuf},
    process::ExitCode,
    time::SystemTime,
};

use clap::ValueEnum;
use lang_driver::{CompileOptions, Driver, OptLevel};
use lang_session::Unit;
use lang_source::diag::Diagnostic;

#[derive(Clone, Copy, ValueEnum)]
pub(crate) enum Backend {
    Jit,
    Aot,
}

#[derive(Clone, Copy, ValueEnum)]
pub(crate) enum IrFormat {
    Mir,
    Clif,
    Horn,
}

#[derive(Clone, Copy, ValueEnum)]
pub(crate) enum MessageFormat {
    Human,
    Compact,
    Json,
}

#[derive(Clone, Copy, ValueEnum)]
pub(crate) enum FixFilterArg {
    All,
    Errors,
    Lints,
    Sigs,
}

#[derive(Clone, Copy, ValueEnum)]
pub(crate) enum TestFormatArg {
    Pretty,
    Compact,
    Json,
}

pub(crate) type ExplicitConfig = (PathBuf, PathBuf, lang_driver::PackageManifest);

#[derive(Clone, Debug, Default)]
pub(crate) struct WorkspaceFlags {
    pub(crate) workspace: bool,
    pub(crate) packages: Vec<String>,
}

pub(crate) struct ResolvedRoots {
    pub(crate) roots: Vec<PathBuf>,
    pub(crate) excludes: Vec<PathBuf>,
    pub(crate) exact_packages: bool,
}

pub(crate) struct PreparedLintTargets {
    pub(crate) parsed_overrides: Vec<lang_lint::CliOverride>,
    pub(crate) explicit_cfg: Option<ExplicitConfig>,
    pub(crate) targets: Vec<PathBuf>,
}

pub(crate) fn parse_opt_level(
    release: bool,
    opt: Option<&str>,
) -> Result<(OptLevel, bool), String> {
    match opt {
        Some("0") => Ok((OptLevel::None, false)),
        Some("1" | "2") => Ok((OptLevel::Speed, true)),
        Some("s" | "z") => Ok((OptLevel::SpeedAndSize, true)),
        Some(other) => Err(format!(
            "invalid optimization level `-O {other}` (expected 0, 1, 2, or s)"
        )),
        None if release => Ok((OptLevel::Speed, true)),
        None => Ok((OptLevel::None, false)),
    }
}

pub(crate) fn compiler_for(
    opt_stack_promote: bool,
    opt_level: OptLevel,
    incremental: Option<PathBuf>,
) -> lang_driver::Compiler {
    let options = CompileOptions {
        opt_stack_promote,
        opt_level,
    };
    match incremental {
        Some(dir) => Driver.with_disk_cache(options, dir),
        None => Driver.with_options(options),
    }
}

pub(crate) fn resolve_incremental_dir(
    explicit: Option<PathBuf>,
    no_incremental: bool,
    target: &Path,
) -> Option<PathBuf> {
    if no_incremental {
        return None;
    }
    if let Some(dir) = explicit {
        return Some(dir);
    }
    let abs = target
        .canonicalize()
        .unwrap_or_else(|_| target.to_path_buf());
    let start = if abs.is_file() {
        abs.parent().unwrap_or(&abs)
    } else {
        abs.as_path()
    };
    let mut outermost_root: Option<PathBuf> = None;
    for ancestor in start.ancestors() {
        if ancestor.join("ril.toml").is_file() {
            outermost_root = Some(ancestor.to_path_buf());
        }
        if ancestor.join(".git").exists() {
            break;
        }
    }
    outermost_root.map(|root| root.join("target").join("ril-cache"))
}

pub(crate) fn render_compile_errors(
    diagnostics: &[Diagnostic],
    compiler: &lang_driver::Compiler,
    package: &lang_session::VirtualPackage,
    message_format: MessageFormat,
) -> Result<ExitCode, String> {
    let sources = compiler.sources_for(package);
    let use_color = std::io::stderr().is_terminal();
    for diagnostic in diagnostics {
        render_diagnostic(diagnostic, &sources, message_format, use_color)?;
    }
    Ok(ExitCode::FAILURE)
}

pub(crate) fn ordered_lint_overrides(
    sub: &clap::ArgMatches,
) -> Vec<(lang_lint::LintLevel, String)> {
    let mut entries: Vec<(usize, lang_lint::LintLevel, String)> = Vec::new();
    for (arg, level) in [
        ("allow", lang_lint::LintLevel::Allow),
        ("warn", lang_lint::LintLevel::Warn),
        ("deny", lang_lint::LintLevel::Deny),
    ] {
        if let (Some(indices), Some(values)) = (sub.indices_of(arg), sub.get_many::<String>(arg)) {
            for (idx, val) in indices.zip(values) {
                entries.push((idx, level, val.clone()));
            }
        }
    }
    entries.sort_by_key(|(idx, _, _)| *idx);
    entries
        .into_iter()
        .map(|(_, level, val)| (level, val))
        .collect()
}

pub(crate) fn prepare_lint_targets(
    paths: Vec<PathBuf>,
    unit: Option<Unit>,
    config: Option<&Path>,
    strict: bool,
    lint_cli_overrides: Vec<(lang_lint::LintLevel, String)>,
    ws_flags: WorkspaceFlags,
    verb: &str,
) -> Result<PreparedLintTargets, ExitCode> {
    let mut parsed_overrides = Vec::with_capacity(lint_cli_overrides.len() + usize::from(strict));
    if strict {
        parsed_overrides.push(lang_lint::CliOverride {
            level: lang_lint::LintLevel::Warn,
            target: lang_lint::CliTarget::Pedantic,
        });
    }
    for (level, raw) in lint_cli_overrides {
        match lang_lint::LintConfig::parse_cli_override(level, &raw) {
            Ok(ov) => parsed_overrides.push(ov),
            Err(e) => {
                eprintln!("{e}");
                return Err(ExitCode::from(2));
            }
        }
    }
    let explicit_cfg = match load_explicit_config(config) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("{e}");
            return Err(ExitCode::from(2));
        }
    };
    let resolved = match resolve_cli_roots(paths, explicit_cfg.as_ref(), ws_flags) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("{e}");
            return Err(ExitCode::from(2));
        }
    };
    let targets = if resolved.exact_packages {
        resolved.roots
    } else {
        match lang_driver::discover_targets(&resolved.roots, &resolved.excludes) {
            Ok(t) => t,
            Err(e) => {
                eprintln!("{e}");
                return Err(ExitCode::from(2));
            }
        }
    };
    if targets.is_empty() {
        eprintln!("no {verb} targets found");
        return Err(ExitCode::from(2));
    }
    if unit.is_some() && targets.len() > 1 {
        eprintln!("`--unit` cannot be used when {verb}ing multiple targets");
        return Err(ExitCode::from(2));
    }
    Ok(PreparedLintTargets {
        parsed_overrides,
        explicit_cfg,
        targets,
    })
}

pub(crate) fn resolve_target_lint_config(
    target: &Path,
    explicit_cfg: Option<&ExplicitConfig>,
    parsed_overrides: &[lang_lint::CliOverride],
) -> Result<lang_lint::LintConfig, ExitCode> {
    let mut lint_cfg = if let Some((_, _, manifest)) = explicit_cfg {
        manifest.lint.clone()
    } else {
        match lang_driver::resolve_lint_config_for(target) {
            Ok(cfg) => cfg,
            Err(e) => {
                eprintln!("{e}");
                return Err(ExitCode::from(2));
            }
        }
    };
    lint_cfg
        .cli_overrides
        .extend(parsed_overrides.iter().cloned());
    Ok(lint_cfg)
}

pub(crate) fn same_file(a: &Path, b: &Path) -> bool {
    a == b
        || b.canonicalize()
            .is_ok_and(|output| a.canonicalize().is_ok_and(|input| output == input))
}

pub(crate) fn exit(status: std::process::ExitStatus) -> ExitCode {
    if let Some(code) = status.code().and_then(|code| u8::try_from(code).ok()) {
        return ExitCode::from(code);
    }
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt as _;
        if let Some(code) = status
            .signal()
            .and_then(|signal| u8::try_from(128 + signal).ok())
        {
            return ExitCode::from(code);
        }
    }
    ExitCode::FAILURE
}

pub(crate) fn load_explicit_config(
    config: Option<&Path>,
) -> Result<Option<ExplicitConfig>, String> {
    let Some(cfg_path) = config else {
        return Ok(None);
    };
    let canon = cfg_path
        .canonicalize()
        .map_err(|e| format!("{}: {e}", cfg_path.display()))?;
    let text = std::fs::read_to_string(&canon).map_err(|e| format!("{}: {e}", canon.display()))?;
    let manifest =
        lang_driver::parse_manifest(&text).map_err(|e| format!("{}: {e}", canon.display()))?;
    let dir = canon
        .parent()
        .map_or_else(|| PathBuf::from("."), Path::to_path_buf);
    Ok(Some((canon, dir, manifest)))
}

pub(crate) fn resolve_cli_roots(
    paths: Vec<PathBuf>,
    explicit_cfg: Option<&ExplicitConfig>,
    ws_flags: WorkspaceFlags,
) -> Result<ResolvedRoots, String> {
    if ws_flags.workspace && !ws_flags.packages.is_empty() {
        return Err("cannot combine `--workspace` and `-p/--package`".to_owned());
    }
    if !paths.is_empty() && (ws_flags.workspace || !ws_flags.packages.is_empty()) {
        return Err(
            "cannot combine explicit <PATH> arguments with `--workspace` or `-p/--package`"
                .to_owned(),
        );
    }

    if ws_flags.workspace || !ws_flags.packages.is_empty() {
        let (ws_dir, ws_manifest) = if let Some((cfg_file, dir, manifest)) = explicit_cfg {
            if !manifest.is_workspace() {
                return Err(format!(
                    "`{}` does not declare `[workspace]`",
                    cfg_file.display()
                ));
            }
            (dir.clone(), manifest.clone())
        } else {
            let cwd = std::env::current_dir().map_err(|e| e.to_string())?;
            lang_driver::find_workspace_root(&cwd)?
                .ok_or_else(|| "no enclosing `[workspace]` found in `ril.toml`".to_owned())?
        };
        let ws = lang_driver::resolve_workspace(&ws_dir, &ws_manifest)?;
        let mut excludes: Vec<PathBuf> = ws_manifest
            .targets
            .exclude
            .iter()
            .map(|p| ws.root_dir.join(p))
            .collect();
        if ws_flags.workspace {
            let roots = ws.members.into_iter().map(|m| m.dir).collect();
            return Ok(ResolvedRoots {
                roots,
                excludes,
                exact_packages: true,
            });
        }
        let available: Vec<&str> = ws.members.iter().map(|m| m.name.as_str()).collect();
        let mut selected = Vec::new();
        let mut seen = std::collections::BTreeSet::new();
        for req in &ws_flags.packages {
            let Some(member) = ws.members.iter().find(|m| &m.name == req) else {
                return Err(format!(
                    "unknown workspace package `{req}` (available: {})",
                    available.join(", ")
                ));
            };
            if seen.insert(member.dir.clone()) {
                selected.push(member.dir.clone());
            }
        }
        // When selecting the root package of a hybrid root+workspace, exclude unselected
        // member directories so recursive tools like `ril fmt` do not touch sibling members.
        if seen.contains(&ws.root_dir) {
            for member in &ws.members {
                if !seen.contains(&member.dir) {
                    excludes.push(member.dir.clone());
                }
            }
        }
        return Ok(ResolvedRoots {
            roots: selected,
            excludes,
            exact_packages: true,
        });
    }

    if !paths.is_empty() {
        let excludes = explicit_cfg
            .map(|(_, dir, m)| m.targets.exclude.iter().map(|p| dir.join(p)).collect())
            .unwrap_or_default();
        return Ok(ResolvedRoots {
            roots: paths,
            excludes,
            exact_packages: false,
        });
    }
    if let Some((cfg_file, dir, manifest)) = explicit_cfg {
        if manifest.is_workspace() {
            let ws = lang_driver::resolve_workspace(dir, manifest)?;
            let excludes = manifest
                .targets
                .exclude
                .iter()
                .map(|p| dir.join(p))
                .collect();
            return Ok(ResolvedRoots {
                roots: ws.members.into_iter().map(|m| m.dir).collect(),
                excludes,
                exact_packages: true,
            });
        }
        if let Some(cfg_paths) = &manifest.targets.paths {
            if cfg_paths.is_empty() {
                return Err(format!(
                    "`[targets].paths` in `{}` is empty",
                    cfg_file.display()
                ));
            }
            return Ok(ResolvedRoots {
                roots: cfg_paths.iter().map(|p| dir.join(p)).collect(),
                excludes: manifest
                    .targets
                    .exclude
                    .iter()
                    .map(|p| dir.join(p))
                    .collect(),
                exact_packages: false,
            });
        }
        if manifest.is_package() {
            return Ok(ResolvedRoots {
                roots: vec![dir.clone()],
                excludes: Vec::new(),
                exact_packages: true,
            });
        }
        return Err(format!(
            "missing <PATH> argument and `{}` defines no `[targets].paths` or `[workspace]`",
            cfg_file.display()
        ));
    }
    let cwd = std::env::current_dir().map_err(|e| e.to_string())?;
    let Some((dir, manifest)) = lang_driver::find_targets_manifest(&cwd)? else {
        return Err("missing <PATH> argument (no enclosing `ril.toml` found)".to_owned());
    };
    if manifest.is_workspace() {
        let ws = lang_driver::resolve_workspace(&dir, &manifest)?;
        let excludes = manifest
            .targets
            .exclude
            .iter()
            .map(|p| dir.join(p))
            .collect();
        return Ok(ResolvedRoots {
            roots: ws.members.into_iter().map(|m| m.dir).collect(),
            excludes,
            exact_packages: true,
        });
    }
    if let Some(cfg_paths) = &manifest.targets.paths {
        if cfg_paths.is_empty() {
            return Err(format!(
                "`[targets].paths` in `{}` is empty",
                dir.join("ril.toml").display()
            ));
        }
        Ok(ResolvedRoots {
            roots: cfg_paths.iter().map(|p| dir.join(p)).collect(),
            excludes: manifest
                .targets
                .exclude
                .iter()
                .map(|p| dir.join(p))
                .collect(),
            exact_packages: false,
        })
    } else {
        Ok(ResolvedRoots {
            roots: vec![dir],
            excludes: Vec::new(),
            exact_packages: true,
        })
    }
}

/// Resolves package/file targets for `ril check` and `ril build`, expanding `[workspace]`
/// manifests when invoked at a workspace root, via `--workspace` / `-p`, or with an explicit
/// workspace directory path.
pub(crate) fn resolve_package_targets(
    path: Option<PathBuf>,
    ws_flags: WorkspaceFlags,
) -> Result<Vec<PathBuf>, String> {
    let resolved = resolve_cli_roots(path.into_iter().collect(), None, ws_flags)?;
    if resolved.exact_packages {
        return Ok(resolved.roots);
    }
    if let [single] = resolved.roots.as_slice()
        && single.is_file()
    {
        if single.file_name().is_some_and(|n| n == "ril.toml")
            && let Ok(text) = std::fs::read_to_string(single)
            && let Ok(manifest) = lang_driver::parse_manifest(&text)
            && manifest.is_workspace()
        {
            let dir = single
                .parent()
                .map_or_else(|| PathBuf::from("."), Path::to_path_buf);
            let ws = lang_driver::resolve_workspace(&dir, &manifest)?;
            return Ok(ws.members.into_iter().map(|m| m.dir).collect());
        }
        return Ok(vec![single.clone()]);
    }
    let targets = lang_driver::discover_targets(&resolved.roots, &resolved.excludes)?;
    if targets.is_empty() {
        return Err("no build/check targets found".to_owned());
    }
    Ok(targets)
}

fn file_stamp(path: &Path) -> Option<(SystemTime, u64)> {
    let meta = std::fs::metadata(path).ok()?;
    Some((meta.modified().ok()?, meta.len()))
}

type FileStamp = Option<(SystemTime, u64)>;

#[derive(Default)]
pub(crate) struct WatchCache {
    resources_by_file: std::collections::HashMap<PathBuf, (FileStamp, Vec<PathBuf>)>,
}

pub(crate) fn watch_fingerprint_cached(
    roots: &[PathBuf],
    cache: &mut WatchCache,
) -> Vec<(PathBuf, Option<(SystemTime, u64)>)> {
    let mut watched = Vec::new();
    for path in roots {
        let root = if path.is_dir() {
            path.to_path_buf()
        } else {
            path.parent()
                .map_or_else(|| path.to_path_buf(), Path::to_path_buf)
        };
        let files = lang_driver::collect_ril_files_checked(std::slice::from_ref(&root), &[])
            .unwrap_or_default();
        let manifest_info = lang_driver::find_manifest_for(&root);
        let res_roots = manifest_info
            .as_ref()
            .and_then(|(_, m)| m.resource_roots.clone())
            .unwrap_or_else(|| vec!["assets".to_owned(), "resources".to_owned()]);
        for file in files {
            let stamp = file_stamp(&file);
            if let Some((manifest_dir, _)) = &manifest_info {
                let cached_res = match cache.resources_by_file.get(&file) {
                    Some((prev_stamp, deps)) if *prev_stamp == stamp => deps.clone(),
                    _ => {
                        let mut deps = Vec::new();
                        if let Ok(bytes) = std::fs::read(&file)
                            && let Ok(src) = lang_source::span::SourceFile::from_bytes(
                                lang_source::span::FileId::from_path(&file),
                                file.clone(),
                                &bytes,
                            )
                        {
                            let lexed = lang_syntax::lexer::lex_with_recovery(&src);
                            for raw_path in lang_driver::scan_embed_resources(&src, &lexed.tokens) {
                                if let Ok(norm) =
                                    lang_driver::validate_resource_path(&raw_path, &res_roots)
                                {
                                    deps.push(manifest_dir.join(&norm));
                                }
                            }
                        }
                        cache
                            .resources_by_file
                            .insert(file.clone(), (stamp, deps.clone()));
                        deps
                    }
                };
                for res_path in cached_res {
                    let res_stamp = file_stamp(&res_path);
                    watched.push((res_path, res_stamp));
                }
            }
            watched.push((file, stamp));
        }
        for ancestor in root.ancestors() {
            let manifest = ancestor.join("ril.toml");
            if manifest.is_file() {
                let stamp = file_stamp(&manifest);
                watched.push((manifest, stamp));
            }
            if ancestor.join(".git").exists() {
                break;
            }
        }
        if watched.is_empty() {
            watched.push((path.to_path_buf(), file_stamp(path)));
        }
    }
    watched
}

pub(crate) fn run_watch_loop(
    roots: &[PathBuf],
    label: &str,
    mut run_once: impl FnMut() -> Result<ExitCode, String>,
) -> Result<ExitCode, String> {
    let mut cache = WatchCache::default();
    let mut last_state = watch_fingerprint_cached(roots, &mut cache);
    let _ = run_once()?;
    loop {
        std::thread::sleep(std::time::Duration::from_millis(250));
        let current = watch_fingerprint_cached(roots, &mut cache);
        if current != last_state {
            last_state = current;
            eprintln!("--- change detected, re-running {label} ---");
            let _ = run_once()?;
        }
    }
}

pub(crate) fn render_diagnostic(
    diagnostic: &Diagnostic,
    sources: &lang_source::span::SourceMap,
    message_format: MessageFormat,
    use_color: bool,
) -> Result<(), String> {
    match message_format {
        MessageFormat::Human => diagnostic
            .render_with_color(sources, use_color, std::io::stderr().lock())
            .map_err(|err| err.to_string()),
        MessageFormat::Compact => writeln!(
            std::io::stderr().lock(),
            "{}",
            diagnostic.to_compact_line(sources)
        )
        .map_err(|err| err.to_string()),
        MessageFormat::Json => writeln!(
            std::io::stdout().lock(),
            "{}",
            diagnostic.to_json_line(sources)
        )
        .map_err(|err| err.to_string()),
    }
}

pub(crate) fn render_lint_diagnostic(
    diagnostic: &lang_lint::LintDiagnostic,
    sources: &lang_source::span::SourceMap,
    message_format: MessageFormat,
    use_color: bool,
) -> Result<(), String> {
    match message_format {
        MessageFormat::Human => diagnostic
            .render_with_color(sources, use_color, std::io::stderr().lock())
            .map_err(|err| err.to_string()),
        MessageFormat::Compact => writeln!(
            std::io::stderr().lock(),
            "{}",
            diagnostic.to_compact_line(sources)
        )
        .map_err(|err| err.to_string()),
        MessageFormat::Json => writeln!(
            std::io::stdout().lock(),
            "{}",
            diagnostic.to_json_line(sources)
        )
        .map_err(|err| err.to_string()),
    }
}

pub(crate) fn display(diagnostics: Vec<Diagnostic>) -> String {
    diagnostics
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join("\n")
}

/// Generates a compact unified diff between `original` and `revised` with 3 lines of context.
pub(crate) fn unified_diff(label: &str, original: &str, revised: &str) -> String {
    if original == revised {
        return String::new();
    }
    let old: Vec<&str> = original.lines().collect();
    let new: Vec<&str> = revised.lines().collect();

    let mut prefix = 0usize;
    while prefix < old.len() && prefix < new.len() && old.get(prefix) == new.get(prefix) {
        prefix += 1;
    }
    let mut suffix = 0usize;
    while prefix + suffix < old.len()
        && prefix + suffix < new.len()
        && old.get(old.len() - 1 - suffix) == new.get(new.len() - 1 - suffix)
    {
        suffix += 1;
    }

    let old_mid = old.get(prefix..old.len() - suffix).unwrap_or(&[]);
    let new_mid = new.get(prefix..new.len() - suffix).unwrap_or(&[]);

    #[derive(Clone, Copy)]
    enum Op<'a> {
        Equal(&'a str),
        Delete(&'a str),
        Insert(&'a str),
    }

    let mut ops: Vec<Op<'_>> = Vec::with_capacity(old.len() + new.len());
    for &line in old.get(..prefix).unwrap_or(&[]) {
        ops.push(Op::Equal(line));
    }

    if old_mid.len().saturating_mul(new_mid.len()) <= 250_000 {
        let m = old_mid.len();
        let n = new_mid.len();
        let stride = n + 1;
        let mut dp = vec![0u32; (m + 1) * stride];
        for i in (0..m).rev() {
            for j in (0..n).rev() {
                let val = if old_mid.get(i) == new_mid.get(j) {
                    dp.get((i + 1) * stride + (j + 1)).copied().unwrap_or(0) + 1
                } else {
                    let down = dp.get((i + 1) * stride + j).copied().unwrap_or(0);
                    let right = dp.get(i * stride + (j + 1)).copied().unwrap_or(0);
                    down.max(right)
                };
                if let Some(slot) = dp.get_mut(i * stride + j) {
                    *slot = val;
                }
            }
        }
        let (mut i, mut j) = (0usize, 0usize);
        while i < m && j < n {
            if old_mid.get(i) == new_mid.get(j) {
                if let Some(&l) = old_mid.get(i) {
                    ops.push(Op::Equal(l));
                }
                i += 1;
                j += 1;
            } else {
                let down = dp.get((i + 1) * stride + j).copied().unwrap_or(0);
                let right = dp.get(i * stride + (j + 1)).copied().unwrap_or(0);
                if down >= right {
                    if let Some(&l) = old_mid.get(i) {
                        ops.push(Op::Delete(l));
                    }
                    i += 1;
                } else {
                    if let Some(&l) = new_mid.get(j) {
                        ops.push(Op::Insert(l));
                    }
                    j += 1;
                }
            }
        }
        while i < m {
            if let Some(&l) = old_mid.get(i) {
                ops.push(Op::Delete(l));
            }
            i += 1;
        }
        while j < n {
            if let Some(&l) = new_mid.get(j) {
                ops.push(Op::Insert(l));
            }
            j += 1;
        }
    } else {
        for &l in old_mid {
            ops.push(Op::Delete(l));
        }
        for &l in new_mid {
            ops.push(Op::Insert(l));
        }
    }

    for &line in old.get(old.len() - suffix..).unwrap_or(&[]) {
        ops.push(Op::Equal(line));
    }

    let context = 3usize;
    let changed: Vec<usize> = ops
        .iter()
        .enumerate()
        .filter_map(|(idx, op)| (!matches!(op, Op::Equal(_))).then_some(idx))
        .collect();
    if changed.is_empty() {
        return String::new();
    }

    let mut out = format!("--- a/{label}\n+++ b/{label}\n");
    let mut hunks: Vec<(usize, usize)> = Vec::new();
    for idx in changed {
        let start = idx.saturating_sub(context);
        let end = (idx + context + 1).min(ops.len());
        if let Some(last) = hunks.last_mut()
            && start <= last.1
        {
            last.1 = end;
        } else {
            hunks.push((start, end));
        }
    }

    for (h_start, h_end) in hunks {
        let mut old_line = 1usize;
        let mut new_line = 1usize;
        for op in ops.get(..h_start).unwrap_or(&[]) {
            match op {
                Op::Equal(_) => {
                    old_line += 1;
                    new_line += 1;
                }
                Op::Delete(_) => old_line += 1,
                Op::Insert(_) => new_line += 1,
            }
        }
        let mut old_count = 0usize;
        let mut new_count = 0usize;
        for op in ops.get(h_start..h_end).unwrap_or(&[]) {
            match op {
                Op::Equal(_) => {
                    old_count += 1;
                    new_count += 1;
                }
                Op::Delete(_) => old_count += 1,
                Op::Insert(_) => new_count += 1,
            }
        }
        out.push_str(&format!(
            "@@ -{old_line},{old_count} +{new_line},{new_count} @@\n"
        ));
        for op in ops.get(h_start..h_end).unwrap_or(&[]) {
            match op {
                Op::Equal(l) => {
                    out.push(' ');
                    out.push_str(l);
                    out.push('\n');
                }
                Op::Delete(l) => {
                    out.push('-');
                    out.push_str(l);
                    out.push('\n');
                }
                Op::Insert(l) => {
                    out.push('+');
                    out.push_str(l);
                    out.push('\n');
                }
            }
        }
    }
    out
}
