use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

use ril_sema::iface::Interface;
use ril_source::span::{FileId, SourceFile};
use ril_syntax::lexer::{self, Kind, Token};
use ril_test::{Unit, VirtualPackage};

/// Lightweight token-stream check for a top-level `fn main` without constructing an AST.
fn has_top_level_main(source: &SourceFile, tokens: &[Token]) -> bool {
    ril_syntax::parser::infer_file_kind(source, tokens) == ril_syntax::parser::FileKind::Executable
}

/// Lightweight token-stream scanner collecting module `use a/b/c` import paths without full parsing.
fn scan_use_imports(source: &SourceFile, tokens: &[Token]) -> Vec<Vec<String>> {
    let mut out = Vec::new();
    let mut i = 0;
    while let Some(tok) = tokens.get(i) {
        if tok.text(source) == "use" {
            let mut j = i + 1;
            // Collect `use a/b/c` import paths (`/` immediately after the first segment).
            let mut parts = Vec::new();
            if let Some(first) = tokens.get(j)
                && matches!(first.kind, Kind::Word(_))
            {
                let first_text = first.text(source);
                if tokens.get(j + 1).is_some_and(|t| t.text(source) == "/") {
                    parts.push(first_text.to_owned());
                    j += 1;
                    while tokens.get(j).is_some_and(|t| t.text(source) == "/") {
                        j += 1;
                        if let Some(seg) = tokens.get(j)
                            && matches!(seg.kind, Kind::Word(_))
                        {
                            parts.push(seg.text(source).to_owned());
                            j += 1;
                        } else {
                            break;
                        }
                    }
                    if parts.len() >= 2 {
                        out.push(parts);
                    }
                    i = j;
                    continue;
                }
            }
        }
        i += 1;
    }
    out
}

pub fn infer_unit(path: &Path) -> Unit {
    let target = if path.is_dir() {
        fs::read_to_string(path.join("ril.toml"))
            .ok()
            .and_then(|text| parse_manifest(&text).ok())
            .and_then(|m| m.entry)
            .map_or_else(|| path.join("src/main.ril"), |entry| path.join(entry))
    } else {
        path.to_owned()
    };
    let main = (|| {
        let bytes = fs::read(&target).ok()?;
        let source =
            SourceFile::from_bytes(FileId::from_path(&target), target.clone(), &bytes).ok()?;
        let tokens = lexer::lex(&source).ok()?;
        Some(has_top_level_main(&source, &tokens))
    })();
    if main == Some(true) {
        Unit::Bin
    } else {
        Unit::Lib
    }
}

/// Sparse `[lint.options]` overlay recorded from a single `ril.toml` so child
/// manifests only override options they explicitly specify.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct LintOptionsOverlay {
    pub max_args: Option<usize>,
    pub max_nesting: Option<usize>,
    pub max_lines: Option<usize>,
    pub proof_placement: Option<ril_lint::ProofPlacement>,
}

impl LintOptionsOverlay {
    pub fn apply_to(&self, target: &mut ril_lint::LintOptions) {
        if let Some(v) = self.max_args {
            target.max_args = v;
        }
        if let Some(v) = self.max_nesting {
            target.max_nesting = v;
        }
        if let Some(v) = self.max_lines {
            target.max_lines = v;
        }
        if let Some(v) = self.proof_placement {
            target.proof_placement = v;
        }
    }
}

/// `[targets]` discovery settings from a `ril.toml` manifest, shared by `lint`, `fmt`, `fix`, and `check`.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ProjectTargets {
    pub paths: Option<Vec<PathBuf>>,
    pub exclude: Vec<PathBuf>,
}

/// Parsed subset of a `ril.toml` package or repository manifest.
#[derive(Clone, Debug, Default)]
pub struct PackageManifest {
    pub has_package_section: bool,
    pub is_stdlib: bool,
    pub name: Option<String>,
    pub entry: Option<PathBuf>,
    pub dependencies: BTreeMap<String, PathBuf>,
    pub lint: ril_lint::LintConfig,
    pub lint_options: LintOptionsOverlay,
    pub targets: ProjectTargets,
}

impl PackageManifest {
    pub fn is_package(&self) -> bool {
        self.has_package_section || self.name.is_some() || self.entry.is_some()
    }

    pub fn apply_lint_to(&self, target: &mut ril_lint::LintConfig) {
        for (&cat, &level) in &self.lint.categories {
            target.categories.insert(cat, level);
        }
        for (rule, &level) in &self.lint.rules {
            target.rules.insert(rule.clone(), level);
        }
        self.lint_options.apply_to(&mut target.options);
    }
}

fn strip_toml_comment(raw: &str) -> &str {
    let mut in_double = false;
    let mut in_single = false;
    let mut escaped = false;
    for (idx, ch) in raw.char_indices() {
        if in_double {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_double = false;
            }
        } else if in_single {
            if ch == '\'' {
                in_single = false;
            }
        } else {
            match ch {
                '"' => in_double = true,
                '\'' => in_single = true,
                '#' => return raw.get(..idx).unwrap_or(raw),
                _ => {}
            }
        }
    }
    raw
}

fn unquote_toml_string(raw: &str) -> Option<String> {
    let trimmed = raw.trim();
    if let Some(inner) = trimmed.strip_prefix('"').and_then(|s| s.strip_suffix('"')) {
        let mut out = String::with_capacity(inner.len());
        let mut chars = inner.chars();
        while let Some(ch) = chars.next() {
            if ch == '\\' {
                match chars.next()? {
                    '"' => out.push('"'),
                    '\\' => out.push('\\'),
                    'n' => out.push('\n'),
                    'r' => out.push('\r'),
                    't' => out.push('\t'),
                    other => {
                        out.push('\\');
                        out.push(other);
                    }
                }
            } else {
                out.push(ch);
            }
        }
        Some(out)
    } else {
        trimmed
            .strip_prefix('\'')
            .and_then(|s| s.strip_suffix('\''))
            .map(str::to_owned)
    }
}

fn bracket_depth_delta(line: &str) -> isize {
    let mut in_double = false;
    let mut in_single = false;
    let mut escaped = false;
    let mut delta = 0isize;
    for ch in line.chars() {
        if in_double {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_double = false;
            }
        } else if in_single {
            if ch == '\'' {
                in_single = false;
            }
        } else {
            match ch {
                '"' => in_double = true,
                '\'' => in_single = true,
                '[' => delta += 1,
                ']' => delta -= 1,
                _ => {}
            }
        }
    }
    delta
}

fn parse_toml_string_array(raw: &str, line_no: usize, key: &str) -> Result<Vec<PathBuf>, String> {
    let trimmed = raw.trim();
    let Some(inner) = trimmed.strip_prefix('[').and_then(|s| s.strip_suffix(']')) else {
        return Err(format!(
            "ril.toml:{line_no}: expected string array `[...]` for `{key}`"
        ));
    };
    let mut items = Vec::new();
    let bytes = inner.as_bytes();
    let mut i = 0usize;
    let skip_ws = |idx: &mut usize| {
        while bytes.get(*idx).is_some_and(u8::is_ascii_whitespace) {
            *idx += 1;
        }
    };
    skip_ws(&mut i);
    while let Some(&quote) = bytes.get(i) {
        let start = i;
        if quote != b'"' && quote != b'\'' {
            return Err(format!(
                "ril.toml:{line_no}: expected quoted string element in `{key}` array"
            ));
        }
        i += 1;
        let mut escaped = false;
        let mut closed = false;
        while let Some(&b) = bytes.get(i) {
            if quote == b'"' {
                if escaped {
                    escaped = false;
                } else if b == b'\\' {
                    escaped = true;
                } else if b == b'"' {
                    i += 1;
                    closed = true;
                    break;
                }
            } else if b == b'\'' {
                i += 1;
                closed = true;
                break;
            }
            i += 1;
        }
        if !closed {
            return Err(format!(
                "ril.toml:{line_no}: unterminated string in `{key}` array"
            ));
        }
        let token = inner
            .get(start..i)
            .ok_or_else(|| format!("ril.toml:{line_no}: invalid string slice in `{key}` array"))?;
        let val = unquote_toml_string(token).ok_or_else(|| {
            format!("ril.toml:{line_no}: invalid string literal `{token}` in `{key}`")
        })?;
        items.push(PathBuf::from(val));
        skip_ws(&mut i);
        if let Some(&next) = bytes.get(i) {
            if next == b',' {
                i += 1;
                skip_ws(&mut i);
            } else {
                return Err(format!(
                    "ril.toml:{line_no}: expected `,` between elements in `{key}` array"
                ));
            }
        }
    }
    Ok(items)
}

/// Parse a `ril.toml` manifest (`[package]`, `[dependencies]`, `[targets]`, `[lint]`, `[lint.options]`).
pub fn parse_manifest(text: &str) -> Result<PackageManifest, String> {
    let mut manifest = PackageManifest::default();
    let mut section = String::new();
    let mut pending: Option<(usize, String)> = None;
    let mut bracket_depth = 0isize;

    let mut logical_entries: Vec<(usize, String)> = Vec::new();
    for (idx, raw_line) in text.lines().enumerate() {
        let line_no = idx + 1;
        let line = strip_toml_comment(raw_line).trim();
        if line.is_empty() {
            continue;
        }
        if let Some((start_line, mut buf)) = pending.take() {
            buf.push(' ');
            buf.push_str(line);
            bracket_depth += bracket_depth_delta(line);
            if bracket_depth < 0 {
                return Err(format!("ril.toml:{line_no}: unexpected `]`"));
            }
            if bracket_depth == 0 {
                logical_entries.push((start_line, buf));
            } else {
                pending = Some((start_line, buf));
            }
            continue;
        }
        if line.starts_with('[') && line.ends_with(']') && !line.contains('=') {
            logical_entries.push((line_no, line.to_owned()));
            continue;
        }
        let delta = bracket_depth_delta(line);
        if delta < 0 {
            return Err(format!("ril.toml:{line_no}: unexpected `]`"));
        }
        if delta > 0 {
            bracket_depth = delta;
            pending = Some((line_no, line.to_owned()));
        } else {
            logical_entries.push((line_no, line.to_owned()));
        }
    }
    if let Some((start_line, _)) = pending {
        return Err(format!("ril.toml:{start_line}: unclosed `[` array"));
    }

    for (line_no, line) in logical_entries {
        if let Some(header) = line.strip_prefix('[').and_then(|s| s.strip_suffix(']'))
            && !line.contains('=')
        {
            section = header.trim().to_owned();
            if section == "package" {
                manifest.has_package_section = true;
            } else if section.starts_with("lint.") && section != "lint.options" {
                return Err(format!(
                    "ril.toml:{line_no}: unknown lint section `[{section}]`"
                ));
            }
            continue;
        }
        let Some((key, value)) = line.split_once('=') else {
            return Err(format!("ril.toml:{line_no}: expected `key = value`"));
        };
        let key = key.trim();
        let value = value.trim();
        match section.as_str() {
            "package" => match key {
                "name" => {
                    manifest.name = Some(unquote_toml_string(value).ok_or_else(|| {
                        format!("ril.toml:{line_no}: expected string for `name`")
                    })?);
                }
                "entry" => {
                    manifest.entry = Some(PathBuf::from(unquote_toml_string(value).ok_or_else(
                        || format!("ril.toml:{line_no}: expected string for `entry`"),
                    )?));
                }
                "stdlib" => match value {
                    "true" => manifest.is_stdlib = true,
                    "false" => manifest.is_stdlib = false,
                    _ => {
                        return Err(format!(
                            "ril.toml:{line_no}: expected boolean (`true` or `false`) for `package.stdlib`"
                        ));
                    }
                },
                _ => {}
            },
            "dependencies" => {
                let dep_path = if let Some(s) = unquote_toml_string(value) {
                    s
                } else if let Some(inner) =
                    value.strip_prefix('{').and_then(|s| s.strip_suffix('}'))
                {
                    let mut found = None;
                    for pair in inner.split(',') {
                        if let Some((k, v)) = pair.split_once('=')
                            && k.trim() == "path"
                        {
                            found = unquote_toml_string(v);
                        }
                    }
                    found.ok_or_else(|| {
                        format!("ril.toml:{line_no}: dependency `{key}` requires `path = \"...\"`")
                    })?
                } else {
                    return Err(format!("ril.toml:{line_no}: invalid dependency `{key}`"));
                };
                manifest
                    .dependencies
                    .insert(key.to_owned(), PathBuf::from(dep_path));
            }
            "lint" => {
                let level_str = unquote_toml_string(value).ok_or_else(|| {
                    format!(
                        "ril.toml:{line_no}: expected string level (\"allow\"|\"warn\"|\"deny\") for `{key}`"
                    )
                })?;
                manifest
                    .lint
                    .insert_manifest_entry(key, &level_str)
                    .map_err(|e| format!("ril.toml:{line_no}: {e}"))?;
            }
            "lint.options" => match key {
                "max_args" | "max_nesting" | "max_lines" => {
                    let num = value.parse::<usize>().map_err(|_| {
                        format!(
                            "ril.toml:{line_no}: expected non-negative integer for `lint.options.{key}`"
                        )
                    })?;
                    match key {
                        "max_args" => {
                            manifest.lint.options.max_args = num;
                            manifest.lint_options.max_args = Some(num);
                        }
                        "max_nesting" => {
                            manifest.lint.options.max_nesting = num;
                            manifest.lint_options.max_nesting = Some(num);
                        }
                        "max_lines" => {
                            manifest.lint.options.max_lines = num;
                            manifest.lint_options.max_lines = Some(num);
                        }
                        _ => {}
                    }
                }
                "proof_placement" => {
                    let mode_str = unquote_toml_string(value).ok_or_else(|| {
                        format!(
                            "ril.toml:{line_no}: expected string (\"signature\"|\"where_multi\"|\"any\") for `lint.options.proof_placement`"
                        )
                    })?;
                    let parsed = mode_str
                        .parse::<ril_lint::ProofPlacement>()
                        .map_err(|()| {
                            format!(
                                "ril.toml:{line_no}: invalid `lint.options.proof_placement` `{mode_str}` (expected `signature`, `where_multi`, or `any`)"
                            )
                        })?;
                    manifest.lint.options.proof_placement = parsed;
                    manifest.lint_options.proof_placement = Some(parsed);
                }
                _ => {
                    return Err(format!("ril.toml:{line_no}: unknown lint option `{key}`"));
                }
            },
            "targets" => match key {
                "paths" => {
                    manifest.targets.paths =
                        Some(parse_toml_string_array(value, line_no, "targets.paths")?);
                }
                "exclude" => {
                    manifest.targets.exclude =
                        parse_toml_string_array(value, line_no, "targets.exclude")?;
                }
                _ => {
                    return Err(format!(
                        "ril.toml:{line_no}: unknown targets key `{key}` (expected `paths` or `exclude`)"
                    ));
                }
            },
            _ => {}
        }
    }
    Ok(manifest)
}

fn canonicalize_existing_prefix(path: &Path) -> PathBuf {
    let abs = if path.is_absolute() {
        path.to_path_buf()
    } else if let Ok(cwd) = std::env::current_dir() {
        cwd.join(path)
    } else {
        path.to_path_buf()
    };
    if let Ok(canon) = abs.canonicalize() {
        return canon;
    }
    let mut suffix = Vec::new();
    let mut cur = abs.as_path();
    while let Some(parent) = cur.parent() {
        if let Some(name) = cur.file_name() {
            suffix.push(name.to_os_string());
        }
        if let Ok(mut canon) = parent.canonicalize() {
            for part in suffix.into_iter().rev() {
                canon.push(part);
            }
            return canon;
        }
        cur = parent;
    }
    abs
}

fn start_dir_for(path: &Path) -> PathBuf {
    let canon = canonicalize_existing_prefix(path);
    if canon.is_dir() {
        canon
    } else {
        canon.parent().map_or(canon.clone(), Path::to_path_buf)
    }
}

/// Collects enclosing `ril.toml` manifests from outermost to innermost (stopping at a `.git` root).
fn collect_enclosing_manifests(path: &Path) -> Result<Vec<(PathBuf, PackageManifest)>, String> {
    let start = start_dir_for(path);
    let mut found = Vec::new();
    for dir in start.ancestors() {
        let candidate = dir.join("ril.toml");
        if candidate.is_file() {
            let text = fs::read_to_string(&candidate)
                .map_err(|e| format!("{}: {e}", candidate.display()))?;
            let manifest =
                parse_manifest(&text).map_err(|e| format!("{}: {e}", candidate.display()))?;
            found.push((dir.to_owned(), manifest));
        }
        if dir.join(".git").exists() {
            break;
        }
    }
    found.reverse();
    Ok(found)
}

/// Resolves the effective `LintConfig` for `path` by layering enclosing `ril.toml` manifests
/// from outermost (e.g., repository root) to innermost (e.g., package root).
pub fn resolve_lint_config_for(path: &Path) -> Result<ril_lint::LintConfig, String> {
    let mut cfg = ril_lint::LintConfig::default();
    for (_, manifest) in collect_enclosing_manifests(path)? {
        manifest.apply_lint_to(&mut cfg);
    }
    Ok(cfg)
}

/// Finds the manifest governing zero-argument target commands (`lint`, `fmt`, `fix`, `check`)
/// from `start`: walks upward from `start` and returns the nearest enclosing `ril.toml`
/// that either declares `[targets].paths` or defines a `[package]`.
pub fn find_targets_manifest(start: &Path) -> Result<Option<(PathBuf, PackageManifest)>, String> {
    let manifests = collect_enclosing_manifests(start)?;
    Ok(manifests
        .into_iter()
        .rev()
        .find(|(_, m)| m.targets.paths.is_some() || m.is_package()))
}

/// Locates and parses the nearest enclosing `ril.toml` manifest for `path`.
pub fn find_manifest_for(path: &Path) -> Option<(PathBuf, PackageManifest)> {
    let start = start_dir_for(path);
    find_manifest(&start)
}

fn find_manifest(start: &Path) -> Option<(PathBuf, PackageManifest)> {
    for dir in start.ancestors() {
        let candidate = dir.join("ril.toml");
        if candidate.is_file() {
            let text = fs::read_to_string(&candidate).ok()?;
            let manifest = parse_manifest(&text).ok()?;
            return Some((dir.to_owned(), manifest));
        }
        if dir.join(".git").exists() {
            break;
        }
    }
    None
}

fn find_package_manifest(start: &Path) -> Option<(PathBuf, PackageManifest)> {
    for dir in start.ancestors() {
        let candidate = dir.join("ril.toml");
        if candidate.is_file() {
            let text = fs::read_to_string(&candidate).ok()?;
            let manifest = parse_manifest(&text).ok()?;
            if manifest.is_package() {
                return Some((dir.to_owned(), manifest));
            }
        }
        if dir.join(".git").exists() {
            break;
        }
    }
    None
}

fn is_excluded(path: &Path, excludes: &[PathBuf]) -> bool {
    excludes.iter().any(|ex| path.starts_with(ex))
}

fn is_declaration_file(path: &Path) -> bool {
    path.file_name()
        .and_then(std::ffi::OsStr::to_str)
        .is_some_and(|n| n.ends_with(".d.ril"))
}

/// Expands configured or CLI-provided root paths into a deterministic, deduplicated
/// list of package directories and standalone `.ril` files.
pub fn discover_targets(roots: &[PathBuf], excludes: &[PathBuf]) -> Result<Vec<PathBuf>, String> {
    let canon_excludes: Vec<PathBuf> = excludes
        .iter()
        .map(|p| canonicalize_existing_prefix(p))
        .collect();
    let mut package_dirs: BTreeSet<PathBuf> = BTreeSet::new();
    let mut files: BTreeSet<PathBuf> = BTreeSet::new();
    let mut visited_dirs: BTreeSet<PathBuf> = BTreeSet::new();

    fn walk_dir(
        dir: &Path,
        excludes: &[PathBuf],
        visited_dirs: &mut BTreeSet<PathBuf>,
        package_dirs: &mut BTreeSet<PathBuf>,
        files: &mut BTreeSet<PathBuf>,
    ) -> Result<(), String> {
        let canon = dir
            .canonicalize()
            .map_err(|e| format!("{}: {e}", dir.display()))?;
        if is_excluded(&canon, excludes) || !visited_dirs.insert(canon.clone()) {
            return Ok(());
        }
        if is_stdlib_dir(&canon) {
            package_dirs.insert(canon);
            return Ok(());
        }
        let manifest_path = canon.join("ril.toml");
        if manifest_path.is_file() {
            let text = fs::read_to_string(&manifest_path)
                .map_err(|e| format!("{}: {e}", manifest_path.display()))?;
            let manifest =
                parse_manifest(&text).map_err(|e| format!("{}: {e}", manifest_path.display()))?;
            if manifest.is_package() {
                package_dirs.insert(canon);
                return Ok(());
            }
        }
        let mut children: Vec<PathBuf> = fs::read_dir(&canon)
            .map_err(|e| format!("{}: {e}", canon.display()))?
            .collect::<Result<Vec<_>, _>>()
            .map_err(|e| format!("{}: {e}", canon.display()))?
            .into_iter()
            .map(|e| e.path())
            .collect();
        children.sort();
        for child in children {
            if child.is_dir() {
                if child
                    .file_name()
                    .and_then(std::ffi::OsStr::to_str)
                    .is_some_and(ril_source::is_ignored_dir_name)
                {
                    continue;
                }
                walk_dir(&child, excludes, visited_dirs, package_dirs, files)?;
            } else if child.extension().is_some_and(|ext| ext == "ril")
                && !is_declaration_file(&child)
            {
                let canon_file = child
                    .canonicalize()
                    .map_err(|e| format!("{}: {e}", child.display()))?;
                if is_excluded(&canon_file, excludes) {
                    continue;
                }
                if let Ok(text) = fs::read_to_string(&canon_file)
                    && ril_syntax::directive::is_suite_file(&text)
                {
                    continue;
                }
                files.insert(canon_file);
            }
        }
        Ok(())
    }

    for root in roots {
        let canon = root
            .canonicalize()
            .map_err(|e| format!("{}: {e}", root.display()))?;
        if is_excluded(&canon, &canon_excludes) {
            continue;
        }
        if canon.is_dir() {
            walk_dir(
                &canon,
                &canon_excludes,
                &mut visited_dirs,
                &mut package_dirs,
                &mut files,
            )?;
        } else if canon.file_name().is_some_and(|n| n == "ril.toml") {
            let parent = canon
                .parent()
                .ok_or_else(|| format!("{}: ril.toml needs a parent directory", canon.display()))?;
            walk_dir(
                parent,
                &canon_excludes,
                &mut visited_dirs,
                &mut package_dirs,
                &mut files,
            )?;
        } else if !is_declaration_file(&canon) {
            files.insert(canon);
        }
    }

    // Drop any standalone file already covered by a discovered package root.
    let mut targets: Vec<PathBuf> = package_dirs.iter().cloned().collect();
    for file in files {
        if !package_dirs.iter().any(|pkg| file.starts_with(pkg)) {
            targets.push(file);
        }
    }
    targets.sort();
    Ok(targets)
}

/// Collects all `.ril` source files under `roots` (excluding `excludes`, ignored directories,
/// and symlink cycles) in deterministic sorted order. Used by `ril fmt`.
pub fn collect_ril_files_checked(
    roots: &[PathBuf],
    excludes: &[PathBuf],
) -> Result<Vec<PathBuf>, String> {
    let canon_excludes: Vec<PathBuf> = excludes
        .iter()
        .map(|p| canonicalize_existing_prefix(p))
        .collect();
    let mut visited_dirs: BTreeSet<PathBuf> = BTreeSet::new();
    let mut files: BTreeSet<PathBuf> = BTreeSet::new();

    fn walk(
        path: &Path,
        excludes: &[PathBuf],
        visited_dirs: &mut BTreeSet<PathBuf>,
        files: &mut BTreeSet<PathBuf>,
    ) -> Result<(), String> {
        let canon = path
            .canonicalize()
            .map_err(|e| format!("{}: {e}", path.display()))?;
        if is_excluded(&canon, excludes) {
            return Ok(());
        }
        if canon.is_dir() {
            if !visited_dirs.insert(canon.clone()) {
                return Ok(());
            }
            let mut children: Vec<PathBuf> = fs::read_dir(&canon)
                .map_err(|e| format!("{}: {e}", canon.display()))?
                .collect::<Result<Vec<_>, _>>()
                .map_err(|e| format!("{}: {e}", canon.display()))?
                .into_iter()
                .map(|e| e.path())
                .collect();
            children.sort();
            for child in children {
                if child.is_dir()
                    && child
                        .file_name()
                        .and_then(std::ffi::OsStr::to_str)
                        .is_some_and(ril_source::is_ignored_dir_name)
                {
                    continue;
                }
                walk(&child, excludes, visited_dirs, files)?;
            }
        } else if canon.extension().is_some_and(|ext| ext == "ril") {
            files.insert(canon);
        }
        Ok(())
    }

    for root in roots {
        walk(root, &canon_excludes, &mut visited_dirs, &mut files)?;
    }
    Ok(files.into_iter().collect())
}

fn resolve_dep_root(base_dir: &Path, raw: &Path) -> PathBuf {
    let joined = base_dir.join(raw);
    let resolved = joined.canonicalize().unwrap_or(joined);
    let pkg_sub = resolved.join("pkg");
    if pkg_sub.is_dir() {
        return pkg_sub;
    }
    let src_sub = resolved.join("src");
    if src_sub.is_dir() {
        return src_sub;
    }
    resolved
}

fn check_manifest_cycles(root_dir: &Path, root_manifest: &PackageManifest) -> Result<(), String> {
    fn dfs(
        dir: &Path,
        manifest: &PackageManifest,
        visiting: &mut Vec<PathBuf>,
        visited: &mut BTreeSet<PathBuf>,
    ) -> Result<(), String> {
        let canonical = dir.canonicalize().unwrap_or_else(|_| dir.to_path_buf());
        visiting.push(canonical.clone());
        for (dep_name, dep_path) in &manifest.dependencies {
            let joined = dir.join(dep_path);
            let dep_dir = joined.canonicalize().unwrap_or(joined);
            if visiting.contains(&dep_dir) {
                return Err(format!(
                    "cyclic package dependency in ril.toml involving `{dep_name}` ({})",
                    dep_dir.display()
                ));
            }
            if !visited.contains(&dep_dir) {
                let toml_path = dep_dir.join("ril.toml");
                if toml_path.is_file() {
                    let text = fs::read_to_string(&toml_path)
                        .map_err(|err| format!("{}: {err}", toml_path.display()))?;
                    let dep_manifest = parse_manifest(&text)?;
                    dfs(&dep_dir, &dep_manifest, visiting, visited)?;
                }
            }
        }
        visiting.pop();
        visited.insert(canonical);
        Ok(())
    }

    let mut visiting = Vec::new();
    let mut visited = BTreeSet::new();
    dfs(root_dir, root_manifest, &mut visiting, &mut visited)
}

/// Reports whether `dir` is a Ril standard-library package directory
/// (contains `prelude.ril` and a `ril.toml` declaring `stdlib = true` under `[package]`).
pub fn is_stdlib_dir(dir: &Path) -> bool {
    if !dir.join("prelude.ril").is_file() {
        return false;
    }
    fs::read_to_string(dir.join("ril.toml"))
        .ok()
        .and_then(|text| parse_manifest(&text).ok())
        .is_some_and(|m| m.is_stdlib)
}

/// Detects whether `fs_path` is a Ril standard-library module file (`<std_dir>/<stem>.ril`),
/// returning `(std_dir, stem)`.
pub fn detect_stdlib_file(fs_path: &Path) -> Option<(PathBuf, &'static str)> {
    let stem_raw = fs_path.file_name()?.to_str()?.strip_suffix(".ril")?;
    let (stem, _) = ril_hir::stdlib_module_specs().find(|&(s, _)| s == stem_raw)?;
    let parent = fs_path.parent()?;
    is_stdlib_dir(parent).then(|| (parent.to_path_buf(), stem))
}

fn load_stdlib_package(
    std_dir: &Path,
    single_stem: Option<&str>,
) -> Result<(VirtualPackage, BTreeMap<PathBuf, PathBuf>), String> {
    let mut package = VirtualPackage::new(Unit::Lib);
    let mut disk_paths = BTreeMap::new();
    if let Some(stem) = single_stem {
        let logical = PathBuf::from(format!("ril/std/{stem}.ril"));
        let disk = std_dir.join(format!("{stem}.ril"));
        let data = fs::read(&disk).map_err(|err| format!("{}: {err}", disk.display()))?;
        package.entry = logical.clone();
        package.insert(logical.clone(), data);
        disk_paths.insert(logical, disk);
        return Ok((package, disk_paths));
    }
    package.entry = PathBuf::from("ril/std/prelude.ril");
    for (stem, _) in ril_hir::stdlib_module_specs() {
        let disk = std_dir.join(format!("{stem}.ril"));
        let data = fs::read(&disk).map_err(|err| format!("{}: {err}", disk.display()))?;
        let logical = PathBuf::from(format!("ril/std/{stem}.ril"));
        package.insert(logical.clone(), data);
        disk_paths.insert(logical, disk);
    }
    Ok((package, disk_paths))
}

pub fn load_package(entry: &Path, unit: Unit) -> Result<VirtualPackage, String> {
    load_package_with_paths(entry, unit).map(|(pkg, _)| pkg)
}

pub fn load_package_with_paths(
    entry: &Path,
    unit: Unit,
) -> Result<(VirtualPackage, BTreeMap<PathBuf, PathBuf>), String> {
    let mut entry = entry
        .canonicalize()
        .map_err(|err| format!("{}: {err}", entry.display()))?;
    if entry.is_dir() && is_stdlib_dir(&entry) {
        return load_stdlib_package(&entry, None);
    }
    if entry.file_name().is_some_and(|name| name == "ril.toml")
        && let Some(parent) = entry.parent()
        && is_stdlib_dir(parent)
    {
        return load_stdlib_package(parent, None);
    }
    if entry.extension().is_some_and(|ext| ext == "ril")
        && let Some(parent) = entry.parent()
        && is_stdlib_dir(parent)
        && let Some(stem) = entry.file_stem().and_then(std::ffi::OsStr::to_str)
        && ril_hir::stdlib_module_specs().any(|(s, _)| s == stem)
    {
        return load_stdlib_package(parent, Some(stem));
    }
    let mut manifest_info: Option<(PathBuf, PackageManifest)> = None;
    if entry.is_dir() {
        let toml_path = entry.join("ril.toml");
        let text = fs::read_to_string(&toml_path)
            .map_err(|err| format!("{}: {err}", toml_path.display()))?;
        let manifest = parse_manifest(&text)?;
        if !manifest.is_package() {
            return Err(format!(
                "{}: ril.toml has no `[package]` section (cannot load as a single package)",
                toml_path.display()
            ));
        }
        let rel = manifest
            .entry
            .clone()
            .unwrap_or_else(|| PathBuf::from("src/main.ril"));
        let dir = entry;
        entry = dir
            .join(&rel)
            .canonicalize()
            .map_err(|err| format!("{}: {err}", dir.join(&rel).display()))?;
        manifest_info = Some((dir, manifest));
    } else if entry.file_name().is_some_and(|name| name == "ril.toml") {
        let dir = entry
            .parent()
            .ok_or("ril.toml needs a parent directory")?
            .to_owned();
        let text =
            fs::read_to_string(&entry).map_err(|err| format!("{}: {err}", entry.display()))?;
        let manifest = parse_manifest(&text)?;
        if !manifest.is_package() {
            return Err(format!(
                "{}: ril.toml has no `[package]` section (cannot load as a single package)",
                entry.display()
            ));
        }
        let rel = manifest
            .entry
            .clone()
            .unwrap_or_else(|| PathBuf::from("src/main.ril"));
        entry = dir
            .join(&rel)
            .canonicalize()
            .map_err(|err| format!("{}: {err}", dir.join(&rel).display()))?;
        manifest_info = Some((dir, manifest));
    } else if let Some(parent) = entry.parent() {
        manifest_info = find_package_manifest(parent);
    }

    let package_dir: PathBuf = entry
        .ancestors()
        .skip(1)
        .find(|parent| parent.file_name().is_some_and(|name| name == "pkg"))
        .map(Path::to_path_buf)
        .or_else(|| {
            manifest_info.as_ref().and_then(|(dir, _)| {
                let src = dir.join("src");
                entry.starts_with(&src).then_some(src)
            })
        })
        .or_else(|| entry.parent().map(Path::to_path_buf))
        .ok_or("source path needs a parent directory")?;
    let local = entry
        .strip_prefix(&package_dir)
        .map_err(|err| err.to_string())?;
    let mut package = VirtualPackage::new(unit);
    package.entry = Path::new("pkg").join(local);
    let mut mounts = BTreeMap::from([("pkg".to_owned(), package_dir.clone())]);
    if let Some((manifest_dir, manifest)) = &manifest_info {
        check_manifest_cycles(manifest_dir, manifest)?;
        for (dep_name, dep_path) in &manifest.dependencies {
            mounts.insert(dep_name.clone(), resolve_dep_root(manifest_dir, dep_path));
        }
    }
    let mut bundled = BTreeMap::new();
    let parent = package_dir.parent().unwrap_or(&package_dir).to_owned();
    let mut pending = vec![(package.entry.clone(), entry)];
    let mut visited = BTreeSet::new();
    let mut disk_paths = BTreeMap::new();
    while let Some((path, source_path)) = pending.pop() {
        if !visited.insert(path.clone()) {
            continue;
        }
        disk_paths.insert(path.clone(), source_path.clone());
        let data =
            fs::read(&source_path).map_err(|err| format!("{}: {err}", source_path.display()))?;
        let mut module = path.clone();
        let current_mount = path
            .iter()
            .next()
            .and_then(std::ffi::OsStr::to_str)
            .unwrap_or("pkg");
        let interface = if path
            .extension()
            .is_some_and(|extension| extension == "rili")
        {
            module.set_extension("ril");
            let interface = Interface::decode(&data)
                .map_err(|error| format!("{}: {error}", source_path.display()))?;
            for name in interface.modules.keys() {
                let Ok(relative) = Path::new(name).strip_prefix("pkg") else {
                    continue;
                };
                let mut logical = Path::new(current_mount).join(relative);
                logical.set_extension("rili");
                bundled
                    .entry(logical)
                    .or_insert_with(|| source_path.clone());
            }
            Some(interface)
        } else {
            None
        };
        let declaration = if let Some(interface) = &interface {
            interface
                .module(&module)
                .ok_or_else(|| {
                    format!(
                        "{}: no declarations for {}",
                        source_path.display(),
                        module.display()
                    )
                })?
                .1
                .as_bytes()
        } else {
            &data
        };
        if let Ok(src) = SourceFile::from_bytes(FileId::from_path(&module), module, declaration) {
            let lexed = lexer::lex_with_recovery(&src);
            let imports = scan_use_imports(&src, &lexed.tokens);
            for parts in imports {
                let Some(anchor) = parts.first() else {
                    continue;
                };
                let anchor = if anchor == "pkg" {
                    current_mount
                } else {
                    anchor
                };
                let mount = mounts
                    .entry(anchor.to_owned())
                    .or_insert_with(|| parent.join(anchor));
                let tail: PathBuf = parts.iter().skip(1).collect();
                let mut source_available = false;
                for extension in ["ril", "d.ril"] {
                    let mut candidate = mount.join(&tail);
                    candidate.set_extension(extension);
                    if candidate.is_file() {
                        source_available = true;
                        let mut vpath = Path::new(anchor).join(&tail);
                        vpath.set_extension(extension);
                        pending.push((vpath, candidate));
                    }
                }
                if !source_available {
                    let mut candidate = mount.join(&tail);
                    candidate.set_extension("rili");
                    let mut vpath = Path::new(anchor).join(&tail);
                    vpath.set_extension("rili");
                    if candidate.is_file() {
                        pending.push((vpath, candidate));
                    } else if let Some(artifact) = bundled.get(&vpath) {
                        pending.push((vpath, artifact.clone()));
                    }
                }
            }
        }
        package.insert(path, data);
    }
    Ok((package, disk_paths))
}

#[cfg(test)]
mod tests {
    use std::{fs, path::PathBuf};

    use super::{discover_targets, parse_manifest, resolve_lint_config_for};

    #[test]
    fn parse_manifest_supports_proof_placement_options() {
        let m = parse_manifest(
            "[package]\nname = \"demo\"\n[lint.options]\nmax_args = 5\nproof_placement = \"where_multi\"\n",
        )
        .expect("valid manifest");
        assert!(m.is_package());
        assert_eq!(m.lint.options.max_args, 5);
        assert_eq!(
            m.lint.options.proof_placement,
            ril_lint::ProofPlacement::WhereMulti
        );

        let m_any =
            parse_manifest("[lint.options]\nproof_placement = \"any\"\n").expect("valid any mode");
        assert!(!m_any.is_package());
        assert_eq!(
            m_any.lint.options.proof_placement,
            ril_lint::ProofPlacement::Any
        );

        let err = parse_manifest("[lint.options]\nproof_placement = \"bogus\"\n")
            .expect_err("invalid mode should fail");
        assert!(err.contains("proof_placement"), "got: {err}");
    }

    #[test]
    fn parse_manifest_supports_multiline_targets_and_rejects_typos() {
        let m = parse_manifest(
            "# root config\n[targets]\npaths = [\n  \"std\", # stdlib\n  \"examples\",\n]\nexclude = [\"tests\"]\n",
        )
        .expect("valid multiline array");
        assert!(!m.is_package());
        assert_eq!(
            m.targets.paths,
            Some(vec![PathBuf::from("std"), PathBuf::from("examples")])
        );
        assert_eq!(m.targets.exclude, vec![PathBuf::from("tests")]);

        let std_m = parse_manifest("[package]\nname = \"std\"\nstdlib = true\n")
            .expect("valid stdlib manifest");
        assert!(std_m.is_package());
        assert!(std_m.is_stdlib);

        let err_sec = parse_manifest("[lint.target]\npaths = [\"std\"]\n")
            .expect_err("typo section should fail");
        assert!(err_sec.contains("unknown lint section"), "got: {err_sec}");

        let err_key = parse_manifest("[targets]\ninclude = [\"std\"]\n")
            .expect_err("unknown key should fail");
        assert!(err_key.contains("unknown targets key"), "got: {err_key}");

        let err_unclosed = parse_manifest("[targets]\npaths = [\"std\"\n")
            .expect_err("unclosed array should fail");
        assert!(err_unclosed.contains("unclosed"), "got: {err_unclosed}");
    }

    #[test]
    fn resolve_lint_config_layers_outer_to_inner_and_discovers_packages() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let root = tmp.path();
        fs::create_dir_all(root.join(".git")).unwrap();
        fs::write(
            root.join("ril.toml"),
            concat!(
                "[lint]\n",
                "unused_binding = \"deny\"\n",
                "needless_return = \"deny\"\n",
                "[lint.options]\n",
                "max_args = 4\n",
                "proof_placement = \"where_multi\"\n",
                "[targets]\n",
                "paths = [\"packages\"]\n",
            ),
        )
        .unwrap();
        let pkg_a = root.join("packages/app");
        fs::create_dir_all(pkg_a.join("src")).unwrap();
        fs::write(
            pkg_a.join("ril.toml"),
            concat!(
                "[package]\n",
                "name = \"app\"\n",
                "[lint]\n",
                "needless_return = \"allow\"\n",
                "[lint.options]\n",
                "max_args = 9\n",
            ),
        )
        .unwrap();
        fs::write(pkg_a.join("src/main.ril"), "fn main() -> () {}\n").unwrap();
        fs::write(pkg_a.join("src/helper.ril"), "pub fn h() -> int { 1 }\n").unwrap();

        let layered = resolve_lint_config_for(&pkg_a.join("src/main.ril")).expect("layered cfg");
        assert_eq!(
            layered.rules.get("unused_binding"),
            Some(&ril_lint::LintLevel::Deny)
        );
        assert_eq!(
            layered.rules.get("needless_return"),
            Some(&ril_lint::LintLevel::Allow)
        );
        assert_eq!(layered.options.max_args, 9);
        assert_eq!(
            layered.options.proof_placement,
            ril_lint::ProofPlacement::WhereMulti
        );

        // Discovery stops at package root (`packages/app`) and deduplicates overlapping roots.
        let discovered = discover_targets(
            &[
                root.join("packages"),
                pkg_a.clone(),
                pkg_a.join("src/main.ril"),
            ],
            &[],
        )
        .expect("discover");
        assert_eq!(discovered, vec![pkg_a.canonicalize().unwrap()]);
    }
}
