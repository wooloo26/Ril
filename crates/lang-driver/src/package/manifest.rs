use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

use super::toml_lite;

/// Sparse `[lint.options]` overlay recorded from a single `ril.toml` so child
/// manifests only override options they explicitly specify.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct LintOptionsOverlay {
    pub max_args: Option<usize>,
    pub max_nesting: Option<usize>,
    pub max_lines: Option<usize>,
    pub max_effects: Option<usize>,
    pub max_match_arm_lines: Option<usize>,
    pub max_cognitive_complexity: Option<usize>,
    pub max_up_captures: Option<usize>,
    pub proof_placement: Option<lang_lint::ProofPlacement>,
}

impl LintOptionsOverlay {
    pub fn apply_to(&self, target: &mut lang_lint::LintOptions) {
        if let Some(v) = self.max_args {
            target.max_args = v;
        }
        if let Some(v) = self.max_nesting {
            target.max_nesting = v;
        }
        if let Some(v) = self.max_lines {
            target.max_lines = v;
        }
        if let Some(v) = self.max_effects {
            target.max_effects = v;
        }
        if let Some(v) = self.max_match_arm_lines {
            target.max_match_arm_lines = v;
        }
        if let Some(v) = self.max_cognitive_complexity {
            target.max_cognitive_complexity = v;
        }
        if let Some(v) = self.max_up_captures {
            target.max_up_captures = v;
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

/// Optional `[test]` runner defaults from a `ril.toml` manifest.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct TestManifestConfig {
    pub timeout_ms: Option<u64>,
    pub gc_stress: Option<bool>,
    pub backend: Option<String>,
}

/// Optional `[target."js/node"]` or `[target."js/browser"]` build settings in `ril.toml`.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct JsTargetConfig {
    pub out_dir: Option<PathBuf>,
    pub source_map: Option<bool>,
    pub emit_dts: Option<bool>,
    pub inline_runtime: Option<bool>,
}

/// Optional `[target.c]` build settings in `ril.toml`.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct CTargetConfig {
    pub out_dir: Option<PathBuf>,
    pub cc: Option<String>,
    pub cflags: Vec<String>,
    pub ldflags: Vec<String>,
    pub emit_bin: Option<bool>,
    pub emit_header: Option<bool>,
    pub inline_runtime: Option<bool>,
    pub freestanding: Option<bool>,
}

/// Parsed subset of a `ril.toml` package or repository manifest.
#[derive(Clone, Debug, Default)]
pub struct PackageManifest {
    pub has_package_section: bool,
    pub is_stdlib: bool,
    pub name: Option<String>,
    pub entry: Option<PathBuf>,
    pub target: Option<lang_source::target::CompileTarget>,
    pub runtime: Option<lang_source::target::RuntimeProfile>,
    pub js_targets: BTreeMap<String, JsTargetConfig>,
    pub c_target: Option<CTargetConfig>,
    pub dependencies: BTreeMap<String, PathBuf>,
    pub dev_dependencies: BTreeMap<String, PathBuf>,
    pub lint: lang_lint::LintConfig,
    pub lint_options: LintOptionsOverlay,
    pub targets: ProjectTargets,
    pub test: TestManifestConfig,
    pub resource_roots: Option<Vec<String>>,
}

impl PackageManifest {
    pub fn is_package(&self) -> bool {
        self.has_package_section || self.name.is_some() || self.entry.is_some()
    }

    pub fn apply_lint_to(&self, target: &mut lang_lint::LintConfig) {
        for (&cat, &level) in &self.lint.categories {
            target.categories.insert(cat, level);
        }
        for (rule, &level) in &self.lint.rules {
            target.rules.insert(rule.clone(), level);
        }
        self.lint_options.apply_to(&mut target.options);
    }
}

/// Parse a `ril.toml` manifest (`[package]`, `[dependencies]`, `[targets]`, `[lint]`, `[lint.options]`).
pub fn parse_manifest(text: &str) -> Result<PackageManifest, String> {
    let mut manifest = PackageManifest::default();
    let mut section = String::new();
    let logical_entries = toml_lite::collect_logical_entries(text)?;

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
                    manifest.name = Some(toml_lite::unquote_string(value).ok_or_else(|| {
                        format!("ril.toml:{line_no}: expected string for `name`")
                    })?);
                }
                "entry" => {
                    manifest.entry =
                        Some(PathBuf::from(toml_lite::unquote_string(value).ok_or_else(
                            || format!("ril.toml:{line_no}: expected string for `entry`"),
                        )?));
                }
                "target" => {
                    let raw = toml_lite::unquote_string(value).ok_or_else(|| {
                        format!("ril.toml:{line_no}: expected string for `package.target`")
                    })?;
                    let parsed = raw
                        .parse::<lang_source::target::CompileTarget>()
                        .map_err(|e| format!("ril.toml:{line_no}: {e}"))?;
                    manifest.target = Some(parsed);
                }
                "runtime" => {
                    let raw = toml_lite::unquote_string(value).ok_or_else(|| {
                        format!("ril.toml:{line_no}: expected string for `package.runtime`")
                    })?;
                    let parsed = raw
                        .parse::<lang_source::target::RuntimeProfile>()
                        .map_err(|e| format!("ril.toml:{line_no}: {e}"))?;
                    manifest.runtime = Some(parsed);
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
            "dependencies" | "dev-dependencies" => {
                if matches!(key, "std" | "pkg") {
                    return Err(format!(
                        "ril.toml:{line_no}: dependency name `{key}` is reserved"
                    ));
                }
                let dep_path = if let Some(s) = toml_lite::unquote_string(value) {
                    s
                } else if let Some(entries) = toml_lite::parse_inline_table(value) {
                    let mut found = None;
                    for (k, v) in entries {
                        if k == "path" {
                            found = toml_lite::unquote_string(v);
                        }
                    }
                    found.ok_or_else(|| {
                        format!("ril.toml:{line_no}: dependency `{key}` requires `path = \"...\"`")
                    })?
                } else {
                    return Err(format!("ril.toml:{line_no}: invalid dependency `{key}`"));
                };
                if section == "dev-dependencies" {
                    manifest
                        .dev_dependencies
                        .insert(key.to_owned(), PathBuf::from(dep_path));
                } else {
                    manifest
                        .dependencies
                        .insert(key.to_owned(), PathBuf::from(dep_path));
                }
            }
            "test" => match key {
                "timeout_ms" => {
                    let ms = toml_lite::parse_u64(value).map_err(|_| {
                        format!(
                            "ril.toml:{line_no}: expected positive integer for `test.timeout_ms`"
                        )
                    })?;
                    if ms == 0 {
                        return Err(format!(
                            "ril.toml:{line_no}: `test.timeout_ms` must be positive"
                        ));
                    }
                    manifest.test.timeout_ms = Some(ms);
                }
                "gc_stress" => match value {
                    "true" => manifest.test.gc_stress = Some(true),
                    "false" => manifest.test.gc_stress = Some(false),
                    _ => {
                        return Err(format!(
                            "ril.toml:{line_no}: expected boolean (`true` or `false`) for `test.gc_stress`"
                        ));
                    }
                },
                "backend" => {
                    let b = toml_lite::unquote_string(value).ok_or_else(|| {
                        format!("ril.toml:{line_no}: expected string (`jit` or `aot`) for `test.backend`")
                    })?;
                    if !matches!(b.as_str(), "jit" | "aot") {
                        return Err(format!(
                            "ril.toml:{line_no}: invalid `test.backend` `{b}` (expected `jit` or `aot`)"
                        ));
                    }
                    manifest.test.backend = Some(b);
                }
                _ => {
                    return Err(format!(
                        "ril.toml:{line_no}: unknown test key `{key}` (expected `timeout_ms`, `gc_stress`, or `backend`)"
                    ));
                }
            },
            "lint" => {
                let level_str = toml_lite::unquote_string(value).ok_or_else(|| {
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
                "max_args"
                | "max_nesting"
                | "max_lines"
                | "max_effects"
                | "max_match_arm_lines"
                | "max_cognitive_complexity"
                | "max_up_captures" => {
                    let num = toml_lite::parse_usize(value).map_err(|_| {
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
                        "max_effects" => {
                            manifest.lint.options.max_effects = num;
                            manifest.lint_options.max_effects = Some(num);
                        }
                        "max_match_arm_lines" => {
                            manifest.lint.options.max_match_arm_lines = num;
                            manifest.lint_options.max_match_arm_lines = Some(num);
                        }
                        "max_cognitive_complexity" => {
                            manifest.lint.options.max_cognitive_complexity = num;
                            manifest.lint_options.max_cognitive_complexity = Some(num);
                        }
                        "max_up_captures" => {
                            manifest.lint.options.max_up_captures = num;
                            manifest.lint_options.max_up_captures = Some(num);
                        }
                        _ => {}
                    }
                }
                "proof_placement" => {
                    let mode_str = toml_lite::unquote_string(value).ok_or_else(|| {
                        format!(
                            "ril.toml:{line_no}: expected string (\"signature\"|\"where_multi\"|\"any\") for `lint.options.proof_placement`"
                        )
                    })?;
                    let parsed = mode_str
                        .parse::<lang_lint::ProofPlacement>()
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
                    manifest.targets.paths = Some(
                        toml_lite::parse_string_array(value, line_no, "targets.paths")?
                            .into_iter()
                            .map(PathBuf::from)
                            .collect(),
                    );
                }
                "exclude" => {
                    manifest.targets.exclude =
                        toml_lite::parse_string_array(value, line_no, "targets.exclude")?
                            .into_iter()
                            .map(PathBuf::from)
                            .collect();
                }
                _ => {
                    return Err(format!(
                        "ril.toml:{line_no}: unknown targets key `{key}` (expected `paths` or `exclude`)"
                    ));
                }
            },
            "resources" => match key {
                "roots" => {
                    manifest.resource_roots = Some(toml_lite::parse_string_array(
                        value,
                        line_no,
                        "resources.roots",
                    )?);
                }
                _ => {
                    return Err(format!(
                        "ril.toml:{line_no}: unknown resources key `{key}` (expected `roots`)"
                    ));
                }
            },
            sec if sec.starts_with("target.") => {
                let raw_target = sec.trim_start_matches("target.").trim();
                let target_name =
                    toml_lite::unquote_string(raw_target).unwrap_or_else(|| raw_target.to_owned());
                if target_name == "c" {
                    let entry = manifest.c_target.get_or_insert_with(CTargetConfig::default);
                    match key {
                        "out_dir" | "outDir" => {
                            entry.out_dir =
                                Some(PathBuf::from(toml_lite::unquote_string(value).ok_or_else(
                                    || format!("ril.toml:{line_no}: expected string for `{key}`"),
                                )?));
                        }
                        "cc" => {
                            entry.cc = Some(toml_lite::unquote_string(value).ok_or_else(|| {
                                format!("ril.toml:{line_no}: expected string for `cc`")
                            })?);
                        }
                        "cflags" => {
                            entry.cflags =
                                toml_lite::parse_string_array(value, line_no, "target.c.cflags")?;
                        }
                        "ldflags" => {
                            entry.ldflags =
                                toml_lite::parse_string_array(value, line_no, "target.c.ldflags")?;
                        }
                        "emit_bin" | "emitBin" => match value {
                            "true" => entry.emit_bin = Some(true),
                            "false" => entry.emit_bin = Some(false),
                            _ => {
                                return Err(format!(
                                    "ril.toml:{line_no}: expected boolean for `{key}`"
                                ));
                            }
                        },
                        "emit_header" | "emitHeader" => match value {
                            "true" => entry.emit_header = Some(true),
                            "false" => entry.emit_header = Some(false),
                            _ => {
                                return Err(format!(
                                    "ril.toml:{line_no}: expected boolean for `{key}`"
                                ));
                            }
                        },
                        "inline_runtime" | "inlineRuntime" => match value {
                            "true" => entry.inline_runtime = Some(true),
                            "false" => entry.inline_runtime = Some(false),
                            _ => {
                                return Err(format!(
                                    "ril.toml:{line_no}: expected boolean for `{key}`"
                                ));
                            }
                        },
                        "freestanding" => match value {
                            "true" => entry.freestanding = Some(true),
                            "false" => entry.freestanding = Some(false),
                            _ => {
                                return Err(format!(
                                    "ril.toml:{line_no}: expected boolean for `{key}`"
                                ));
                            }
                        },
                        _ => {}
                    }
                    continue;
                }
                let entry = manifest.js_targets.entry(target_name).or_default();
                match key {
                    "out_dir" | "outDir" => {
                        entry.out_dir =
                            Some(PathBuf::from(toml_lite::unquote_string(value).ok_or_else(
                                || format!("ril.toml:{line_no}: expected string for `{key}`"),
                            )?));
                    }
                    "source_map" | "sourceMap" => match value {
                        "true" => entry.source_map = Some(true),
                        "false" => entry.source_map = Some(false),
                        _ => {
                            return Err(format!(
                                "ril.toml:{line_no}: expected boolean for `{key}`"
                            ));
                        }
                    },
                    "emit_dts" | "emitDts" => match value {
                        "true" => entry.emit_dts = Some(true),
                        "false" => entry.emit_dts = Some(false),
                        _ => {
                            return Err(format!(
                                "ril.toml:{line_no}: expected boolean for `{key}`"
                            ));
                        }
                    },
                    "inline_runtime" | "inlineRuntime" => match value {
                        "true" => entry.inline_runtime = Some(true),
                        "false" => entry.inline_runtime = Some(false),
                        _ => {
                            return Err(format!(
                                "ril.toml:{line_no}: expected boolean for `{key}`"
                            ));
                        }
                    },
                    _ => {}
                }
            }
            _ => {}
        }
    }
    if let Some(pkg_name) = manifest.name.as_deref() {
        if pkg_name == "pkg" {
            return Err("ril.toml: package name `pkg` is reserved".to_owned());
        }
        if pkg_name == "std" && !manifest.is_stdlib {
            return Err(
                "ril.toml: package name `std` is reserved for the standard library".to_owned(),
            );
        }
    }
    let effective_target = manifest.target.unwrap_or_default();
    let effective_runtime = manifest
        .runtime
        .unwrap_or_else(|| effective_target.default_runtime());
    effective_target
        .validate_runtime(effective_runtime)
        .map_err(|e| format!("ril.toml: {e}"))?;
    if effective_runtime.is_nogc() && manifest.test.gc_stress == Some(true) {
        return Err(
            "ril.toml: `test.gc_stress = true` cannot be used with `nogc` runtime".to_owned(),
        );
    }
    Ok(manifest)
}

pub(super) fn canonicalize_existing_prefix(path: &Path) -> PathBuf {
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
pub fn resolve_lint_config_for(path: &Path) -> Result<lang_lint::LintConfig, String> {
    let mut cfg = lang_lint::LintConfig::default();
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

pub(super) fn find_manifest(start: &Path) -> Option<(PathBuf, PackageManifest)> {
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

pub(super) fn find_package_manifest(start: &Path) -> Option<(PathBuf, PackageManifest)> {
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
