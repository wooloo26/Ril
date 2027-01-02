use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

use super::toml_lite;

/// Canonical fixed keys accepted by `parse_manifest` per section.
///
/// Verified bidirectionally against `crate::help_text::MANIFEST_SECTIONS` in unit tests so adding
/// or renaming a `ril.toml` key cannot silently drift from `ril help manifest`.
#[cfg(test)]
pub(crate) const ACCEPTED_SECTION_KEYS: &[(&str, &[&str])] = &[
    ("package", &["name", "entry", "target", "no", "stdlib"]),
    ("workspace", &["members"]),
    ("resources", &["roots"]),
    ("targets", &["paths", "exclude"]),
    ("test", &["backend", "timeout_ms", "gc_stress"]),
    (
        "lint.options",
        &[
            "max_args",
            "max_nesting",
            "max_lines",
            "max_effects",
            "max_match_arm_lines",
            "max_cognitive_complexity",
            "max_up_captures",
            "proof_placement",
        ],
    ),
    (
        "target.native",
        &["triple", "linker", "sysroot", "rt_dir", "ldflags"],
    ),
    (
        "target.c",
        &[
            "out_dir",
            "cc",
            "cflags",
            "ldflags",
            "emit_bin",
            "emit_header",
            "inline_runtime",
            "freestanding",
        ],
    ),
    (
        "target.js_py",
        &["out_dir", "source_map", "emit_dts", "inline_runtime"],
    ),
    (
        "ffi.c",
        &[
            "module",
            "sources",
            "include_dirs",
            "defines",
            "cflags",
            "libs",
        ],
    ),
];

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

/// `[workspace]` multi-package orchestration settings in `ril.toml`.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct WorkspaceConfig {
    pub members: Vec<PathBuf>,
}

/// Optional `[target.native]` cross-compilation & linking settings in `ril.toml`.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct NativeTargetConfig {
    pub triple: Option<String>,
    pub linker: Option<String>,
    pub sysroot: Option<PathBuf>,
    pub rt_dir: Option<PathBuf>,
    pub ldflags: Vec<String>,
}

/// A resolved workspace member package.
#[derive(Clone, Debug)]
pub struct WorkspaceMember {
    pub name: String,
    pub dir: PathBuf,
    pub manifest: PackageManifest,
}

/// A validated workspace root and its ordered member packages.
#[derive(Clone, Debug)]
pub struct ResolvedWorkspace {
    pub root_dir: PathBuf,
    pub root_manifest: PackageManifest,
    pub members: Vec<WorkspaceMember>,
}

/// Declarative `[[ffi.c]]` native/C companion source bundle in `ril.toml`.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ManifestFfiC {
    pub module: Option<String>,
    pub sources: Vec<PathBuf>,
    pub include_dirs: Vec<PathBuf>,
    pub defines: Vec<String>,
    pub cflags: Vec<String>,
    pub libs: Vec<String>,
}

/// Parsed subset of a `ril.toml` package or repository manifest.
#[derive(Clone, Debug, Default)]
pub struct PackageManifest {
    pub has_package_section: bool,
    pub is_stdlib: bool,
    pub name: Option<String>,
    pub entry: Option<PathBuf>,
    pub target: Option<lang_source::target::CompileTarget>,
    pub no: lang_source::target::NoProfile,
    pub workspace: Option<WorkspaceConfig>,
    pub native_target: Option<NativeTargetConfig>,
    pub js_targets: BTreeMap<String, JsTargetConfig>,
    pub c_target: Option<CTargetConfig>,
    pub ffi_c: Vec<ManifestFfiC>,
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

    pub fn is_workspace(&self) -> bool {
        self.workspace.is_some()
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

pub(super) fn is_valid_snake_ident(s: &str) -> bool {
    if s.is_empty() || s.starts_with('_') || s.ends_with('_') || s.contains("__") {
        return false;
    }
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    first.is_ascii_lowercase()
        && chars.all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_')
}

pub(super) fn is_valid_module_ident(s: &str) -> bool {
    if !is_valid_snake_ident(s) {
        return false;
    }
    let mut derived = String::new();
    for part in s.split('_') {
        let mut letters = part.chars();
        let Some(first) = letters.next().filter(char::is_ascii_lowercase) else {
            return false;
        };
        derived.push(first.to_ascii_uppercase());
        derived.push_str(letters.as_str());
    }
    lang_syntax::lexer::word_kind(&derived) == Some(lang_syntax::lexer::Word::Pascal)
}

fn validate_ffi_c_rel_path(raw: &str, line_no: usize, field: &str) -> Result<PathBuf, String> {
    if raw.is_empty() || raw.starts_with('/') || raw.contains('\\') || raw.contains('\0') {
        return Err(format!(
            "ril.toml:{line_no}: `ffi.c.{field}` path `{raw}` must be a clean relative `/` path"
        ));
    }
    let path = PathBuf::from(raw);
    if path.is_absolute()
        || path.components().any(|c| {
            matches!(
                c,
                std::path::Component::ParentDir
                    | std::path::Component::RootDir
                    | std::path::Component::Prefix(_)
            )
        })
    {
        return Err(format!(
            "ril.toml:{line_no}: `ffi.c.{field}` path `{raw}` cannot escape package root"
        ));
    }
    Ok(path)
}

fn validate_ffi_c_define(raw: &str, line_no: usize) -> Result<(), String> {
    let (name, val) = match raw.split_once('=') {
        Some((n, v)) => (n, Some(v)),
        None => (raw, None),
    };
    let mut chars = name.chars();
    let valid_name = chars
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_');
    let valid_val = val.is_none_or(|v| {
        !v.is_empty()
            && v.chars()
                .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | '/' | '+' | '-'))
    });
    if !valid_name || !valid_val {
        return Err(format!(
            "ril.toml:{line_no}: invalid `ffi.c.defines` entry `{raw}`"
        ));
    }
    Ok(())
}

fn validate_ffi_c_lib(raw: &str, line_no: usize) -> Result<(), String> {
    let ok = !raw.is_empty()
        && !raw.starts_with('-')
        && raw
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '+' | '-'));
    if !ok {
        return Err(format!(
            "ril.toml:{line_no}: invalid `ffi.c.libs` entry `{raw}`"
        ));
    }
    Ok(())
}

fn validate_ffi_c_flag(raw: &str, line_no: usize) -> Result<(), String> {
    let allowed_exact = matches!(
        raw,
        "-std=c99"
            | "-std=c11"
            | "-std=gnu99"
            | "-std=gnu11"
            | "-fno-strict-aliasing"
            | "-fwrapv"
            | "-O0"
            | "-O1"
            | "-O2"
            | "-O3"
            | "-Os"
    );
    let allowed_wno = raw.strip_prefix("-Wno-").is_some_and(|rest| {
        !rest.is_empty()
            && rest
                .chars()
                .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '-')
    });
    if !allowed_exact && !allowed_wno {
        return Err(format!(
            "ril.toml:{line_no}: disallowed `ffi.c.cflags` entry `{raw}` (only `-std=c99|c11|gnu99|gnu11`, `-Wno-*`, `-fno-strict-aliasing`, `-fwrapv`, `-O0|1|2|3|s` are permitted)"
        ));
    }
    Ok(())
}

/// Parse a `ril.toml` manifest (`[package]`, `[dependencies]`, `[[ffi.c]]`, `[targets]`, `[lint]`, `[lint.options]`).
pub fn parse_manifest(text: &str) -> Result<PackageManifest, String> {
    let mut manifest = PackageManifest::default();
    let mut section = String::new();
    let logical_entries = toml_lite::collect_logical_entries(text)?;

    for (line_no, line) in logical_entries {
        if let Some(arr_header) = line.strip_prefix("[[").and_then(|s| s.strip_suffix("]]"))
            && !line.contains('=')
        {
            let name = arr_header.trim();
            if name == "ffi.c" {
                section = "ffi.c".to_owned();
                manifest.ffi_c.push(ManifestFfiC::default());
                continue;
            }
            return Err(format!(
                "ril.toml:{line_no}: unknown array-of-tables section `[[{name}]]`"
            ));
        }
        if let Some(header) = line.strip_prefix('[').and_then(|s| s.strip_suffix(']'))
            && !line.contains('=')
        {
            section = header.trim().to_owned();
            if section == "package" {
                manifest.has_package_section = true;
            } else if section == "workspace" {
                manifest
                    .workspace
                    .get_or_insert_with(WorkspaceConfig::default);
            } else if section == "ffi.c" {
                manifest.ffi_c.push(ManifestFfiC::default());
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
                "no" => {
                    let atoms = toml_lite::parse_string_array(value, line_no, "package.no")?;
                    let parsed = lang_source::target::NoProfile::from_atoms(&atoms)
                        .map_err(|e| format!("ril.toml:{line_no}: {e}"))?;
                    manifest.no = manifest.no.union(parsed);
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
            "ffi.c" => {
                let entry = manifest
                    .ffi_c
                    .last_mut()
                    .ok_or_else(|| format!("ril.toml:{line_no}: missing `[[ffi.c]]` header"))?;
                match key {
                    "module" => {
                        let m = toml_lite::unquote_string(value).ok_or_else(|| {
                            format!("ril.toml:{line_no}: expected string for `ffi.c.module`")
                        })?;
                        if m.is_empty() || m.split('/').any(|seg| !is_valid_snake_ident(seg)) {
                            return Err(format!(
                                "ril.toml:{line_no}: invalid `ffi.c.module` value `{m}`"
                            ));
                        }
                        entry.module = Some(m);
                    }
                    "sources" => {
                        let items = toml_lite::parse_string_array(value, line_no, "ffi.c.sources")?;
                        for item in items {
                            let rel = validate_ffi_c_rel_path(&item, line_no, "sources")?;
                            if rel.extension().and_then(|e| e.to_str()) != Some("c") {
                                return Err(format!(
                                    "ril.toml:{line_no}: `ffi.c.sources` entry `{item}` must have `.c` extension"
                                ));
                            }
                            entry.sources.push(rel);
                        }
                    }
                    "include_dirs" => {
                        let items =
                            toml_lite::parse_string_array(value, line_no, "ffi.c.include_dirs")?;
                        for item in items {
                            entry.include_dirs.push(validate_ffi_c_rel_path(
                                &item,
                                line_no,
                                "include_dirs",
                            )?);
                        }
                    }
                    "defines" => {
                        let items = toml_lite::parse_string_array(value, line_no, "ffi.c.defines")?;
                        for item in items {
                            validate_ffi_c_define(&item, line_no)?;
                            entry.defines.push(item);
                        }
                    }
                    "cflags" => {
                        let items = toml_lite::parse_string_array(value, line_no, "ffi.c.cflags")?;
                        for item in items {
                            validate_ffi_c_flag(&item, line_no)?;
                            entry.cflags.push(item);
                        }
                    }
                    "libs" => {
                        let items = toml_lite::parse_string_array(value, line_no, "ffi.c.libs")?;
                        for item in items {
                            validate_ffi_c_lib(&item, line_no)?;
                            entry.libs.push(item);
                        }
                    }
                    _ => {
                        return Err(format!(
                            "ril.toml:{line_no}: unknown `ffi.c` key `{key}` (expected `module`, `sources`, `include_dirs`, `defines`, `cflags`, or `libs`)"
                        ));
                    }
                }
            }
            "dependencies" | "dev-dependencies" => {
                if matches!(key, "std" | "pkg" | "super") {
                    return Err(format!(
                        "ril.toml:{line_no}: dependency name `{key}` is reserved"
                    ));
                }
                if !is_valid_module_ident(key) {
                    return Err(format!(
                        "ril.toml:{line_no}: dependency name `{key}` must be a valid snake_case module identifier"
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
            "workspace" => match key {
                "members" => {
                    let members =
                        toml_lite::parse_string_array(value, line_no, "workspace.members")?
                            .into_iter()
                            .map(PathBuf::from)
                            .collect();
                    manifest
                        .workspace
                        .get_or_insert_with(WorkspaceConfig::default)
                        .members = members;
                }
                _ => {
                    return Err(format!(
                        "ril.toml:{line_no}: unknown workspace key `{key}` (expected `members`)"
                    ));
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
                if target_name == "native" {
                    let entry = manifest
                        .native_target
                        .get_or_insert_with(NativeTargetConfig::default);
                    match key {
                        "triple" => {
                            let t = toml_lite::unquote_string(value).ok_or_else(|| {
                                format!(
                                    "ril.toml:{line_no}: expected string for `target.native.triple`"
                                )
                            })?;
                            lang_source::target::parse_triple_os_arch(&t)
                                .map_err(|e| format!("ril.toml:{line_no}: {e}"))?;
                            entry.triple = Some(t);
                        }
                        "linker" => {
                            entry.linker = Some(toml_lite::unquote_string(value).ok_or_else(|| {
                                format!("ril.toml:{line_no}: expected string for `target.native.linker`")
                            })?);
                        }
                        "sysroot" => {
                            entry.sysroot = Some(PathBuf::from(
                                toml_lite::unquote_string(value).ok_or_else(|| {
                                    format!("ril.toml:{line_no}: expected string for `target.native.sysroot`")
                                })?,
                            ));
                        }
                        "rt_dir" | "rtDir" => {
                            entry.rt_dir = Some(PathBuf::from(
                                toml_lite::unquote_string(value).ok_or_else(|| {
                                    format!("ril.toml:{line_no}: expected string for `target.native.{key}`")
                                })?,
                            ));
                        }
                        "ldflags" => {
                            entry.ldflags = toml_lite::parse_string_array(
                                value,
                                line_no,
                                "target.native.ldflags",
                            )?;
                        }
                        _ => {
                            return Err(format!(
                                "ril.toml:{line_no}: unknown `target.native` key `{key}` (expected `triple`, `linker`, `sysroot`, `rt_dir`, or `ldflags`)"
                            ));
                        }
                    }
                    continue;
                }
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
        if matches!(pkg_name, "pkg" | "super") {
            return Err(format!("ril.toml: package name `{pkg_name}` is reserved"));
        }
        if pkg_name == "std" && !manifest.is_stdlib {
            return Err(
                "ril.toml: package name `std` is reserved for the standard library".to_owned(),
            );
        }
        if !manifest.is_stdlib && !is_valid_snake_ident(pkg_name) {
            return Err(format!(
                "ril.toml: package name `{pkg_name}` must be a valid snake_case identifier"
            ));
        }
    }
    let effective_target = manifest.target.unwrap_or_default();
    let effective_no = manifest.no.union(effective_target.default_no());
    effective_target
        .validate_no(effective_no)
        .map_err(|e| format!("ril.toml: {e}"))?;
    if effective_no.is_nogc() && manifest.test.gc_stress == Some(true) {
        return Err(
            "ril.toml: `test.gc_stress = true` cannot be used with `gc` in `package.no`".to_owned(),
        );
    }
    if manifest
        .c_target
        .as_ref()
        .is_some_and(|c| c.freestanding == Some(true))
        && manifest.ffi_c.iter().any(|spec| !spec.libs.is_empty())
    {
        return Err(
            "ril.toml: `ffi.c.libs` cannot be non-empty when `target.c.freestanding = true`"
                .to_owned(),
        );
    }
    if let Some(ws) = &manifest.workspace {
        if ws.members.is_empty() {
            return Err("ril.toml: `[workspace].members` cannot be empty".to_owned());
        }
        for member in &ws.members {
            if member.is_absolute()
                || member
                    .components()
                    .any(|c| matches!(c, std::path::Component::ParentDir))
            {
                return Err(format!(
                    "ril.toml: `[workspace].members` entry `{}` must be a relative path inside the workspace",
                    member.display()
                ));
            }
        }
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

/// Locates the enclosing `[workspace]` manifest for `start`, rejecting nested workspaces.
pub fn find_workspace_root(start: &Path) -> Result<Option<(PathBuf, PackageManifest)>, String> {
    let manifests = collect_enclosing_manifests(start)?;
    let workspaces: Vec<(PathBuf, PackageManifest)> = manifests
        .into_iter()
        .filter(|(_, m)| m.is_workspace())
        .collect();
    if workspaces.len() > 1 {
        let paths: Vec<String> = workspaces
            .iter()
            .map(|(d, _)| d.join("ril.toml").display().to_string())
            .collect();
        return Err(format!(
            "nested `[workspace]` manifests are not allowed: {}",
            paths.join(" -> ")
        ));
    }
    Ok(workspaces.into_iter().next())
}

/// Resolves and validates all members declared by a `[workspace]` manifest.
pub fn resolve_workspace(
    root_dir: &Path,
    root_manifest: &PackageManifest,
) -> Result<ResolvedWorkspace, String> {
    let Some(ws) = &root_manifest.workspace else {
        return Err(format!(
            "{}: manifest does not declare `[workspace]`",
            root_dir.join("ril.toml").display()
        ));
    };
    let canon_root = root_dir
        .canonicalize()
        .map_err(|e| format!("{}: {e}", root_dir.display()))?;
    let mut members: Vec<WorkspaceMember> = Vec::new();
    let mut seen_dirs: std::collections::BTreeSet<PathBuf> = std::collections::BTreeSet::new();
    let mut seen_names: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();

    let push_member = |dir: PathBuf,
                       manifest: PackageManifest,
                       members: &mut Vec<WorkspaceMember>,
                       seen_dirs: &mut std::collections::BTreeSet<PathBuf>,
                       seen_names: &mut std::collections::BTreeSet<String>|
     -> Result<(), String> {
        if !seen_dirs.insert(dir.clone()) {
            return Err(format!(
                "duplicate `[workspace]` member directory `{}`",
                dir.display()
            ));
        }
        let name = manifest.name.clone().unwrap_or_else(|| {
            dir.file_name()
                .and_then(std::ffi::OsStr::to_str)
                .unwrap_or("pkg")
                .to_owned()
        });
        if !seen_names.insert(name.clone()) {
            return Err(format!(
                "duplicate `[workspace]` member package name `{name}` ({})",
                dir.display()
            ));
        }
        members.push(WorkspaceMember {
            name,
            dir,
            manifest,
        });
        Ok(())
    };

    let mut root_explicitly_listed = false;
    for rel in &ws.members {
        let joined = canon_root.join(rel);
        let member_dir = joined
            .canonicalize()
            .map_err(|e| format!("workspace member `{}`: {e}", joined.display()))?;
        if !member_dir.is_dir() {
            return Err(format!(
                "workspace member `{}` is not a directory",
                member_dir.display()
            ));
        }
        if !member_dir.starts_with(&canon_root) {
            return Err(format!(
                "workspace member `{}` resolves outside workspace root `{}`",
                rel.display(),
                canon_root.display()
            ));
        }
        if member_dir == canon_root {
            if !root_manifest.is_package() {
                return Err(format!(
                    "workspace member `.` in `{}` requires `[package]` in the root manifest",
                    canon_root.join("ril.toml").display()
                ));
            }
            root_explicitly_listed = true;
            push_member(
                canon_root.clone(),
                root_manifest.clone(),
                &mut members,
                &mut seen_dirs,
                &mut seen_names,
            )?;
            continue;
        }
        let member_toml = member_dir.join("ril.toml");
        if !member_toml.is_file() {
            return Err(format!(
                "workspace member `{}` is missing `ril.toml`",
                member_dir.display()
            ));
        }
        let text = fs::read_to_string(&member_toml)
            .map_err(|e| format!("{}: {e}", member_toml.display()))?;
        let member_manifest =
            parse_manifest(&text).map_err(|e| format!("{}: {e}", member_toml.display()))?;
        if member_manifest.is_workspace() {
            return Err(format!(
                "nested `[workspace]` is not allowed in workspace member `{}`",
                member_toml.display()
            ));
        }
        if !member_manifest.is_package() {
            return Err(format!(
                "workspace member `{}` must declare `[package]`",
                member_toml.display()
            ));
        }
        push_member(
            member_dir,
            member_manifest,
            &mut members,
            &mut seen_dirs,
            &mut seen_names,
        )?;
    }

    if root_manifest.is_package() && !root_explicitly_listed {
        let root_name = root_manifest.name.clone().unwrap_or_else(|| {
            canon_root
                .file_name()
                .and_then(std::ffi::OsStr::to_str)
                .unwrap_or("pkg")
                .to_owned()
        });
        if !seen_names.insert(root_name.clone()) {
            return Err(format!(
                "duplicate `[workspace]` package name `{root_name}` shared by root and member"
            ));
        }
        members.insert(
            0,
            WorkspaceMember {
                name: root_name,
                dir: canon_root.clone(),
                manifest: root_manifest.clone(),
            },
        );
    }

    Ok(ResolvedWorkspace {
        root_dir: canon_root,
        root_manifest: root_manifest.clone(),
        members,
    })
}

/// Finds the manifest governing zero-argument target commands (`lint`, `fmt`, `fix`, `check`, `build`)
/// from `start`: walks upward from `start` and returns the nearest enclosing `ril.toml`
/// that declares `[targets].paths`, `[package]`, or `[workspace]`.
pub fn find_targets_manifest(start: &Path) -> Result<Option<(PathBuf, PackageManifest)>, String> {
    let manifests = collect_enclosing_manifests(start)?;
    let ws_count = manifests.iter().filter(|(_, m)| m.is_workspace()).count();
    if ws_count > 1 {
        let paths: Vec<String> = manifests
            .iter()
            .filter(|(_, m)| m.is_workspace())
            .map(|(d, _)| d.join("ril.toml").display().to_string())
            .collect();
        return Err(format!(
            "nested `[workspace]` manifests are not allowed: {}",
            paths.join(" -> ")
        ));
    }
    Ok(manifests
        .into_iter()
        .rev()
        .find(|(_, m)| m.targets.paths.is_some() || m.is_package() || m.is_workspace()))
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_workspace_and_target_native_manifest_sections() {
        let text = r#"
[workspace]
members = ["core", "edge", "firmware"]

[package]
name = "root_pkg"
target = "native"

[target.native]
triple = "aarch64-unknown-linux-musl"
linker = "zig cc"
sysroot = "sysroots/arm64"
rt_dir = "prebuilt/rt"
ldflags = ["-Wl,-s"]
"#;
        let m = parse_manifest(text).expect("valid manifest");
        assert!(m.is_workspace());
        assert!(m.is_package());
        assert_eq!(
            m.workspace.as_ref().expect("ws").members,
            vec![
                PathBuf::from("core"),
                PathBuf::from("edge"),
                PathBuf::from("firmware")
            ]
        );
        let nt = m.native_target.as_ref().expect("native target");
        assert_eq!(nt.triple.as_deref(), Some("aarch64-unknown-linux-musl"));
        assert_eq!(nt.linker.as_deref(), Some("zig cc"));
        assert_eq!(nt.sysroot.as_deref(), Some(Path::new("sysroots/arm64")));
        assert_eq!(nt.rt_dir.as_deref(), Some(Path::new("prebuilt/rt")));
        assert_eq!(nt.ldflags, vec!["-Wl,-s"]);
    }

    #[test]
    fn rejects_invalid_workspace_and_target_native_configs() {
        assert!(parse_manifest("[workspace]\nmembers = []\n").is_err());
        assert!(parse_manifest("[workspace]\nmembers = [\"../escape\"]\n").is_err());
        assert!(parse_manifest("[workspace]\nmembers = [\"/abs/path\"]\n").is_err());
        assert!(parse_manifest("[workspace]\nunknown_key = true\n").is_err());
        assert!(
            parse_manifest("[target.native]\ntriple = \"thumbv6m-none-eabi\"\n").is_err(),
            "32-bit triple must be rejected in [target.native]"
        );
        assert!(parse_manifest("[target.native]\nunknown = 1\n").is_err());
    }

    #[test]
    fn parses_and_validates_ffi_c_sections() {
        let text = r#"
[package]
name = "crypto_wrap"

[[ffi.c]]
sources = ["vendor/core.c"]
include_dirs = ["vendor/include"]
defines = ["NDEBUG", "WRAP_VER=2"]
cflags = ["-O2", "-Wno-unused-parameter", "-std=c99"]

[[ffi.c]]
module = "sub/extra"
sources = ["vendor/extra.c"]
libs = ["m"]
"#;
        let m = parse_manifest(text).expect("valid [[ffi.c]] manifest");
        assert_eq!(m.ffi_c.len(), 2);
        assert_eq!(m.ffi_c[0].module, None);
        assert_eq!(m.ffi_c[0].sources, vec![PathBuf::from("vendor/core.c")]);
        assert_eq!(
            m.ffi_c[0].include_dirs,
            vec![PathBuf::from("vendor/include")]
        );
        assert_eq!(m.ffi_c[0].defines, vec!["NDEBUG", "WRAP_VER=2"]);
        assert_eq!(
            m.ffi_c[0].cflags,
            vec!["-O2", "-Wno-unused-parameter", "-std=c99"]
        );
        assert_eq!(m.ffi_c[1].module.as_deref(), Some("sub/extra"));
        assert_eq!(m.ffi_c[1].libs, vec!["m"]);
    }

    #[test]
    fn rejects_unsafe_ffi_c_configs() {
        // Parent traversal & absolute paths
        assert!(parse_manifest("[[ffi.c]]\nsources = [\"../escape.c\"]\n").is_err());
        assert!(parse_manifest("[[ffi.c]]\nsources = [\"/etc/passwd.c\"]\n").is_err());
        assert!(parse_manifest("[[ffi.c]]\ninclude_dirs = [\"../inc\"]\n").is_err());
        // Non-.c source
        assert!(parse_manifest("[[ffi.c]]\nsources = [\"vendor/foo.cpp\"]\n").is_err());
        // Disallowed cflags (linker injection, include injection, response files)
        assert!(parse_manifest("[[ffi.c]]\ncflags = [\"-Wl,-rpath,/tmp\"]\n").is_err());
        assert!(parse_manifest("[[ffi.c]]\ncflags = [\"-I/usr/include\"]\n").is_err());
        assert!(parse_manifest("[[ffi.c]]\ncflags = [\"-include\"]\n").is_err());
        assert!(parse_manifest("[[ffi.c]]\ncflags = [\"@args.rsp\"]\n").is_err());
        // Invalid defines & libs
        assert!(parse_manifest("[[ffi.c]]\ndefines = [\"1BAD\"]\n").is_err());
        assert!(parse_manifest("[[ffi.c]]\ndefines = [\"FOO;rm -rf\"]\n").is_err());
        assert!(parse_manifest("[[ffi.c]]\nlibs = [\"-lm\"]\n").is_err());
        assert!(parse_manifest("[[ffi.c]]\nlibs = [\"../bad\"]\n").is_err());
        // Unknown key
        assert!(parse_manifest("[[ffi.c]]\nldflags = [\"-s\"]\n").is_err());
        // Freestanding forbids non-empty libs
        assert!(
            parse_manifest(
                "[target.c]\nfreestanding = true\n\n[[ffi.c]]\nsources = [\"vendor/a.c\"]\nlibs = [\"m\"]\n"
            )
            .is_err()
        );
    }
}
