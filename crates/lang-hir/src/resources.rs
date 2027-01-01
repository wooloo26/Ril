use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
    sync::{Arc, Mutex, PoisonError},
};

/// Maximum size of a single embedded resource file (4 MiB).
pub const MAX_RESOURCE_FILE_BYTES: usize = 4 * 1024 * 1024;
/// Maximum deduplicated embedded resource size per package (32 MiB).
pub const MAX_PACKAGE_RESOURCE_BYTES: usize = 32 * 1024 * 1024;

pub fn default_root_resource_roots() -> Vec<String> {
    vec!["assets".to_owned(), "resources".to_owned()]
}

#[derive(Clone, Debug, Default)]
pub struct ResourceContext {
    pub allow_resources: bool,
    pub resource_roots: BTreeMap<String, Vec<String>>,
    pub package_roots: BTreeMap<String, PathBuf>,
    pub preloaded: BTreeMap<(String, PathBuf), Arc<[u8]>>,
    pub resource_errors: BTreeMap<(String, String), String>,
    pub interface_blobs: BTreeMap<(String, String), Arc<[u8]>>,
    pub disk_reads: Option<DiskResourceReads>,
}

/// Validates and normalizes a resource path against the hard denylist and allowlist.
pub fn validate_resource_path(path_raw: &str, roots: &[String]) -> Result<String, String> {
    if path_raw.is_empty() {
        return Err("resource path cannot be empty".to_owned());
    }
    if path_raw.contains('\\') || path_raw.contains(':') || path_raw.starts_with('/') {
        return Err(format!(
            "resource path '{path_raw}' must be a forward-slash relative path without drive or scheme prefixes"
        ));
    }
    let mut segments = Vec::new();
    for seg in path_raw.split('/') {
        if seg.is_empty() || seg == "." || seg == ".." {
            return Err(format!(
                "resource path '{path_raw}' contains an invalid path segment"
            ));
        }
        if seg.starts_with('.') {
            return Err(format!(
                "resource path '{path_raw}' is forbidden by security denylist (dot-prefixed segment '{seg}')"
            ));
        }
        if seg == "ril.toml" || lang_source::is_ignored_dir_name(seg) {
            return Err(format!(
                "resource path '{path_raw}' is forbidden by security denylist ('{seg}')"
            ));
        }
        segments.push(seg);
    }
    if let Some(last) = segments.last()
        && (last.ends_with(".ril") || last.ends_with(".rili"))
    {
        return Err(format!(
            "resource path '{path_raw}' is forbidden by security denylist (Ril source or interface file)"
        ));
    }
    let normalized = segments.join("/");
    let allowed = roots.iter().any(|root| {
        let root_norm = root.trim_matches('/');
        if root_norm.is_empty() {
            return false;
        }
        normalized == root_norm
            || normalized
                .strip_prefix(root_norm)
                .is_some_and(|rest| rest.starts_with('/'))
    });
    if !allowed {
        return Err(format!(
            "resource path '{normalized}' is outside allowed [resources] roots {roots:?}"
        ));
    }
    Ok(normalized)
}

pub fn verify_case_sensitive_path(root: &Path, normalized_rel: &str) -> Result<(), String> {
    let mut cur = root.to_path_buf();
    for seg in normalized_rel.split('/') {
        let entries = fs::read_dir(&cur)
            .map_err(|err| format!("failed to read directory {}: {err}", cur.display()))?;
        let mut exact = false;
        for entry in entries.flatten() {
            if entry.file_name().to_str() == Some(seg) {
                exact = true;
                break;
            }
        }
        if !exact {
            return Err(format!(
                "resource path '{normalized_rel}' does not match exact on-disk casing at '{seg}'"
            ));
        }
        cur.push(seg);
    }
    Ok(())
}

/// Resolved resource `(normalized_path_or_blob, raw_bytes)`.
pub type LoadedResource = (String, Arc<[u8]>);

pub type ResourceRead = Result<LoadedResource, (bool, String)>;

type ResourceKey = (String, String);
type Reads = BTreeMap<ResourceKey, (usize, ResourceRead)>;

/// A single compilation sees a stable resource snapshot, including failed
/// disk reads. The order lets a subsequent query stop at the first change
/// before loading resources selected by an obsolete branch.
#[derive(Clone, Debug, Default)]
pub struct DiskResourceReads(Arc<Mutex<Reads>>);

impl DiskResourceReads {
    pub fn entries(&self) -> Vec<(ResourceKey, ResourceRead)> {
        let reads = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        let mut entries = reads.iter().collect::<Vec<_>>();
        entries.sort_unstable_by_key(|(_, (order, _))| *order);
        entries
            .into_iter()
            .map(|(key, (_, read))| (key.clone(), read.clone()))
            .collect()
    }

    fn capture(&self, key: ResourceKey, load: impl FnOnce() -> ResourceRead) -> ResourceRead {
        let mut reads = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        let order = reads.len();
        reads
            .entry(key)
            .or_insert_with(|| (order, load()))
            .1
            .clone()
    }
}

impl ResourceContext {
    /// Resolves an embedded resource path for `mount` (either `.rili` blob, preloaded virtual
    /// resource, or sandboxed on-disk file under `package_roots[mount]`).
    /// Returns `(normalized_path_or_blob, raw_bytes)` or `(is_limit_error, message)`.
    pub fn load_raw(
        &self,
        is_interface: bool,
        mount: &str,
        path_raw: &str,
    ) -> Result<LoadedResource, (bool, String)> {
        if is_interface {
            let Some(digest) = path_raw.strip_prefix("blob:") else {
                return Err((
                    false,
                    format!("interface resource '{path_raw}' must reference a .rili blob"),
                ));
            };
            let bytes = self
                .interface_blobs
                .get(&(mount.to_owned(), digest.to_owned()))
                .or_else(|| {
                    self.preloaded
                        .get(&(mount.to_owned(), PathBuf::from(path_raw)))
                });
            let Some(bytes) = bytes else {
                return Err((false, format!("missing .rili resource blob '{digest}'")));
            };
            return Ok((path_raw.to_owned(), Arc::clone(bytes)));
        }

        if !self.allow_resources {
            return Err((
                false,
                "embedded resources require a package with ril.toml".to_owned(),
            ));
        }

        if let Some(err) = self
            .resource_errors
            .get(&(mount.to_owned(), path_raw.to_owned()))
        {
            return Err((err.contains("limit"), err.clone()));
        }

        let allowed_roots: Vec<String> =
            self.resource_roots.get(mount).cloned().unwrap_or_else(|| {
                if mount == "pkg" {
                    default_root_resource_roots()
                } else {
                    Vec::new()
                }
            });
        let normalized =
            validate_resource_path(path_raw, &allowed_roots).map_err(|msg| (false, msg))?;

        if let Some(raw_bytes) = self
            .preloaded
            .get(&(mount.to_owned(), PathBuf::from(&normalized)))
        {
            if raw_bytes.len() > MAX_RESOURCE_FILE_BYTES {
                return Err((
                    true,
                    format!(
                        "resource '{normalized}' exceeds single-file limit of {} bytes ({} bytes)",
                        MAX_RESOURCE_FILE_BYTES,
                        raw_bytes.len()
                    ),
                ));
            }
            return Ok((normalized, Arc::clone(raw_bytes)));
        }

        if let Some(reads) = &self.disk_reads {
            return reads.capture((mount.to_owned(), normalized.clone()), || {
                self.read_disk(mount, normalized)
            });
        }
        self.read_disk(mount, normalized)
    }

    fn read_disk(&self, mount: &str, normalized: String) -> ResourceRead {
        if let Some(pkg_root) = self.package_roots.get(mount) {
            let canon_root = pkg_root.canonicalize().map_err(|_| {
                (
                    false,
                    format!("failed to canonicalize package root {}", pkg_root.display()),
                )
            })?;
            let disk_target = pkg_root.join(&normalized);
            let canon_target = disk_target.canonicalize().map_err(|err| {
                (
                    false,
                    format!("missing embedded resource '{normalized}': {err}"),
                )
            })?;
            if !canon_target.starts_with(&canon_root) {
                return Err((
                    false,
                    format!("resource path '{normalized}' escapes package root via symlink"),
                ));
            }
            if !canon_target.is_file() {
                return Err((
                    false,
                    format!("resource path '{normalized}' is not a regular file"),
                ));
            }
            verify_case_sensitive_path(&canon_root, &normalized).map_err(|msg| (false, msg))?;
            let bytes = fs::read(&canon_target).map_err(|err| {
                (
                    false,
                    format!("failed to read resource '{normalized}': {err}"),
                )
            })?;
            if bytes.len() > MAX_RESOURCE_FILE_BYTES {
                return Err((
                    true,
                    format!(
                        "resource '{normalized}' exceeds single-file limit of {} bytes ({} bytes)",
                        MAX_RESOURCE_FILE_BYTES,
                        bytes.len()
                    ),
                ));
            }
            return Ok((normalized, Arc::from(bytes)));
        }

        Err((false, format!("missing embedded resource '{normalized}'")))
    }
}
