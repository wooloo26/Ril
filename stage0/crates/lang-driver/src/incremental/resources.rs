//! Resources selected during evaluation are not visible to the package
//! scanner. Index just those reads by the immutable program inputs, then
//! include their verified contents in every downstream cache entry.
use super::{ContentDigest, IncrementalCache, PackageKey, sha256, write_atomic};
use lang_hir::{
    ResourceContext,
    resources::{DiskResourceReads, ResourceRead},
};
use serde::{Deserialize, Serialize};
use std::{
    fs,
    hash::{Hash, Hasher},
    sync::{Arc, Mutex, PoisonError},
};

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub(super) struct Dependency {
    mount: String,
    path: String,
    content: Result<ContentDigest, ContentDigest>,
}

fn content(read: &ResourceRead) -> Result<ContentDigest, ContentDigest> {
    match read {
        Ok((_, bytes)) => Ok(sha256(bytes)),
        Err((limit, message)) => Err(sha256(format!("{limit} {message}").as_bytes())),
    }
}

#[derive(Debug)]
struct Recording {
    basis: Option<ContentDigest>,
    reads: DiskResourceReads,
    verified: Mutex<Vec<Dependency>>,
}

/// The digest is immutable for the lifetime of a lookup key. The observation
/// handle travels with in-flight queries and is detached before insertion.
#[derive(Clone, Debug, Default, Serialize)]
pub(super) struct ResourceInputs {
    digest: Option<ContentDigest>,
    #[serde(skip)]
    recording: Option<Arc<Recording>>,
}

impl PartialEq for ResourceInputs {
    fn eq(&self, other: &Self) -> bool {
        self.digest == other.digest
    }
}
impl Eq for ResourceInputs {}
impl Hash for ResourceInputs {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.digest.hash(state);
    }
}

fn fingerprint(entries: &[Dependency]) -> ContentDigest {
    sha256(
        &serde_json::to_vec(entries)
            .unwrap_or_else(|error| lang_source::ice!("cannot serialize resource reads: {error}")),
    )
}

impl IncrementalCache {
    pub(crate) fn observe_resources(
        &self,
        key: &mut PackageKey,
        resources: &mut ResourceContext,
        budget: Option<u64>,
    ) {
        // Non-Unicode paths have no JSON disk key. We can still isolate
        // observed inputs without persisting an index for such packages.
        let basis = serde_json::to_vec(&(&*key, budget))
            .ok()
            .map(|bytes| sha256(&bytes));
        let prior = basis
            .and_then(|basis| {
                let known = self.lock().resource_paths.get(&basis).cloned();
                known.or_else(|| {
                    let path = self.disk_path("reads", "json", &basis)?;
                    serde_json::from_slice::<Vec<Dependency>>(&fs::read(path).ok()?).ok()
                })
            })
            .unwrap_or_default();
        let reads = DiskResourceReads::default();
        resources.disk_reads = Some(reads.clone());
        let mut verified = Vec::with_capacity(prior.len());
        for dependency in prior {
            let read = resources.load_raw(false, &dependency.mount, &dependency.path);
            if content(&read) != dependency.content {
                break;
            }
            verified.push(dependency);
        }
        // A mismatching read belongs to the new snapshot, but the old
        // branch after it may not even execute in this compilation.
        let mut lookup = verified.clone();
        for ((mount, path), read) in reads.entries().into_iter().skip(verified.len()) {
            lookup.push(Dependency {
                mount,
                path,
                content: content(&read),
            });
        }
        key.observed = ResourceInputs {
            digest: Some(fingerprint(&lookup)),
            recording: Some(Arc::new(Recording {
                basis,
                reads,
                verified: Mutex::new(verified),
            })),
        };
    }

    pub(super) fn seal_resources(&self, key: &mut PackageKey) {
        let Some(recording) = key.observed.recording.take() else {
            return;
        };
        let entries = recording.reads.entries();
        if entries.is_empty() {
            return;
        }
        let mut verified = recording
            .verified
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        if entries.len() > verified.len() {
            let start = verified.len();
            for ((mount, path), read) in entries.into_iter().skip(start) {
                verified.push(Dependency {
                    mount,
                    path,
                    content: content(&read),
                });
            }
            if let Some(basis) = recording.basis {
                self.lock().resource_paths.insert(basis, verified.clone());
                if let Some(path) = self.disk_path("reads", "json", &basis)
                    && let Ok(bytes) = serde_json::to_vec(&*verified)
                {
                    write_atomic(&path, &bytes);
                }
            }
        }
        key.observed.digest = Some(fingerprint(&verified));
    }
}
