mod resources;

use std::{
    collections::{BTreeMap, HashMap},
    fs,
    path::{Path, PathBuf},
    sync::{Arc, Mutex, OnceLock, PoisonError},
};

use lang_access::{Analysis, iface::Interface};
use lang_hir as hir;
#[cfg(feature = "native")]
use lang_mir as mir;
use lang_session::{CheckResult, CompileTarget, NoProfile, Stage, Unit};
use lang_source::{
    diag::{Code, Diagnostic},
    span::{FileId, SourceFile, SourceMap, Span},
};
use lang_syntax::{
    lexer,
    parser::{self, FileKind},
};
use lang_ty::TypedProgram;
use serde::{Deserialize, Serialize};
use sha2::{Digest as _, Sha256};

use crate::CompileOptions;

const DISK_SCHEMA_VERSION: u32 = 2;

pub(crate) type ContentDigest = [u8; 32];

pub(crate) fn sha256(bytes: &[u8]) -> ContentDigest {
    let mut hasher = Sha256::new();
    hasher.update(bytes);
    hasher.finalize().into()
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct QueryStats {
    pub interface_decode_hits: usize,
    pub interface_decode_misses: usize,
    pub parse_hits: usize,
    pub parse_misses: usize,
    pub check_hits: usize,
    pub check_misses: usize,
    pub type_hits: usize,
    pub type_misses: usize,
    pub access_hits: usize,
    pub access_misses: usize,
    pub interface_build_hits: usize,
    pub interface_build_misses: usize,
    pub mir_hits: usize,
    pub mir_misses: usize,
    pub clif_hits: usize,
    pub clif_misses: usize,
    pub object_hits: usize,
    pub object_misses: usize,
    pub lint_hits: usize,
    pub lint_misses: usize,
    pub disk_hits: usize,
    pub disk_misses: usize,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq, Serialize)]
pub(crate) enum FileFingerprint {
    Source {
        path: PathBuf,
        hash: ContentDigest,
    },
    Interface {
        path: PathBuf,
        abi_hash: String,
        eval_hash: String,
        behavior_hash: ContentDigest,
    },
    InvalidInterface {
        path: PathBuf,
        hash: ContentDigest,
    },
    Resource {
        path: PathBuf,
        hash: ContentDigest,
    },
}

#[derive(Clone, Debug, Eq, Hash, PartialEq, Serialize)]
pub(crate) struct PackageKey {
    observed: resources::ResourceInputs,
    pub(crate) unit: String,
    pub(crate) target: CompileTarget,
    pub(crate) no: NoProfile,
    pub(crate) triple: Option<String>,
    pub(crate) entry: PathBuf,
    pub(crate) files: Vec<FileFingerprint>,
    pub(crate) allow_resources: bool,
    pub(crate) resource_roots: BTreeMap<String, Vec<String>>,
    pub(crate) resource_errors: Vec<((String, String), String)>,
    pub(crate) package_names: BTreeMap<String, String>,
    pub(crate) dep_mounts: Vec<((String, String), String)>,
}

impl PackageKey {
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn new(
        unit: Unit,
        target: CompileTarget,
        no: NoProfile,
        triple: Option<String>,
        entry: PathBuf,
        files: Vec<FileFingerprint>,
        allow_resources: bool,
        resource_roots: BTreeMap<String, Vec<String>>,
        resource_errors: BTreeMap<(String, String), String>,
        package_names: BTreeMap<String, String>,
        dep_mounts: BTreeMap<(String, String), String>,
    ) -> Self {
        let unit = match unit {
            Unit::Bin => "bin",
            Unit::Lib => "lib",
            Unit::Cdylib => "cdylib",
            Unit::Snippet => "snippet",
        };
        Self {
            observed: resources::ResourceInputs::default(),
            unit: unit.into(),
            target,
            no,
            triple,
            entry,
            files,
            allow_resources,
            resource_roots,
            resource_errors: resource_errors.into_iter().collect(),
            package_names,
            dep_mounts: dep_mounts.into_iter().collect(),
        }
    }
}

#[derive(Clone, Debug, Eq, Hash, PartialEq, Serialize)]
pub(crate) struct ParseKey {
    pub(crate) file_id: u32,
    pub(crate) path: PathBuf,
    pub(crate) kind: u8,
    pub(crate) hash: ContentDigest,
}

impl ParseKey {
    pub(crate) fn new(file_id: FileId, path: PathBuf, kind: FileKind, hash: ContentDigest) -> Self {
        let kind = match kind {
            FileKind::Module => 0,
            FileKind::Interface => 1,
            FileKind::Executable => 2,
            FileKind::Snippet => 4,
        };
        Self {
            file_id: file_id.0,
            path,
            kind,
            hash,
        }
    }
}

#[derive(Clone, Debug, Eq, Hash, PartialEq, Serialize)]
pub(crate) struct TypeKey {
    pub(crate) package: PackageKey,
    pub(crate) budget: Option<u64>,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq, Serialize)]
pub(crate) struct LintKey {
    pub(crate) type_key: TypeKey,
    pub(crate) config_hash: ContentDigest,
}

#[cfg(feature = "native")]
#[derive(Clone, Debug, Eq, Hash, PartialEq, Serialize)]
pub(crate) struct MirKey {
    pub(crate) access: TypeKey,
    pub(crate) codegen_hashes: Vec<(PathBuf, String)>,
    pub(crate) options: CompileOptions,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq, Serialize)]
pub(crate) struct CheckKey {
    pub(crate) package: PackageKey,
    pub(crate) budget: Option<u64>,
    pub(crate) stage: u8,
    pub(crate) options: Option<CompileOptions>,
}

impl CheckKey {
    pub(crate) fn new(
        package: PackageKey,
        budget: Option<u64>,
        stage: Stage,
        options: CompileOptions,
    ) -> Self {
        let stage_code = match stage {
            Stage::Source => 0,
            Stage::Lex => 1,
            Stage::Parse => 2,
            Stage::Hir => 3,
            Stage::Type => 4,
            Stage::Access => 5,
            Stage::Mir => 6,
            Stage::Run => 7,
        };
        Self {
            package,
            budget,
            stage: stage_code,
            options: (stage >= Stage::Mir).then_some(options),
        }
    }
}

type TypedPair = (Arc<TypedProgram>, Arc<lang_access::ImportedAccess>);
type TypedResult = Result<TypedPair, Vec<Diagnostic>>;
type AnalysisPair = (Arc<TypedProgram>, Arc<Analysis>);
type AnalysisResult = Result<AnalysisPair, Vec<Diagnostic>>;

/// Zero-dependency bounded LRU cache backed by `HashMap<K, (u64, V)>` with monotonic access ticks.
struct LruCache<K, V> {
    map: HashMap<K, (u64, V)>,
    cap: usize,
    tick: u64,
}

impl<K: Eq + std::hash::Hash + Clone, V> LruCache<K, V> {
    fn new(cap: usize) -> Self {
        Self {
            map: HashMap::new(),
            cap: cap.max(1),
            tick: 0,
        }
    }

    fn get(&mut self, key: &K) -> Option<&V> {
        let tick = self.tick.wrapping_add(1);
        self.tick = tick;
        if let Some((slot_tick, val)) = self.map.get_mut(key) {
            *slot_tick = tick;
            Some(val)
        } else {
            None
        }
    }

    fn insert(&mut self, key: K, value: V) {
        let tick = self.tick.wrapping_add(1);
        self.tick = tick;
        if let Some(slot) = self.map.get_mut(&key) {
            *slot = (tick, value);
            return;
        }
        while self.map.len() >= self.cap {
            let Some(oldest_key) = self
                .map
                .iter()
                .min_by_key(|(_, (t, _))| *t)
                .map(|(k, _)| k.clone())
            else {
                break;
            };
            self.map.remove(&oldest_key);
        }
        self.map.insert(key, (tick, value));
    }
}

struct CacheState {
    resource_paths: LruCache<ContentDigest, Vec<resources::Dependency>>,
    stats: QueryStats,
    decoded_interfaces: LruCache<ContentDigest, Result<Arc<Interface>, String>>,
    parsed_files: LruCache<ParseKey, Result<hir::File, Vec<Diagnostic>>>,
    checks: LruCache<CheckKey, (SourceMap, CheckResult)>,
    typed: LruCache<TypeKey, TypedResult>,
    analysis: LruCache<TypeKey, AnalysisResult>,
    interfaces: LruCache<TypeKey, Result<Arc<Interface>, Vec<Diagnostic>>>,
    #[cfg(feature = "native")]
    mir: LruCache<MirKey, Result<Arc<mir::Program>, Vec<Diagnostic>>>,
    #[cfg(feature = "native")]
    clif: LruCache<MirKey, Result<Arc<String>, Vec<Diagnostic>>>,
    #[cfg(feature = "native")]
    objects: LruCache<MirKey, Result<Arc<Vec<u8>>, Vec<Diagnostic>>>,
    lints: LruCache<LintKey, Arc<lang_lint::LintReport>>,
    partial_analyses: LruCache<(TypeKey, u8), crate::PartialAnalysis>,
}

impl Default for CacheState {
    fn default() -> Self {
        Self {
            resource_paths: LruCache::new(64),
            stats: QueryStats::default(),
            decoded_interfaces: LruCache::new(128),
            parsed_files: LruCache::new(512),
            checks: LruCache::new(64),
            typed: LruCache::new(16),
            analysis: LruCache::new(16),
            interfaces: LruCache::new(32),
            #[cfg(feature = "native")]
            mir: LruCache::new(8),
            #[cfg(feature = "native")]
            clif: LruCache::new(8),
            #[cfg(feature = "native")]
            objects: LruCache::new(16),
            lints: LruCache::new(32),
            partial_analyses: LruCache::new(16),
        }
    }
}

pub struct IncrementalCache {
    disk_dir: Option<PathBuf>,
    state: Mutex<CacheState>,
}

impl std::fmt::Debug for IncrementalCache {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("IncrementalCache")
            .field("disk_dir", &self.disk_dir)
            .field("stats", &self.stats())
            .finish()
    }
}

impl Default for IncrementalCache {
    fn default() -> Self {
        Self::new()
    }
}

impl IncrementalCache {
    pub fn new() -> Self {
        Self {
            disk_dir: None,
            state: Mutex::new(CacheState::default()),
        }
    }

    pub fn with_disk_dir(dir: PathBuf) -> Self {
        Self {
            disk_dir: Some(dir),
            state: Mutex::new(CacheState::default()),
        }
    }

    #[cfg(feature = "native")]
    pub(crate) fn disk_dir(&self) -> Option<&Path> {
        self.disk_dir.as_deref()
    }

    pub fn stats(&self) -> QueryStats {
        self.lock().stats
    }

    pub fn reset_stats(&self) {
        self.lock().stats = QueryStats::default();
    }

    fn lock(&self) -> std::sync::MutexGuard<'_, CacheState> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    pub(crate) fn decode_interface(&self, bytes: &[u8]) -> Result<Arc<Interface>, String> {
        let digest = sha256(bytes);
        {
            let mut state = self.lock();
            if let Some(hit) = state.decoded_interfaces.get(&digest).cloned() {
                state.stats.interface_decode_hits += 1;
                return hit;
            }
            state.stats.interface_decode_misses += 1;
        }
        let decoded = Interface::decode(bytes).map(Arc::new);
        self.lock()
            .decoded_interfaces
            .insert(digest, decoded.clone());
        decoded
    }

    pub(crate) fn parse_file(
        &self,
        source: &SourceFile,
        kind: FileKind,
        content_hash: ContentDigest,
    ) -> Result<hir::File, Vec<Diagnostic>> {
        let key = ParseKey::new(source.id(), source.path().to_path_buf(), kind, content_hash);
        {
            let mut state = self.lock();
            if let Some(hit) = state.parsed_files.get(&key).cloned() {
                state.stats.parse_hits += 1;
                return hit;
            }
            state.stats.parse_misses += 1;
        }
        let lexed = lexer::lex_with_recovery(source);
        let parsed = if !lexed.diagnostics.is_empty() {
            Err(lexed.diagnostics)
        } else {
            let out = parser::parse_with_recovery(source, &lexed.tokens, kind);
            if !out.diagnostics.is_empty() {
                Err(out.diagnostics)
            } else {
                Ok(hir::File::new(source.clone(), kind, out.ast, lexed.tokens)
                    .with_trivia(lexed.trivia))
            }
        };
        self.lock().parsed_files.insert(key, parsed.clone());
        parsed
    }

    pub(crate) fn parse_file_partial(
        &self,
        source: &SourceFile,
        kind: FileKind,
        content_hash: ContentDigest,
    ) -> (hir::File, Vec<Diagnostic>) {
        let key = ParseKey::new(source.id(), source.path().to_path_buf(), kind, content_hash);
        {
            let mut state = self.lock();
            if let Some(Ok(hit)) = state.parsed_files.get(&key).cloned() {
                state.stats.parse_hits += 1;
                return (hit, Vec::new());
            }
            state.stats.parse_misses += 1;
        }
        let lexed = lexer::lex_with_recovery(source);
        let mut diags = lexed.diagnostics;
        let out = parser::parse_with_recovery(source, &lexed.tokens, kind);
        diags.extend(out.diagnostics);
        let hir_file =
            hir::File::new(source.clone(), kind, out.ast, lexed.tokens).with_trivia(lexed.trivia);
        if diags.is_empty() {
            self.lock().parsed_files.insert(key, Ok(hir_file.clone()));
        }
        (hir_file, diags)
    }

    pub(crate) fn get_check(&self, key: &CheckKey) -> Option<(SourceMap, CheckResult)> {
        let mut state = self.lock();
        if let Some(hit) = state.checks.get(key).cloned() {
            state.stats.check_hits += 1;
            return Some(hit);
        }
        state.stats.check_misses += 1;
        None
    }

    pub(crate) fn put_check(&self, mut key: CheckKey, sources: SourceMap, result: CheckResult) {
        self.seal_resources(&mut key.package);
        self.lock().checks.insert(key, (sources, result));
    }

    pub(crate) fn read_disk_check(&self, key: &CheckKey) -> Option<CheckResult> {
        let path = self.disk_path("check", "json", key)?;
        let Ok(bytes) = fs::read(&path) else {
            self.lock().stats.disk_misses += 1;
            return None;
        };
        let Ok(entry) = serde_json::from_slice::<DiskCheckEntry>(&bytes) else {
            self.lock().stats.disk_misses += 1;
            return None;
        };
        let Some(result) = entry.into_check_result() else {
            self.lock().stats.disk_misses += 1;
            return None;
        };
        self.lock().stats.disk_hits += 1;
        Some(result)
    }

    pub(crate) fn write_disk_check(&self, key: &CheckKey, result: &CheckResult) {
        if self.disk_dir.is_none() {
            return;
        }
        let mut key = key.clone();
        self.seal_resources(&mut key.package);
        let Some(path) = self.disk_path("check", "json", &key) else {
            return;
        };
        let entry = DiskCheckEntry::from(result);
        if let Ok(bytes) = serde_json::to_vec(&entry) {
            write_atomic(&path, &bytes);
        }
    }

    pub(crate) fn get_typed(&self, key: &TypeKey) -> Option<TypedResult> {
        let mut state = self.lock();
        if let Some(hit) = state.typed.get(key).cloned() {
            state.stats.type_hits += 1;
            return Some(hit);
        }
        state.stats.type_misses += 1;
        None
    }

    pub(crate) fn put_typed(&self, mut key: TypeKey, value: TypedResult) {
        self.seal_resources(&mut key.package);
        self.lock().typed.insert(key, value);
    }

    pub(crate) fn get_analysis(&self, key: &TypeKey) -> Option<AnalysisResult> {
        let mut state = self.lock();
        if let Some(hit) = state.analysis.get(key).cloned() {
            state.stats.access_hits += 1;
            return Some(hit);
        }
        state.stats.access_misses += 1;
        None
    }

    pub(crate) fn put_analysis(&self, mut key: TypeKey, value: AnalysisResult) {
        self.seal_resources(&mut key.package);
        self.lock().analysis.insert(key, value);
    }

    pub(crate) fn get_interface(
        &self,
        key: &TypeKey,
    ) -> Option<Result<Arc<Interface>, Vec<Diagnostic>>> {
        {
            let mut state = self.lock();
            if let Some(hit) = state.interfaces.get(key).cloned() {
                state.stats.interface_build_hits += 1;
                return Some(hit);
            }
            state.stats.interface_build_misses += 1;
        }
        let path = self.disk_path("iface", "rili", key)?;
        let Ok(bytes) = fs::read(&path) else {
            self.lock().stats.disk_misses += 1;
            return None;
        };
        let Ok(interface) = Interface::decode(&bytes) else {
            self.lock().stats.disk_misses += 1;
            return None;
        };
        let interface = Arc::new(interface);
        let mut state = self.lock();
        state.stats.disk_hits += 1;
        state
            .interfaces
            .insert(key.clone(), Ok(Arc::clone(&interface)));
        Some(Ok(interface))
    }

    pub(crate) fn put_interface(
        &self,
        mut key: TypeKey,
        value: Result<Arc<Interface>, Vec<Diagnostic>>,
    ) {
        self.seal_resources(&mut key.package);
        if let Ok(interface) = &value
            && let Some(path) = self.disk_path("iface", "rili", &key)
            && let Ok(bytes) = interface.encode()
        {
            write_atomic(&path, &bytes);
        }
        self.lock().interfaces.insert(key, value);
    }

    #[cfg(feature = "native")]
    pub(crate) fn get_mir(
        &self,
        key: &MirKey,
    ) -> Option<Result<Arc<mir::Program>, Vec<Diagnostic>>> {
        let mut state = self.lock();
        if let Some(hit) = state.mir.get(key).cloned() {
            state.stats.mir_hits += 1;
            return Some(hit);
        }
        state.stats.mir_misses += 1;
        None
    }

    #[cfg(feature = "native")]
    pub(crate) fn put_mir(
        &self,
        mut key: MirKey,
        value: Result<Arc<mir::Program>, Vec<Diagnostic>>,
    ) {
        self.seal_resources(&mut key.access.package);
        self.lock().mir.insert(key, value);
    }

    #[cfg(feature = "native")]
    pub(crate) fn get_mir_disk(
        &self,
        key: &MirKey,
    ) -> Option<Result<Arc<mir::Program>, Vec<Diagnostic>>> {
        {
            let mut state = self.lock();
            if let Some(hit) = state.mir.get(key).cloned() {
                state.stats.mir_hits += 1;
                return Some(hit);
            }
            state.stats.mir_misses += 1;
        }
        let path = self.disk_path("mir", "json", key)?;
        let Ok(bytes) = fs::read(&path) else {
            self.lock().stats.disk_misses += 1;
            return None;
        };
        let Ok(program) = serde_json::from_slice::<mir::Program>(&bytes) else {
            self.lock().stats.disk_misses += 1;
            return None;
        };
        let program = Arc::new(program);
        let mut state = self.lock();
        state.stats.disk_hits += 1;
        state.mir.insert(key.clone(), Ok(Arc::clone(&program)));
        Some(Ok(program))
    }

    #[cfg(feature = "native")]
    pub(crate) fn put_mir_disk(
        &self,
        mut key: MirKey,
        value: Result<Arc<mir::Program>, Vec<Diagnostic>>,
    ) {
        self.seal_resources(&mut key.access.package);
        if let Ok(program) = &value
            && let Some(path) = self.disk_path("mir", "json", &key)
            && let Ok(bytes) = serde_json::to_vec(&**program)
        {
            write_atomic(&path, &bytes);
            self.maybe_prune_disk_cache();
        }
        self.lock().mir.insert(key, value);
    }

    #[cfg(feature = "native")]
    pub(crate) fn get_cgu_object(&self, digest: &ContentDigest) -> Option<Vec<u8>> {
        let path = self.disk_path("cgu", "o", digest)?;
        let Ok(bytes) = fs::read(&path) else {
            self.lock().stats.disk_misses += 1;
            return None;
        };
        self.lock().stats.disk_hits += 1;
        Some(bytes)
    }

    #[cfg(feature = "native")]
    pub(crate) fn put_cgu_object(&self, digest: &ContentDigest, bytes: &[u8]) {
        if let Some(path) = self.disk_path("cgu", "o", digest) {
            write_atomic(&path, bytes);
            self.maybe_prune_disk_cache();
        }
    }

    #[cfg(feature = "native")]
    pub(crate) fn get_clif(&self, key: &MirKey) -> Option<Result<Arc<String>, Vec<Diagnostic>>> {
        let mut state = self.lock();
        if let Some(hit) = state.clif.get(key).cloned() {
            state.stats.clif_hits += 1;
            return Some(hit);
        }
        state.stats.clif_misses += 1;
        None
    }

    #[cfg(feature = "native")]
    pub(crate) fn put_clif(&self, mut key: MirKey, value: Result<Arc<String>, Vec<Diagnostic>>) {
        self.seal_resources(&mut key.access.package);
        self.lock().clif.insert(key, value);
    }

    #[cfg(feature = "native")]
    pub(crate) fn get_object(&self, key: &MirKey) -> Option<Result<Arc<Vec<u8>>, Vec<Diagnostic>>> {
        {
            let mut state = self.lock();
            if let Some(hit) = state.objects.get(key).cloned() {
                state.stats.object_hits += 1;
                return Some(hit);
            }
            state.stats.object_misses += 1;
        }
        let path = self.disk_path("obj", "o", key)?;
        let Ok(bytes) = fs::read(&path) else {
            self.lock().stats.disk_misses += 1;
            return None;
        };
        let object = Arc::new(bytes);
        let mut state = self.lock();
        state.stats.disk_hits += 1;
        state.objects.insert(key.clone(), Ok(Arc::clone(&object)));
        Some(Ok(object))
    }

    #[cfg(feature = "native")]
    pub(crate) fn put_object(&self, mut key: MirKey, value: Result<Arc<Vec<u8>>, Vec<Diagnostic>>) {
        self.seal_resources(&mut key.access.package);
        if let Ok(bytes) = &value
            && let Some(path) = self.disk_path("obj", "o", &key)
        {
            write_atomic(&path, bytes);
            self.maybe_prune_disk_cache();
        }
        self.lock().objects.insert(key, value);
    }

    pub(crate) fn get_lint(&self, key: &LintKey) -> Option<Arc<lang_lint::LintReport>> {
        {
            let mut state = self.lock();
            if let Some(hit) = state.lints.get(key).cloned() {
                state.stats.lint_hits += 1;
                return Some(hit);
            }
            state.stats.lint_misses += 1;
        }
        let path = self.disk_path("lint", "json", key)?;
        let Ok(bytes) = fs::read(&path) else {
            self.lock().stats.disk_misses += 1;
            return None;
        };
        let Ok(report) = serde_json::from_slice::<lang_lint::LintReport>(&bytes) else {
            self.lock().stats.disk_misses += 1;
            return None;
        };
        let report = Arc::new(report);
        let mut state = self.lock();
        state.stats.disk_hits += 1;
        state.lints.insert(key.clone(), Arc::clone(&report));
        Some(report)
    }

    pub(crate) fn put_lint(&self, mut key: LintKey, value: Arc<lang_lint::LintReport>) {
        self.seal_resources(&mut key.type_key.package);
        if let Some(path) = self.disk_path("lint", "json", &key)
            && let Ok(bytes) = serde_json::to_vec(&*value)
        {
            write_atomic(&path, &bytes);
            self.maybe_prune_disk_cache();
        }
        self.lock().lints.insert(key, value);
    }

    pub(crate) fn get_partial(&self, key: &(TypeKey, u8)) -> Option<crate::PartialAnalysis> {
        self.lock().partial_analyses.get(key).cloned()
    }

    pub(crate) fn put_partial(&self, mut key: (TypeKey, u8), value: crate::PartialAnalysis) {
        self.seal_resources(&mut key.0.package);
        self.lock().partial_analyses.insert(key, value);
    }

    fn maybe_prune_disk_cache(&self) {
        use std::sync::atomic::{AtomicU64, Ordering};
        static WRITES: AtomicU64 = AtomicU64::new(0);
        const PRUNE_INTERVAL: u64 = 64;
        const MAX_ENTRIES: usize = 512;
        const KEEP_ENTRIES: usize = 384;

        let count = WRITES.fetch_add(1, Ordering::Relaxed);
        if !count.is_multiple_of(PRUNE_INTERVAL) {
            return;
        }
        let Some(base) = self.disk_dir.as_ref() else {
            return;
        };
        let dir = base.join(format!("v{DISK_SCHEMA_VERSION}"));
        let Ok(read_dir) = fs::read_dir(&dir) else {
            return;
        };
        let now = std::time::SystemTime::now();
        let mut entries: Vec<(std::time::SystemTime, PathBuf)> = Vec::new();
        for entry in read_dir.flatten() {
            let path = entry.path();
            if !path.is_file() {
                continue;
            }
            let modified = entry
                .metadata()
                .ok()
                .and_then(|m| m.modified().ok())
                .unwrap_or(std::time::UNIX_EPOCH);
            entries.push((modified, path));
        }
        if entries.len() <= MAX_ENTRIES {
            return;
        }
        entries.sort_by_key(|b| std::cmp::Reverse(b.0));
        for (modified, path) in entries.into_iter().skip(KEEP_ENTRIES) {
            let too_fresh = now
                .duration_since(modified)
                .is_ok_and(|age| age.as_secs() < 60);
            if !too_fresh {
                let _ = fs::remove_file(path);
            }
        }
    }

    fn disk_path<K: Serialize>(&self, prefix: &str, ext: &str, key: &K) -> Option<PathBuf> {
        let dir = self.disk_dir.as_ref()?;
        let payload = serde_json::to_vec(&(
            DISK_SCHEMA_VERSION,
            env!("CARGO_PKG_VERSION"),
            compiler_fingerprint(),
            std::env::consts::ARCH,
            std::env::consts::OS,
            prefix,
            key,
        ))
        .ok()?;
        let hash = hex_digest(&sha256(&payload));
        Some(
            dir.join(format!("v{DISK_SCHEMA_VERSION}"))
                .join(format!("{prefix}-{hash}.{ext}")),
        )
    }
}

pub(crate) fn compiler_fingerprint() -> &'static str {
    static FINGERPRINT: OnceLock<String> = OnceLock::new();
    FINGERPRINT.get_or_init(|| {
        if let Ok(exe) = std::env::current_exe() {
            let canon = fs::canonicalize(&exe).unwrap_or(exe);
            if let Ok(meta) = fs::metadata(&canon) {
                let len = meta.len();
                let modified_nanos = meta
                    .modified()
                    .ok()
                    .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
                    .map_or(0u128, |d| d.as_nanos());
                let payload = format!(
                    "{}\0{}\0{}\0{}",
                    env!("CARGO_PKG_VERSION"),
                    canon.display(),
                    len,
                    modified_nanos
                );
                return hex_digest(&sha256(payload.as_bytes()));
            }
        }
        env!("CARGO_PKG_VERSION").to_owned()
    })
}

fn hex_digest(bytes: &ContentDigest) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        use std::fmt::Write as _;
        let _ = write!(out, "{byte:02x}");
    }
    out
}

fn write_atomic(path: &Path, bytes: &[u8]) {
    use std::sync::atomic::{AtomicU64, Ordering};
    static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

    let Some(parent) = path.parent() else {
        return;
    };
    if fs::create_dir_all(parent).is_err() {
        return;
    }
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp = path.with_extension(format!("tmp.{}.{seq}", std::process::id()));
    if fs::write(&tmp, bytes).is_ok() {
        let _ = fs::rename(&tmp, path);
    }
}

#[derive(Serialize, Deserialize)]
struct DiskLabel {
    span: (u32, usize, usize),
    message: String,
}

#[derive(Serialize, Deserialize)]
struct DiskDiagnostic {
    severity: String,
    code: Option<String>,
    primary: Option<(u32, usize, usize)>,
    message: String,
    labels: Vec<DiskLabel>,
    notes: Vec<String>,
    help: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    tags: Vec<lang_source::fix::DiagnosticTag>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    fixes: Vec<lang_source::fix::Fix>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    auto_fix: Option<lang_source::fix::FixSafety>,
}

#[derive(Serialize, Deserialize)]
struct DiskCheckEntry {
    diagnostics: Vec<DiskDiagnostic>,
    signatures: BTreeMap<String, String>,
    file_paths: BTreeMap<u32, PathBuf>,
}

impl From<&CheckResult> for DiskCheckEntry {
    fn from(result: &CheckResult) -> Self {
        Self {
            diagnostics: result
                .diagnostics
                .iter()
                .map(|diag| DiskDiagnostic {
                    severity: diag.severity.as_str().to_owned(),
                    code: diag.code.map(|code| code.as_str().to_owned()),
                    primary: diag.primary.map(|span| (span.file.0, span.start, span.end)),
                    message: diag.message.clone(),
                    labels: diag
                        .labels()
                        .iter()
                        .map(|label| DiskLabel {
                            span: (label.span.file.0, label.span.start, label.span.end),
                            message: label.message.clone(),
                        })
                        .collect(),
                    notes: diag.notes().to_vec(),
                    help: diag.help().to_vec(),
                    tags: diag.tags().to_vec(),
                    fixes: diag.fixes().to_vec(),
                    auto_fix: diag.auto_fix_hint(),
                })
                .collect(),
            signatures: result.signatures.clone(),
            file_paths: result
                .file_paths
                .iter()
                .map(|(id, path)| (id.0, path.clone()))
                .collect(),
        }
    }
}

impl DiskCheckEntry {
    fn into_check_result(self) -> Option<CheckResult> {
        let mut diagnostics = Vec::with_capacity(self.diagnostics.len());
        for item in self.diagnostics {
            let severity = match item.severity.as_str() {
                "warning" => lang_source::diag::Severity::Warning,
                _ => lang_source::diag::Severity::Error,
            };
            let code = match item.code {
                Some(text) => Some(text.parse::<Code>().ok()?),
                None => None,
            };
            let primary = item
                .primary
                .map(|(file, start, end)| Span::new(FileId(file), start, end));
            let mut diag = Diagnostic::unsupported(item.message);
            diag.severity = severity;
            diag.code = code;
            diag.primary = primary;
            for label in item.labels {
                diag = diag.with_label(
                    Span::new(FileId(label.span.0), label.span.1, label.span.2),
                    label.message,
                );
            }
            for note in item.notes {
                diag = diag.with_note(note);
            }
            for help in item.help {
                diag = diag.with_help(help);
            }
            for tag in item.tags {
                diag = diag.with_tag(tag);
            }
            for fix in item.fixes {
                diag = diag.with_fix(fix);
            }
            if let Some(safety) = item.auto_fix {
                diag = diag.with_auto_fix(safety);
            }
            diagnostics.push(diag);
        }
        let file_paths = self
            .file_paths
            .into_iter()
            .map(|(id, path)| (FileId(id), path))
            .collect();
        Some(CheckResult {
            diagnostics,
            signatures: self.signatures,
            file_paths,
        })
    }
}
