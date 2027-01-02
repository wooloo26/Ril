//! Compilation of the embedded library has two inputs: the immutable
//! declaration catalog and the static computations needed by its consumers.
//! No compilation here enters the package driver or reads user sources.
//!
//! Embedded stdlib files with body-only macro invocations are expanded lazily
//! per file and cached per target so cold commands pay only for the stdlib
//! modules they actually use.
use lang_hir::{File, Library, Program};
mod dependency;
pub(crate) use dependency::StaticEntry;
use lang_source::{
    diag::Diagnostic,
    span::{FileId, Span},
    target::CompileTarget,
};
use std::{
    collections::BTreeMap,
    sync::{Arc, Mutex, OnceLock},
};

type Prepared = Result<Library, Vec<Diagnostic>>;
type ExpandedFile = Result<File, Vec<Diagnostic>>;

struct TargetCache {
    base: OnceLock<Prepared>,
    library: Mutex<Option<Library>>,
    files: Mutex<BTreeMap<FileId, Arc<OnceLock<ExpandedFile>>>>,
}

impl TargetCache {
    fn new() -> Self {
        Self {
            base: OnceLock::new(),
            library: Mutex::new(None),
            files: Mutex::new(BTreeMap::new()),
        }
    }

    fn base_library(&self, target: CompileTarget) -> Prepared {
        self.base
            .get_or_init(|| {
                let library = Library::declarations(target);
                let decls = library.pending_declaration_sources();
                if decls.is_empty() {
                    Ok(library)
                } else {
                    dependency::prepare_library(|| expand(library, decls))
                }
            })
            .clone()
    }

    fn current_library(&self, target: CompileTarget) -> Prepared {
        let guard = self
            .library
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        if let Some(lib) = guard.as_ref() {
            return Ok(lib.clone());
        }
        drop(guard);
        let base = self.base_library(target)?;
        let mut guard = self
            .library
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        Ok(guard.get_or_insert_with(|| base).clone())
    }

    fn expand_files(&self, target: CompileTarget, needed: Vec<File>) -> Prepared {
        let mut expanded_results = Vec::with_capacity(needed.len());
        for file in needed {
            let file_id = file.id;
            let cell = self
                .files
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                .entry(file_id)
                .or_default()
                .clone();
            let expanded = cell
                .get_or_init(|| {
                    let snapshot = self.base_library(target)?;
                    let updated = dependency::prepare_library(|| expand(snapshot, vec![file]))?;
                    updated.prepared_file(file_id).cloned().ok_or_else(|| {
                        vec![Diagnostic::unsupported(format!(
                            "missing expanded embedded stdlib file {file_id:?}"
                        ))]
                    })
                })
                .clone()?;
            expanded_results.push(expanded);
        }
        let mut guard = self
            .library
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let lib = match guard.as_mut() {
            Some(lib) => lib,
            None => {
                drop(guard);
                let base = self.base_library(target)?;
                guard = self
                    .library
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                guard.get_or_insert_with(|| base)
            }
        };
        for file in expanded_results {
            lib.insert_expanded(file);
        }
        Ok(lib.clone())
    }
}

fn target_cache(target: CompileTarget) -> Arc<TargetCache> {
    static CACHES: Mutex<BTreeMap<CompileTarget, Arc<TargetCache>>> = Mutex::new(BTreeMap::new());
    CACHES
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .entry(target)
        .or_insert_with(|| Arc::new(TargetCache::new()))
        .clone()
}

/// Eagerly expand and cache all remaining embedded stdlib files for `target`.
/// Used before full-stdlib verification and `inspect_stdlib(None)`.
pub fn prepare_full_stdlib(target: CompileTarget) -> Result<(), Vec<Diagnostic>> {
    let cache = target_cache(target);
    let current = cache.current_library(target)?;
    let pending = current.pending_sources();
    if !pending.is_empty() {
        cache.expand_files(target, pending)?;
    }
    Ok(())
}

/// Expand and cache a specific subset of embedded stdlib files for `target`.
pub fn prepare_stdlib_files(
    target: CompileTarget,
    files: Vec<File>,
) -> Result<(), Vec<Diagnostic>> {
    if files.is_empty() {
        return Ok(());
    }
    let cache = target_cache(target);
    cache.expand_files(target, files)?;
    Ok(())
}

/// A working copy can share an embedded file's ID across several fix
/// passes. Drop cached edits and keep stale locations out of fix synthesis.
fn isolate_library_diagnostics(errors: &mut [Diagnostic], files: &[File]) {
    for error in errors {
        let shadowed = |span: Span| files.iter().find(|file| file.id == span.file);
        if let Some(span) = error.primary
            && let Some(file) = shadowed(span)
        {
            error.message = format!(
                "embedded {} at bytes {}..{}: {}",
                file.path.display(),
                span.start,
                span.end,
                error.message
            );
        }
        error.project_spans(|span| {
            if shadowed(span).is_some() {
                Span::new(FileId::BUILTIN, 0, 0)
            } else {
                span
            }
        });
    }
}

fn expand(library: Library, mut files: Vec<File>) -> Prepared {
    let Some(entry) = files.first().map(|file| file.id) else {
        return Ok(library);
    };
    let errors = crate::prepare_expansions(
        &mut files,
        library.target(),
        None,
        |probes| library.lower_with_packages(probes, entry, BTreeMap::new(), BTreeMap::new(), true),
        |program| crate::check_partial(program, None),
    );
    if !errors.is_empty() {
        return Err(errors);
    }
    library.expand(files)
}

pub fn lower(files: Vec<File>, entry: FileId) -> Result<Program, Vec<Diagnostic>> {
    lower_for_target(files, entry, CompileTarget::Native)
}

pub fn lower_for_target(
    files: Vec<File>,
    entry: FileId,
    target: CompileTarget,
) -> Result<Program, Vec<Diagnostic>> {
    lower_with_packages(files, entry, target, BTreeMap::new(), BTreeMap::new())
}

pub fn lower_with_packages(
    files: Vec<File>,
    entry: FileId,
    target: CompileTarget,
    package_names: BTreeMap<String, String>,
    dep_mounts: BTreeMap<(String, String), String>,
) -> Result<Program, Vec<Diagnostic>> {
    let cache = target_cache(target);
    let mut library = cache.current_library(target).map_err(|mut errors| {
        isolate_library_diagnostics(&mut errors, &files);
        errors
    })?;
    loop {
        let (program, errors) = library.lower_with_packages(
            files.clone(),
            entry,
            package_names.clone(),
            dep_mounts.clone(),
            false,
        );
        if !errors.is_empty() {
            return Err(errors);
        }
        let needed = program.reachable_expansion_dependencies();
        if needed.is_empty() {
            return Ok(program);
        }
        drop(program);
        library = cache.expand_files(target, needed).map_err(|mut errors| {
            isolate_library_diagnostics(&mut errors, &files);
            errors
        })?;
    }
}

/// Lowering variant for IDE/LSP use that always returns the partially resolved
/// `Program` alongside any HIR diagnostics.
pub fn lower_partial(files: Vec<File>, entry: FileId) -> (Program, Vec<Diagnostic>) {
    lower_partial_for_target(files, entry, CompileTarget::Native)
}

pub fn lower_partial_for_target(
    files: Vec<File>,
    entry: FileId,
    target: CompileTarget,
) -> (Program, Vec<Diagnostic>) {
    lower_partial_with_packages(files, entry, target, BTreeMap::new(), BTreeMap::new())
}

pub fn lower_partial_with_packages(
    files: Vec<File>,
    entry: FileId,
    target: CompileTarget,
    package_names: BTreeMap<String, String>,
    dep_mounts: BTreeMap<(String, String), String>,
) -> (Program, Vec<Diagnostic>) {
    let cache = target_cache(target);
    let mut library = match cache.current_library(target) {
        Ok(lib) => lib,
        Err(mut errors) => {
            isolate_library_diagnostics(&mut errors, &files);
            let (program, current) = Library::declarations(target).lower_with_packages(
                files,
                entry,
                package_names,
                dep_mounts,
                true,
            );
            errors.extend(current);
            return (program, errors);
        }
    };
    loop {
        let (program, mut errors) = library.lower_with_packages(
            files.clone(),
            entry,
            package_names.clone(),
            dep_mounts.clone(),
            true,
        );
        let needed = program.reachable_expansion_dependencies();
        if needed.is_empty() {
            return (program, errors);
        }
        match cache.expand_files(target, needed) {
            Ok(next) => {
                drop(program);
                library = next;
            }
            Err(mut lib_errors) => {
                isolate_library_diagnostics(&mut lib_errors, &files);
                errors.extend(lib_errors);
                return (program, errors);
            }
        }
    }
}

#[cfg(test)]
mod tests;
