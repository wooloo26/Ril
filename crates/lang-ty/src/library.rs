//! Compilation of the embedded library has two inputs: the immutable
//! declaration catalog and the static computations needed by its consumers.
//! No compilation here enters the package driver or reads user sources.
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

/// Each target owns its expansion results. The library uses its own
/// default fuel. A caller's budget applies only to its own expansions.
fn prepared(target: CompileTarget, files: &[File]) -> Prepared {
    static LIBRARIES: Mutex<BTreeMap<CompileTarget, Arc<OnceLock<Prepared>>>> =
        Mutex::new(BTreeMap::new());
    let cell = LIBRARIES
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .entry(target)
        .or_default()
        .clone();
    cell.get_or_init(|| {
        let library = Library::declarations(target);
        let files = library.pending_sources();
        dependency::prepare_library(|| expand(library, files))
    })
    .clone()
    .map_err(|mut errors| {
        isolate_library_diagnostics(&mut errors, files);
        errors
    })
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
    let (program, errors) = prepared(target, &files)?.lower_with_packages(
        files,
        entry,
        package_names,
        dep_mounts,
        false,
    );
    if errors.is_empty() {
        Ok(program)
    } else {
        Err(errors)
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
    match prepared(target, &files) {
        Ok(library) => library.lower_with_packages(files, entry, package_names, dep_mounts, true),
        Err(mut errors) => {
            let (program, current) = Library::declarations(target).lower_with_packages(
                files,
                entry,
                package_names,
                dep_mounts,
                true,
            );
            errors.extend(current);
            (program, errors)
        }
    }
}

#[cfg(test)]
mod tests;
