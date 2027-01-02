//! A compiler-owned static call is identified by an ordinary import and a
//! resolved declaration. A dependency may itself need expanded library code.
//! Never hold a cache lock while lowering, checking or invoking a dependency.
use crate::TypedProgram;
use lang_hir::{DefinitionId, File, Library, Program};
use lang_source::{
    diag::{Code, Diagnostic},
    span::{FileId, Span},
    target::CompileTarget,
};
use lang_syntax::{
    lexer,
    parser::{self, FileKind},
};
use std::{
    cell::RefCell,
    collections::BTreeMap,
    path::Path,
    sync::{Arc, Mutex},
};

type Resolve = fn(&Program, Span) -> Result<DefinitionId, Vec<Diagnostic>>;
pub(crate) struct StaticEntry {
    module: &'static str,
    resolve: Resolve,
    // Bound memory to one checked budget per target. Concurrent targets do
    // not evict one another while expanding the same library sources.
    cached: Mutex<BTreeMap<CompileTarget, Arc<Dependency>>>,
}

pub(crate) struct Dependency {
    pub program: TypedProgram,
    pub root: DefinitionId,
    budget: Option<u64>,
}

// Probes can discard evaluation errors and retry with more precise types.
// Loading a dependency does not depend on its arguments. Preserve the
// original failure, including its source locations, for this build only.
#[derive(Default)]
struct Build {
    failure: Option<Vec<Diagnostic>>,
}

thread_local! {
    static ACTIVE: RefCell<Vec<(&'static StaticEntry, Span)>> = const { RefCell::new(Vec::new()) };
    static BUILD: RefCell<Option<Build>> = const { RefCell::new(None) };
}

pub(super) fn prepare_library(prepare: impl FnOnce() -> super::Prepared) -> super::Prepared {
    struct Restore(Option<Build>);
    impl Drop for Restore {
        fn drop(&mut self) {
            BUILD.set(self.0.take());
        }
    }
    let _restore = Restore(BUILD.replace(Some(Build::default())));
    let result = prepare();
    match BUILD.take().and_then(|build| build.failure) {
        Some(errors) => Err(errors),
        None => result,
    }
}

struct Active;
impl Drop for Active {
    fn drop(&mut self) {
        ACTIVE.with(|active| {
            active.borrow_mut().pop();
        });
    }
}

impl StaticEntry {
    pub(crate) const fn new(module: &'static str, resolve: Resolve) -> Self {
        Self {
            module,
            resolve,
            cached: Mutex::new(BTreeMap::new()),
        }
    }

    pub(crate) fn load(
        &'static self,
        target: CompileTarget,
        budget: Option<u64>,
        site: Span,
    ) -> Result<Arc<Dependency>, Vec<Diagnostic>> {
        if let Some(errors) = BUILD.with_borrow(|build| build.as_ref()?.failure.clone()) {
            return Err(errors);
        }
        let result = self.load_entry(target, budget, site);
        if let Err(errors) = &result {
            BUILD.with_borrow_mut(|build| {
                if let Some(build) = build {
                    build.failure.get_or_insert_with(|| errors.clone());
                }
            });
        }
        result
    }

    fn load_entry(
        &'static self,
        target: CompileTarget,
        budget: Option<u64>,
        site: Span,
    ) -> Result<Arc<Dependency>, Vec<Diagnostic>> {
        let _active = ACTIVE.with(|active| {
            let mut stack = active.borrow_mut();
            if let Some(start) = stack
                .iter()
                .position(|(entry, _)| std::ptr::eq(*entry, self))
            {
                let mut error = Diagnostic::error(
                    Code::E0811,
                    site,
                    "cyclic compile-time expansion dependency",
                );
                for (entry, span) in stack.iter().skip(start) {
                    error = error.with_label(*span, format!("waiting for {}", entry.module));
                }
                return Err(vec![error]);
            }
            stack.push((self, site));
            Ok(Active)
        })?;
        if let Some(entry) = self
            .cached
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .get(&target)
            && entry.budget == budget
        {
            return Ok(Arc::clone(entry));
        }

        // This import gives the compiler exactly the access of a source
        // caller. Only this isolated program is cached, never its arguments.
        let path = Path::new("pkg/static_dependency.ril");
        let id = FileId::from_path(path);
        let source = lang_source::span::SourceFile::from_bytes(
            id,
            path.to_owned(),
            format!("use {}\n", self.module).as_bytes(),
        )
        .map_err(|error| vec![error])?;
        let tokens = lexer::lex(&source).map_err(|error| vec![error])?;
        let syntax =
            parser::parse(&source, &tokens, FileKind::Module).map_err(|error| vec![error])?;
        let mut caller = File::new(source, FileKind::Module, syntax, tokens);
        caller.set_expansion_budget(budget);
        let mut library = Library::declarations(target);
        loop {
            let (hir, errors) = library.lower_with_packages(
                vec![caller.clone()],
                id,
                BTreeMap::new(),
                BTreeMap::new(),
                true,
            );
            let root = (self.resolve)(&hir, caller.source().span(0, 0))?;
            let pending = hir.expansion_dependencies(root);
            if pending.is_empty() {
                hir.check_static_resolution(root, errors)?;
                let program = crate::check_static_dependency(hir, budget, root)?;
                let entry = Arc::new(Dependency {
                    program,
                    root,
                    budget,
                });
                self.cached
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner)
                    .insert(target, Arc::clone(&entry));
                return Ok(entry);
            }
            // Every step completes at least one new source. Re-resolve the
            // entry afterwards: no ID from a provisional program may escape.
            drop(hir);
            library = super::expand(library, pending)?;
        }
    }
}
