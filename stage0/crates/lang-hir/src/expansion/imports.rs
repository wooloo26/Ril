//! Resolve the compile-time namespace before ordinary declaration collection.
//! Declaration identifiers refer to the original file, including for imports
//! whose ordinary expression bodies have already been expanded.
use std::{
    collections::{BTreeMap, BTreeSet},
    path::PathBuf,
};

use lang_source::{
    diag::{Code, Diagnostic},
    span::{FileId, Span},
};
use lang_syntax::{
    parser::FileKind,
    syntax::{Import, ImportTarget, Name, StmtId, StmtKind, Visibility},
};

use crate::{File, Program, ScopeId, builtins, module_name};

pub(crate) fn definition_file(program: &Program, id: FileId) -> Option<&File> {
    program.files.get(&id.0).map(File::original).or_else(|| {
        builtins::stdlib_modules()
            .iter()
            .find(|module| module.file.id == id)
            .map(|module| &module.file)
    })
}

#[derive(Clone, Copy, Debug)]
struct Binding {
    file: FileId,
    declaration: StmtId,
    visibility: Visibility,
}

type Members = BTreeMap<String, Binding>;

struct Index<'a> {
    mounts: &'a BTreeMap<(String, String), String>,
    modules: BTreeMap<PathBuf, &'a File>,
    resolving: BTreeSet<FileId>,
    resolved: BTreeMap<FileId, Members>,
}

fn mount(file: &File) -> &str {
    file.path
        .iter()
        .next()
        .and_then(|component| component.to_str())
        .filter(|_| file.path.components().count() >= 2)
        .unwrap_or("pkg")
}

fn qualify(prefix: &str, name: &str) -> String {
    if prefix.is_empty() {
        name.to_owned()
    } else {
        format!("{prefix}::{name}")
    }
}

fn insert(
    members: &mut Members,
    key: String,
    binding: Binding,
    span: Span,
) -> Result<(), Diagnostic> {
    if let Some(previous) = members.get(&key)
        && (previous.file != binding.file || previous.declaration != binding.declaration)
    {
        return Err(Diagnostic::error(
            Code::E0203,
            span,
            format!("duplicate macro binding '{key}'"),
        ));
    }
    members.insert(key, binding);
    Ok(())
}

impl<'a> Index<'a> {
    fn embedded(mounts: &'a BTreeMap<(String, String), String>) -> Self {
        let modules = builtins::stdlib_modules()
            .iter()
            .map(|module| (PathBuf::from(module.import_key), module.file.original()))
            .collect();
        Self {
            mounts,
            modules,
            resolving: BTreeSet::new(),
            resolved: BTreeMap::new(),
        }
    }

    fn new(program: &'a Program) -> Self {
        let mut index = Self::embedded(&program.dep_mounts);
        for file in program
            .files()
            .filter(|file| file.kind != FileKind::Executable)
        {
            index
                .modules
                .insert(program.module_key_for(&file.path), file.original());
        }
        index
    }

    fn target(&self, caller: &File, parts: &[Name]) -> Option<&'a File> {
        let anchor = &parts.first()?.value;
        let package = mount(caller);
        let root = if anchor == "pkg" {
            package
        } else {
            self.mounts
                .get(&(package.to_owned(), anchor.clone()))
                .map_or(anchor.as_str(), String::as_str)
        };
        let mut key = PathBuf::from(root);
        key.extend(parts.iter().skip(1).map(|segment| &segment.value));
        let file = *self.modules.get(&key)?;
        if file.id == caller.id
            || (file
                .path
                .file_stem()
                .and_then(|name| name.to_str())
                .is_some_and(|name| name.ends_with("_test"))
                && !crate::is_test_module_path(&caller.path))
        {
            return None;
        }
        Some(file)
    }

    fn module(&mut self, file: &File) -> Result<Members, Diagnostic> {
        if let Some(cached) = self.resolved.get(&file.id) {
            return Ok(cached.clone());
        }
        if !self.resolving.insert(file.id) {
            // Sibling files may import each other. Their direct declarations
            // are visible even before any re-export is resolved.
            return self.scope(file, &file.ast.items, false);
        }
        let members = self.scope(file, &file.ast.items, true)?;
        self.resolving.remove(&file.id);
        self.resolved.insert(file.id, members.clone());
        Ok(members)
    }

    fn scope(
        &mut self,
        file: &File,
        items: &[StmtId],
        imports: bool,
    ) -> Result<Members, Diagnostic> {
        let mut members = Members::new();
        let mut children = BTreeMap::new();
        for &declaration in items {
            let statement = file.ast.stmt(declaration);
            let visibility = statement.value.visibility;
            match &statement.value.kind {
                StmtKind::Macro(definition) => {
                    insert(
                        &mut members,
                        definition.name.value.clone(),
                        Binding {
                            file: file.id,
                            declaration,
                            visibility,
                        },
                        definition.name.span,
                    )?;
                }
                StmtKind::Sub { name, items, .. } => {
                    let child = self.scope(file, items, imports)?;
                    for (key, &binding) in &child {
                        if binding.visibility != Visibility::Private {
                            insert(
                                &mut members,
                                qualify(&name.value, key),
                                Binding {
                                    visibility: binding.visibility.min(visibility),
                                    ..binding
                                },
                                name.span,
                            )?;
                        }
                    }
                    children.insert(name.value.as_str(), child);
                }
                _ => {}
            }
        }
        if !imports {
            return Ok(members);
        }
        // Resolve file imports first so local selections may use aliases
        // regardless of declaration order.
        for file_import in [true, false] {
            for &item in items {
                let statement = file.ast.stmt(item);
                let StmtKind::Import(import) = &statement.value.kind else {
                    continue;
                };
                if import.file.is_some() != file_import {
                    continue;
                }
                let (source, prefix, required_visibility) = if let Some(parts) = &import.file {
                    let Some(target) = self.target(file, parts) else {
                        continue;
                    };
                    (
                        self.module(target)?,
                        import.modules.as_slice(),
                        if mount(target) == mount(file) {
                            Visibility::Package
                        } else {
                            Visibility::Public
                        },
                    )
                } else if let Some((first, tail)) = import.modules.split_first() {
                    if let Some(child) = children.get(first.value.as_str()) {
                        // A same-file facade may forward a public member of a
                        // private sub without publishing the namespace itself.
                        (child.clone(), tail, Visibility::Package)
                    } else {
                        (
                            members.clone(),
                            import.modules.as_slice(),
                            Visibility::Private,
                        )
                    }
                } else {
                    continue;
                };
                Self::bind_import(
                    &mut members,
                    &source,
                    import,
                    prefix,
                    required_visibility,
                    statement.value.visibility,
                    statement.span,
                )?;
            }
        }
        Ok(members)
    }

    fn bind_import(
        members: &mut Members,
        source: &Members,
        import: &Import,
        prefix: &[Name],
        required_visibility: Visibility,
        visibility: Visibility,
        span: Span,
    ) -> Result<(), Diagnostic> {
        let path = prefix
            .iter()
            .map(|part| part.value.as_str())
            .collect::<Vec<_>>()
            .join("::");
        let selected = match &import.target {
            ImportTarget::Module(Some(alias)) => alias.value.clone(),
            ImportTarget::Module(None) => {
                if let Some(last) = import.modules.last() {
                    last.value.clone()
                } else if let Some(last) = import.file.as_ref().and_then(|parts| parts.last()) {
                    module_name(last)?.value
                } else {
                    return Ok(());
                }
            }
            _ => String::new(),
        };
        for (key, &binding) in source {
            if required_visibility.max(visibility) > binding.visibility {
                continue;
            }
            let relative = if path.is_empty() {
                key.as_str()
            } else if let Some(relative) = key
                .strip_prefix(&path)
                .and_then(|name| name.strip_prefix("::"))
            {
                relative
            } else {
                continue;
            };
            let imported = Binding {
                visibility,
                ..binding
            };
            match &import.target {
                ImportTarget::Items(items) => {
                    for (name, alias) in items {
                        let local = alias.as_ref().unwrap_or(name);
                        if relative == name.value {
                            insert(members, local.value.clone(), imported, local.span)?;
                        } else if let Some(tail) = relative
                            .strip_prefix(&name.value)
                            .and_then(|name| name.strip_prefix("::"))
                        {
                            insert(members, qualify(&local.value, tail), imported, local.span)?;
                        }
                    }
                }
                ImportTarget::Module(_) | ImportTarget::Glob => {
                    insert(members, qualify(&selected, relative), imported, span)?;
                }
            }
        }
        Ok(())
    }
}

/// Prelude declarations are resolved once through the same import rules
/// that apply to source modules. They never become re-exports of a consumer.
pub(crate) fn prelude_macros() -> &'static BTreeMap<String, Span> {
    static PRELUDE: std::sync::OnceLock<BTreeMap<String, Span>> = std::sync::OnceLock::new();
    PRELUDE.get_or_init(|| {
        let mounts = BTreeMap::new();
        let mut index = Index::embedded(&mounts);
        let Some(&prelude) = index.modules.get(std::path::Path::new("std/prelude")) else {
            lang_source::ice!("missing embedded prelude")
        };
        let members = index
            .module(prelude)
            .unwrap_or_else(|error| lang_source::ice!("invalid prelude import: {error}"));
        members
            .into_iter()
            .filter_map(|(name, binding)| {
                if binding.visibility != Visibility::Public {
                    return None;
                }
                let file = index
                    .modules
                    .values()
                    .find(|file| file.id == binding.file)?;
                let StmtKind::Macro(declaration) = &file.ast.stmt(binding.declaration).value.kind
                else {
                    return None;
                };
                Some((name, declaration.name.span))
            })
            .collect()
    })
}

/// Include local and imported declarations, preserving aliases and the
/// actual definition in its original source file.
pub(crate) fn macro_bindings(
    program: &Program,
    caller: &File,
) -> Result<Vec<(String, FileId, StmtId)>, Diagnostic> {
    Ok(Index::new(program)
        .module(caller.original())?
        .into_iter()
        .map(|(path, binding)| (path, binding.file, binding.declaration))
        .collect())
}

/// Source spans identify scopes even after declaration bodies have been
/// copied to a temporary file. Dependencies retain their internal namespaces,
/// independently of which public names the caller has imported or renamed.
#[derive(Debug, Default)]
pub(crate) struct MacroScopes {
    files: BTreeMap<FileId, Vec<MacroScope>>,
}

#[derive(Debug)]
struct MacroScope {
    span: Span,
    parent: Option<usize>,
    children: BTreeMap<String, usize>,
    members: BTreeMap<String, Span>,
}

impl MacroScopes {
    pub(crate) fn collect(
        program: &Program,
        caller: &File,
    ) -> Result<(Self, Vec<(FileId, StmtId)>), Diagnostic> {
        let mut index = Index::new(program);
        let mut table = Self::default();
        let mut pending = BTreeSet::from([caller.id]);
        let mut copies = BTreeMap::new();
        while let Some(owner) = pending.pop_first() {
            if table.files.contains_key(&owner) {
                continue;
            }
            let source = if owner == caller.id {
                caller.original()
            } else {
                definition_file(program, owner).ok_or_else(|| {
                    Diagnostic::error(
                        Code::E0204,
                        caller.source().span(0, 0),
                        "macro definition file is unavailable",
                    )
                })?
            };
            let mut scopes = Vec::<MacroScope>::new();
            let mut work = vec![(
                None::<(usize, String)>,
                source.source().span(0, source.source_text().len()),
                source.ast.items.as_slice(),
            )];
            while let Some((parent, span, items)) = work.pop() {
                let mut members = BTreeMap::new();
                for (path, binding) in index.scope(source, items, true)? {
                    let definition = if binding.file == caller.id {
                        caller.original()
                    } else {
                        definition_file(program, binding.file).ok_or_else(|| {
                            Diagnostic::error(
                                Code::E0204,
                                span,
                                "macro definition file is unavailable",
                            )
                        })?
                    };
                    let StmtKind::Macro(declaration) =
                        &definition.ast.stmt(binding.declaration).value.kind
                    else {
                        continue;
                    };
                    members.insert(path, declaration.name.span);
                    if binding.file != caller.id {
                        pending.insert(binding.file);
                        copies.insert(declaration.name.span, (binding.file, binding.declaration));
                    }
                }
                let current = scopes.len();
                if let Some((index, name)) = &parent
                    && let Some(scope) = scopes.get_mut(*index)
                {
                    scope.children.insert(name.clone(), current);
                }
                scopes.push(MacroScope {
                    span,
                    parent: parent.map(|(id, _)| id),
                    members,
                    children: BTreeMap::new(),
                });
                for &id in items {
                    let node = source.ast.stmt(id);
                    if let StmtKind::Sub { name, items } = &node.value.kind {
                        work.push((
                            Some((current, name.value.clone())),
                            node.span,
                            items.as_slice(),
                        ));
                    }
                }
            }
            table.files.insert(owner, scopes);
        }
        Ok((table, copies.into_values().collect()))
    }

    pub(super) fn contains(&self, site: Span, name: &str) -> Option<bool> {
        let scope = self
            .files
            .get(&site.file)?
            .iter()
            .rev()
            .find(|scope| scope.span.start <= site.start && site.end <= scope.span.end)?;
        Some(scope.members.contains_key(name))
    }

    pub(super) fn resolve(
        &self,
        site: Span,
        path: &lang_syntax::syntax::Path,
    ) -> Result<Span, Diagnostic> {
        let unresolved = || {
            Diagnostic::error(
                Code::E0204,
                path.span,
                format!(
                    "unresolved macro '{}'",
                    path.segments
                        .iter()
                        .map(|part| part.name.value.as_str())
                        .collect::<Vec<_>>()
                        .join("::")
                ),
            )
        };
        let scopes = self.files.get(&site.file).ok_or_else(unresolved)?;
        let mut scope = scopes
            .iter()
            .rev()
            .find(|scope| scope.span.start <= site.start && site.end <= scope.span.end)
            .ok_or_else(unresolved)?;
        let mut parts = path.segments.as_slice();
        while let [head, tail @ ..] = parts
            && head.name.value == "Super"
        {
            scope = scope.parent.and_then(|id| scopes.get(id)).ok_or_else(|| {
                Diagnostic::error(
                    Code::E0208,
                    head.name.span,
                    "there is no enclosing macro namespace",
                )
            })?;
            parts = tail;
        }
        let key = parts
            .iter()
            .map(|part| part.name.value.as_str())
            .collect::<Vec<_>>()
            .join("::");
        if let Some(&target) = scope.members.get(&key) {
            return Ok(target);
        }
        // The caller can name a child namespace, but its private declarations
        // do not become accessible merely because we copied their templates.
        if let Some((last, prefix)) = parts.split_last() {
            for part in prefix {
                scope = scope
                    .children
                    .get(&part.name.value)
                    .and_then(|&id| scopes.get(id))
                    .ok_or_else(unresolved)?;
            }
            if scope.members.contains_key(&last.name.value) {
                return Err(Diagnostic::error(
                    Code::E0201,
                    last.name.span,
                    "macro is private",
                ));
            }
        }
        Err(unresolved())
    }
}

/// Consult the macro namespace only after normal member resolution fails.
pub(crate) fn named_import(
    program: &Program,
    caller: ScopeId,
    namespace: ScopeId,
    name: &Name,
    visibility: Visibility,
    path_visibility: Visibility,
) -> Result<bool, Diagnostic> {
    let source = program.scope(namespace);
    let Some(file) = definition_file(program, source.file) else {
        return Ok(false);
    };
    let mut index = Index::new(program);
    let members = if program.roots.get(&source.file.0) == Some(&namespace) {
        index.module(file)?
    } else if let Some(sub) = source.sub_stmt {
        let expanded = program.file(source.file);
        let StmtKind::Sub { items, .. } = &expanded.ast.stmt(sub).value.kind else {
            return Ok(false);
        };
        index.scope(expanded, items, true)?
    } else {
        return Ok(false);
    };
    let Some(binding) = members.get(&name.value) else {
        return Ok(false);
    };
    let allowed = match binding.visibility {
        Visibility::Public => true,
        Visibility::Package => source.package == program.scope(caller).package,
        Visibility::Private => program.is_same_or_ancestor(namespace, caller),
    };
    if !allowed || visibility > binding.visibility.min(path_visibility) {
        return Err(Diagnostic::error(
            Code::E0201,
            name.span,
            format!("macro '{}' is private to its defining scope", name.value),
        ));
    }
    Ok(true)
}

impl File {
    /// Include embedded helpers whenever an imported declaration carries
    /// shape bounds. Ordinary library imports do not require a probe.
    pub fn imports_structural_helpers(&self) -> bool {
        self.ast.statements().any(|item| {
            let StmtKind::Import(import) = &item.value.kind else {
                return false;
            };
            let Some(parts) = import.file.as_deref() else {
                return false;
            };
            if parts.len() < 2 || parts.first().is_none_or(|root| root.value != "std") {
                return false;
            }
            let import_key = parts
                .iter()
                .map(|part| part.value.as_str())
                .collect::<Vec<_>>()
                .join("/");
            builtins::stdlib_modules().iter().any(|library| {
                library.import_key == import_key
                    && library.file.ast.statements().any(|statement| {
                        matches!(
                            &statement.value.kind,
                            StmtKind::Macro(definition)
                                if definition.generics.iter().any(|param| !param.bound.is_empty())
                        )
                    })
            })
        })
    }
}

impl Program {
    /// Resolve simple predicate bounds in the lexical scope of each authored
    /// macro. They are not runtime references in the expanded caller.
    pub fn template_predicates(&self) -> Vec<(Span, crate::DefinitionId, ScopeId)> {
        fn visit(
            program: &Program,
            file: &File,
            scope: ScopeId,
            items: &[StmtId],
            output: &mut Vec<(Span, crate::DefinitionId, ScopeId)>,
        ) {
            for &item in items {
                match &file.ast.stmt(item).value.kind {
                    StmtKind::Sub { name, items, .. } => {
                        if let Ok(target) = program.lookup(scope, scope, name, Code::E0204)
                            && let Some(child) = program.namespace(target)
                        {
                            visit(program, file, child, items, output);
                        }
                    }
                    StmtKind::Macro(definition) => {
                        for parameter in &definition.generics {
                            for &bound in &parameter.bound {
                                let guards = file.ast.refined_named_guards(bound);
                                let [guard] = guards.as_slice() else { continue };
                                if let Some(target) = program.resolve_static_path(scope, guard) {
                                    output.push((file.ast.ty(bound).span, target, scope));
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }

        let mut predicates = Vec::new();
        for file in self.files() {
            let file = file.original();
            if file
                .ast
                .statements()
                .any(|item| matches!(item.value.kind, StmtKind::Macro(_)))
            {
                visit(
                    self,
                    file,
                    self.module_scope(file.id),
                    &file.ast.items,
                    &mut predicates,
                );
            }
        }
        predicates
    }

    pub(crate) fn resolve_static_path(
        &self,
        scope: ScopeId,
        path: &lang_syntax::syntax::Path,
    ) -> Option<crate::DefinitionId> {
        if path
            .segments
            .iter()
            .any(|segment| !segment.arguments.is_empty())
        {
            return None;
        }
        let (root, tail) = path.segments.split_first()?;
        let mut target = self
            .lookup(scope, scope, &root.name, Code::E0204)
            .or_else(|_| self.lookup_prelude(scope, &root.name))
            .ok()?;
        for part in tail {
            let namespace = self.namespace(target)?;
            target = self
                .lookup_member(scope, namespace, &part.name, Code::E0204)
                .ok()?
                .target;
        }
        match target {
            crate::Target::Def(id) | crate::Target::TypeAndModule(id, _) => Some(id),
            crate::Target::Module(_) => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lang_source::{span::SourceFile, target::CompileTarget};
    use lang_syntax::{lexer, parser};

    fn build(files: &[(&str, &str)]) -> Result<(Program, Vec<Diagnostic>), String> {
        let mut inputs = Vec::new();
        for &(path, source) in files {
            let path = PathBuf::from(path);
            let kind = if path.extension().is_some_and(|ext| ext == "rili") {
                FileKind::Interface
            } else {
                FileKind::Module
            };
            let source = SourceFile::from_bytes(FileId::from_path(&path), path, source.as_bytes())
                .map_err(|error| error.to_string())?;
            let tokens = lexer::lex(&source).map_err(|error| error.to_string())?;
            let ast = parser::parse(&source, &tokens, kind).map_err(|error| error.to_string())?;
            inputs.push(File::new(source, kind, ast, tokens));
        }
        let entry = inputs.first().ok_or("no files")?.id;
        Ok(
            crate::Library::declarations(CompileTarget::Native).lower_with_packages(
                inputs,
                entry,
                BTreeMap::from([("vendor".into(), "wire".into())]),
                BTreeMap::from([(("pkg".into(), "protocol".into()), "vendor".into())]),
                true,
            ),
        )
    }

    fn names(program: &Program) -> Result<BTreeMap<String, Vec<String>>, String> {
        let imported = macro_bindings(program, program.file(program.entry))
            .map_err(|error| error.to_string())?;
        let mut names = BTreeMap::<String, Vec<String>>::new();
        for (path, owner, declaration) in imported {
            if owner == program.entry {
                continue;
            }
            let file = definition_file(program, owner).ok_or("no definition file")?;
            assert!(matches!(
                file.ast.stmt(declaration).value.kind,
                StmtKind::Macro(_)
            ));
            let (alias, name) = path.rsplit_once("::").unwrap_or(("", &path));
            names
                .entry(alias.to_owned())
                .or_default()
                .push(name.to_owned());
        }
        Ok(names)
    }

    #[test]
    fn mounted_interfaces_preserve_public_submodules_and_aliases() -> Result<(), String> {
        // Use the complete module so the fixture exercises its actual public
        // macro while preserving the types imported by other library modules.
        let macros = crate::stdlib_source("macro").ok_or("missing std/macro")?;
        let (program, diagnostics) = build(&[
            (
                "pkg/root.ril",
                "use protocol as Packet\nuse protocol::Flags::(ready as decode)\nuse pkg/facade\nuse std/macro",
            ),
            (
                "vendor/wire.rili",
                "pub sub Flags { pub quote fn ready(value: int) -> int { value } }\npub quote fn wrap(value: int) -> int { value }\npkg quote fn local() -> int { 1 }",
            ),
            (
                "pkg/facade.ril",
                "pub use protocol::Flags::(ready as published)",
            ),
            ("std/macro.ril", macros),
        ])?;
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        assert_eq!(
            names(&program)?,
            BTreeMap::from([
                ("".to_owned(), vec!["decode".to_owned()]),
                ("Packet".to_owned(), vec!["wrap".to_owned()]),
                ("Packet::Flags".to_owned(), vec!["ready".to_owned()]),
                ("Facade".to_owned(), vec!["published".to_owned()]),
                ("Macro".to_owned(), vec!["each".to_owned()]),
            ])
        );
        Ok(())
    }

    #[test]
    fn macro_glob_filters_private_names_and_keeps_ordinary_functions() -> Result<(), String> {
        let (program, diagnostics) = build(&[
            (
                "pkg/root.ril",
                "use pkg/helpers::*\nfn run() -> int { shared() }\nsub Local { pub quote fn another() -> int { 0 } }",
            ),
            (
                "pkg/helpers/helpers.ril",
                "pub fn shared() -> int { 2 }\npub quote fn shared() -> int { 1 }\npkg quote fn local() -> int { 3 }\nquote fn hidden() -> int { 4 }",
            ),
        ])?;
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        assert_eq!(
            names(&program)?,
            BTreeMap::from([("".into(), vec!["local".into(), "shared".into()])])
        );
        Ok(())
    }

    #[test]
    fn pure_macro_imports_respect_visibility_and_reexports() -> Result<(), String> {
        for (statement, target, definition, code) in [
            (
                "use pkg/helpers::hidden",
                "pkg/helpers.ril",
                "quote fn hidden() -> int { 1 }",
                Code::E0201,
            ),
            (
                "pub use pkg/helpers::local",
                "pkg/helpers.ril",
                "pkg quote fn local() -> int { 1 }",
                Code::E0201,
            ),
            (
                "use protocol::local",
                "vendor/wire.rili",
                "pub fn marker() -> int\npkg quote fn local() -> int { 1 }",
                Code::E0201,
            ),
            (
                "use pkg/helpers::missing",
                "pkg/helpers.ril",
                "pub quote fn other() -> int { 1 }",
                Code::E0209,
            ),
        ] {
            let (_, diagnostics) = build(&[("pkg/root.ril", statement), (target, definition)])?;
            assert!(
                diagnostics
                    .iter()
                    .any(|diagnostic| diagnostic.code == Some(code)),
                "{statement} produced {diagnostics:?}"
            );
        }
        Ok(())
    }

    #[test]
    fn a_facade_can_export_a_macro_from_an_inline_private_submodule() -> Result<(), String> {
        let (program, diagnostics) = build(&[
            ("pkg/root.ril", "use pkg/facade::(external)"),
            (
                "pkg/facade.ril",
                "sub Internal { pub quote fn inner() -> int { 1 } }\npub use Internal::(inner as external)",
            ),
        ])?;
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        assert_eq!(
            names(&program)?,
            BTreeMap::from([("".into(), vec!["external".into()])])
        );
        Ok(())
    }
}
