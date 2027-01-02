//! A library view belongs to a compilation target. It overlays compiled
//! bodies on the immutable catalog without changing any source bindings.
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};

use crate::{
    DefinitionId, File, Program, builtins,
    collect::{expand_sources, finish, initial_program},
};
use lang_source::{
    diag::Diagnostic,
    span::{FileId, Span},
    target::CompileTarget,
};
use lang_syntax::{
    macro_syntax::MacroExpression,
    syntax::{Expr, StmtKind},
};

#[derive(Clone)]
pub struct Library {
    target: CompileTarget,
    prepared: Arc<BTreeMap<FileId, File>>,
    pending: BTreeMap<FileId, Vec<Span>>,
}

impl Library {
    /// Register signatures and lexical scopes before demanding any body.
    pub fn declarations(target: CompileTarget) -> Self {
        Self {
            target,
            prepared: Arc::default(),
            pending: builtins::stdlib_modules()
                .iter()
                .filter_map(|module| {
                    let spans: Vec<_> = module.file.invocations().collect();
                    (!spans.is_empty()).then_some((module.file.id, spans))
                })
                .collect(),
        }
    }

    pub fn target(&self) -> CompileTarget {
        self.target
    }

    pub(crate) fn module<'a>(&'a self, module: &'a builtins::StdModule) -> &'a File {
        self.prepared.get(&module.file.id).unwrap_or(&module.file)
    }

    pub fn pending_sources(&self) -> Vec<File> {
        builtins::stdlib_modules()
            .iter()
            .map(|item| &item.file)
            .filter(|file| self.pending.contains_key(&file.id))
            .cloned()
            .collect()
    }

    /// Pending embedded stdlib files that contain macro invocations outside
    /// function bodies (e.g. declaration or type-variant generators).
    pub fn pending_declaration_sources(&self) -> Vec<File> {
        builtins::stdlib_modules()
            .iter()
            .map(|item| &item.file)
            .filter(|file| {
                self.pending
                    .get(&file.id)
                    .is_some_and(|spans| has_declaration_invocation(file, spans))
            })
            .cloned()
            .collect()
    }

    pub fn prepared_file(&self, id: FileId) -> Option<&File> {
        self.prepared.get(&id)
    }

    pub fn insert_expanded(&mut self, file: File) {
        self.pending.remove(&file.id);
        Arc::make_mut(&mut self.prepared).insert(file.id, file);
    }

    /// The overlay is complete before any consuming definition IDs are
    /// assigned. No type or proof information from a probe is published.
    pub fn expand(mut self, files: Vec<File>) -> Result<Self, Vec<Diagnostic>> {
        let mut program = initial_program(
            files,
            FileId::BUILTIN,
            BTreeMap::new(),
            BTreeMap::new(),
            self.clone(),
        );
        let errors = expand_sources(&mut program);
        if !errors.is_empty() {
            return Err(errors);
        }
        let expanded = std::mem::take(&mut program.files);
        drop(program);
        let ready = Arc::make_mut(&mut self.prepared);
        for file in expanded.into_values() {
            self.pending.remove(&file.id);
            ready.insert(file.id, file);
        }
        Ok(self)
    }

    pub fn lower_with_packages(
        &self,
        files: Vec<File>,
        entry: FileId,
        package_names: BTreeMap<String, String>,
        dep_mounts: BTreeMap<(String, String), String>,
        partial: bool,
    ) -> (Program, Vec<Diagnostic>) {
        let mut program = initial_program(files, entry, package_names, dep_mounts, self.clone());
        let errors = expand_sources(&mut program);
        finish(program, partial, errors)
    }
}

impl File {
    /// Probes temporarily treat the source being expanded as an input.
    /// Preserve the catalog identity without trusting a matching file path.
    pub fn from_embedded_catalog(&self) -> bool {
        builtins::stdlib_modules().iter().any(|module| {
            self.id == module.file.id && Arc::ptr_eq(&self.original().ast, &module.file.ast)
        })
    }

    fn invocations(&self) -> impl Iterator<Item = Span> + '_ {
        self.ast.expressions().filter_map(|node| {
            let Expr::Macro(expression) = &node.value else {
                return None;
            };
            matches!(
                expression.as_ref(),
                MacroExpression::Call(_)
                    | MacroExpression::Block(_)
                    | MacroExpression::FunctionBody { .. }
            )
            .then_some(node.span)
        })
    }
}

impl Program {
    pub(crate) fn pending_invocation(&self, span: Span) -> bool {
        self.library
            .pending
            .get(&span.file)
            .is_some_and(|calls| calls.contains(&span))
            && self.is_embedded_stdlib_file(span.file)
    }

    /// A declaration-only program can support probes and checked static
    /// roots, but cannot serve as a finished program.
    pub fn require_expanded_library(&self) -> Result<(), Diagnostic> {
        if let Some(&span) = self
            .library
            .pending
            .values()
            .flatten()
            .find(|span| self.is_embedded_stdlib_file(span.file))
        {
            return Err(Diagnostic::error(
                lang_source::diag::Code::E0811,
                span,
                "an embedded invocation still requires compile-time expansion",
            ));
        }
        Ok(())
    }

    /// Verify that every embedded stdlib definition in `defs` has no pending
    /// macro invocations left unexpanded.
    pub fn require_expanded_library_for(
        &self,
        defs: &std::collections::HashSet<DefinitionId>,
    ) -> Result<(), Diagnostic> {
        for &id in defs {
            let def = self.definition(id);
            let owner = def.name.span.file;
            if !self.is_embedded_stdlib_file(owner) {
                continue;
            }
            if let Some(spans) = self.library.pending.get(&owner)
                && let Some(stmt) = def.stmt
            {
                let node = self.file(owner).ast.stmt(stmt);
                if !matches!(node.value.kind, StmtKind::Sub { .. })
                    && let Some(&span) = spans
                        .iter()
                        .find(|span| node.span.start <= span.start && span.end <= node.span.end)
                {
                    return Err(Diagnostic::error(
                        lang_source::diag::Code::E0811,
                        span,
                        "an embedded invocation still requires compile-time expansion",
                    ));
                }
            }
        }
        Ok(())
    }

    /// A provisional static check may share a module with a pending
    /// initializer. Nested modules are visited declaration by declaration.
    pub fn pending_library_item(&self, id: FileId, item: lang_syntax::syntax::StmtId) -> bool {
        let Some(spans) = self.library.pending.get(&id) else {
            return false;
        };
        if !self.is_embedded_stdlib_file(id) {
            return false;
        }
        let node = self.file(id).ast.stmt(item);
        !matches!(node.value.kind, StmtKind::Sub { .. })
            && spans
                .iter()
                .any(|span| node.span.start <= span.start && span.end <= node.span.end)
    }

    /// An independent module can still be waiting for generated names.
    /// Its diagnostics belong to final resolution, after expansion. Never
    /// defer an error in the import or a module required by this root.
    pub fn check_static_resolution(
        &self,
        root: DefinitionId,
        mut errors: Vec<Diagnostic>,
    ) -> Result<(), Vec<Diagnostic>> {
        if errors.is_empty() {
            return Ok(());
        }
        let needed: BTreeSet<_> = self
            .reachable_stdlib_from([root])
            .into_iter()
            .map(|id| self.definition(id).name.span.file)
            .collect();
        errors.retain(|error| {
            error.primary.is_none_or(|site| {
                !self.is_embedded_stdlib_file(site.file) || needed.contains(&site.file)
            })
        });
        if errors.is_empty() {
            Ok(())
        } else {
            Err(errors)
        }
    }

    /// Ordinary recursion is handled by the declaration graph. Only a
    /// pending invocation in a reachable declaration adds an expansion
    /// dependency. Merely sharing a module with one is not sufficient.
    pub fn expansion_dependencies(&self, root: DefinitionId) -> Vec<File> {
        let reachable = self.reachable_stdlib_from([root]);
        self.expansion_dependencies_for(&reachable)
    }

    pub fn reachable_expansion_dependencies(&self) -> Vec<File> {
        let reachable = self.reachable_stdlib_defs();
        self.expansion_dependencies_for(&reachable)
    }

    pub fn expansion_dependencies_for(
        &self,
        defs: &std::collections::HashSet<DefinitionId>,
    ) -> Vec<File> {
        let mut needed = BTreeSet::new();
        for &id in defs {
            let def = self.definition(id);
            let owner = def.name.span.file;
            if !needed.contains(&owner)
                && let Some(stmt) = def.stmt
                && self.pending_library_item(owner, stmt)
            {
                needed.insert(owner);
            }
        }
        needed.into_iter().map(|id| self.file(id).clone()).collect()
    }
}

fn collect_fn_body_spans(file: &File, items: &[lang_syntax::syntax::StmtId], out: &mut Vec<Span>) {
    for &stmt_id in items {
        match &file.ast.stmt(stmt_id).value.kind {
            StmtKind::Function(fun) => {
                if let Some(body) = fun.body {
                    out.push(file.ast.expr(body).span);
                }
            }
            StmtKind::Sub { items, .. } => collect_fn_body_spans(file, items, out),
            _ => {}
        }
    }
}

fn has_declaration_invocation(file: &File, spans: &[Span]) -> bool {
    let mut body_spans = Vec::new();
    collect_fn_body_spans(file, &file.ast.items, &mut body_spans);
    spans.iter().any(|span| {
        !body_spans
            .iter()
            .any(|body| body.start <= span.start && span.end <= body.end)
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn static_resolution_follows_selected_members_and_defers_independent_names()
    -> Result<(), String> {
        // Only this private view contains the two extra modules.
        let mut library = Library::declarations(CompileTarget::Native);
        let provider = builtins::parse_embedded(
            "std/bits.ril",
            r"
sub Helpers {
    pub fn chosen() -> int { 7 }
    pub fn sibling() -> int { macro(bits { int: 1 and 1 }) }
}
pub fn root() -> int { Helpers::chosen() }
",
        );
        let branch = builtins::parse_embedded(
            "std/bytes.ril",
            r"
quote fn members() -> Macro::Variants { Ready }
type sum State { macro(members()) }
fn current() -> State { State::Ready }
",
        );
        let id = provider.id;
        let other = branch.id;
        for file in [provider, branch] {
            library
                .pending
                .insert(file.id, file.invocations().collect());
            Arc::make_mut(&mut library.prepared).insert(file.id, file);
        }
        let (program, errors) = library.lower_with_packages(
            vec![],
            FileId::BUILTIN,
            BTreeMap::new(),
            BTreeMap::new(),
            true,
        );
        let find = |owner, name| {
            program
                .definitions()
                .find_map(|(id, def)| {
                    (def.name.span.file == owner && def.name.value == name).then_some(id)
                })
                .ok_or_else(|| format!("missing {name}"))
        };
        let root = find(id, "root")?;
        let chosen = find(id, "chosen")?;
        let sibling = find(id, "sibling")?;
        let reachable = program.reachable_stdlib_from([root]);
        assert!(reachable.contains(&chosen));
        assert!(!reachable.contains(&sibling));
        assert!(program.expansion_dependencies(root).is_empty());
        assert_eq!(program.expansion_dependencies(sibling).len(), 1);
        assert!(
            errors
                .iter()
                .any(|issue| issue.primary.is_some_and(|site| site.file == other))
        );
        assert!(
            program
                .check_static_resolution(find(other, "current")?, errors.clone())
                .is_err()
        );
        program
            .check_static_resolution(root, errors)
            .map_err(|issues| format!("{issues:?}"))?;
        Ok(())
    }
}
