use std::{
    collections::{BTreeMap, BTreeSet},
    path::PathBuf,
};

use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};

use lang_syntax::syntax::{Import, ImportTarget, Name, StmtId, StmtKind, Visibility};

use super::{Entry, Program, ScopeId, Target, module_name};

impl Program {
    pub(super) fn load_imports(
        &mut self,
        mut pending: Vec<(ScopeId, StmtId)>,
        errors: &mut Vec<Diagnostic>,
    ) {
        while !pending.is_empty() {
            let mut retry = Vec::new();
            let mut missing = Vec::new();
            let mut changed = false;
            for (scope, id) in pending {
                let file = self.scope(scope).file;
                let stmt = self.file(file).ast.stmt(id);
                let StmtKind::Import(import) = &stmt.value.kind else {
                    continue;
                };
                let vis = stmt.value.visibility;
                let import_span = self.import_span(import);
                match self.import_targets(scope, import) {
                    Ok((target_namespace, targets)) => {
                        self.record_package_edge(scope, target_namespace, import_span);
                        for (name, entry) in targets {
                            if vis > entry.visibility {
                                errors.push(Diagnostic::error(
                                    Code::E0201,
                                    name.span,
                                    "import visibility would widen the target visibility",
                                ));
                            } else if let Err(err) = self.insert(
                                scope,
                                &name,
                                Entry {
                                    target: entry.target,
                                    visibility: vis,
                                },
                            ) {
                                errors.push(err);
                            }
                        }
                        changed = true;
                    }
                    Err(err) if err.code == Some(Code::E0209) => {
                        retry.push((scope, id));
                        missing.push(err);
                    }
                    Err(err) => errors.push(err),
                }
            }
            if !changed {
                errors.extend(missing);
                break;
            }
            pending = retry;
        }
    }

    pub(super) fn check_package_cycles(&self, errors: &mut Vec<Diagnostic>) {
        #[derive(Clone, Copy, Eq, PartialEq)]
        enum Color {
            Visiting,
            Done,
        }
        fn dfs(
            node: &str,
            edges: &BTreeMap<String, Vec<(String, Span)>>,
            colors: &mut BTreeMap<String, Color>,
            reported: &mut BTreeSet<(String, String)>,
            errors: &mut Vec<Diagnostic>,
        ) {
            colors.insert(node.to_owned(), Color::Visiting);
            if let Some(neighbors) = edges.get(node) {
                for (next, span) in neighbors {
                    match colors.get(next.as_str()).copied() {
                        Some(Color::Visiting) => {
                            if reported.insert((node.to_owned(), next.clone())) {
                                errors.push(Diagnostic::error(
                                    Code::E0208,
                                    *span,
                                    format!(
                                        "cyclic package dependency involving {node} and {next}"
                                    ),
                                ));
                            }
                        }
                        None => dfs(next, edges, colors, reported, errors),
                        Some(Color::Done) => {}
                    }
                }
            }
            colors.insert(node.to_owned(), Color::Done);
        }

        let mut colors = BTreeMap::new();
        let mut reported = BTreeSet::new();
        for pkg in self.package_edges.keys() {
            if !colors.contains_key(pkg.as_str()) {
                dfs(pkg, &self.package_edges, &mut colors, &mut reported, errors);
            }
        }

        // File-level module DAG cycle check (covers intra-package modules & stdlib).
        fn dfs_file(
            program: &Program,
            node: lang_source::span::FileId,
            edges: &BTreeMap<lang_source::span::FileId, Vec<(lang_source::span::FileId, Span)>>,
            colors: &mut BTreeMap<lang_source::span::FileId, Color>,
            reported: &mut BTreeSet<(lang_source::span::FileId, lang_source::span::FileId)>,
            errors: &mut Vec<Diagnostic>,
        ) {
            colors.insert(node, Color::Visiting);
            if let Some(neighbors) = edges.get(&node) {
                for &(next, span) in neighbors {
                    match colors.get(&next).copied() {
                        Some(Color::Visiting) => {
                            if reported.insert((node, next)) {
                                let from_name = program.file(node).path.display();
                                let to_name = program.file(next).path.display();
                                errors.push(Diagnostic::error(
                                    Code::E0208,
                                    span,
                                    format!(
                                        "cyclic module dependency involving {from_name} and {to_name}"
                                    ),
                                ));
                            }
                        }
                        None => dfs_file(program, next, edges, colors, reported, errors),
                        Some(Color::Done) => {}
                    }
                }
            }
            colors.insert(node, Color::Done);
        }

        let mut file_colors = BTreeMap::new();
        let mut file_reported = BTreeSet::new();
        for &file in self.module_edges.keys() {
            if !file_colors.contains_key(&file) {
                dfs_file(
                    self,
                    file,
                    &self.module_edges,
                    &mut file_colors,
                    &mut file_reported,
                    errors,
                );
            }
        }
    }

    fn import_targets(
        &self,
        scope: ScopeId,
        import: &Import,
    ) -> Result<(ScopeId, Vec<(Name, Entry)>), Diagnostic> {
        let mut namespace = scope;
        let mut path_vis = Visibility::Public;
        if let Some(parts) = &import.file {
            let path: PathBuf = parts.iter().map(|name| name.value.as_str()).collect();
            let anchor = parts
                .first()
                .unwrap_or_else(|| lang_source::ice!("empty import path"));
            let filename = parts.last().unwrap_or(anchor);
            let key = if anchor.value == "pkg" {
                let mut key = PathBuf::from(&self.scope(scope).package);
                key.extend(parts.iter().skip(1).map(|name| &name.value));
                key
            } else {
                path.clone()
            };
            namespace = *self.modules.get(&key).ok_or_else(|| {
                Diagnostic::error(
                    Code::E0208,
                    filename.span,
                    format!("missing module {}", path.display()),
                )
            })?;
            let target_path = &self.file(self.scope(namespace).file).path;
            let caller_path = &self.file(self.scope(scope).file).path;
            let target_is_test_suffix = target_path
                .file_stem()
                .and_then(|s| s.to_str())
                .is_some_and(|s| s.ends_with("_test"));
            if target_is_test_suffix && !super::is_test_module_path(caller_path) {
                return Err(Diagnostic::error(
                    Code::E0208,
                    filename.span,
                    "non-test module cannot import a `*_test.ril` test module",
                ));
            }
            path_vis = self.scope(namespace).cap;
            if self.scope(namespace).package != self.scope(scope).package
                && path_vis < Visibility::Public
            {
                return Err(Diagnostic::error(
                    Code::E0201,
                    filename.span,
                    "module has package visibility",
                ));
            }
        }
        for (index, part) in import.modules.iter().enumerate() {
            if import.file.is_none() && part.value == "Super" {
                namespace = self.scope(namespace).parent.ok_or_else(|| {
                    Diagnostic::error(Code::E0208, part.span, "no enclosing module")
                })?;
            } else {
                let (target, entry_vis) = match self.lookup(scope, namespace, part, Code::E0209) {
                    Ok(target) => {
                        let vis = self
                            .scope(namespace)
                            .names
                            .get(&part.value)
                            .map(|entry| entry.visibility);
                        (target, vis)
                    }
                    Err(_)
                        if import.file.is_none()
                            && index == 0
                            && !self.is_stdlib_file(self.scope(scope).file) =>
                    {
                        let target = self.lookup(scope, self.prelude, part, Code::E0209)?;
                        let vis = self
                            .scope(self.prelude)
                            .names
                            .get(&part.value)
                            .map(|entry| entry.visibility);
                        (target, vis)
                    }
                    Err(err) => return Err(err),
                };
                if let Some(vis) = entry_vis {
                    path_vis = path_vis.min(vis);
                }
                namespace = self.namespace(target).ok_or_else(|| {
                    Diagnostic::error(Code::E0208, part.span, "import path does not name a module")
                })?;
            }
        }
        if namespace == scope
            || (import.file.is_some() && self.is_same_or_ancestor(namespace, scope))
        {
            return Err(Diagnostic::error(
                Code::E0208,
                self.import_span(import),
                "module cannot import itself",
            ));
        }
        let mut bindings = Vec::new();
        match &import.target {
            ImportTarget::Module(alias) => {
                let name = if let Some(alias) = alias {
                    alias.clone()
                } else if let Some(name) = import.modules.last() {
                    name.clone()
                } else {
                    let filename = import
                        .file
                        .as_ref()
                        .and_then(|parts| parts.last())
                        .unwrap_or_else(|| lang_source::ice!("import has no module name"));
                    module_name(filename)?
                };
                bindings.push((
                    name,
                    Entry {
                        target: Target::Module(namespace),
                        visibility: path_vis,
                    },
                ));
            }
            ImportTarget::Items(items) => {
                for (name, alias) in items {
                    let target = self.lookup(scope, namespace, name, Code::E0209)?;
                    if self.namespace(target) == Some(scope) {
                        return Err(Diagnostic::error(
                            Code::E0208,
                            name.span,
                            "module cannot import itself",
                        ));
                    }
                    let visibility = self
                        .scope(namespace)
                        .names
                        .get(&name.value)
                        .map_or(path_vis, |entry| path_vis.min(entry.visibility));
                    bindings.push((
                        alias.as_ref().unwrap_or(name).clone(),
                        Entry { target, visibility },
                    ));
                }
            }
            ImportTarget::Glob => {
                for (name, entry) in &self.scope(namespace).names {
                    if self.namespace(entry.target) == Some(scope) {
                        continue;
                    }
                    if self.visible(namespace, scope, entry.visibility) {
                        bindings.push((
                            Name::new(name.clone(), self.import_span(import)),
                            Entry {
                                target: entry.target,
                                visibility: path_vis.min(entry.visibility),
                            },
                        ));
                    }
                }
            }
        }
        Ok((namespace, bindings))
    }

    fn import_span(&self, import: &Import) -> lang_source::span::Span {
        import
            .modules
            .last()
            .or_else(|| import.file.as_ref()?.last())
            .unwrap_or_else(|| lang_source::ice!("import has no span"))
            .span
    }
}
