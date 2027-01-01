use std::{
    collections::{BTreeMap, BTreeSet},
    path::PathBuf,
};

use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};

use lang_syntax::syntax::{Import, ImportTarget, Name, StmtId, StmtKind, Visibility};

use super::{DefinitionKind, Entry, Program, ScopeId, Target, module_name};

impl Program {
    pub(super) fn load_imports(
        &mut self,
        mut pending: Vec<(ScopeId, StmtId)>,
        errors: &mut Vec<Diagnostic>,
    ) {
        // A local binding may gain its public type or namespace through a
        // chain of re-exports. Recheck incomplete bindings until no component
        // changes, then report the conflicts that still exist.
        let mut edges = BTreeSet::new();
        let mut bound = BTreeSet::new();
        loop {
            let mut retry = Vec::new();
            let mut pending_errors = Vec::new();
            let mut changed = false;
            for (scope, id) in pending {
                let file = self.scope(scope).file;
                let stmt = self.file(file).ast.stmt(id);
                let StmtKind::Import(import) = &stmt.value.kind else {
                    continue;
                };
                let vis = stmt.value.visibility;
                let span = self.import_span(import);
                let mut revisit = matches!(import.target, ImportTarget::Glob);
                let (namespace, targets) = match self.import_targets(scope, import, vis) {
                    Ok(result) => result,
                    Err(err) => {
                        pending_errors.push(err);
                        retry.push((scope, id));
                        continue;
                    }
                };
                // A same-named ordinary re-export may resolve after the
                // compile-time-only binding on a subsequent pass.
                revisit |= matches!(&import.target, ImportTarget::Items(items) if items.len() > targets.len());
                if edges.insert((scope, span)) {
                    self.record_package_edge(scope, namespace, span);
                }
                for (name, entry) in targets {
                    let Some(entry) = entry.at(vis) else {
                        pending_errors.push(Diagnostic::error(
                            Code::E0201,
                            name.span,
                            "import visibility would widen the target visibility",
                        ));
                        revisit = true;
                        continue;
                    };
                    revisit |= matches!(entry.target, Target::Def(def) if self.is_module_type(def)
                        || matches!(self.definition(def).kind, DefinitionKind::Namespace(_)));
                    let key = (scope, name.span, name.value.clone());
                    let before = self.scope(scope).names.get(&name.value).copied();
                    if bound.contains(&key)
                        && (!matches!(entry.target, Target::TypeAndModule(..))
                            || before.is_some_and(|prior| prior.target == entry.target))
                    {
                        continue;
                    }
                    if let Err(err) = self.insert(scope, &name, Entry::new(entry.target, vis)) {
                        pending_errors.push(err);
                        revisit = true;
                        continue;
                    }
                    bound.insert(key);
                    if self.scope(scope).names.get(&name.value).copied() != before {
                        self.promote_reexported_visibility(scope, entry.target, vis);
                        changed = true;
                    }
                }
                if revisit {
                    retry.push((scope, id));
                }
            }
            if !changed {
                errors.extend(pending_errors);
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
                                    Code::E0211,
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

        // Directory-scoped module cycle check: files within the same directory may form
        // strongly connected components (cycles), while any cycle crossing directory
        // boundaries is rejected with E0208. Uses the file's actual (unfolded) directory
        // so a directory-named entry like `pkg/parser/parser.ril` shares `pkg/parser`
        // with its siblings.
        fn dir_key(path: &std::path::Path) -> PathBuf {
            let normalized = if path.components().count() == 1 {
                std::path::Path::new("pkg").join(path)
            } else {
                path.to_path_buf()
            };
            normalized
                .parent()
                .map(std::path::Path::to_path_buf)
                .unwrap_or_default()
        }

        // Tarjan SCC on the file-level module graph.
        struct Tarjan<'a> {
            edges: &'a BTreeMap<lang_source::span::FileId, Vec<(lang_source::span::FileId, Span)>>,
            index: usize,
            indices: BTreeMap<lang_source::span::FileId, usize>,
            lowlink: BTreeMap<lang_source::span::FileId, usize>,
            stack: Vec<lang_source::span::FileId>,
            on_stack: BTreeSet<lang_source::span::FileId>,
            sccs: Vec<Vec<lang_source::span::FileId>>,
        }

        impl Tarjan<'_> {
            fn strongconnect(&mut self, v: lang_source::span::FileId) {
                self.indices.insert(v, self.index);
                self.lowlink.insert(v, self.index);
                self.index += 1;
                self.stack.push(v);
                self.on_stack.insert(v);

                if let Some(neighbors) = self.edges.get(&v) {
                    for &(w, _) in neighbors {
                        if !self.indices.contains_key(&w) {
                            self.strongconnect(w);
                            if let Some(low_w) = self.lowlink.get(&w).copied()
                                && let Some(low_v) = self.lowlink.get_mut(&v)
                            {
                                *low_v = (*low_v).min(low_w);
                            }
                        } else if self.on_stack.contains(&w)
                            && let Some(idx_w) = self.indices.get(&w).copied()
                            && let Some(low_v) = self.lowlink.get_mut(&v)
                        {
                            *low_v = (*low_v).min(idx_w);
                        }
                    }
                }

                if self.lowlink.get(&v) == self.indices.get(&v) {
                    let mut scc = Vec::new();
                    while let Some(w) = self.stack.pop() {
                        self.on_stack.remove(&w);
                        scc.push(w);
                        if w == v {
                            break;
                        }
                    }
                    self.sccs.push(scc);
                }
            }
        }

        let mut tarjan = Tarjan {
            edges: &self.module_edges,
            index: 0,
            indices: BTreeMap::new(),
            lowlink: BTreeMap::new(),
            stack: Vec::new(),
            on_stack: BTreeSet::new(),
            sccs: Vec::new(),
        };
        for &file in self.module_edges.keys() {
            if !tarjan.indices.contains_key(&file) {
                tarjan.strongconnect(file);
            }
        }

        fn dfs_cross_dir_scc(
            program: &Program,
            node: lang_source::span::FileId,
            members: &BTreeSet<lang_source::span::FileId>,
            colors: &mut BTreeMap<lang_source::span::FileId, Color>,
            reported: &mut BTreeSet<(lang_source::span::FileId, lang_source::span::FileId)>,
            errors: &mut Vec<Diagnostic>,
        ) {
            colors.insert(node, Color::Visiting);
            if let Some(neighbors) = program.module_edges.get(&node) {
                for &(next, span) in neighbors {
                    if !members.contains(&next) {
                        continue;
                    }
                    match colors.get(&next).copied() {
                        Some(Color::Visiting) => {
                            if reported.insert((node, next)) {
                                let from_dir = dir_key(&program.file(node).path);
                                let to_dir = dir_key(&program.file(next).path);
                                errors.push(Diagnostic::error(
                                    Code::E0211,
                                    span,
                                    format!(
                                        "cyclic cross-directory module dependency involving {} and {}",
                                        from_dir.display(),
                                        to_dir.display()
                                    ),
                                ));
                            }
                        }
                        None => dfs_cross_dir_scc(program, next, members, colors, reported, errors),
                        Some(Color::Done) => {}
                    }
                }
            }
            colors.insert(node, Color::Done);
        }

        for scc in tarjan.sccs {
            if scc.len() < 2 {
                continue;
            }
            let dirs: BTreeSet<PathBuf> =
                scc.iter().map(|&f| dir_key(&self.file(f).path)).collect();
            if dirs.len() < 2 {
                continue;
            }
            let members: BTreeSet<_> = scc.into_iter().collect();
            let mut ordered: Vec<_> = members.iter().copied().collect();
            ordered.sort_by(|a, b| self.file(*a).path.cmp(&self.file(*b).path));
            let mut colors = BTreeMap::new();
            let mut reported = BTreeSet::new();
            for file in ordered {
                if !colors.contains_key(&file) {
                    dfs_cross_dir_scc(self, file, &members, &mut colors, &mut reported, errors);
                }
            }
        }
    }

    fn import_targets(
        &self,
        scope: ScopeId,
        import: &Import,
        visibility: Visibility,
    ) -> Result<(ScopeId, Vec<(Name, Entry)>), Diagnostic> {
        let mut namespace = scope;
        let mut path_vis = Visibility::Public;
        // Same-file private inline `sub` namespaces may hold `pub` items re-exported at an
        // enclosing facade (`pub use PrivateSub::item`) without exposing `PrivateSub` itself
        // (`pub use PrivateSub` still caps through `path_vis`).
        let mut item_path_vis = Visibility::Public;
        if let Some(parts) = &import.file {
            let path: PathBuf = parts.iter().map(|name| name.value.as_str()).collect();
            let anchor = parts
                .first()
                .unwrap_or_else(|| lang_source::ice!("empty import path"));
            let filename = parts.last().unwrap_or(anchor);
            if parts.len() == 1 {
                if anchor.value == "std" {
                    return Err(Diagnostic::error(
                        Code::E0208,
                        anchor.span,
                        "cannot import 'std' root directly; import a module such as 'use std/fs'",
                    ));
                }
                if anchor.value == "pkg"
                    && import.modules.is_empty()
                    && matches!(import.target, ImportTarget::Module(None))
                {
                    return Err(Diagnostic::error(
                        Code::E0208,
                        anchor.span,
                        "bare 'use pkg' requires '::(...)' or an explicit alias 'use pkg as Name'",
                    ));
                }
            }
            let resolved_mount = if anchor.value == "pkg" {
                self.scope(scope).package.as_str()
            } else {
                self.dep_mounts
                    .get(&(self.scope(scope).package.clone(), anchor.value.clone()))
                    .map_or(anchor.value.as_str(), String::as_str)
            };
            let mut key = PathBuf::from(resolved_mount);
            key.extend(parts.iter().skip(1).map(|name| &name.value));
            namespace = *self.modules.get(&key).ok_or_else(|| {
                let folded = crate::module_key_with_packages(&key, &self.package_names);
                if folded != key && self.modules.contains_key(&folded) {
                    let canonical = if anchor.value == "pkg" && parts.len() == 2 {
                        "pkg".to_owned()
                    } else if parts.len() == 2 {
                        anchor.value.clone()
                    } else {
                        folded.display().to_string()
                    };
                    Diagnostic::error(
                        Code::E0208,
                        filename.span,
                        format!(
                            "use the canonical module path '{canonical}' instead of '{}'",
                            path.display()
                        ),
                    )
                } else {
                    Diagnostic::error(
                        Code::E0208,
                        filename.span,
                        format!("missing module {}", path.display()),
                    )
                }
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
            item_path_vis = path_vis;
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
                            .map(|entry| entry.path_visibility(target));
                        (target, vis)
                    }
                    Err(_)
                        if import.file.is_none()
                            && index == 0
                            && !self.is_core_file(self.scope(scope).file)
                            && self.scope(scope).file != self.scope(self.prelude).file =>
                    {
                        let raw_target = self.lookup(scope, self.prelude, part, Code::E0209)?;
                        let target = match raw_target {
                            Target::Module(target) if self.is_same_or_ancestor(target, scope) => {
                                return Err(Diagnostic::error(
                                    Code::E0211,
                                    part.span,
                                    "module cannot import itself",
                                ));
                            }
                            Target::TypeAndModule(def, target)
                                if self.is_same_or_ancestor(target, scope) =>
                            {
                                Target::Def(def)
                            }
                            other => other,
                        };
                        let vis = self
                            .scope(self.prelude)
                            .names
                            .get(&part.value)
                            .map(|entry| entry.path_visibility(target));
                        (target, vis)
                    }
                    Err(err) => return Err(err),
                };
                let next_ns = self.namespace(target).ok_or_else(|| {
                    Diagnostic::error(Code::E0208, part.span, "import path does not name a module")
                })?;
                if let Some(vis) = entry_vis {
                    path_vis = path_vis.min(vis);
                    let is_same_file_inline_sub = import.file.is_none()
                        && match target {
                            Target::Def(def_id) => {
                                let def = self.definition(def_id);
                                matches!(def.kind, DefinitionKind::Namespace(_))
                                    && def.stmt.is_some_and(|stmt_id| {
                                        matches!(
                                            self.file(def.name.span.file)
                                                .ast
                                                .stmt(stmt_id)
                                                .value
                                                .kind,
                                            StmtKind::Sub { .. }
                                        )
                                    })
                            }
                            Target::TypeAndModule(_, sub_scope) => {
                                self.namespace_owner.get(&sub_scope).is_some_and(|&owner| {
                                    let def = self.definition(owner);
                                    def.stmt.is_some_and(|stmt_id| {
                                        matches!(
                                            self.file(def.name.span.file)
                                                .ast
                                                .stmt(stmt_id)
                                                .value
                                                .kind,
                                            StmtKind::Sub { .. }
                                        )
                                    })
                                })
                            }
                            Target::Module(_) => false,
                        }
                        && self.scope(next_ns).file == self.scope(scope).file;
                    if !is_same_file_inline_sub {
                        item_path_vis = item_path_vis.min(vis);
                    }
                }
                namespace = next_ns;
            }
        }
        if namespace == scope
            || (import.file.is_some() && self.is_same_or_ancestor(namespace, scope))
        {
            return Err(Diagnostic::error(
                Code::E0211,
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
                bindings.push((name, Entry::new(Target::Module(namespace), path_vis)));
            }
            ImportTarget::Items(items) => {
                for (name, alias) in items {
                    let entry = match self.lookup_member(scope, namespace, name, Code::E0209) {
                        Ok(entry) => entry,
                        Err(error) if error.code == Some(Code::E0209) => {
                            // A macro-only import establishes a dependency but
                            // has no runtime name or callable symbol to bind.
                            if crate::expansion::imports::named_import(
                                self,
                                scope,
                                namespace,
                                name,
                                visibility,
                                item_path_vis,
                            )? {
                                continue;
                            }
                            return Err(error);
                        }
                        Err(error) => return Err(error),
                    };
                    let mut target = entry.target;
                    if let Target::TypeAndModule(def, ns) = target
                        && self.is_same_or_ancestor(ns, scope)
                    {
                        target = Target::Def(def);
                    }
                    if self.namespace(target) == Some(scope) {
                        return Err(Diagnostic::error(
                            Code::E0211,
                            name.span,
                            "module cannot import itself",
                        ));
                    }
                    bindings.push((
                        alias.as_ref().unwrap_or(name).clone(),
                        Entry {
                            target,
                            ..entry.limit(item_path_vis)
                        },
                    ));
                }
            }
            ImportTarget::Glob => {
                for (name, entry) in &self.scope(namespace).names {
                    let Some(entry) = self.view(namespace, scope, *entry) else {
                        continue;
                    };
                    if self.namespace(entry.target) == Some(scope) {
                        continue;
                    }
                    if matches!(
                        entry.target,
                        Target::Def(def_id) | Target::TypeAndModule(def_id, _)
                            if self.definition(def_id).scope == scope
                    ) {
                        continue;
                    }
                    bindings.push((
                        Name::new(name.clone(), self.import_span(import)),
                        entry.limit(item_path_vis),
                    ));
                }
            }
        }
        Ok((namespace, bindings))
    }

    fn promote_reexported_visibility(
        &mut self,
        scope: ScopeId,
        target: Target,
        import_vis: Visibility,
    ) {
        let effective = import_vis.min(self.scope(scope).cap);
        if effective == Visibility::Private {
            return;
        }
        let scope_file = self.scope(scope).file;
        let def_id = match target {
            Target::Def(id) | Target::TypeAndModule(id, _) => id,
            Target::Module(_) => return,
        };
        if self.definition(def_id).name.span.file != scope_file {
            return;
        }
        if let Some(def) = self.definitions.get_mut(def_id.0) {
            def.visibility = def.visibility.max(effective);
        }
        if let DefinitionKind::Sum(ns) | DefinitionKind::Effect(ns) = self.definition(def_id).kind {
            let member_ids: Vec<_> = self
                .scope(ns)
                .names
                .values()
                .filter_map(|e| match e.target {
                    Target::Def(id) | Target::TypeAndModule(id, _) if e.visibility >= effective => {
                        Some(id)
                    }
                    _ => None,
                })
                .collect();
            for member_id in member_ids {
                if let Some(def) = self.definitions.get_mut(member_id.0) {
                    def.visibility = def.visibility.max(effective);
                }
            }
        }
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
