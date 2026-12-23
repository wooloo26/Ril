mod decls;
mod exprs;
mod patterns;
mod types;

use std::{
    collections::{BTreeMap, HashMap, HashSet},
    sync::Arc,
};

use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};
use lang_syntax::syntax::{
    Ast, GenericArg, Import, ImportTarget, Name, Path, StmtId, StmtKind, Visibility,
};

use super::{DefinitionId, DefinitionKind, Program, Resolution, ScopeId, Target};

pub(super) fn check(program: &mut Program, errors: &mut Vec<Diagnostic>) {
    let units: Vec<_> = program
        .roots
        .iter()
        .map(|(&file, &scope)| (file, scope))
        .collect();
    for (file, scope) in units {
        let Some(ast) = program
            .files
            .get(&file)
            .map(|source| Arc::clone(&source.ast))
        else {
            continue;
        };
        let mut walk = Walk {
            ast: &ast,
            program,
            errors,
            scope,
            frames: Vec::new(),
            refs: HashMap::new(),
            local_types: HashSet::new(),
            helper: None,
            signature: None,
            exposure: Visibility::Private,
            funcs: 0,
            recurs: Vec::new(),
            in_barrier: 0,
            fn_top_block: false,
            field_default: false,
            implicit_index_owner: None,
            in_type_expr: false,
        };
        for &item in &ast.items {
            walk.statement(item);
        }
    }
}

#[derive(Clone, Default)]
struct Frame {
    bound: BTreeMap<String, DefinitionId>,
    future: BTreeMap<String, DefinitionId>,
    imported: BTreeMap<String, Target>,
    /// True for synthetic label frames (`Type::Record` field defaults and `Type::Callable` param names)
    /// which are field/parameter labels rather than value bindings shadowing outer/prelude names.
    synthetic_labels: bool,
}

struct SignatureBarrier {
    names: HashSet<String>,
    code: Code,
}

struct Walk<'a> {
    ast: &'a Ast,
    program: &'a mut Program,
    errors: &'a mut Vec<Diagnostic>,
    scope: ScopeId,
    frames: Vec<Frame>,
    refs: HashMap<DefinitionId, HashSet<DefinitionId>>,
    local_types: HashSet<DefinitionId>,
    helper: Option<DefinitionId>,
    signature: Option<SignatureBarrier>,
    exposure: Visibility,
    funcs: usize,
    recurs: Vec<Vec<(String, DefinitionId)>>,
    in_barrier: usize,
    fn_top_block: bool,
    field_default: bool,
    implicit_index_owner: Option<Span>,
    in_type_expr: bool,
}

impl Walk<'_> {
    fn report(&mut self, code: Code, span: Span, message: impl Into<String>) {
        self.errors.push(Diagnostic::error(code, span, message));
    }

    fn definition_at(&self, span: Span) -> Option<DefinitionId> {
        match self.program.resolve(span) {
            Some(Resolution::Definition(id)) => Some(id),
            _ => None,
        }
    }

    fn declaration_name(&self, item: StmtId) -> Option<&Name> {
        match &self.ast.stmt(item).value.kind {
            StmtKind::Function(fun) => Some(&fun.name),
            StmtKind::Type(decl) => Some(&decl.name),
            StmtKind::Effect { name, .. }
            | StmtKind::EffectAlias { name, .. }
            | StmtKind::Sub { name, .. } => Some(name),
            _ => None,
        }
    }

    /// Checks whether declaring or importing `name` violates Ril's shadowing rule:
    /// only inner local variables (`DefinitionKind::Local`) may shadow outer local variables;
    /// all other shadowing (declarations, imports, prelude, module items) fails `E0203`.
    fn check_shadowing(&mut self, name: &Name, kind: DefinitionKind, is_import: bool) -> bool {
        if matches!(kind, DefinitionKind::Variant(_)) && !is_import {
            return true;
        }
        if matches!(name.value.as_str(), "Type" | "Super") {
            self.report(
                Code::E0203,
                name.span,
                format!("duplicate or protected name {}", name.value),
            );
            return false;
        }
        let Some(current) = self.frames.last() else {
            return true;
        };
        if current.bound.contains_key(&name.value)
            || current.future.contains_key(&name.value)
            || current.imported.contains_key(&name.value)
        {
            self.report(
                Code::E0203,
                name.span,
                format!("duplicate or protected name {}", name.value),
            );
            return false;
        }
        if current.synthetic_labels {
            return true;
        }
        let is_local_var = !is_import && kind == DefinitionKind::Local;
        // Check enclosing frames.
        for outer in self.frames.iter().rev().skip(1) {
            if outer.synthetic_labels {
                continue;
            }
            if outer.imported.contains_key(&name.value) {
                self.report(
                    Code::E0203,
                    name.span,
                    format!("name {} shadows an outer import", name.value),
                );
                return false;
            }
            if let Some(&id) = outer
                .bound
                .get(&name.value)
                .or_else(|| outer.future.get(&name.value))
            {
                let outer_is_local = self.program.definition(id).kind == DefinitionKind::Local;
                if !(is_local_var && outer_is_local) {
                    self.report(
                        Code::E0203,
                        name.span,
                        format!("name {} shadows an outer declaration", name.value),
                    );
                    return false;
                }
            }
        }
        // Check enclosing module/`sub` scope.
        if self
            .program
            .scope(self.scope)
            .names
            .contains_key(&name.value)
        {
            self.report(
                Code::E0203,
                name.span,
                format!("name {} shadows a module declaration", name.value),
            );
            return false;
        }
        // Check ambient prelude for non-stdlib files.
        let file = self.program.scope(self.scope).file;
        if !self.program.is_stdlib_file(file) && self.program.is_prelude_public_name(&name.value) {
            self.report(
                Code::E0203,
                name.span,
                format!("name {} shadows a prelude binding", name.value),
            );
            return false;
        }
        true
    }

    fn declare_derive_draft(&mut self, name: &Name, shorthand: bool) -> DefinitionId {
        if !shorthand {
            return self.declare(name, DefinitionKind::Local, None, false);
        }
        // In shorthand `derive user { ... }`, `name.span` is shared with the outer `base`
        // `Expr::Path` whose resolution in `self.program.resolutions` must stay pointing to the
        // outer binding, while the new draft `DefinitionId` is indexed by `defs_by_name_span`
        // and bound in the inner frame for the body.
        let id = self.program.new_def_inner(
            self.scope,
            name.clone(),
            DefinitionKind::Local,
            None,
            Visibility::Private,
            false,
        );
        if name.value != "_"
            && !self.frames.is_empty()
            && self.check_shadowing(name, DefinitionKind::Local, false)
            && let Some(frame) = self.frames.last_mut()
        {
            frame.bound.insert(name.value.clone(), id);
        }
        id
    }

    fn declare(
        &mut self,
        name: &Name,
        kind: DefinitionKind,
        stmt: Option<StmtId>,
        defer: bool,
    ) -> DefinitionId {
        if let Some(id) = self.definition_at(name.span) {
            return id;
        }
        let id = self
            .program
            .new_def(self.scope, name.clone(), kind, stmt, Visibility::Private);
        if name.value != "_"
            && !self.frames.is_empty()
            && self.check_shadowing(name, kind, false)
            && let Some(frame) = self.frames.last_mut()
        {
            if defer {
                frame.future.insert(name.value.clone(), id);
            } else {
                frame.bound.insert(name.value.clone(), id);
            }
        }
        id
    }

    fn target_param_expects_value(&self, target: Option<Target>, param_idx: usize) -> Option<bool> {
        let def_id = match target? {
            Target::Def(id) | Target::TypeAndModule(id, _) => id,
            Target::Module(_) => return None,
        };
        let def = self.program.definition(def_id);
        match def.kind {
            DefinitionKind::Primitive(_) if def.name.value == "Type" => return Some(false),
            DefinitionKind::Local => return Some(true),
            DefinitionKind::Generic => {
                return def
                    .name
                    .value
                    .starts_with(|c: char| c.is_ascii_lowercase() || c == '_')
                    .then_some(true);
            }
            _ => {}
        }
        let stmt_id = def.stmt?;
        let file_id = def.name.span.file;
        let ast = &self.program.file(file_id).ast;
        let params: &[lang_syntax::syntax::GenericParam] = match &ast.stmt(stmt_id).value.kind {
            StmtKind::Type(decl) => match &decl.definition {
                lang_syntax::syntax::TypeDefinition::Function(params, _)
                | lang_syntax::syntax::TypeDefinition::BuiltinFunction(params, _) => params,
                _ => &decl.generics,
            },
            StmtKind::Function(fun) => &fun.generics,
            StmtKind::Effect { generics, .. } | StmtKind::EffectAlias { generics, .. } => generics,
            _ => return None,
        };
        let param = params.get(param_idx)?;
        if param.is_effect {
            return None;
        }
        Some(
            param
                .name
                .value
                .starts_with(|c: char| c.is_ascii_lowercase() || c == '_'),
        )
    }

    pub(super) fn argument_with_kind(
        &mut self,
        argument: &GenericArg,
        expects_value: Option<bool>,
    ) {
        match argument {
            GenericArg::Type(ty) => self.ty(*ty),
            GenericArg::Value(expr) => self.expr(*expr),
            GenericArg::Mode(mode) => self.storage(mode),
            GenericArg::Effect(paths, _) => {
                for path in paths {
                    self.resolve_effect_path(path);
                }
            }
            GenericArg::Angled {
                unquote,
                quote,
                span,
            } => {
                if expects_value == Some(true) {
                    self.program
                        .angled_arg_kinds
                        .insert(*span, crate::AngledKind::Quote);
                    self.expr(*quote);
                } else {
                    self.program
                        .angled_arg_kinds
                        .insert(*span, crate::AngledKind::Unquote);
                    self.ty(*unquote);
                }
            }
        }
    }

    pub(super) fn path(&mut self, path: &Path) {
        self.resolve_path_with(path, Code::E0209, true, 0, |this, target, idx, arg| {
            let expects_value = this.target_param_expects_value(target, idx);
            this.argument_with_kind(arg, expects_value);
        });
    }

    pub(super) fn guard_path(&mut self, path: &Path) {
        self.resolve_path_with(path, Code::E0209, true, 1, |this, target, idx, arg| {
            let expects_value = this.target_param_expects_value(target, idx);
            this.argument_with_kind(arg, expects_value);
        });
    }

    /// Resolves a qualified `Path`, invoking `walk_arg` on every segment's generic arguments.
    /// `last_arg_offset` shifts the parameter index on the final segment (1 for `|>` guards).
    pub(super) fn resolve_path_with(
        &mut self,
        path: &Path,
        qual_err: Code,
        allow_defer: bool,
        last_arg_offset: usize,
        mut walk_arg: impl FnMut(&mut Self, Option<Target>, usize, &GenericArg),
    ) {
        let seg_count = path.segments.len();
        let mut parts = path.segments.iter();
        let Some(first) = parts.next() else { return };
        let mut target = if first.name.value == "Super" {
            self.super_scope(self.scope, &first.name)
                .map(Target::Module)
        } else {
            self.resolve_name(&first.name)
        };
        let first_offset = if seg_count == 1 { last_arg_offset } else { 0 };
        for (idx, argument) in first.arguments.iter().enumerate() {
            walk_arg(self, target, idx + first_offset, argument);
        }
        for (seg_idx, segment) in path.segments.iter().enumerate().skip(1) {
            target = target.and_then(|current| {
                let Some(namespace) = self.program.namespace(current) else {
                    let msg = if qual_err == Code::E0204 {
                        format!("cannot access {} here", segment.name.value)
                    } else {
                        "qualified name requires a module, sum, or effect".to_owned()
                    };
                    self.report(qual_err, segment.name.span, msg);
                    return None;
                };
                if segment.name.value == "Super" {
                    self.super_scope(namespace, &segment.name)
                        .map(Target::Module)
                } else {
                    match self
                        .program
                        .lookup(self.scope, namespace, &segment.name, qual_err)
                    {
                        Ok(target) => {
                            self.record(&segment.name, target);
                            Some(target)
                        }
                        Err(err) => {
                            if allow_defer
                                && self.program.defer_operation(
                                    current,
                                    self.scope,
                                    &segment.name,
                                    path,
                                    &err,
                                )
                            {
                                return None;
                            }
                            self.errors.push(err);
                            None
                        }
                    }
                }
            });
            let offset = if seg_idx + 1 == seg_count {
                last_arg_offset
            } else {
                0
            };
            for (idx, argument) in segment.arguments.iter().enumerate() {
                walk_arg(self, target, idx + offset, argument);
            }
        }
        if let Some(target) = target {
            self.program.resolutions.insert(path.span, target.into());
            if !self
                .program
                .is_stdlib_file(self.program.scope(self.scope).file)
                && let Some(def_id) = Resolution::from(target).definition()
            {
                let def = self.program.definition(def_id);
                if let Some(mod_name) = self.program.scope(def.scope).primitive_module {
                    let cap =
                        crate::builtins::public_std_target_capability(mod_name, &def.name.value);
                    if !self.program.target.supports(cap) {
                        let name = def.name.value.clone();
                        let active = self.program.target;
                        self.report(
                            Code::E0911,
                            path.span,
                            format!("'{mod_name}::{name}' is unavailable on target '{active}'"),
                        );
                    }
                }
            }
        }
    }
    fn super_scope(&mut self, scope: ScopeId, name: &Name) -> Option<ScopeId> {
        let parent = self.program.scope(scope).parent;
        if parent.is_none() {
            self.report(Code::E0208, name.span, "Super has no enclosing scope");
        }
        parent
    }

    fn local_import(&mut self, import: &Import) {
        let mut namespace = self.scope;
        if let Some(parts) = &import.file {
            let path: std::path::PathBuf = parts.iter().map(|name| name.value.as_str()).collect();
            let anchor = parts
                .first()
                .unwrap_or_else(|| lang_source::ice!("empty import path"));
            let filename = parts.last().unwrap_or(anchor);
            let key = if anchor.value == "pkg" {
                let mut key = std::path::PathBuf::from(&self.program.scope(self.scope).package);
                key.extend(parts.iter().skip(1).map(|name| &name.value));
                key
            } else {
                path.clone()
            };
            let Some(&scope) = self.program.modules.get(&key) else {
                self.report(
                    Code::E0208,
                    filename.span,
                    format!("missing module {}", path.display()),
                );
                return;
            };
            if self.program.scope(scope).package != self.program.scope(self.scope).package
                && self.program.scope(scope).cap < Visibility::Public
            {
                self.report(Code::E0201, filename.span, "module has package visibility");
                return;
            }
            namespace = scope;
        }
        for (index, part) in import.modules.iter().enumerate() {
            if import.file.is_none() && part.value == "Super" {
                let Some(parent) = self.super_scope(namespace, part) else {
                    return;
                };
                namespace = parent;
                continue;
            }
            let target = if import.file.is_none() && index == 0 {
                let Some(target) = self.resolve_name(part) else {
                    return;
                };
                target
            } else {
                match self
                    .program
                    .lookup(self.scope, namespace, part, Code::E0209)
                {
                    Ok(target) => target,
                    Err(err) => {
                        self.errors.push(err);
                        return;
                    }
                }
            };
            let Some(next) = self.program.namespace(target) else {
                self.report(Code::E0208, part.span, "import path does not name a module");
                return;
            };
            namespace = next;
        }
        let import_span = import
            .modules
            .last()
            .or_else(|| import.file.as_ref().and_then(|parts| parts.last()))
            .map_or(Span::new(self.program.scope(self.scope).file, 0, 0), |n| {
                n.span
            });
        if namespace == self.scope
            || (import.file.is_some() && self.program.is_same_or_ancestor(namespace, self.scope))
        {
            self.report(Code::E0208, import_span, "module cannot import itself");
            return;
        }
        self.program
            .record_package_edge(self.scope, namespace, import_span);
        let mut entries: Vec<(Name, Target)> = Vec::new();
        match &import.target {
            ImportTarget::Module(alias) => {
                let name = if let Some(alias) = alias {
                    alias.clone()
                } else if let Some(name) = import.modules.last() {
                    name.clone()
                } else if let Some(filename) = import.file.as_ref().and_then(|parts| parts.last()) {
                    match super::collect::module_name(filename) {
                        Ok(name) => name,
                        Err(err) => {
                            self.errors.push(err);
                            return;
                        }
                    }
                } else {
                    return;
                };
                entries.push((name, Target::Module(namespace)));
            }
            ImportTarget::Items(items) => {
                for (name, alias) in items {
                    match self
                        .program
                        .lookup(self.scope, namespace, name, Code::E0209)
                    {
                        Ok(target) => {
                            if self.program.namespace(target) == Some(self.scope) {
                                self.report(Code::E0208, name.span, "module cannot import itself");
                                continue;
                            }
                            self.program.resolutions.insert(name.span, target.into());
                            entries.push((alias.as_ref().unwrap_or(name).clone(), target));
                        }
                        Err(err) => self.errors.push(err),
                    }
                }
            }
            ImportTarget::Glob => {
                let items: Vec<_> = self
                    .program
                    .scope(namespace)
                    .names
                    .iter()
                    .filter(|(_, entry)| {
                        self.program.namespace(entry.target) != Some(self.scope)
                            && self
                                .program
                                .visible(namespace, self.scope, entry.visibility)
                    })
                    .map(|(name, entry)| (name.clone(), entry.target))
                    .collect();
                let span = import
                    .modules
                    .last()
                    .or_else(|| import.file.as_ref()?.last())
                    .map_or(
                        lang_source::span::Span::new(self.program.scope(self.scope).file, 0, 0),
                        |n| n.span,
                    );
                for (name, target) in items {
                    entries.push((Name::new(name, span), target));
                }
            }
        }
        if !self.frames.is_empty() {
            for (name, target) in entries {
                if !self.check_shadowing(&name, DefinitionKind::Local, true) {
                    continue;
                }
                if let Some(frame) = self.frames.last_mut() {
                    match target {
                        Target::Def(def) => {
                            frame.bound.insert(name.value, def);
                        }
                        other => {
                            frame.imported.insert(name.value, other);
                        }
                    }
                }
            }
        }
    }

    fn resolve_name(&mut self, name: &Name) -> Option<Target> {
        let mut uninitialized = None;
        for frame in self.frames.iter().rev() {
            if let Some(&def) = frame.bound.get(&name.value) {
                let target = Target::Def(def);
                self.record(name, target);
                return Some(target);
            }
            if let Some(&target) = frame.imported.get(&name.value) {
                self.record(name, target);
                return Some(target);
            }
            uninitialized = uninitialized.or_else(|| frame.future.get(&name.value));
        }
        match self
            .program
            .lookup(self.scope, self.scope, name, Code::E0204)
        {
            Ok(target) => {
                self.record(name, target);
                return Some(target);
            }
            Err(err) if err.code != Some(Code::E0204) => {
                self.errors.push(err);
                return None;
            }
            Err(_) => {}
        }
        if let Ok(target) = self.program.lookup_prelude(self.scope, name) {
            self.record(name, target);
            return Some(target);
        }
        if let Some(owner) = self.implicit_index_owner
            && self.in_type_expr
            && uninitialized.is_none()
            && !self
                .signature
                .as_ref()
                .is_some_and(|b| b.names.contains(&name.value))
            && name.value.starts_with(|c: char| c.is_ascii_lowercase())
            && !lang_syntax::lexer::PRIMITIVES.contains(&name.value.as_str())
        {
            let id = self.declare(name, DefinitionKind::Generic, None, false);
            self.program.erased_indices.insert(id);
            self.program
                .signature_implicit_indices
                .entry(owner)
                .or_default()
                .push(id);
            let target = Target::Def(id);
            self.record(name, target);
            return Some(target);
        }
        if let Some(barrier) = &self.signature
            && barrier.names.contains(&name.value)
        {
            self.report(
                barrier.code,
                name.span,
                "signature cannot refer to a block where declaration",
            );
        } else if uninitialized.is_some() {
            self.report(
                if self.field_default {
                    Code::E0408
                } else {
                    Code::E0207
                },
                name.span,
                format!("{} is used before initialization", name.value),
            );
        } else if name.value == "_" {
            self.report(Code::E0322, name.span, "wildcard is not a value");
        } else {
            self.report(
                Code::E0204,
                name.span,
                format!("unresolved name {}", name.value),
            );
        }
        None
    }

    fn record(&mut self, name: &Name, target: Target) {
        self.program.resolutions.insert(name.span, target.into());
        if let Target::Def(def) | Target::TypeAndModule(def, _) = target {
            let kind = self.program.definition(def).kind;
            if self.exposure > self.program.definition(def).visibility
                && !matches!(kind, DefinitionKind::Generic | DefinitionKind::Local)
                && !(matches!(
                    kind,
                    DefinitionKind::Primitive(_) | DefinitionKind::Type | DefinitionKind::Function
                ) && self.program.is_stdlib_file(name.span.file))
                && !self.local_types.contains(&def)
            {
                self.report(
                    Code::E0910,
                    name.span,
                    format!("{} is less visible than this declaration", name.value),
                );
            }
            if let Some(helper) = self.helper {
                self.refs.entry(helper).or_default().insert(def);
            } else if self.refs.contains_key(&def) && self.captures_pending(def) {
                self.report(
                    Code::E0207,
                    name.span,
                    format!("{} captures a binding before it is initialized", name.value),
                );
            }
        }
    }

    fn captures_pending(&self, helper: DefinitionId) -> bool {
        let mut pending = vec![helper];
        let mut visited = HashSet::new();
        while let Some(def) = pending.pop() {
            if visited.insert(def) {
                if self
                    .frames
                    .iter()
                    .any(|frame| frame.future.values().any(|&local| local == def))
                {
                    return true;
                }
                pending.extend(self.refs.get(&def).into_iter().flatten().copied());
            }
        }
        false
    }
}
