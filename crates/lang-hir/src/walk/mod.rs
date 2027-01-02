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
        let source = program.file(lang_source::span::FileId(file));
        let static_blocks = if source.probing_template_inputs() {
            source
                .static_blocks()
                .map(|(span, locals)| (span, locals.to_vec()))
                .collect()
        } else {
            BTreeMap::new()
        };
        let mut walk = Walk {
            static_blocks,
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
            current_fn: None,
            current_where_siblings: Vec::new(),
            in_tail_jump_barrier: 0,
        };
        for &item in &ast.items {
            walk.statement(item);
        }
        // List and declaration slots need no ordinary expression walk.
        // Their initializers still belong to the enclosing module.
        for (span, locals) in std::mem::take(&mut walk.static_blocks) {
            walk.scope = walk.program.template_scope(span).unwrap_or(scope);
            walk.block(&locals, &[]);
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

#[derive(Clone)]
enum LoopTarget {
    Per,
    Loop(Vec<(String, DefinitionId)>),
}

struct Walk<'a> {
    static_blocks: BTreeMap<Span, Vec<StmtId>>,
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
    recurs: Vec<LoopTarget>,
    in_barrier: usize,
    fn_top_block: bool,
    field_default: bool,
    implicit_index_owner: Option<Span>,
    in_type_expr: bool,
    current_fn: Option<DefinitionId>,
    current_where_siblings: Vec<DefinitionId>,
    in_tail_jump_barrier: usize,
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
        if name.value == "Super" {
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
        // Outer non-local, import, module, and prelude shadowing is permitted by lexical
        // resolution and recorded for the `shadowed_declaration` lint.
        let mut shadowed_reason: Option<&'static str> = None;
        for outer in self.frames.iter().rev().skip(1) {
            if outer.synthetic_labels {
                continue;
            }
            if outer.imported.contains_key(&name.value) {
                shadowed_reason = Some("an outer import");
                break;
            }
            if let Some(&id) = outer
                .bound
                .get(&name.value)
                .or_else(|| outer.future.get(&name.value))
            {
                let outer_is_local = self.program.definition(id).kind == DefinitionKind::Local;
                if !(is_local_var && outer_is_local) {
                    shadowed_reason = Some("an outer declaration");
                    break;
                }
            }
        }
        if shadowed_reason.is_none()
            && self
                .program
                .scope(self.scope)
                .names
                .contains_key(&name.value)
        {
            shadowed_reason = Some("a module declaration");
        }
        let file = self.program.scope(self.scope).file;
        if shadowed_reason.is_none()
            && !self.program.is_stdlib_file(file)
            && self.program.is_prelude_public_name(&name.value)
        {
            shadowed_reason = Some("a prelude binding");
        }
        if let Some(reason) = shadowed_reason {
            self.program
                .shadowed_declarations
                .push(crate::ShadowedDeclaration {
                    span: name.span,
                    name: name.value.clone(),
                    reason,
                });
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

    pub(super) fn argument(&mut self, argument: &GenericArg) {
        match argument {
            GenericArg::Type(ty) => self.ty(*ty),
            GenericArg::Value(expr)
                if matches!(
                    self.ast.expr(*expr).value,
                    lang_syntax::syntax::Expr::Block { .. }
                ) =>
            {
                // A computed argument has its own return boundary. Its free
                // names still resolve in the surrounding lexical environment.
                let recurs = std::mem::take(&mut self.recurs);
                let prev_fn = self.current_fn.take();
                let prev_top = std::mem::replace(&mut self.fn_top_block, false);
                self.in_tail_jump_barrier += 1;
                self.funcs += 1;
                self.expr(*expr);
                self.funcs -= 1;
                self.in_tail_jump_barrier -= 1;
                self.fn_top_block = prev_top;
                self.current_fn = prev_fn;
                self.recurs = recurs;
            }
            GenericArg::Value(expr) => self.expr(*expr),
            GenericArg::Mode(mode) => self.storage(mode),
            GenericArg::Effect(paths, _) => {
                for path in paths {
                    self.resolve_effect_path(path);
                }
            }
        }
    }

    pub(super) fn path(&mut self, path: &Path) {
        self.resolve_path_with(path, Code::E0209, true, 0, |this, _, _, arg| {
            this.argument(arg);
        });
    }

    pub(super) fn guard_path(&mut self, path: &Path) {
        self.resolve_path_with(path, Code::E0209, true, 1, |this, _, _, arg| {
            this.argument(arg);
        });
    }

    /// Resolves a qualified `Path`, invoking `walk_arg` on every segment's generic arguments.
    /// `last_arg_offset` shifts the parameter index on the final segment (1 for `|>` guards).
    pub(super) fn resolve_path_with(
        &mut self,
        path: &Path,
        qual_err: Code,
        _allow_defer: bool,
        last_arg_offset: usize,
        mut walk_arg: impl FnMut(&mut Self, Option<Target>, usize, &GenericArg),
    ) {
        let seg_count = path.segments.len();
        let mut parts = path.segments.iter();
        let Some(first) = parts.next() else { return };
        let mut target = if first.name.value == "Super" {
            self.super_scope(self.definition_scope(first.name.span), &first.name)
                .map(Target::Module)
        } else {
            self.resolve_name(&first.name)
        };
        let first_offset = if seg_count == 1 { last_arg_offset } else { 0 };
        for (idx, argument) in first.arguments.iter().enumerate() {
            walk_arg(self, target, idx + first_offset, argument);
        }
        for (seg_idx, segment) in path.segments.iter().enumerate().skip(1) {
            let is_final_pascal = seg_idx + 1 == seg_count
                && lang_syntax::lexer::word_kind(&segment.name.value)
                    == Some(lang_syntax::lexer::Word::Pascal);
            target = target.and_then(|current| {
                let Some(namespace) = self.program.namespace(current) else {
                    if is_final_pascal
                        && let Target::Def(def_id) = current
                        && self.program.may_produce_dynamic_sum(def_id)
                    {
                        return None;
                    }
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
                        .lookup_member(self.scope, namespace, &segment.name, qual_err)
                        .map(|e| e.target)
                    {
                        Ok(target) => {
                            self.record(&segment.name, target);
                            Some(target)
                        }
                        Err(mut err) => {
                            if is_final_pascal
                                && let Target::TypeAndModule(def_id, _) = current
                                && self.program.may_produce_dynamic_sum(def_id)
                            {
                                return None;
                            }
                            if err.code == Some(qual_err)
                                && let Some(best) =
                                    self.did_you_mean_in_scope(namespace, &segment.name.value)
                            {
                                err = err.with_help(format!("did you mean `{best}`?"));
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
            self.report(Code::E0211, import_span, "module cannot import itself");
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
                let target = self
                    .program
                    .file_module_type(namespace)
                    .map_or(Target::Module(namespace), |def| {
                        Target::TypeAndModule(def, namespace)
                    });
                entries.push((name, target));
            }
            ImportTarget::Items(items) => {
                for (name, alias) in items {
                    match self
                        .program
                        .lookup_member(self.scope, namespace, name, Code::E0209)
                        .map(|e| e.target)
                    {
                        Ok(target) => {
                            if self.program.namespace(target) == Some(self.scope) {
                                self.report(Code::E0211, name.span, "module cannot import itself");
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
                    .filter_map(|(name, entry)| {
                        let entry = self.program.view(namespace, self.scope, *entry)?;
                        (self.program.namespace(entry.target) != Some(self.scope))
                            .then(|| (name.clone(), entry.target))
                    })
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

    fn definition_scope(&self, span: Span) -> ScopeId {
        let origin = self.program.file(span.file).origin(span);
        if origin.context == 0 {
            return self.scope;
        }
        self.program
            .template_scope(origin.authored)
            .unwrap_or(self.scope)
    }

    fn resolve_name(&mut self, name: &Name) -> Option<Target> {
        let file = self.program.file(name.span.file);
        let origin = file.origin(name.span);
        let context = origin.context;
        // A template written inside an argument can close over the lexical
        // environment of that argument. It cannot see the locals of the
        // receiving macro, nor can a definition-site template see the caller.
        let caller = origin.invocation.is_some_and(|site| {
            site.file == origin.authored.file
                && site.start <= origin.authored.start
                && origin.authored.end <= site.end
        });
        let visible = |id: DefinitionId| {
            let binding = self.program.definition(id);
            let declared = file.origin(binding.name.span).context;
            file.origins.is_empty() || declared == context || (caller && declared == 0)
        };
        let mut uninitialized = None;
        for frame in self.frames.iter().rev() {
            if let Some(&def) = frame.bound.get(&name.value)
                && visible(def)
            {
                let target = Target::Def(def);
                self.record(name, target);
                return Some(target);
            }
            if (context == 0 || caller)
                && let Some(&target) = frame.imported.get(&name.value)
            {
                self.record(name, target);
                return Some(target);
            }
            uninitialized =
                uninitialized.or_else(|| frame.future.get(&name.value).filter(|id| visible(**id)));
        }
        let scope = self.definition_scope(name.span);
        match self.program.lookup(scope, scope, name, Code::E0204) {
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
                    Code::E0404
                } else {
                    Code::E0207
                },
                name.span,
                format!("{} is used before initialization", name.value),
            );
        } else if name.value == "_" {
            self.report(Code::E0322, name.span, "wildcard is not a value");
        } else {
            let mut diag = Diagnostic::error(
                Code::E0204,
                name.span,
                format!("unresolved name {}", name.value),
            );
            if let Some((stem, pascal)) = crate::stdlib_module_specs()
                .find(|&(_, p)| p == name.value || p.eq_ignore_ascii_case(&name.value))
            {
                diag = diag
                    .with_help(format!("add `use std/{stem}` to import `{pascal}`"))
                    .with_auto_fix(lang_source::fix::FixSafety::Safe);
            } else if let Some(best) = self.did_you_mean_unqualified(&name.value) {
                diag = diag.with_help(format!("did you mean `{best}`?"));
            }
            self.errors.push(diag);
        }
        None
    }

    fn did_you_mean_in_scope(&self, scope: ScopeId, target: &str) -> Option<String> {
        let mut best: Option<(usize, String)> = None;
        for (candidate, entry) in &self.program.scope(scope).names {
            if self.program.visible(scope, self.scope, entry.visibility) {
                consider_candidate(target, candidate, &mut best);
            }
        }
        best.map(|(_, name)| name)
    }

    fn did_you_mean_unqualified(&self, target: &str) -> Option<String> {
        let mut best: Option<(usize, String)> = None;
        for frame in self.frames.iter().rev() {
            for candidate in frame.bound.keys().chain(frame.imported.keys()) {
                consider_candidate(target, candidate, &mut best);
            }
        }
        for (candidate, entry) in &self.program.scope(self.scope).names {
            if self
                .program
                .visible(self.scope, self.scope, entry.visibility)
            {
                consider_candidate(target, candidate, &mut best);
            }
        }
        for (candidate, _) in self.program.visible_prelude_entries(self.scope) {
            consider_candidate(target, &candidate, &mut best);
        }
        best.map(|(_, name)| name)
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

fn consider_candidate(target: &str, candidate: &str, best: &mut Option<(usize, String)>) {
    if candidate == target || candidate.starts_with("__") || candidate.len() < 2 {
        return;
    }
    let max_dist = if target.len() <= 3 { 1 } else { 2 };
    if target.len().abs_diff(candidate.len()) > max_dist {
        return;
    }
    let dist = edit_distance(target, candidate);
    if dist == 0 || dist > max_dist {
        return;
    }
    match best {
        Some((best_dist, best_name))
            if dist > *best_dist || (dist == *best_dist && candidate >= best_name.as_str()) => {}
        _ => *best = Some((dist, candidate.to_owned())),
    }
}

fn edit_distance(a: &str, b: &str) -> usize {
    let a_chars: Vec<char> = a.chars().collect();
    let b_chars: Vec<char> = b.chars().collect();
    let m = a_chars.len();
    let n = b_chars.len();
    let mut prev: Vec<usize> = (0..=n).collect();
    let mut curr = vec![0usize; n + 1];
    for (i, &ac) in a_chars.iter().enumerate() {
        if let Some(first) = curr.first_mut() {
            *first = i + 1;
        }
        for (j, &bc) in b_chars.iter().enumerate() {
            let cost = usize::from(ac != bc);
            let del = prev
                .get(j + 1)
                .copied()
                .unwrap_or(usize::MAX)
                .saturating_add(1);
            let ins = curr.get(j).copied().unwrap_or(usize::MAX).saturating_add(1);
            let sub = prev
                .get(j)
                .copied()
                .unwrap_or(usize::MAX)
                .saturating_add(cost);
            if let Some(slot) = curr.get_mut(j + 1) {
                *slot = del.min(ins).min(sub);
            }
        }
        std::mem::swap(&mut prev, &mut curr);
    }
    prev.get(n).copied().unwrap_or(m.max(n))
}
