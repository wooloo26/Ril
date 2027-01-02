use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    path::{Path, PathBuf},
};

use lang_source::{
    diag::{Code, Diagnostic},
    span::{FileId, Span},
    target::CompileTarget,
};
use lang_syntax::{
    lexer::{Word, word_kind},
    parser::FileKind,
    syntax::{Name, Pattern, StmtId, StmtKind, Type, TypeDefinition, Variant, Visibility},
};

use crate::{
    DeclFnInfo, DefinitionId, DefinitionKind, Entry, File, Program, ScopeId, Target, builtins, walk,
};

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
    let (program, errors) = lower_impl(files, entry, target, package_names, dep_mounts, false);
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
    lower_impl(files, entry, target, package_names, dep_mounts, true)
}

fn lower_impl(
    files: Vec<File>,
    entry: FileId,
    target: CompileTarget,
    package_names: BTreeMap<String, String>,
    dep_mounts: BTreeMap<(String, String), String>,
    partial: bool,
) -> (Program, Vec<Diagnostic>) {
    let mut program = Program {
        files: files.into_iter().map(|file| (file.id.0, file)).collect(),
        modules: BTreeMap::new(),
        roots: BTreeMap::new(),
        scopes: Vec::new(),
        definitions: Vec::new(),
        defs_by_name_span: HashMap::new(),
        resolutions: HashMap::new(),
        resolutions_by_file: HashMap::new(),
        namespace_owner: HashMap::new(),
        effect_owner: HashMap::new(),
        effect_by_label_map: HashMap::new(),
        local_effects: BTreeSet::new(),
        effect_params: BTreeMap::new(),
        package_edges: BTreeMap::new(),
        module_edges: BTreeMap::new(),
        std_types: BTreeMap::new(),
        std_type_ids: HashMap::new(),
        stdlib_files: BTreeSet::new(),
        embedded_stdlib_files: BTreeSet::new(),
        erased_indices: BTreeSet::new(),
        signature_implicit_indices: HashMap::new(),
        decl_fns: HashMap::new(),
        where_fn_siblings: HashMap::new(),
        shadowed_declarations: Vec::new(),
        target,
        target_triple: None,
        entry,
        prelude: ScopeId(0),
        resource_ctx: crate::ResourceContext::default(),
        package_names,
        dep_mounts,
    };
    program.init_prelude();
    let mut expansion_errors = Vec::new();
    for id in program.files.keys().copied().collect::<Vec<_>>() {
        let Some(mut expanded) = program.files.get(&id).cloned() else {
            continue;
        };
        // Retain the authored initializers until the provisional checker
        // has resolved their names and recorded their ordinary types.
        if expanded.probing_template_inputs() && expanded.static_blocks().next().is_some() {
            continue;
        }
        match super::expansion::domain::expand(&mut expanded, target)
            .and_then(|()| super::expansion::expand(&mut expanded, &program))
        {
            Ok(()) => {
                // The provisional checker belongs only to expansion.
                expanded.static_evaluator = None;
                expanded.layout_planners = Default::default();
                expanded.layout_plans = None;
                if let Some(original) = expanded.original.as_mut() {
                    let original = std::sync::Arc::make_mut(original);
                    original.static_evaluator = None;
                    original.layout_planners = Default::default();
                    original.layout_plans = None;
                }
                program.files.insert(id, expanded);
            }
            Err(mut diagnostic) => {
                expanded.project_diagnostic(&mut diagnostic);
                if let Some(original) = program.files.get_mut(&id) {
                    // Partial analysis keeps the source tree. Its remaining
                    // macro calls are a consequence of this first error.
                    original.expansion_failed = true;
                    original.static_evaluator = None;
                    original.layout_plans = None;
                    original.layout_planners = Default::default();
                }
                expansion_errors.push(diagnostic);
            }
        }
    }
    let units: Vec<_> = program
        .files()
        .map(|file| {
            (
                file.id,
                file.path.clone(),
                file.kind,
                file.ast.items.clone(),
            )
        })
        .collect();
    let mut errors = Vec::new();
    let mut imports = Vec::new();
    let mut executable_roots = Vec::new();
    for (id, path, kind, items) in units {
        if let Some(std_key) = builtins::std_import_key(&path) {
            program.stdlib_files.insert(id);
            if std_key == "std/prelude" {
                let root = program.prelude;
                program.scope_mut(root).file = id;
                program.roots.insert(id.0, root);
                program.modules.insert(PathBuf::from(std_key), root);
                program.collect(root, &items, &mut imports, &mut errors);
                continue;
            }
            let root = program.new_scope(id, "std".into(), None, Visibility::Public);
            program.scope_mut(root).primitive_module = builtins::module(&path);
            program.roots.insert(id.0, root);
            program.modules.insert(PathBuf::from(std_key), root);
            program.collect(root, &items, &mut imports, &mut errors);
            continue;
        }
        let package = mount(&path).to_owned();
        let has_pub = items.iter().any(|&id_stmt| {
            program.file(id).ast.stmt(id_stmt).value.visibility == Visibility::Public
        });
        let cap = if has_pub {
            Visibility::Public
        } else {
            Visibility::Package
        };
        let root = program.new_scope(id, package.clone(), None, cap);
        program.scope_mut(root).primitive_module = builtins::module(&path);
        program.roots.insert(id.0, root);
        if kind != FileKind::Executable {
            if let Some(pkg_name) = package_root_name(&package, &program.package_names)
                && let Some(first_rel) = first_relative_subdir(&path)
                && first_rel == pkg_name
            {
                errors.push(Diagnostic::error(
                    Code::E0203,
                    Span::new(id, 0, 0),
                    format!("subdirectory '{pkg_name}' cannot share the package name"),
                ));
            }
            let name = module_key_with_packages(&path, &program.package_names);
            if program
                .modules
                .insert(name, root)
                .is_some_and(|old| program.scope(old).file != FileId::BUILTIN)
            {
                errors.push(Diagnostic::error(
                    Code::E0203,
                    Span::new(id, 0, 0),
                    "duplicate module file",
                ));
            }
        }
        program.collect(root, &items, &mut imports, &mut errors);
        if kind == FileKind::Executable {
            executable_roots.push(root);
        }
    }
    program.attach_stdlib(&mut imports, &mut errors);
    program.load_imports(imports, &mut errors);
    program.bind_file_types();
    program.validate_member_tables(&mut errors);
    program.record_prelude_shadowings();
    if errors.is_empty() || partial {
        walk::check(&mut program, &mut errors);
        program.check_package_cycles(&mut errors);
        program.check_effect_alias_cycles(&mut errors);
        program.finalize_indices();
    }
    for root in executable_roots {
        program.validate_main(root, &mut errors);
    }
    program.project_diagnostics(&mut errors);
    errors.extend(expansion_errors);
    (program, errors)
}

fn mount(path: &Path) -> &str {
    path.iter()
        .next()
        .and_then(std::ffi::OsStr::to_str)
        .filter(|_| path.components().count() >= 2)
        .unwrap_or("pkg")
}

pub(crate) fn package_root_name<'a>(
    mount: &'a str,
    package_names: &'a BTreeMap<String, String>,
) -> Option<&'a str> {
    if mount == "std" {
        return None;
    }
    if mount == "pkg" {
        package_names.get("pkg").map(String::as_str)
    } else {
        Some(package_names.get(mount).map_or(mount, String::as_str))
    }
}

fn first_relative_subdir(path: &Path) -> Option<&str> {
    let mut comps = path.components();
    let count = path.components().count();
    if count >= 3 {
        let _mount = comps.next()?;
        comps.next()?.as_os_str().to_str()
    } else {
        None
    }
}

pub fn module_key(path: &Path) -> PathBuf {
    module_key_with_packages(path, &BTreeMap::new())
}

fn module_stem(path: &Path) -> Option<&str> {
    let name = path.file_name()?.to_str()?;
    Some(
        name.strip_suffix(".d.ril")
            .or_else(|| name.strip_suffix(".rili"))
            .or_else(|| name.strip_suffix(".ril"))
            .unwrap_or(name),
    )
}

pub fn module_key_with_packages(path: &Path, package_names: &BTreeMap<String, String>) -> PathBuf {
    let mut result = if path.components().count() == 1 {
        Path::new("pkg").join(path)
    } else {
        path.to_owned()
    };
    if let Some(stem) = module_stem(path) {
        result.set_file_name(stem);
    }
    let count = result.components().count();
    if count == 2 {
        let mut comps = result.components();
        if let (Some(first), Some(second)) = (comps.next(), comps.next())
            && let (Some(mount), Some(stem)) =
                (first.as_os_str().to_str(), second.as_os_str().to_str())
            && package_root_name(mount, package_names) == Some(stem)
        {
            result.pop();
        }
    } else if count >= 3
        && let Some(stem) = result.file_name()
        && let Some(parent) = result.parent()
        && parent.file_name() == Some(stem)
    {
        result.pop();
    }
    result
}

pub(crate) fn module_name(name: &Name) -> Result<Name, Diagnostic> {
    let mut derived = String::new();
    for part in name.value.split('_') {
        let mut letters = part.chars();
        let Some(first) = letters.next().filter(char::is_ascii_lowercase) else {
            return Err(Diagnostic::error(
                Code::E0102,
                name.span,
                "invalid derived module name",
            ));
        };
        derived.push(first.to_ascii_uppercase());
        derived.push_str(letters.as_str());
    }
    if word_kind(&derived) != Some(Word::Pascal) {
        return Err(Diagnostic::error(
            Code::E0102,
            name.span,
            "invalid derived module name",
        ));
    }
    Ok(Name::new(derived, name.span))
}

impl Program {
    /// Declaration path for disambiguating equal type names in diagnostics.
    /// Keep the module stem even when package lookup folds a root file into its mount.
    pub fn diagnostic_type_path(&self, id: DefinitionId) -> Vec<String> {
        let definition = self.definition(id);
        let mut parts = vec![definition.name.value.clone()];
        let mut scope = definition.scope;
        while let Some(parent) = self.scope(scope).parent {
            if let Some(&owner) = self.namespace_owner.get(&scope) {
                parts.push(self.definition(owner).name.value.clone());
            }
            scope = parent;
        }
        let span = definition.name.span;
        if let Some(file) = self.files.get(&span.file.0)
            && let Some(stem) = module_stem(&file.path)
        {
            for component in file.path.with_file_name(stem).iter().rev() {
                let name = Name::new(component.to_string_lossy().into_owned(), span);
                parts.push(module_name(&name).unwrap_or(name).value);
            }
        }
        parts.reverse();
        parts
    }

    /// A file's public type is selected by its own stem, before package folding
    /// or import aliasing. Inline namespaces require their own explicit binding.
    pub fn file_module_type(&self, module: ScopeId) -> Option<DefinitionId> {
        self.file_type_entry(module).map(|(def, _)| def)
    }

    pub(super) fn file_type_entry(&self, module: ScopeId) -> Option<(DefinitionId, Entry)> {
        let scope = self.scope(module);
        let file = scope.file;
        if file == FileId::BUILTIN || self.roots.get(&file.0) != Some(&module) {
            return None;
        }
        let stem = module_stem(&self.file(file).path)?;
        let name = module_name(&Name::new(stem.to_owned(), Span::new(file, 0, 0))).ok()?;
        let entry = scope.names.get(&name.value)?;
        let def = crate::Resolution::from(entry.target).definition()?;
        (entry.visibility == Visibility::Public && self.is_module_type(def))
            .then_some((def, *entry))
    }

    fn bind_file_types(&mut self) {
        // Re-exports can introduce the matching type. Wait for all imports to
        // settle so the result is independent of file and declaration order.
        let types: HashMap<_, _> = self
            .roots
            .values()
            .filter_map(|&scope| self.file_module_type(scope).map(|def| (scope, def)))
            .collect();
        for scope in &mut self.scopes {
            for entry in scope.names.values_mut() {
                if let Target::Module(module) = entry.target
                    && let Some(&def) = types.get(&module)
                {
                    entry.target = Target::TypeAndModule(def, module);
                }
            }
        }
    }

    pub(crate) fn collect(
        &mut self,
        scope: ScopeId,
        items: &[StmtId],
        imports: &mut Vec<(ScopeId, StmtId)>,
        errors: &mut Vec<Diagnostic>,
    ) {
        let file = self.scope(scope).file;
        for &id in items {
            let node = self.file(file).ast.stmt(id).clone();
            let vis = node.value.visibility;
            let declaration = match node.value.kind {
                StmtKind::Function(function) => {
                    let kind =
                        if function.body.is_none() && self.file(file).kind != FileKind::Interface {
                            let registered =
                                if let Some(prim_mod) = self.scope(scope).primitive_module {
                                    builtins::bodyless(
                                        self.file(file),
                                        self.is_embedded_stdlib_file(file),
                                        prim_mod,
                                        node.span,
                                        &function,
                                    )
                                } else {
                                    Err(builtins::missing_body(function.name.span))
                                };
                            match registered {
                                Ok(phase) => DefinitionKind::Primitive(phase),
                                Err(diagnostic) => {
                                    errors.push(diagnostic);
                                    DefinitionKind::Function
                                }
                            }
                        } else {
                            DefinitionKind::Function
                        };
                    self.register(scope, function.name, kind, id, vis)
                }
                StmtKind::Type(decl) => {
                    let registration = if let Some(prim_mod) = self.scope(scope).primitive_module {
                        builtins::registered_type(
                            self.file(file),
                            self.is_embedded_stdlib_file(file),
                            prim_mod,
                            node.span,
                            &decl,
                        )
                    } else {
                        None
                    };
                    let contract = match registration {
                        Some(Ok(registration)) => Some(registration),
                        Some(Err(diagnostic)) => {
                            errors.push(diagnostic);
                            continue;
                        }
                        None => None,
                    };
                    if matches!(decl.definition, TypeDefinition::Sealed)
                        && contract.is_none()
                        && self.file(file).kind != FileKind::Interface
                    {
                        errors.push(Diagnostic::error(
                            Code::E0902,
                            decl.name.span,
                            "bodyless sealed type requires a representation",
                        ));
                    }
                    if matches!(decl.definition, TypeDefinition::BuiltinFunction(_, _))
                        && contract.is_none()
                        && !(self.file(file).kind == FileKind::Interface
                            && decl.rep_vis.is_sealed()
                            && matches!(
                                decl.definition,
                                TypeDefinition::BuiltinFunction(
                                    _,
                                    lang_syntax::syntax::TypeFnReturn::Nominal
                                        | lang_syntax::syntax::TypeFnReturn::Sum
                                )
                            ))
                    {
                        errors.push(Diagnostic::error(
                            Code::E0902,
                            decl.name.span,
                            "type function requires a body",
                        ));
                    }
                    if let TypeDefinition::Sum(variants) = decl.definition {
                        let namespace = self.child(scope, vis, false);
                        let type_name = decl.name.value.clone();
                        let Ok(sum) = self
                            .register(scope, decl.name, DefinitionKind::Sum(namespace), id, vis)
                            .map_err(|err| errors.push(err))
                        else {
                            continue;
                        };
                        if let Some(module_name) = self.scope(scope).primitive_module
                            && let Some(std_type) = builtins::std_type_for(module_name, &type_name)
                        {
                            self.std_types.entry(std_type).or_insert(sum);
                            self.std_type_ids.insert(sum, std_type);
                        }
                        for variant in variants {
                            if let Variant::Constructor { name, .. } = variant
                                && let Err(err) = self.register(
                                    namespace,
                                    name.clone(),
                                    DefinitionKind::Variant(sum),
                                    id,
                                    Visibility::Public,
                                )
                            {
                                errors.push(err);
                            }
                        }
                        Ok(sum)
                    } else {
                        let kind =
                            if let Some(builtins::TypeRegistration::Primitive(phase)) = contract {
                                DefinitionKind::Primitive(phase)
                            } else {
                                DefinitionKind::Type
                            };
                        let type_name = decl.name.value.clone();
                        let result = self.register(scope, decl.name, kind, id, vis);
                        if let Ok(def_id) = result
                            && let Some(module_name) = self.scope(scope).primitive_module
                            && let Some(std_type) = builtins::std_type_for(module_name, &type_name)
                        {
                            self.std_types.entry(std_type).or_insert(def_id);
                            self.std_type_ids.insert(def_id, std_type);
                        }
                        result
                    }
                }
                StmtKind::Effect {
                    name, operations, ..
                } => {
                    let namespace = self.child(scope, vis, false);
                    let eff_name = name.value.clone();
                    let effect =
                        self.register(scope, name, DefinitionKind::Effect(namespace), id, vis);
                    if let Ok(def_id) = effect
                        && let Some(module_name) = self.scope(scope).primitive_module
                        && let Some(std_type) = builtins::std_type_for(module_name, &eff_name)
                    {
                        self.std_types.entry(std_type).or_insert(def_id);
                        self.std_type_ids.insert(def_id, std_type);
                    }
                    for operation in operations {
                        if let StmtKind::Function(function) =
                            &self.file(file).ast.stmt(operation).value.kind
                            && let Err(err) = self.register(
                                namespace,
                                function.name.clone(),
                                DefinitionKind::Function,
                                operation,
                                Visibility::Public,
                            )
                        {
                            errors.push(err);
                        }
                    }
                    effect
                }
                StmtKind::EffectAlias { name, .. } => {
                    self.register(scope, name, DefinitionKind::EffectAlias, id, vis)
                }
                StmtKind::Sub { name, items, .. } => {
                    let namespace = self.child(scope, vis, true);
                    if let Some(child_scope) = self.scopes.get_mut(namespace.0) {
                        child_scope.sub_stmt = Some(id);
                    }
                    if let Some(parent_prim) = self.scope(scope).primitive_module
                        && let Some(sub_prim) = builtins::sub_module(parent_prim, &name.value)
                        && let Some(child_scope) = self.scopes.get_mut(namespace.0)
                    {
                        child_scope.primitive_module = Some(sub_prim);
                    }
                    let result =
                        self.register(scope, name, DefinitionKind::Namespace(namespace), id, vis);
                    self.collect(namespace, &items, imports, errors);
                    result
                }
                StmtKind::ForeignUse {
                    name,
                    target,
                    target_span,
                    module_override,
                    items,
                } => {
                    let target_path = target
                        .iter()
                        .map(|seg| seg.value.as_str())
                        .collect::<Vec<_>>()
                        .join("/");
                    // Unknown foreign target names fail eagerly; known cross-target foreign
                    // blocks defer `E0911` to `lang-ty` on live branches after `meta if`
                    // pruning so multi-target packages can co-locate platform adapters.
                    if !matches!(
                        target_path.as_str(),
                        "c" | "js" | "js/node" | "js/browser" | "py"
                    ) {
                        errors.push(Diagnostic::error(
                            Code::E0911,
                            target_span,
                            format!("unknown foreign target '{target_path}'"),
                        ));
                    }
                    let module_override = module_override.map(|(spec, _)| spec);
                    let namespace = self.child(scope, vis, false);
                    let decl_ns_name = name.value.clone();
                    let ns_res =
                        self.register(scope, name, DefinitionKind::Namespace(namespace), id, vis);
                    for item_id in items {
                        let item_stmt = self.file(file).ast.stmt(item_id).clone();
                        if let StmtKind::Function(function) = item_stmt.value.kind {
                            match self.register(
                                namespace,
                                function.name,
                                DefinitionKind::Function,
                                item_id,
                                Visibility::Public,
                            ) {
                                Ok(def_id) => {
                                    self.decl_fns.insert(
                                        def_id,
                                        DeclFnInfo {
                                            namespace: decl_ns_name.clone(),
                                            target: target_path.clone(),
                                            target_span,
                                            module_override: module_override.clone(),
                                            decl_stmt: id,
                                        },
                                    );
                                }
                                Err(err) => errors.push(err),
                            }
                        }
                    }
                    ns_res
                }
                StmtKind::Binding(binding) => {
                    let pattern = binding.pattern;
                    let storage = &binding.storage;
                    let is_meta = binding.is_meta;
                    let value = binding.value;
                    if let Pattern::Binding(_, name) = &self.file(file).ast.pattern(pattern).value {
                        let source = self.file(file);
                        let kind = if source.kind == FileKind::Snippet
                            && !is_meta
                            && (storage.variable
                                || storage.mode != lang_syntax::syntax::Mode::Plain
                                || value.is_some_and(|value| {
                                    matches!(
                                        source.ast.expr(value).value,
                                        lang_syntax::syntax::Expr::Closure { .. }
                                    )
                                })) {
                            DefinitionKind::Local
                        } else {
                            DefinitionKind::Constant
                        };
                        self.register(scope, name.clone(), kind, id, vis)
                    } else {
                        continue;
                    }
                }
                StmtKind::Import(_) => {
                    imports.push((scope, id));
                    continue;
                }
                StmtKind::ModuleForbids(_)
                | StmtKind::Defer { .. }
                | StmtKind::With(_)
                | StmtKind::WithCall { .. }
                | StmtKind::Expr(_)
                | StmtKind::Macro(_)
                | StmtKind::Error => {
                    continue;
                }
            };
            if let Err(err) = declaration {
                errors.push(err);
            }
        }
    }

    fn finalize_indices(&mut self) {
        self.resolutions_by_file.clear();
        for (&span, &resolved) in &self.resolutions {
            if let Some(id) = resolved.definition() {
                self.resolutions_by_file
                    .entry(span.file)
                    .or_default()
                    .push((span, id));
            }
            if let crate::Resolution::TypeAndModule(_, sub_scope) = resolved
                && let Some(&owner_id) = self.namespace_owner.get(&sub_scope)
            {
                self.resolutions_by_file
                    .entry(span.file)
                    .or_default()
                    .push((span, owner_id));
            }
        }
        for entries in self.resolutions_by_file.values_mut() {
            entries.sort_unstable_by_key(|(span, _)| (span.start, span.end));
        }
        self.effect_by_label_map.clear();
        let effect_ids: Vec<_> = self
            .definitions
            .iter()
            .enumerate()
            .filter_map(|(idx, def)| {
                matches!(def.kind, DefinitionKind::Effect(_)).then_some(DefinitionId(idx))
            })
            .collect();
        for id in effect_ids {
            let label = self.effect_label(id);
            self.effect_by_label_map.insert(label, id);
        }
    }

    fn validate_main(&self, root: ScopeId, errors: &mut Vec<Diagnostic>) {
        let scope = self.scope(root);
        let Some(Entry {
            target: Target::Def(def),
            ..
        }) = scope.names.get("main")
        else {
            errors.push(Diagnostic::error(
                Code::E0903,
                Span::new(scope.file, 0, 0),
                "missing executable entry point",
            ));
            return;
        };
        let is_unit_ty = |file_id: FileId, ty_id: lang_syntax::syntax::TypeId| {
            let (f, t) = self.resolve_alias_ty(file_id, ty_id);
            matches!(self.file(f).ast.ty(t).value, Type::Unit)
        };
        let is_str_ty = |file_id: FileId, ty_id: lang_syntax::syntax::TypeId| {
            let (f, t) = self.resolve_alias_ty(file_id, ty_id);
            matches!(&self.file(f).ast.ty(t).value, Type::Named(p)
                if p.segments.len() == 1
                    && p.segments.first().is_some_and(|s| s.name.value == "str"))
        };
        let def = self.definition(*def);
        let ast = &self.file(scope.file).ast;
        let valid = def.stmt.is_some_and(|id| match &ast.stmt(id).value.kind {
            StmtKind::Function(fun) => {
                let signature = &fun.signature;
                let result_ok = match signature.result {
                    Some(res_id) => {
                        let (res_file, res_ty) = self.resolve_alias_ty(scope.file, res_id);
                        match &self.file(res_file).ast.ty(res_ty).value {
                            Type::Unit => signature.result_mode == lang_syntax::syntax::Mode::Plain,
                            Type::Result(ok, err) => {
                                is_unit_ty(res_file, *ok)
                                    && is_str_ty(res_file, *err)
                                    && matches!(
                                        signature.result_mode,
                                        lang_syntax::syntax::Mode::New
                                            | lang_syntax::syntax::Mode::Plain
                                    )
                            }
                            Type::Named(path) => {
                                let is_std_result = self
                                    .resolve(path.span)
                                    .and_then(crate::Resolution::definition)
                                    .and_then(|d| self.std_type(d))
                                    == Some(crate::StdType::Result);
                                let args = path
                                    .segments
                                    .last()
                                    .map_or(&[][..], |s| s.arguments.as_slice());
                                is_std_result
                                    && args.len() == 2
                                    && matches!(
                                        args.first(),
                                        Some(lang_syntax::syntax::GenericArg::Type(ok))
                                            if is_unit_ty(res_file, *ok)
                                    )
                                    && matches!(
                                        args.get(1),
                                        Some(lang_syntax::syntax::GenericArg::Type(err))
                                            if is_str_ty(res_file, *err)
                                    )
                                    && matches!(
                                        signature.result_mode,
                                        lang_syntax::syntax::Mode::New
                                            | lang_syntax::syntax::Mode::Plain
                                    )
                            }
                            _ => false,
                        }
                    }
                    None => false,
                };
                for eff in &signature.obligations.effects {
                    let is_io = eff.segments.len() == 1
                        && eff.segments.first().is_some_and(|s| s.name.value == "io");
                    let is_implicit_behavior = eff.segments.len() == 1
                        && eff.segments.first().is_some_and(|s| {
                            s.arguments.is_empty()
                                && lang_syntax::syntax::ForbiddenBehavior::from_name(&s.name.value)
                                    .is_some()
                        });
                    let is_effect_alias = self
                        .resolve(eff.span)
                        .and_then(crate::Resolution::definition)
                        .is_some_and(|d| self.definition(d).kind == DefinitionKind::EffectAlias);
                    let is_allowed_async = self.target.allows_async_entry()
                        && self
                            .resolve(eff.span)
                            .and_then(crate::Resolution::definition)
                            .is_some_and(|d| self.is_ffi_async_effect(d));
                    if !is_io && !is_implicit_behavior && !is_effect_alias && !is_allowed_async {
                        errors.push(Diagnostic::error(
                            Code::E0612,
                            eff.span,
                            "unhandled user-defined effect on executable entry point",
                        ));
                    }
                }
                let obligations_ok = !signature.obligations.open_effects
                    && !signature.obligations.open_state
                    && signature.obligations.state.is_empty()
                    && signature.where_proofs.is_empty();
                def.visibility == Visibility::Private
                    && !fun.is_meta
                    && fun.generics.is_empty()
                    && signature.params.is_empty()
                    && result_ok
                    && obligations_ok
            }
            _ => false,
        });
        if !valid {
            errors.push(Diagnostic::error(
                Code::E0904,
                def.name.span,
                "invalid executable entry signature",
            ));
        }
    }

    pub(super) fn record_prelude_shadowings(&mut self) {
        let mut recorded = Vec::new();
        for (idx, scope) in self.scopes.iter().enumerate() {
            let scope_id = ScopeId(idx);
            let is_module_or_sub = self.roots.values().any(|&r| r == scope_id)
                || self.namespace_owner.contains_key(&scope_id);
            if scope_id == self.prelude
                || self.is_stdlib_file(scope.file)
                || scope.file == FileId::BUILTIN
                || !is_module_or_sub
            {
                continue;
            }
            for (name, entry) in &scope.names {
                if !self.is_prelude_public_name(name) {
                    continue;
                }
                // Allow re-importing the exact same target that prelude already exposes.
                if let Some(prelude_entry) = self.scope(self.prelude).names.get(name) {
                    let same_target = match (entry.target, prelude_entry.target) {
                        (Target::Def(a), Target::Def(b)) => a == b,
                        (Target::Module(a), Target::Module(b)) => a == b,
                        (Target::Module(a), Target::TypeAndModule(_, mb)) => a == mb,
                        (Target::Def(a), Target::TypeAndModule(db, _)) => a == db,
                        (Target::TypeAndModule(da, ma), Target::TypeAndModule(db, mb)) => {
                            da == db && ma == mb
                        }
                        _ => false,
                    };
                    if same_target {
                        continue;
                    }
                }
                let span = match entry.target {
                    Target::Def(id) | Target::TypeAndModule(id, _) => self.definition(id).name.span,
                    Target::Module(target_scope) => Span::new(scope.file, 0, 0)
                        .min_or(self.scope(target_scope).file, scope.file),
                };
                recorded.push(crate::ShadowedDeclaration {
                    span,
                    name: name.clone(),
                    reason: "a prelude binding",
                });
            }
        }
        self.shadowed_declarations.extend(recorded);
    }
}

trait SpanFallback {
    fn min_or(self, _other: FileId, fallback: FileId) -> Span;
}

impl SpanFallback for Span {
    fn min_or(self, _other: FileId, fallback: FileId) -> Span {
        Span::new(fallback, 0, 0)
    }
}
