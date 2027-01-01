//! Evaluate structural constraints before the first template is expanded.
//! This pass enters ordinary HIR and static type checking directly. It never
//! re-enters the driver or publishes diagnostics from a provisional program.

use lang_hir::File;
use lang_session::VirtualPackage;
use lang_source::span::FileId;
use lang_syntax::syntax::{Expr, StmtKind};
use lang_ty::Value;

use super::{build_imported_tables, build_resource_context, domain_inputs::Context};

fn descriptors() -> [Value; 5] {
    [
        ("Expression", 1, false),
        ("Statements", 0, true),
        ("MatchArms", 0, true),
        ("Variants", 0, true),
        ("ForeignFunctions", 0, true),
    ]
    .map(|(kind, minimum, can_append)| {
        Value::Record(
            [
                ("kind".into(), Value::Tag(kind.into(), Vec::new())),
                ("minimum".into(), Value::Int(minimum.into())),
                ("can_append".into(), Value::Bool(can_append)),
            ]
            .into(),
        )
    })
}

fn has_constraints(file: &File) -> bool {
    file.ast
        .statements()
        .any(|statement| match &statement.value.kind {
            StmtKind::Macro(definition) => definition
                .generics
                .iter()
                .any(|parameter| !file.ast.generic_param_named_guards(parameter).is_empty()),
            StmtKind::Import(import) => matches!(import.file.as_deref(),
            Some([root, module]) if root.value == "std" && module.value == "template"),
            _ => false,
        })
}

pub(super) fn prepare(
    package: &VirtualPackage,
    entry: FileId,
    files: &mut [File],
    context: &Context<'_>,
) {
    if !files.iter().any(has_constraints)
        || !files.iter().any(|file| {
            file.ast
                .expressions()
                .any(|node| matches!(node.value, Expr::Macro(_)))
        })
    {
        return;
    }
    let (mut program, _) = lang_hir::lower_partial_with_packages(
        files.to_vec(),
        entry,
        package.target,
        context.package_names.clone(),
        package.dep_mounts.clone(),
    );
    program.target_triple = package.triple.clone();
    program.set_resource_context(build_resource_context(
        package,
        context.interface_blobs.clone(),
    ));
    let imports = build_imported_tables(
        &program,
        context.imports,
        context.must_consume,
        context.must_consume_params,
        context.type_meta,
    );
    let (typed, _) = lang_ty::check_partial_with_imports(program, package.budget, imports);
    // The descriptor has a nominal kind. Structural equality of variant
    // spellings alone must not allow a record from another module to bind.
    let Some(descriptor) = typed.hir.module_scopes().find_map(|(path, scope)| {
        if path != std::path::Path::new("std/macro") {
            return None;
        }
        typed
            .hir
            .scope_entries(scope)
            .into_iter()
            .find_map(|(name, resolution, _)| {
                let definition = resolution.definition()?;
                (name == "Shape" && typed.hir.definition(definition).scope == scope)
                    .then_some(definition)
            })
    }) else {
        return;
    };
    let constraints = typed.template_constraints(descriptor, &descriptors());
    for file in files {
        if file
            .ast
            .expressions()
            .any(|node| matches!(node.value, Expr::Macro(_)))
        {
            for &(guard, accepted) in &constraints {
                file.set_template_constraint(guard, accepted);
            }
        }
    }
}
