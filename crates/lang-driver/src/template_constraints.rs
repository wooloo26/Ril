//! Evaluate structural constraints before the first template is expanded.
//! This pass enters ordinary HIR and static type checking directly. It never
//! re-enters the driver or publishes diagnostics from a provisional program.

use lang_hir::{File, TemplateData};
use lang_session::VirtualPackage;
use lang_source::span::FileId;
use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};
use lang_syntax::{
    macro_syntax::TEMPLATE_SHAPES,
    syntax::{Expr, StmtKind},
};
use lang_ty::Value;
use std::sync::Arc;

use super::{build_imported_tables, build_resource_context, domain_inputs::Context};

fn descriptors() -> [Value; TEMPLATE_SHAPES.len()] {
    TEMPLATE_SHAPES.map(|(kind, minimum, can_append)| {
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
    let helpers = files.iter().any(|file| {
        !file.path.starts_with("std")
            && file
                .ast
                .statements()
                .any(|item| matches!(&item.value.kind, StmtKind::Macro(_)))
    });
    if (!helpers && !files.iter().any(has_constraints))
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
    let descriptor = typed.hir.module_scopes().find_map(|(path, scope)| {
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
    });
    let constraints = descriptor
        .map(|descriptor| typed.template_constraints(descriptor, &descriptors()))
        .unwrap_or_default();
    let program = Arc::new(typed);
    for file in files {
        if file
            .ast
            .expressions()
            .any(|node| matches!(node.value, Expr::Macro(_)))
        {
            if helpers {
                let program = Arc::clone(&program);
                file.bind_static_evaluator(move |site, path, arguments, remaining| {
                    let arguments = arguments.into_iter().map(to_static).collect();
                    let result = program
                        .evaluate_template_helper(site, path, arguments, remaining)
                        .map_err(|issues| {
                            issues.into_iter().next().unwrap_or_else(|| {
                                Diagnostic::error(
                                    Code::E0814,
                                    site,
                                    "static helper evaluation failed",
                                )
                            })
                        })?;
                    from_static(site, result)
                });
            }
            for &(guard, accepted) in &constraints {
                file.set_template_constraint(guard, accepted);
            }
        }
    }
}

fn to_static(value: TemplateData) -> Value {
    match value {
        TemplateData::Integer(value) => Value::Int(value),
        TemplateData::String(value) => Value::Str(value),
        TemplateData::Boolean(value) => Value::Bool(value),
        TemplateData::Sequence(items) => Value::Array(items.into_iter().map(to_static).collect()),
        TemplateData::Record(fields) => Value::Record(
            fields
                .into_iter()
                .map(|(name, value)| (name, to_static(value)))
                .collect(),
        ),
    }
}

fn from_static(site: Span, value: Value) -> Result<TemplateData, Diagnostic> {
    Ok(match value {
        Value::Int(value) => TemplateData::Integer(value),
        Value::Str(value) => TemplateData::String(value),
        Value::Bool(value) => TemplateData::Boolean(value),
        Value::Array(items) => TemplateData::Sequence(
            items
                .into_iter()
                .map(|item| from_static(site, item))
                .collect::<Result<_, _>>()?,
        ),
        Value::Record(fields) => TemplateData::Record(
            fields
                .into_iter()
                .map(|(key, value)| from_static(site, value).map(|value| (key, value)))
                .collect::<Result<_, _>>()?,
        ),
        _ => {
            return Err(Diagnostic::error(
                Code::E0816,
                site,
                "expected ordinary template data",
            ));
        }
    })
}
