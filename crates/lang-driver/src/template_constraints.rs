//! Evaluate structural constraints before the first template is expanded.
//! This pass enters ordinary HIR and static type checking directly. It never
//! re-enters the driver. Only errors inside independent template contracts
//! are reported from the provisional program.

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

use super::{build_imported_tables, domain_inputs::Context};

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

pub(super) fn prepare(
    package: &VirtualPackage,
    entry: FileId,
    files: &mut [File],
    context: &Context<'_>,
) -> Vec<Diagnostic> {
    let helpers = files.iter().any(|file| {
        !file.path.starts_with("std")
            && file.ast.statements().any(|item| {
                matches!(&item.value.kind, StmtKind::Macro(_))
                    || matches!(&item.value.kind,StmtKind::Function(function) if function.is_meta)
            })
    });
    let calls = files.iter().any(|file| {
        file.ast
            .expressions()
            .any(|node| matches!(node.value, Expr::Macro(_)))
    });
    let contracts = files.iter().any(|file| {
        file.ast.statements().any(
            |node| matches!(&node.value.kind,StmtKind::Macro(definition) if definition.is_template),
        )
    });
    if !contracts && (!calls || (!helpers && !files.iter().any(File::imports_structural_helpers))) {
        return Vec::new();
    }
    let mut spans = Vec::new();
    let mut probes = Vec::with_capacity(files.len());
    for file in files.iter() {
        match file.template_contracts() {
            Ok((probe, ranges)) => {
                probes.push(probe);
                spans.extend(ranges);
            }
            Err(error) => return vec![error],
        }
    }
    let (mut program, mut diagnostics) = lang_hir::lower_partial_with_packages(
        probes,
        entry,
        package.target,
        context.package_names.clone(),
        package.dep_mounts.clone(),
    );
    program.target_triple = package.triple.clone();
    program.set_resource_context(context.resources.clone());
    let imports = build_imported_tables(
        &program,
        context.imports,
        context.must_consume,
        context.must_consume_params,
        context.type_meta,
    );
    let (typed, errors) = lang_ty::check_partial_with_imports(program, package.budget, imports);
    diagnostics.extend(errors);
    // The probe has no knowledge of generated declarations or of the caller's
    // path conditions. Report only intrinsic declaration errors from its body.
    diagnostics.retain(|issue| {
        matches!(
            issue.code,
            Some(Code::E0301 | Code::E0314 | Code::E0306 | Code::E0352 | Code::E0303)
        ) && issue.primary.is_some_and(|point| {
            spans.iter().any(|span| {
                point.file == span.file && point.start >= span.start && point.end <= span.end
            })
        })
    });
    if !diagnostics.is_empty() || !calls {
        return diagnostics;
    }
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
            {
                let program = Arc::clone(&program);
                file.bind_static_evaluator(
                    Signatures(Arc::clone(&program)),
                    move |site, path, arguments, remaining| {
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
                    },
                );
            }
            for &(guard, accepted) in &constraints {
                file.set_template_constraint(guard, accepted);
            }
        }
    }
    diagnostics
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

struct Signatures(Arc<lang_ty::TypedProgram>);

impl Signatures {
    fn signature_type(&self, file: &File, ty: lang_syntax::syntax::TypeId) -> Option<lang_ty::Ty> {
        use lang_syntax::syntax::Type;
        use lang_ty::Ty;
        let node = file.ast.ty(ty);
        if matches!(node.value, Type::Unit) {
            return Some(Ty::Unit);
        }
        let Type::Named(path) = &node.value else {
            return None;
        };
        let [name] = path.segments.as_slice() else {
            return self.named_type(file, path);
        };
        match name.name.value.as_str() {
            "int" => Some(Ty::Int),
            "str" => Some(Ty::Str),
            "bool" => Some(Ty::Bool),
            "bytes" => Some(Ty::Bytes),
            "f64" => Some(Ty::F64),
            "f32" => Some(Ty::F32),
            _ => self.named_type(file, path),
        }
    }

    fn named_type(&self, file: &File, path: &lang_syntax::syntax::Path) -> Option<lang_ty::Ty> {
        use lang_syntax::syntax::{TypeDefinition, TypeKind};
        let program = &self.0.hir;
        let id = program.template_function(file.token_source(path.span), path)?;
        let definition = program.definition(id);
        let source = program.file(definition.name.span.file);
        let StmtKind::Type(decl) = &source.ast.stmt(definition.stmt?).value.kind else {
            return None;
        };
        if decl.kind == TypeKind::Alias
            && decl.generics.is_empty()
            && let TypeDefinition::Data(ty) = decl.definition
        {
            let (owner, ty) = program.resolve_alias_ty(source.id, ty);
            let ast = &program.file(owner).ast;
            if let Some(ty) = self.0.types.get(&ast.ty(ty).span)
                && !matches!(ty, lang_ty::Ty::Unknown)
            {
                return Some(ty.clone());
            }
            return self.0.template_alias_type(owner, ty);
        }
        // A nominal type's defining identity matters even if its unqualified
        // name and representation coincide with those from another package.
        Some(lang_ty::Ty::Param(id))
    }
}

impl lang_hir::TemplateTypes for Signatures {
    fn same_input(
        &self,
        file: &File,
        actual: lang_syntax::syntax::TypeId,
        expected: lang_syntax::syntax::TypeId,
    ) -> Option<bool> {
        Some(self.signature_type(file, actual)? == self.signature_type(file, expected)?)
    }
    fn accepts_data(
        &self,
        file: &File,
        expected: lang_syntax::syntax::TypeId,
        data: &TemplateData,
    ) -> Option<bool> {
        let ty = self.signature_type(file, expected)?;
        Some(self.0.template_accepts_value(
            file.token_source(file.ast.ty(expected).span),
            &ty,
            &to_static(data.clone()),
        ))
    }
}
