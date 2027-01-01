//! Connect visible layout declarations to checked static Ril calls. The
//! preliminary program has no callbacks installed, so it cannot recursively
//! request its own layout environment.
use std::{collections::BTreeSet, sync::Arc};

use lang_hir::{File, domain::LayoutDeclaration};
use lang_session::VirtualPackage;
use lang_source::{
    diag::{Code, Diagnostic},
    span::{FileId, Span},
};
use lang_ty::TypedProgram;

use super::{bit_layout, build_imported_tables, domain_inputs::Context, domain_plan};

fn check_signature(
    program: &TypedProgram,
    standard: LayoutDeclaration,
    declaration: LayoutDeclaration,
) -> Result<(), Diagnostic> {
    let invalid = || {
        Diagnostic::error(
            Code::E0301,
            declaration.caller,
            "expected a public BitLayout planner and its matching output type",
        )
    };
    let expected = program
        .callables
        .get(&standard.planner)
        .ok_or_else(invalid)?;
    let actual = program
        .callables
        .get(&declaration.planner)
        .ok_or_else(invalid)?;
    let [input] = actual.parameters.as_slice() else {
        return Err(invalid());
    };
    let [view] = expected.parameters.as_slice() else {
        return Err(invalid());
    };
    let definition = program.hir.definition(declaration.planner);
    let valid_output = if declaration.limits_projection {
        let owner = program.hir.definition(standard.output).scope;
        let member = |wanted: &str| {
            program
                .hir
                .scope_entries(owner)
                .into_iter()
                .find_map(|(name, resolution, _)| {
                    (name == wanted).then(|| resolution.definition()).flatten()
                })
        };
        member("Output") == Some(declaration.output)
            && member("plan")
                .and_then(|id| program.callables.get(&id))
                .is_some_and(|fixed| fixed.result == actual.result)
    } else {
        declaration.output == standard.output && actual.result == expected.result
    };
    if !valid_output
        || input.ty != view.ty
        || definition.visibility != lang_syntax::syntax::Visibility::Public
        || definition.scope != program.hir.module_scope(definition.name.span.file)
    {
        return Err(invalid());
    }
    let statement = definition.stmt.ok_or_else(invalid)?;
    let lang_syntax::syntax::StmtKind::Function(function) = &program
        .hir
        .file(definition.name.span.file)
        .ast
        .stmt(statement)
        .value
        .kind
    else {
        return Err(invalid());
    };
    if !function.is_meta || !function.generics.is_empty() || function.body.is_none() {
        return Err(invalid());
    }
    Ok(())
}

fn at_invocation(errors: Vec<Diagnostic>, invocation: Span, declaration: Span) -> Diagnostic {
    let mut diagnostic = errors
        .into_iter()
        .next()
        .unwrap_or_else(|| Diagnostic::error(Code::E0814, invocation, "layout planning failed"));
    diagnostic.project_spans(|_| invocation);
    diagnostic.with_label(declaration, "layout declared here")
}

pub(super) fn prepare(
    package: &VirtualPackage,
    entry: FileId,
    files: &mut [File],
    context: &Context<'_>,
) -> Vec<Diagnostic> {
    if !files.iter().any(File::declares_layouts) {
        return Vec::new();
    }
    let (mut program, _) = lang_hir::lower_partial_with_packages(
        files.to_vec(),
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
    let (typed, _) = lang_ty::check_partial_with_imports(program, package.budget, imports);
    let program = Arc::new(typed);
    let standard = match program.hir.standard_layout() {
        Ok(declaration) => declaration,
        Err(error) => return vec![error],
    };
    let mut diagnostics = Vec::new();
    let mut reported = BTreeSet::new();
    for file in files {
        let bindings = match program.hir.layout_declarations(file) {
            Ok(bindings) => bindings,
            Err(error) => {
                diagnostics.push(error);
                continue;
            }
        };
        for (name, declaration) in bindings {
            let checked = declaration.and_then(|declaration| {
                check_signature(&program, standard, declaration)?;
                Ok(declaration)
            });
            match checked {
                Err(error) => {
                    if reported.insert(error.primary) {
                        diagnostics.push(error);
                    }
                }
                Ok(declaration) if program.hir.is_embedded_stdlib_file(declaration.caller.file) => {
                    let target = package.target;
                    let budget = package.budget;
                    file.bind_layout(name, move |source, span, inputs, nodes| {
                        domain_plan::build(
                            source,
                            span,
                            target,
                            budget.unwrap_or(lang_source::DEFAULT_STATIC_BUDGET),
                            inputs,
                            nodes,
                        )
                    });
                }
                Ok(declaration) => {
                    let program = Arc::clone(&program);
                    file.bind_layout(name, move |source, span, inputs, nodes| {
                        domain_plan::checked(source, nodes, inputs, span, |inputs| {
                            let view = bit_layout::View::from_tokens(source, inputs, nodes)?;
                            bit_layout::plan_with(
                                &program,
                                declaration.caller,
                                declaration.planner,
                                &view,
                            )
                            .map_err(|errors| at_invocation(errors, span, declaration.caller))
                        })
                    });
                }
            }
        }
    }
    diagnostics
}
