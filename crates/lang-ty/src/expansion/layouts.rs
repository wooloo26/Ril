//! Connect visible layout declarations to checked static Ril calls. The
//! preliminary program has no callbacks installed, so it cannot recursively
//! request its own layout environment.
use std::{collections::BTreeSet, sync::Arc};

use crate::{TypedProgram, bit_layout};
use lang_hir::{File, Program, domain::LayoutDeclaration};
use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
    target::CompileTarget,
};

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
    files: &mut [File],
    target: CompileTarget,
    budget: Option<u64>,
    lower: impl FnOnce(Vec<File>) -> Program,
    check: impl FnOnce(Program) -> TypedProgram,
) -> Vec<Diagnostic> {
    if !files.iter().any(File::declares_layouts) {
        return Vec::new();
    }
    // A glob may shadow a prelude macro without importing any planners.
    // Resolve the scopes first and only check signatures for real bindings.
    let hir = lower(files.to_vec());
    let mut diagnostics = Vec::new();
    let mut pending = Vec::new();
    for file in files {
        match hir.layout_declarations(file) {
            Ok(bindings) if !bindings.is_empty() => pending.push((file, bindings)),
            Ok(_) => {}
            Err(error) => diagnostics.push(error),
        }
    }
    if pending.is_empty() {
        return diagnostics;
    }
    let standard = match hir.standard_layout() {
        Ok(declaration) => declaration,
        Err(error) => return vec![error],
    };
    let program = Arc::new(check(hir));
    let mut reported = BTreeSet::new();
    for (file, bindings) in pending {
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
                Ok(declaration)
                    if declaration.caller == standard.caller
                        && program
                            .hir
                            .file(declaration.caller.file)
                            .from_embedded_catalog() =>
                {
                    file.bind_layout(name, move |source, span, inputs, nodes| {
                        bit_layout::build_plan(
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
                        bit_layout::checked_plan(source, nodes, inputs, span, |inputs| {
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
