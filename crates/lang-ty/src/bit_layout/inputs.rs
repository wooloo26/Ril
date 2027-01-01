//! Infer layout widths in a disposable copy of the calling environment.
//! The caller supplies ordinary lowering and checking with its own imports.

use std::collections::BTreeSet;

use crate::{BoundExpr, Ty, TypeRefinement, TypedProgram, Value};
use lang_hir::{File, Program, domain::ProbeInput};
use lang_source::{diag::Diagnostic, target::CompileTarget};
use lang_syntax::syntax::{Expr, ExprId, StmtKind};

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct InputWidth {
    pub width: Option<usize>,
    pub required_width: Option<usize>,
}

impl InputWidth {
    fn unsigned_width(ty: &Ty) -> Option<usize> {
        if !matches!(ty.base_ty(), Ty::Int) {
            return None;
        }
        ty.refinements().iter().find_map(|refinement| {
            let TypeRefinement::IntRange {
                lo: Some(BoundExpr::Const(0)),
                hi: Some(BoundExpr::Const(upper)),
                inclusive,
            } = refinement
            else {
                return None;
            };
            let size = u128::try_from(*upper).ok()? + u128::from(*inclusive);
            (size > 1 && size.is_power_of_two()).then(|| size.trailing_zeros() as usize)
        })
    }

    fn observed(program: &TypedProgram, file: &File, value: ExprId) -> Self {
        let expression = file.ast.expr(value);
        let Some(actual) = program.types.get(&expression.span) else {
            return Self::default();
        };
        if !matches!(actual.base_ty(), Ty::Int | Ty::Literal(Value::Int(_))) {
            return Self::default();
        }
        // Branch facts affect the minimum width only. Prefer the binding's
        // authoritative domain over a narrowed use of that same binding.
        let declared = if let Expr::Path(path) = &expression.value {
            program
                .hir
                .resolve(path.span)
                .and_then(|resolution| resolution.definition())
                .and_then(|definition| program.bindings.get(&definition))
                .unwrap_or(actual)
        } else {
            actual
        };
        let width = Self::unsigned_width(declared);
        let required_width = match program.proofs.expr_int_bounds.get(&expression.span) {
            Some(&(lower, upper)) if lower >= 0 && upper >= lower => {
                Some((i128::BITS - upper.leading_zeros()).max(1) as usize)
            }
            Some(_) => None,
            None => width,
        };
        Self {
            width,
            required_width,
        }
    }
}

pub struct Observation {
    position: usize,
    input: ProbeInput,
    pub value: InputWidth,
    uninitialized: bool,
}

/// Resolve dependent layouts without retaining provisional proofs.
pub fn prepare_inputs(
    files: &mut [File],
    target: CompileTarget,
    mut lower: impl FnMut(Vec<File>) -> (Program, Vec<Diagnostic>),
    mut check: impl FnMut(Program) -> TypedProgram,
) {
    for file in files.iter_mut() {
        lang_hir::domain::plan_independent_inputs(file, target, crate::domain_plan::build);
    }
    // A completed layout can determine the type of another input. Rebuild
    // the probe only after learning a new source slot, never on a blind retry.
    let mut known = BTreeSet::new();
    loop {
        let mut progress = false;
        let mut pending = false;
        for observation in observe(files, &mut lower, &mut check) {
            let Observation {
                position,
                input,
                value,
                uninitialized,
            } = observation;
            let Some(file) = files.get_mut(position) else {
                continue;
            };
            if uninitialized {
                file.mark_uninitialized_input(input.invocation, input.index);
                continue;
            }
            if value.required_width.is_none() {
                pending = true;
                continue;
            }
            if known.insert((input.invocation, input.index)) {
                file.set_input_widths(
                    input.invocation,
                    input.index,
                    value.width,
                    value.required_width,
                );
                progress = true;
            }
        }
        if !pending || !progress {
            break;
        }
    }
    for file in files {
        file.set_domain_planner(crate::domain_plan::build);
    }
}

/// Inspect one round without committing any widths to the source files.
pub fn observe(
    files: &[File],
    lower: impl FnOnce(Vec<File>) -> (Program, Vec<Diagnostic>),
    check: impl FnOnce(Program) -> TypedProgram,
) -> Vec<Observation> {
    if !files.iter().any(File::may_request_widths) {
        return Vec::new();
    }
    let mut temporary = files.to_vec();
    for file in &mut temporary {
        file.begin_layout_probe(crate::domain_plan::build);
    }
    let (program, diagnostics) = lower(temporary);
    if !program.files().any(File::has_layout_probes) {
        return Vec::new();
    }
    let forward_references: Vec<_> = diagnostics
        .iter()
        .filter(|issue| issue.code == Some(lang_source::diag::Code::E0207))
        .filter_map(|issue| issue.primary)
        .collect();
    let typed = check(program);
    let mut observations = Vec::new();
    for (position, original) in files.iter().enumerate() {
        let file = typed.hir.file(original.id);
        if !file.has_layout_probes() {
            continue;
        }
        for statement in file.ast.statements() {
            if let StmtKind::Binding(binding) = &statement.value.kind
                && let Some(value) = binding.value
                && let Some(input) = file.layout_probe(statement.span)
            {
                // Forward and self references cannot gain a type in a later
                // round. Preserve only this dependency status. Final lowering
                // diagnoses it on the original operand.
                let uninitialized = forward_references.iter().any(|span| {
                    span.file == input.expression.file
                        && input.expression.start <= span.start
                        && span.end <= input.expression.end
                });
                observations.push(Observation {
                    position,
                    input,
                    value: InputWidth::observed(&typed, file, value),
                    uninitialized,
                });
            }
        }
    }
    observations
}
