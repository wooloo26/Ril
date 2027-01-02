//! Compile-time preparation for both source and embedded modules. The
//! caller supplies ordinary name resolution and typing for its own scope.
//! Probes never supply proof or runtime facts to the final program.
mod layouts;
mod templates;

use crate::TypedProgram;
use lang_hir::{File, Program};
use lang_source::{diag::Diagnostic, target::CompileTarget};

pub fn prepare_expansions(
    files: &mut [File],
    target: CompileTarget,
    budget: Option<u64>,
    mut lower: impl FnMut(Vec<File>) -> (Program, Vec<Diagnostic>),
    mut check: impl FnMut(Program) -> (TypedProgram, Vec<Diagnostic>),
) -> Vec<Diagnostic> {
    let contracts = templates::prepare(files, |probes| {
        let (program, mut issues) = lower(probes);
        let (typed, errors) = check(program);
        issues.extend(errors);
        (typed, issues)
    });
    if !contracts.is_empty() {
        return contracts;
    }
    let diagnostics = layouts::prepare(
        files,
        target,
        budget,
        |probes| lower(probes).0,
        |program| check(program).0,
    );
    crate::bit_layout::prepare_inputs(files, target, lower, |program| check(program).0);
    diagnostics
}
