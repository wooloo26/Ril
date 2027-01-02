use lang_source::diag::Diagnostic;
use lang_syntax::syntax::StmtKind;

/// A projected operand or guard can report the declaration error again
/// during partial expansion. Keep independent errors from the caller.
pub(super) fn merge_expansion_errors(
    issues: &mut Vec<Diagnostic>,
    contracts: Vec<Diagnostic>,
    mut expansion: Vec<Diagnostic>,
) {
    if !contracts.is_empty() {
        expansion.retain(|error| {
            error.primary.is_none()
                || !contracts.iter().any(|declaration| {
                    declaration.code == error.code && declaration.primary == error.primary
                })
        });
    }
    issues.extend(contracts);
    issues.extend(expansion);
}

/// Partial analysis goes on to check generated code even if there was a
/// declaration error. Preserve independent caller diagnostics, and report
/// the same invalid contract only once, at its source.
pub(super) fn merge_type_errors(
    program: &lang_hir::Program,
    issues: &mut Vec<Diagnostic>,
    mut additional: Vec<Diagnostic>,
) {
    if !issues.is_empty() && !additional.is_empty() {
        let mut invalid = std::collections::BTreeSet::new();
        for file in program
            .files()
            .filter(|file| !file.macro_expansions().is_empty())
        {
            for call in file.macro_expansions() {
                let Some(definition) = call.definition else {
                    continue;
                };
                if !issues.iter().any(|error| {
                    error
                        .primary
                        .is_some_and(|span| span.file == definition.file)
                }) {
                    continue;
                }
                let Some(owner) = program.files().find(|file| file.id == definition.file) else {
                    continue;
                };
                let Some(decl)=owner.original().ast.statements().find(|stmt|
                    matches!(&stmt.value.kind,StmtKind::Macro(template) if template.name.span==definition)
                ) else {continue};
                for issue in issues.iter() {
                    if issue.primary.is_some_and(|point| {
                        point.file == decl.span.file
                            && decl.span.start <= point.start
                            && point.end <= decl.span.end
                    }) {
                        invalid.insert((call.invocation, issue.code));
                    }
                }
            }
        }
        additional.retain(|issue| {
            issue
                .primary
                .is_none_or(|span| !invalid.contains(&(span, issue.code)))
        });
    }
    issues.extend(additional);
}
