//! Native Ril test discovery and static validation (`meta(Testing::Test)`).

use std::collections::HashSet;

use lang_hir::{DefinitionId, Resolution};
use lang_source::{
    diag::{Code, Diagnostic},
    span::{FileId, Span},
};
use lang_syntax::syntax::{Ast, StmtId, StmtKind, Visibility};
use lang_ty::{Ty, TypedProgram, Value};

use crate::{Analysis, behavior};

/// Discovered and statically validated native Ril test case.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TestCaseDesc {
    pub def_id: DefinitionId,
    pub full_id: String,
    pub display_name: Option<String>,
    pub file: FileId,
    pub span: Span,
    pub tags: Vec<String>,
    pub skip_reason: Option<String>,
    pub should_panic: Option<String>,
    pub gc_stress: bool,
    pub timeout_ms: Option<u64>,
    pub is_io: bool,
    pub may_abort: bool,
    pub may_diverge: bool,
    pub may_gc: bool,
    pub returns_result: bool,
}

/// Discovers and validates all `meta(Testing::Test)` functions in `typed`.
///
/// When `only_files` is `Some`, only files in that set are scanned; otherwise all
/// non-stdlib files in `typed.hir` are scanned.
pub fn discover_tests(
    typed: &TypedProgram,
    analysis: &Analysis,
    only_files: Option<&HashSet<FileId>>,
) -> (Vec<TestCaseDesc>, Vec<Diagnostic>) {
    let mut collector = TestCollector {
        typed,
        tests: Vec::new(),
        diagnostics: Vec::new(),
    };

    for file in typed.hir.files() {
        if typed.hir.is_stdlib_file(file.id) {
            continue;
        }
        if only_files.is_some_and(|allowed| !allowed.contains(&file.id)) {
            continue;
        }
        let stem = file
            .path
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("test")
            .to_owned();
        let mut prefix = vec![stem];
        let mut inherited_tags = Vec::new();
        collector.collect_items(
            file.id,
            &file.ast,
            &file.ast.items,
            &mut prefix,
            &mut inherited_tags,
            None,
        );
    }
    let mut tests = collector.tests;
    let diagnostics = collector.diagnostics;

    if !tests.is_empty() {
        let beh = behavior::analyze(typed, analysis, &crate::ImportedAccess::default());
        for test in &mut tests {
            test.may_abort = beh.witnesses.get(&test.def_id).is_some_and(|w| {
                w.may_abort.iter().any(|step| {
                    matches!(
                        step.cause,
                        Some(
                            behavior::WitnessCause::DeferDoublePanic
                                | behavior::WitnessCause::StackOverflow,
                        )
                    )
                })
            });
            if let Some(summary) = beh.summaries.get(&test.def_id) {
                test.may_diverge = summary.may_diverge;
                test.may_gc = summary.may_gc;
            }
        }
    }

    (tests, diagnostics)
}

struct TestCollector<'a> {
    typed: &'a TypedProgram,
    tests: Vec<TestCaseDesc>,
    diagnostics: Vec<Diagnostic>,
}

impl TestCollector<'_> {
    fn collect_items(
        &mut self,
        file: FileId,
        ast: &Ast,
        items: &[StmtId],
        prefix: &mut Vec<String>,
        inherited_tags: &mut Vec<String>,
        inherited_target_skip: Option<&str>,
    ) {
        let typed = self.typed;
        for &stmt_id in items {
            let stmt = ast.stmt(stmt_id);
            let stmt_target_skip = target_skip_reason(typed, ast, &stmt.value.attrs);
            let active_target_skip = inherited_target_skip.or(stmt_target_skip.as_deref());
            match &stmt.value.kind {
                StmtKind::Sub { name, items, .. } => {
                    let prev_len = inherited_tags.len();
                    for &attr_id in &stmt.value.attrs {
                        let attr_span = ast.expr(attr_id).span;
                        if let Some(("Tag", value)) = testing_attr(typed, attr_span)
                            && let Some(tag) = extract_str(value)
                        {
                            inherited_tags.push(tag);
                        }
                    }
                    prefix.push(name.value.clone());
                    self.collect_items(
                        file,
                        ast,
                        items,
                        prefix,
                        inherited_tags,
                        active_target_skip,
                    );
                    prefix.pop();
                    inherited_tags.truncate(prev_len);
                }
                StmtKind::Function(fun) => {
                    let tests = &mut self.tests;
                    let diagnostics = &mut self.diagnostics;
                    let mut is_test = false;
                    let mut display_name = None;
                    let mut skip_reason = active_target_skip.map(str::to_owned);
                    let mut should_panic = None;
                    let mut tags = inherited_tags.clone();
                    let mut gc_stress = false;
                    let mut timeout_ms = None;

                    for &attr_id in &stmt.value.attrs {
                        let attr_span = ast.expr(attr_id).span;
                        let Some((kind, value)) = testing_attr(typed, attr_span) else {
                            continue;
                        };
                        match kind {
                            "Case" => is_test = true,
                            "Name" => {
                                if let Some(s) = extract_str(value) {
                                    display_name = Some(s);
                                }
                            }
                            "Skip" => {
                                if let Some(s) = extract_str(value) {
                                    skip_reason = Some(s);
                                }
                            }
                            "ShouldPanic" => {
                                if let Some(s) = extract_str(value) {
                                    should_panic = Some(s);
                                }
                            }
                            "Tag" => {
                                if let Some(s) = extract_str(value)
                                    && !tags.contains(&s)
                                {
                                    tags.push(s);
                                }
                            }
                            "GcStress" => gc_stress = true,
                            "TimeoutMs" => match extract_positive_u64(value) {
                                Some(ms) => timeout_ms = Some(ms),
                                None => diagnostics.push(Diagnostic::error(
                                    Code::E0904,
                                    attr_span,
                                    "Test::timeout_ms must be a positive integer",
                                )),
                            },
                            _ => {}
                        }
                    }

                    if !is_test {
                        continue;
                    }

                    let Some(Resolution::Definition(def_id)) = typed.hir.resolve(fun.name.span)
                    else {
                        continue;
                    };

                    let mut valid = true;
                    if stmt.value.visibility != Visibility::Private {
                        diagnostics.push(Diagnostic::error(
                            Code::E0904,
                            fun.name.span,
                            "test function must be private (remove `pub` or `pkg`)",
                        ));
                        valid = false;
                    }
                    if fun.is_meta {
                        diagnostics.push(Diagnostic::error(
                            Code::E0904,
                            fun.name.span,
                            "test function must be an ordinary runtime `fn`",
                        ));
                        valid = false;
                    }
                    if !fun.generics.is_empty() {
                        diagnostics.push(Diagnostic::error(
                            Code::E0904,
                            fun.name.span,
                            "test function cannot declare generic parameters",
                        ));
                        valid = false;
                    }
                    if !fun.signature.params.is_empty() {
                        diagnostics.push(Diagnostic::error(
                            Code::E0904,
                            fun.name.span,
                            "test function must take zero parameters",
                        ));
                        valid = false;
                    }

                    let Some(callable) = typed.callables.get(&def_id) else {
                        continue;
                    };

                    let returns_result = match &callable.result {
                        Ty::Unit => false,
                        ty if is_unit_str_result(typed, ty) => true,
                        _ => {
                            diagnostics.push(Diagnostic::error(
                                Code::E0904,
                                fun.name.span,
                                "test function must return `()`, `!<(), str>`, or `new !<(), str>`",
                            ));
                            valid = false;
                            false
                        }
                    };

                    let mut is_io = false;
                    if callable.open_effects || !callable.effect_vars.is_empty() {
                        diagnostics.push(Diagnostic::error(
                            Code::E0612,
                            fun.name.span,
                            "test function cannot have open or polymorphic effects",
                        ));
                        valid = false;
                    } else {
                        for eff in &callable.effects {
                            if eff == "io" {
                                is_io = true;
                            } else {
                                diagnostics.push(Diagnostic::error(
                                Code::E0612,
                                fun.name.span,
                                format!(
                                    "test function cannot have unhandled effect `@{eff}`; handle it with `with`"
                                ),
                            ));
                                valid = false;
                            }
                        }
                    }

                    if !valid {
                        continue;
                    }

                    let mut full_parts = prefix.clone();
                    full_parts.push(fun.name.value.clone());
                    tests.push(TestCaseDesc {
                        def_id,
                        full_id: full_parts.join("::"),
                        display_name,
                        file,
                        span: fun.name.span,
                        tags,
                        skip_reason,
                        should_panic,
                        gc_stress,
                        timeout_ms,
                        is_io,
                        may_abort: false,
                        may_diverge: false,
                        may_gc: false,
                        returns_result,
                    });
                }
                _ => {}
            }
        }
    }
}

fn target_skip_reason(
    typed: &TypedProgram,
    ast: &Ast,
    attrs: &[lang_syntax::syntax::ExprId],
) -> Option<String> {
    for &attr_id in attrs {
        let attr_span = ast.expr(attr_id).span;
        let Some(Ty::Adt(adt)) = typed.types.get(&attr_span) else {
            continue;
        };
        if typed.hir.std_type(adt.definition) != Some(lang_hir::StdType::PlatformTargets) {
            continue;
        }
        let Some(val) = typed.staging.static_values.get(&attr_span) else {
            continue;
        };
        let items = match val {
            Value::Array(items) => items.as_slice(),
            Value::Tag(_, inner) => match inner.first() {
                Some(Value::Array(items)) => items.as_slice(),
                _ => continue,
            },
            _ => continue,
        };
        let matched = items.iter().any(
            |item| matches!(item, Value::Str(pat) if typed.hir.target.matches_target_pattern(pat)),
        );
        if !matched {
            return Some(format!("unavailable on target '{}'", typed.hir.target));
        }
    }
    None
}

fn testing_attr(typed: &TypedProgram, attr_span: Span) -> Option<(&str, Option<&Value>)> {
    let Ty::Adt(adt) = typed.types.get(&attr_span)? else {
        return None;
    };
    let def = typed.hir.definition(adt.definition);
    if !typed.hir.is_testing_stdlib_file(def.name.span.file) {
        return None;
    }
    Some((
        def.name.value.as_str(),
        typed.staging.static_values.get(&attr_span),
    ))
}

fn extract_str(value: Option<&Value>) -> Option<String> {
    match value? {
        Value::Str(s) => Some(s.clone()),
        Value::Tag(_, items) => items.first().and_then(|v| extract_str(Some(v))),
        _ => None,
    }
}

fn extract_positive_u64(value: Option<&Value>) -> Option<u64> {
    match value? {
        Value::Int(n) => {
            let v = u64::try_from(n).ok()?;
            (v > 0).then_some(v)
        }
        Value::Tag(_, items) => items.first().and_then(|v| extract_positive_u64(Some(v))),
        _ => None,
    }
}

fn is_unit_str_result(typed: &TypedProgram, ty: &Ty) -> bool {
    let Ty::Adt(adt) = ty else {
        return false;
    };
    let def = typed.hir.definition(adt.definition);
    if def.name.value != "Result" || !typed.hir.is_stdlib_file(def.name.span.file) {
        return false;
    }
    matches!(
        adt.arguments.as_slice(),
        [
            lang_ty::GenericValue::Type(Ty::Unit),
            lang_ty::GenericValue::Type(Ty::Str)
        ]
    )
}
