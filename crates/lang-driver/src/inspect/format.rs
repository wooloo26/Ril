use std::collections::BTreeSet;

use lang_access::{
    Analysis, Input,
    behavior::{BehaviorSummary, BehaviorWitnesses, WitnessStep, is_pure, is_total},
};
use lang_hir::{DefinitionId, DefinitionKind};
use lang_source::{
    diag::{Diagnostic, Severity},
    span::{FileId, Span},
};
use lang_syntax::syntax::{Mode, StmtKind};
use lang_ty::{Callable, Ty, TypedProgram};

use super::{
    BehaviorDetails, FileIndex, InspectDiagnostic, InspectLabel, SymbolFact, WitnessStepJson,
};

/// Shared helper for `lang-lsp`: renders a named function's signature with parameter names
/// and return containment annotations when `Analysis` is available.
pub fn format_expanded_signature(
    typed: &TypedProgram,
    analysis: Option<&Analysis>,
    def_id: DefinitionId,
) -> Option<String> {
    let callable = typed.callables.get(&def_id)?;
    let def = typed.hir.definition(def_id);
    let param_names = function_param_names(typed, def_id);

    let ast_fun = def.stmt.and_then(|s| {
        if def.name.span.file == FileId::BUILTIN {
            return None;
        }
        let file = typed.hir.file(def.name.span.file);
        match &file.ast.stmt(s).value.kind {
            StmtKind::Function(f) => Some((file, f)),
            _ => None,
        }
    });

    let mut out = String::new();
    let is_meta = ast_fun.is_some_and(|(_, f)| f.is_meta);
    let is_with = ast_fun.is_some_and(|(_, f)| f.is_with) || callable.is_with;
    if is_meta {
        out.push_str("meta ");
    } else if is_with {
        out.push_str("with ");
    }
    if let Some((_, fun)) = ast_fun {
        match fun.write_mode {
            Mode::Ref => out.push_str("ref "),
            Mode::Mut => out.push_str("mut "),
            Mode::Shared => out.push_str("^mut "),
            _ => {}
        }
    }
    out.push_str("fn ");
    out.push_str(&def.name.value);
    out.push('(');
    for (i, param) in callable.parameters.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        if param.is_meta {
            out.push_str("meta ");
        }
        match param.mode {
            Mode::Plain => {}
            Mode::Ref => out.push_str("ref "),
            Mode::Mut => out.push_str("mut "),
            Mode::Shared => out.push_str("^mut "),
            Mode::New => out.push_str("new "),
            Mode::Via => out.push_str("via "),
        }
        if let Some(Some(name)) = param_names.get(i) {
            out.push_str(name);
            out.push_str(": ");
        }
        out.push_str(&param.ty.display(&typed.hir).to_string());
        if let Some((file, fun)) = ast_fun
            && let Some(ast_param) = fun.signature.params.get(i)
        {
            for guard in file.ast.refined_named_guards_opt(ast_param.ty) {
                if let Some(text) = compact_span_source(file, guard.span) {
                    out.push_str(" |> ");
                    out.push_str(&text);
                }
            }
        }
    }
    out.push(')');

    // Effects
    if typed.hir.is_ctl_operation(def_id) {
        out.push_str(" @ctl");
    }
    if callable.open_effects && callable.open_state {
        out.push_str(" @&");
    } else if callable.open_effects {
        out.push_str(" @..");
    }
    for eff in &callable.effects {
        out.push_str(" @");
        out.push_str(eff);
    }
    for &var in &callable.effect_vars {
        out.push_str(" @");
        out.push_str(&typed.hir.definition(var).name.value);
    }
    if !callable.with_effects.is_empty() || !callable.with_effect_vars.is_empty() {
        out.push_str(" @with(");
        let mut first = true;
        for eff in &callable.with_effects {
            if !first {
                out.push_str(", ");
            }
            first = false;
            out.push_str(eff);
        }
        for &var in &callable.with_effect_vars {
            if !first {
                out.push_str(", ");
            }
            first = false;
            out.push_str(&typed.hir.definition(var).name.value);
        }
        out.push(')');
    }
    if callable.has_any_forbid() {
        out.push_str(" @no(");
        if callable.forbid_all_effects {
            out.push_str("all");
        } else {
            let mut first = true;
            let mut effs = callable.forbid_effects.clone();
            effs.sort();
            effs.dedup();
            for eff in &effs {
                if !first {
                    out.push_str(", ");
                }
                first = false;
                out.push_str(eff);
            }
            let mut ordered = callable.forbid_behaviors.clone();
            ordered.sort();
            ordered.dedup();
            for b in &ordered {
                if !first {
                    out.push_str(", ");
                }
                first = false;
                out.push_str(b.as_str());
            }
        }
        out.push(')');
    }

    // State
    if callable.open_state && !callable.open_effects {
        out.push_str(" &..");
    }
    let _ = analysis;
    for clause in &callable.state {
        out.push_str(" &");
        let _ = std::fmt::Write::write_fmt(&mut out, format_args!("{clause}"));
    }

    out.push_str(" -> ");
    if callable.result_mode == Mode::New && !callable.return_contained.is_empty() {
        out.push_str("new(");
        for (i, b) in callable.return_contained.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            let _ = std::fmt::Write::write_fmt(&mut out, format_args!("{b}"));
        }
        out.push_str(") ");
    } else {
        match callable.result_mode {
            Mode::Plain => {}
            Mode::Ref | Mode::Shared | Mode::Via => {
                let label = match callable.result_mode {
                    Mode::Ref => "ref",
                    Mode::Shared => "^mut",
                    _ => "via",
                };
                out.push_str(label);
                if let Some((_, fun)) = ast_fun
                    && !fun.signature.result_sources.is_empty()
                {
                    out.push('(');
                    for (i, s) in fun.signature.result_sources.iter().enumerate() {
                        if i > 0 {
                            out.push_str(" | ");
                        }
                        out.push_str(&s.value);
                    }
                    out.push(')');
                }
                out.push(' ');
            }
            Mode::Mut => out.push_str("mut "),
            Mode::New => out.push_str("new "),
        }
    }
    out.push_str(&callable.result.display(&typed.hir).to_string());
    if let Some((file, fun)) = ast_fun {
        for guard in file.ast.refined_named_guards_opt(fun.signature.result) {
            if let Some(text) = compact_span_source(file, guard.span) {
                out.push_str(" |> ");
                out.push_str(&text);
            }
        }
    }
    Some(out)
}

fn compact_span_source(file: &lang_hir::File, span: lang_source::span::Span) -> Option<String> {
    let raw = file.source_text().get(span.start..span.end)?;
    let compact: String = raw.split_whitespace().collect::<Vec<_>>().join(" ");
    (!compact.is_empty()).then_some(compact)
}

/// Shared helper for `lang-lsp`: extracts parameter names written or retained by the function.
pub fn expanded_mut_params(
    typed: &TypedProgram,
    analysis: &Analysis,
    def_id: DefinitionId,
) -> (Vec<String>, Vec<String>) {
    if analysis.tainted_defs.contains(&def_id) {
        return (Vec::new(), Vec::new());
    }
    let Some(summary) = analysis.summaries.get(&def_id) else {
        return (Vec::new(), Vec::new());
    };
    let param_names = function_param_names(typed, def_id);
    (
        formal_names(&param_names, &summary.writes),
        formal_names(&param_names, &summary.retained),
    )
}

pub(super) fn build_symbol_fact(
    index: &mut FileIndex<'_>,
    typed: &TypedProgram,
    analysis: Option<&Analysis>,
    def_id: DefinitionId,
    callable: &Callable,
) -> SymbolFact {
    let def = typed.hir.definition(def_id);
    let sym = display_symbol_name(typed, def_id);
    let loc = index.format_span(def.name.span);
    let sig = format_expanded_signature(typed, analysis, def_id).unwrap_or_else(|| {
        Ty::Callable(std::sync::Arc::new(callable.clone()))
            .display(&typed.hir)
            .to_string()
    });
    let kind = if typed.hir.operation_effect(def_id).is_some() {
        if typed.hir.is_ctl_operation(def_id) {
            Some("ctl_op")
        } else {
            Some("eff_op")
        }
    } else if def.stmt.is_some_and(|s| {
        matches!(
            &typed.hir.file(def.name.span.file).ast.stmt(s).value.kind,
            StmtKind::Function(f) if f.is_meta
        )
    }) {
        Some("meta_fn")
    } else {
        None
    };

    let Some(analysis) = analysis.filter(|a| !a.tainted_defs.contains(&def_id)) else {
        return SymbolFact {
            sym,
            kind,
            loc,
            sig,
            partial: true,
            pure: false,
            total: false,
            r#mut: Vec::new(),
            shared_mut: Vec::new(),
            captures: false,
            effect_ops: Vec::new(),
            behavior: BehaviorDetails::default(),
        };
    };

    let summary = analysis.summaries.get(&def_id).cloned().unwrap_or_default();
    let behavior = analysis
        .behavior
        .summaries
        .get(&def_id)
        .cloned()
        .unwrap_or_default();
    let param_names = function_param_names(typed, def_id);
    let mut_params = formal_names(&param_names, &summary.writes);
    let shared_params = formal_names(&param_names, &summary.retained);

    let mut effect_ops = BTreeSet::new();
    for eu in &summary.effect_uses {
        if eu.effect == "io" {
            effect_ops.insert("@io".into());
        } else if let Some(op) = &eu.operation {
            let short_op = op.rsplit("::").next().unwrap_or(op);
            let short_eff = eu.effect.rsplit("::").next().unwrap_or(&eu.effect);
            let is_ctl = typed.hir.definitions().any(|(id, d)| {
                d.name.value == short_op
                    && typed.hir.operation_effect(id).is_some_and(|eff_id| {
                        let eff_name = &typed.hir.definition(eff_id).name.value;
                        eff_name == short_eff || typed.hir.export_name(eff_id) == eu.effect
                    })
                    && typed.hir.is_ctl_operation(id)
            });
            if is_ctl {
                effect_ops.insert(format!("@ctl {short_eff}::{short_op}"));
            } else {
                effect_ops.insert(format!("{short_eff}::{short_op}"));
            }
        } else {
            let short_eff = eu.effect.rsplit("::").next().unwrap_or(&eu.effect);
            effect_ops.insert(format!("@{short_eff}"));
        }
    }
    for eff in &summary.effects {
        if eff == "io" {
            effect_ops.insert("@io".into());
        } else {
            let short_eff = eff.rsplit("::").next().unwrap_or(eff);
            if !effect_ops
                .iter()
                .any(|e| e.contains(&format!("{short_eff}::")) || e == &format!("@{short_eff}"))
            {
                effect_ops.insert(format!("@{short_eff}"));
            }
        }
    }
    if callable.open_effects {
        effect_ops.insert("@..".into());
    }

    let pure = is_pure(callable, &summary);
    let total = is_total(callable, &summary, &behavior);
    SymbolFact {
        sym,
        kind,
        loc,
        sig,
        partial: false,
        pure,
        total,
        r#mut: mut_params,
        shared_mut: shared_params,
        captures: summary.captures,
        effect_ops: effect_ops.into_iter().collect(),
        behavior: behavior_details(index, &behavior, analysis.behavior.witnesses.get(&def_id)),
    }
}

pub(super) fn behavior_details(
    index: &mut FileIndex<'_>,
    behavior: &BehaviorSummary,
    witnesses: Option<&BehaviorWitnesses>,
) -> BehaviorDetails {
    let mut steps = |flag: bool, chain: Option<&[WitnessStep]>| match chain {
        Some(w) => convert_witnesses(index, w),
        None => default_witness_if(flag),
    };
    BehaviorDetails {
        may_gc: steps(behavior.may_gc, witnesses.map(|w| w.may_gc.as_slice())),
        may_alloc: steps(
            behavior.may_alloc,
            witnesses.map(|w| w.may_alloc.as_slice()),
        ),
        may_ctl: steps(behavior.may_ctl, witnesses.map(|w| w.may_ctl.as_slice())),
        may_block: steps(
            behavior.may_block,
            witnesses.map(|w| w.may_block.as_slice()),
        ),
        may_panic: steps(
            behavior.may_panic,
            witnesses.map(|w| w.may_panic.as_slice()),
        ),
        may_abort: steps(
            behavior.may_abort,
            witnesses.map(|w| w.may_abort.as_slice()),
        ),
        may_diverge: steps(
            behavior.may_diverge,
            witnesses.map(|w| w.may_diverge.as_slice()),
        ),
        direct_behaviors: behavior.direct_behaviors.clone(),
        effect_conditions: behavior.effect_conditions.clone(),
        behavior_inputs: behavior.behavior_inputs.clone(),
        returned_behavior: behavior.returned_behavior.clone(),
    }
}

fn default_witness_if(flag: bool) -> Vec<WitnessStepJson> {
    if flag {
        vec![WitnessStepJson {
            at: None,
            call: None,
            cause: Some("external"),
            detail: None,
        }]
    } else {
        Vec::new()
    }
}

pub(super) fn convert_witnesses(
    index: &mut FileIndex<'_>,
    steps: &[WitnessStep],
) -> Vec<WitnessStepJson> {
    steps
        .iter()
        .map(|s| WitnessStepJson {
            at: s.at.and_then(|sp| index.format_point(sp)),
            call: s.call.clone(),
            cause: s.cause.map(lang_access::behavior::WitnessCause::as_str),
            detail: s.detail.clone(),
        })
        .collect()
}

pub(super) fn convert_diagnostic(
    index: &mut FileIndex<'_>,
    diag: &Diagnostic,
) -> InspectDiagnostic {
    let sev = match diag.severity {
        Severity::Error => "error",
        Severity::Warning => "warning",
    };
    let loc = diag.primary.and_then(|sp| index.format_span(sp));
    let labels = diag
        .labels()
        .iter()
        .filter_map(|l| {
            let loc = index.format_span(l.span)?;
            Some(InspectLabel {
                loc,
                msg: l.message.clone(),
            })
        })
        .collect();
    InspectDiagnostic {
        sev,
        code: diag.code.map(|c| c.as_str().to_owned()),
        loc,
        msg: diag.message.clone(),
        labels,
        notes: diag.notes().to_vec(),
        help: diag.help().to_vec(),
    }
}

pub(super) fn diag_matches_file(
    index: &FileIndex<'_>,
    diag: &Diagnostic,
    filters: &[String],
) -> bool {
    if filters.is_empty() {
        return true;
    }
    if diag
        .primary
        .is_some_and(|sp| index.file_matches_filter(sp.file, filters))
    {
        return true;
    }
    diag.labels()
        .iter()
        .any(|l| index.file_matches_filter(l.span.file, filters))
}

pub(super) fn display_symbol_name(typed: &TypedProgram, id: DefinitionId) -> String {
    let def = typed.hir.definition(id);
    if let Some(eff_id) = typed.hir.operation_effect(id) {
        let eff = &typed.hir.definition(eff_id).name.value;
        return format!("{eff}::{}", def.name.value);
    }
    def.name.value.clone()
}

pub(super) fn symbol_matches_filter(sym: &str, bare: &str, filters: &[String]) -> bool {
    if filters.is_empty() {
        return true;
    }
    filters
        .iter()
        .any(|f| sym == f || bare == f || sym.ends_with(&format!("::{f}")))
}

pub fn function_param_names(typed: &TypedProgram, def_id: DefinitionId) -> Vec<Option<String>> {
    let def = typed.hir.definition(def_id);
    let Some(stmt) = def.stmt else {
        return Vec::new();
    };
    if def.name.span.file == FileId::BUILTIN {
        return Vec::new();
    }
    let ast = &typed.hir.file(def.name.span.file).ast;
    match &ast.stmt(stmt).value.kind {
        StmtKind::Function(f) => f
            .signature
            .params
            .iter()
            .map(|p| p.name.as_ref().map(|n| n.value.clone()))
            .collect(),
        _ => Vec::new(),
    }
}

fn formal_names(param_names: &[Option<String>], indices: &[usize]) -> Vec<String> {
    indices
        .iter()
        .map(|&idx| {
            param_names
                .get(idx)
                .and_then(|n| n.clone())
                .unwrap_or_else(|| format!("arg{idx}"))
        })
        .collect()
}

pub(super) fn input_mode_str(mode: Input) -> &'static str {
    match mode {
        Input::Plain => "imm",
        Input::Ref => "ref",
        Input::Mut => "mut",
        Input::Shared => "^mut",
        Input::New => "new",
    }
}

pub(super) fn find_enclosing_fn(typed: &TypedProgram, span: Span) -> Option<DefinitionId> {
    typed
        .hir
        .definitions()
        .filter(|(_, d)| {
            d.kind == DefinitionKind::Function && d.name.span.file == span.file && d.stmt.is_some()
        })
        .filter_map(|(id, d)| {
            let stmt_span = typed.hir.file(span.file).ast.stmt(d.stmt?).span;
            (span.start >= stmt_span.start && span.end <= stmt_span.end)
                .then_some((stmt_span.end.saturating_sub(stmt_span.start), id))
        })
        .min_by_key(|(len, _)| *len)
        .map(|(_, id)| id)
}
