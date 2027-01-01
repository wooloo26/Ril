//! Static standard-library inspection (`ril inspect std` / `ril inspect std/<module>`).
//!
//! Produces a machine- and AI-readable classification of every public standard-library
//! function's static `@no(...)` guarantees, GC behavior (`no_gc` / `poly` / `gc`),
//! implicit traps, effects, and shortest GC witness directly from `lang-access`.

use std::collections::BTreeSet;

use lang_access::Analysis;
use lang_hir::{DefinitionId, DefinitionKind};
use lang_source::{
    span::{FileId, Span},
    target::NoProfile,
};
use lang_syntax::syntax::{ForbiddenBehavior, StmtKind, Visibility};
use lang_ty::{Callable, Ty, TypedProgram};
use serde::Serialize;

use super::{SCHEMA_VERSION, format::format_expanded_signature};

#[derive(Clone, Debug, Serialize)]
pub struct StdlibInspectReport {
    pub schema_version: u32,
    pub ok: bool,
    pub modules: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub no_filter: Vec<&'static str>,
    pub functions: Vec<StdlibFnFact>,
}

impl StdlibInspectReport {
    pub fn to_json(&self, pretty: bool) -> String {
        if pretty {
            serde_json::to_string_pretty(self)
        } else {
            serde_json::to_string(self)
        }
        .unwrap_or_else(|err| lang_source::ice!("stdlib inspect JSON serialization failed: {err}"))
    }
}

#[derive(Clone, Debug, Serialize)]
pub struct StdlibFnFact {
    #[serde(flatten)]
    pub conditions: super::BehaviorConditions,
    #[serde(skip)]
    pub(crate) name_span: Span,
    pub module: String,
    pub sym: String,
    pub sig: String,
    /// `"no_alloc"` (unconditionally zero-alloc & zero-GC), `"alloc"` (OS heap allocation only,
    /// zero-GC), `"poly"` (depends on generic type/callback/effect instantiation), or `"gc"`
    /// (unconditionally may allocate on the GC heap).
    pub gc_class: &'static str,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub explicit_no: Vec<&'static str>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub effects: Vec<String>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub may_gc: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub may_alloc: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub may_ctl: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub may_block: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub may_panic: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub may_abort: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub may_diverge: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub gc_witness: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub alloc_witness: Option<String>,
}

fn callable_has_open_callback(callable: &Callable) -> bool {
    callable.parameters.iter().any(|p| {
        matches!(
            p.ty.base_ty(),
            Ty::Callable(c) if !c.forbids_behavior(ForbiddenBehavior::Gc)
        )
    })
}

fn format_first_witness(
    witnesses: &[lang_access::behavior::WitnessStep],
    fallback: &str,
) -> Option<String> {
    witnesses
        .first()
        .map(|step| match (&step.call, step.cause, &step.detail) {
            (Some(call), Some(cause), _) => format!("via `{call}` ({})", cause.as_str()),
            (Some(call), None, _) => format!("via `{call}`"),
            (None, Some(cause), Some(d)) => format!("{}: {d}", cause.as_str()),
            (None, Some(cause), None) => cause.as_str().to_owned(),
            (None, None, Some(d)) => d.clone(),
            (None, None, None) => fallback.to_owned(),
        })
}

fn classify_memory(
    typed: &TypedProgram,
    analysis: &Analysis,
    def_id: DefinitionId,
    callable: &Callable,
) -> (&'static str, bool, bool, Option<String>, Option<String>) {
    let explicit_no_gc = callable.forbids_behavior(ForbiddenBehavior::Gc);
    let explicit_no_alloc = callable.forbids_behavior(ForbiddenBehavior::Alloc);
    let beh = analysis.behavior.summaries.get(&def_id);
    let may_gc = !explicit_no_gc && beh.is_some_and(|b| b.may_gc);
    let may_alloc = !explicit_no_alloc && beh.is_some_and(|b| b.may_alloc);
    let own_may_gc = !explicit_no_gc && beh.is_some_and(|b| b.own_may_gc);
    let own_may_alloc = !explicit_no_alloc && beh.is_some_and(|b| b.own_may_alloc);
    let w = analysis.behavior.witnesses.get(&def_id);
    let gc_witness = w.and_then(|w| format_first_witness(&w.may_gc, "gc"));
    let alloc_witness = w.and_then(|w| format_first_witness(&w.may_alloc, "alloc"));

    let def = typed.hir.definition(def_id);
    let is_generic = def.stmt.is_some_and(|s| {
        matches!(
            &typed.hir.file(def.name.span.file).ast.stmt(s).value.kind,
            StmtKind::Function(f) if !f.generics.is_empty()
        )
    });
    let has_cb = callable_has_open_callback(callable);
    let has_user_effect =
        callable.effects.iter().any(|e| e != "io") || typed.hir.operation_effect(def_id).is_some();

    let class = if own_may_gc {
        "gc"
    } else if own_may_alloc {
        "alloc"
    } else if !explicit_no_gc
        && (may_gc
            || has_cb
            || has_user_effect
            || (is_generic
                && callable.result_mode == lang_syntax::syntax::Mode::New
                && typed.is_flat_nogc_layout(&callable.result).is_none()))
    {
        "poly"
    } else {
        "no_alloc"
    };
    (
        class,
        may_gc,
        may_alloc,
        if may_gc { gc_witness } else { None },
        if may_alloc { alloc_witness } else { None },
    )
}

fn stdlib_qualified_name(typed: &TypedProgram, mod_pascal: &str, def_id: DefinitionId) -> String {
    let def = typed.hir.definition(def_id);
    let mod_scope = typed.hir.module_scope(def.name.span.file);
    // Prefer canonical top-level `pub use` re-export name (e.g. `Numeric::clamp` for `NoGc::clamp`).
    for (entry_name, res, vis) in typed.hir.scope_entries(mod_scope) {
        if vis == Visibility::Public && res.definition() == Some(def_id) {
            return format!("{mod_pascal}::{entry_name}");
        }
    }
    let mut parts = vec![def.name.value.clone()];
    let mut scope = def.scope;
    while scope != mod_scope {
        if let Some(parent) = typed.hir.scope_parent(scope) {
            for (name, res, _) in typed.hir.scope_entries(parent) {
                let matches_scope = res.module() == Some(scope)
                    || res.definition().is_some_and(|ns_id| {
                        matches!(
                            typed.hir.definition(ns_id).kind,
                            DefinitionKind::Namespace(s) if s == scope
                        )
                    });
                if matches_scope {
                    parts.push(name);
                    break;
                }
            }
            scope = parent;
        } else {
            break;
        }
    }
    parts.push(mod_pascal.to_owned());
    parts.reverse();
    parts.join("::")
}

pub(crate) struct FunctionBehavior {
    pub gc_class: &'static str,
    pub effects: Vec<String>,
    may_gc: bool,
    may_alloc: bool,
    may_ctl: bool,
    may_block: bool,
    may_panic: bool,
    may_abort: bool,
    may_diverge: bool,
    gc_witness: Option<String>,
    alloc_witness: Option<String>,
}

/// Apply the same per-function profile to inspection and local package docs.
pub(crate) fn classify_function(
    typed: &TypedProgram,
    analysis: &Analysis,
    def_id: DefinitionId,
    no_filter: NoProfile,
) -> Option<FunctionBehavior> {
    let callable = typed.callables.get(&def_id)?;
    let (gc_class, may_gc, may_alloc, gc_witness, alloc_witness) =
        classify_memory(typed, analysis, def_id, callable);
    let beh = analysis.behavior.summaries.get(&def_id);
    let may_panic =
        !callable.forbids_behavior(ForbiddenBehavior::Panic) && beh.is_some_and(|b| b.may_panic);
    let may_abort =
        !callable.forbids_behavior(ForbiddenBehavior::Abort) && beh.is_some_and(|b| b.may_abort);
    let may_diverge = !callable.forbids_behavior(ForbiddenBehavior::Diverge)
        && beh.is_some_and(|b| b.may_diverge);
    let has_io = beh.is_some_and(|b| b.may_io)
        || callable.effects.iter().any(|e| e == "io")
        || analysis
            .summaries
            .get(&def_id)
            .is_some_and(|s| s.effect_uses.iter().any(|u| u.effect == "io"));

    let may_ctl = !callable.forbids_behavior(ForbiddenBehavior::Ctl)
        && (typed.hir.is_ctl_operation(def_id) || beh.is_some_and(|b| b.may_ctl));
    let may_block =
        !callable.forbids_behavior(ForbiddenBehavior::Block) && beh.is_some_and(|b| b.may_block);
    // A polymorphic memory classification is useful to callers but it
    // does not by itself guarantee an exclusion for arbitrary inputs.
    if (no_filter.gc && may_gc)
        || (no_filter.alloc && may_alloc)
        || (no_filter.io && has_io)
        || (no_filter.ctl && may_ctl)
        || (no_filter.block && may_block)
        || (no_filter.panic && may_panic)
        || (no_filter.abort && may_abort)
        || (no_filter.diverge && may_diverge)
    {
        return None;
    }

    let mut effects = callable.effects.clone();
    if let Some(eff_id) = typed.hir.operation_effect(def_id) {
        effects.push(typed.hir.definition(eff_id).name.value.clone());
    }
    effects.sort();
    effects.dedup();

    Some(FunctionBehavior {
        gc_class,
        effects,
        may_gc,
        may_alloc,
        may_ctl,
        may_block,
        may_panic,
        may_abort,
        may_diverge,
        gc_witness,
        alloc_witness,
    })
}

pub fn build_stdlib_report(
    typed: &TypedProgram,
    analysis: &Analysis,
    selected_stems: &[(&'static str, &'static str)],
    no_filter: NoProfile,
    symbol_filters: &[String],
) -> StdlibInspectReport {
    let mut modules = Vec::new();
    let mut functions = Vec::new();
    let stem_map: std::collections::BTreeMap<String, &'static str> = selected_stems
        .iter()
        .map(|&(stem, pascal)| (format!("std/{stem}"), pascal))
        .collect();
    let mut seen_mods = BTreeSet::new();

    for file in typed.hir.files() {
        if !typed.hir.is_embedded_stdlib_file(file.id) {
            continue;
        }
        let mod_key = lang_hir::module_key(&file.path)
            .to_string_lossy()
            .replace('\\', "/");
        let Some(&pascal) = stem_map.get(&mod_key) else {
            continue;
        };
        if seen_mods.insert(mod_key.clone()) {
            modules.push(mod_key.clone());
        }
        for (def_id, def) in typed.hir.definitions() {
            if def.name.span.file != file.id || def.name.span.file == FileId::BUILTIN {
                continue;
            }
            if !matches!(
                def.kind,
                DefinitionKind::Function | DefinitionKind::Primitive(_)
            ) || def.visibility != Visibility::Public
            {
                continue;
            }
            if typed.hir.operation_effect(def_id).is_some() {
                let mod_scope = typed.hir.module_scope(file.id);
                let is_reexported =
                    typed
                        .hir
                        .scope_entries(mod_scope)
                        .into_iter()
                        .any(|(_, res, vis)| {
                            vis == Visibility::Public && res.definition() == Some(def_id)
                        });
                if !is_reexported {
                    continue;
                }
            }
            let is_meta = def.stmt.is_some_and(|s| {
                matches!(
                    &file.ast.stmt(s).value.kind,
                    StmtKind::Function(f) if f.is_meta
                )
            });
            if is_meta {
                continue;
            }
            let Some(callable) = typed.callables.get(&def_id) else {
                continue;
            };
            let sym = stdlib_qualified_name(typed, pascal, def_id);
            if !symbol_filters.is_empty()
                && !symbol_filters
                    .iter()
                    .any(|f| sym == *f || def.name.value == *f || sym.ends_with(&format!("::{f}")))
            {
                continue;
            }
            let Some(FunctionBehavior {
                gc_class,
                effects,
                may_gc,
                may_alloc,
                may_ctl,
                may_block,
                may_panic,
                may_abort,
                may_diverge,
                gc_witness,
                alloc_witness,
            }) = classify_function(typed, analysis, def_id, no_filter)
            else {
                continue;
            };
            let mut explicit_no: Vec<&'static str> = callable
                .effective_forbid_behaviors()
                .into_iter()
                .map(|b| b.as_str())
                .collect();
            explicit_no.sort_unstable();
            explicit_no.dedup();

            let sig =
                format_expanded_signature(typed, Some(analysis), def_id).unwrap_or_else(|| {
                    Ty::Callable(callable.clone())
                        .display(&typed.hir)
                        .to_string()
                });

            functions.push(StdlibFnFact {
                conditions: analysis
                    .behavior
                    .summaries
                    .get(&def_id)
                    .map(Into::into)
                    .unwrap_or_default(),
                name_span: file.authored_span(def.name.span),
                module: mod_key.clone(),
                sym,
                sig,
                gc_class,
                explicit_no,
                effects,
                may_gc,
                may_alloc,
                may_ctl,
                may_block,
                may_panic,
                may_abort,
                may_diverge,
                gc_witness,
                alloc_witness,
            });
        }
    }

    modules.sort();
    functions.sort_by(|a, b| a.module.cmp(&b.module).then_with(|| a.sym.cmp(&b.sym)));

    StdlibInspectReport {
        schema_version: SCHEMA_VERSION,
        ok: true,
        modules,
        no_filter: no_filter.names(),
        functions,
    }
}
