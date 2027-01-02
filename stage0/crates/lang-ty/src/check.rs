mod behavior;
mod decls;
mod resources;
mod subtyping;

use std::{
    borrow::Cow,
    collections::{BTreeMap, HashMap, HashSet},
    sync::Arc,
};

use lang_hir::{DefinitionId, DefinitionKind, Program, Resolution, ScopeId};
use lang_source::{
    diag::{Code, Diagnostic},
    span::{FileId, Span},
};
use lang_syntax::syntax::{self, Ast, Mode, Name, StmtKind, Storage};

pub(super) use super::env::{
    CtlResumeProof, Env, PendingClosureParamProof, PendingHandlerProofs, Phase, StagingEnv,
};
pub(super) use super::sct::{
    RecurFrame, RecurRangeSlot, RecurSlot, RecurTerminationTrack, SctMatrix, SctRel,
};
pub(super) use super::subst::{
    any_ty, path_name, substitute, transform, try_transform, unknown_callable, visit_ty,
};
use super::{
    AdtKind, AdtTables, Callable, EffectTables, GenericValue, ImportedTables, MemberMode,
    Parameter, ProofTables, StagingTables, Ty, TypedProgram, Value,
    cow_table::{CowBTreeMap, CowMap, CowSet},
};

pub(super) const DEFAULT_BUDGET: u64 = lang_source::DEFAULT_STATIC_BUDGET;
pub(super) const MAX_TYPE_EVAL_DEPTH: u64 = 256;

enum LibraryCheck {
    Complete,
    Reachable,
    Static(DefinitionId),
    Subset(HashSet<DefinitionId>),
}

/// Prepare an embedded static dependency for a compiler-owned call. Keep
/// the ordinary declaration and proof checks on the reachable graph, but
/// omit signatures and files outside that graph. The result is only for
/// static evaluation, which still checks caller visibility and purity.
pub fn check_static_dependency(
    hir: Program,
    budget: Option<u64>,
    root: DefinitionId,
) -> Result<TypedProgram, Vec<Diagnostic>> {
    if !hir.definitions().any(|(id, def)| {
        id == root
            && def.kind == DefinitionKind::Function
            && hir.is_embedded_stdlib_file(def.name.span.file)
    }) {
        return Err(vec![Diagnostic::error(
            Code::E0202,
            Span::default(),
            "expected an embedded function",
        )]);
    }
    if !hir.expansion_dependencies(root).is_empty() {
        return Err(vec![Diagnostic::error(
            Code::E0811,
            hir.definition(root).name.span,
            "an embedded dependency requires expansion before static evaluation",
        )]);
    }
    let (program, diagnostics) = check_impl(
        hir,
        budget,
        ImportedTables::default(),
        false,
        LibraryCheck::Static(root),
    );
    if diagnostics.is_empty() {
        Ok(program)
    } else {
        Err(diagnostics)
    }
}

pub(super) fn check_with_imports(
    hir: Program,
    budget: Option<u64>,
    imported: ImportedTables,
) -> Result<TypedProgram, Vec<Diagnostic>> {
    let reachable = hir.reachable_stdlib_defs();
    hir.require_expanded_library_for(&reachable)
        .map_err(|error| vec![error])?;
    let (program, diagnostics) = check_impl(hir, budget, imported, false, LibraryCheck::Reachable);
    if diagnostics.is_empty() {
        Ok(program)
    } else {
        Err(diagnostics)
    }
}

pub(crate) fn check_full_stdlib(
    hir: Program,
    budget: Option<u64>,
) -> Result<TypedProgram, Vec<Diagnostic>> {
    hir.require_expanded_library()
        .map_err(|error| vec![error])?;
    let (program, diagnostics) = check_impl(
        hir,
        budget,
        ImportedTables::default(),
        false,
        LibraryCheck::Complete,
    );
    if diagnostics.is_empty() {
        Ok(program)
    } else {
        Err(diagnostics)
    }
}

pub(crate) fn check_stdlib_subset(
    hir: Program,
    reachable: HashSet<DefinitionId>,
    budget: Option<u64>,
) -> Result<TypedProgram, Vec<Diagnostic>> {
    hir.require_expanded_library_for(&reachable)
        .map_err(|error| vec![error])?;
    let (program, diagnostics) = check_impl(
        hir,
        budget,
        ImportedTables::default(),
        false,
        LibraryCheck::Subset(reachable),
    );
    if diagnostics.is_empty() {
        Ok(program)
    } else {
        Err(diagnostics)
    }
}

pub(super) fn check_partial_with_imports(
    hir: Program,
    budget: Option<u64>,
    imported: ImportedTables,
) -> (TypedProgram, Vec<Diagnostic>) {
    check_impl(hir, budget, imported, true, LibraryCheck::Reachable)
}

fn check_impl(
    hir: Program,
    budget: Option<u64>,
    imported: ImportedTables,
    partial: bool,
    selection: LibraryCheck,
) -> (TypedProgram, Vec<Diagnostic>) {
    let mut ck = Checker::new(&hir, budget, imported);
    loop {
        let known = ck.arithmetic_parameters.clone();
        ck.reachable_stdlib = match &selection {
            LibraryCheck::Complete => None,
            LibraryCheck::Reachable => Some(hir.reachable_stdlib_defs()),
            LibraryCheck::Static(root) => Some(hir.reachable_stdlib_from([*root])),
            LibraryCheck::Subset(reachable) => Some(reachable.clone()),
        };
        // Explicit static calls have no syntactic use in the dependency
        // module. Seed the ordinary transitive analysis with the resolved
        // function, so its bodies and type-directed rewrites are reusable.
        let static_only = matches!(selection, LibraryCheck::Static(_));
        let mut used_files = HashSet::new();
        for (id, def) in hir.definitions() {
            if static_only && hir.is_embedded_stdlib_file(def.name.span.file) {
                if !ck
                    .reachable_stdlib
                    .as_ref()
                    .is_some_and(|set| set.contains(&id))
                {
                    continue;
                }
                used_files.insert(def.name.span.file);
            }
            if def.kind == DefinitionKind::Function && def.stmt.is_some() {
                ck.declare_function(id);
            }
        }
        let mut ordered_files: Vec<_> = hir
            .files()
            .filter(|file| {
                !static_only
                    || !hir.is_embedded_stdlib_file(file.id)
                    || used_files.contains(&file.id)
            })
            .collect();
        ordered_files.sort_by_key(|file| (!hir.is_stdlib_file(file.id), &file.path));
        for file in ordered_files {
            let scope = hir.module_scope(file.id);
            let mut env = Env::new(file.id, scope);
            let ordered_items = ck.order_top_level_items_for_summaries(file.id, &file.ast.items);
            for item in ordered_items {
                let infer_mark = ck.pending_infer_checks.len();
                ck.top_level_statement(&mut env, item);
                ck.drain_pending_infer_checks(infer_mark);
            }
            if file.probing_template_inputs() {
                for (site, locals) in file.static_blocks() {
                    let mut local = Env::new(file.id, hir.template_scope(site).unwrap_or(scope));
                    local.ctx.phase = Phase::MetaValue;
                    for &id in locals {
                        ck.statement(&mut local, id, false);
                    }
                }
            }
        }
        ck.drain_pending_infer_checks(0);
        for (env, ty, span) in std::mem::take(&mut ck.pending_clone_checks) {
            ck.check_clone(&env, &ty, span, false);
        }
        if !ck.validate_generic_requirements(&known) {
            break;
        }
        // A call can precede its definition, including across files. Only
        // retry if a newly discovered arithmetic requirement changes an
        // inferred scalar. Each pass learns at least one new formal.
        let learned = ck.arithmetic_parameters;
        ck = Checker::new(&hir, budget, ck.imported.into_owned());
        ck.arithmetic_parameters = learned;
    }
    ck.check_resource_privacy();
    let mut diagnostics = std::mem::take(&mut ck.diagnostics);
    // A refined payload can be checked both at construction and on the
    // return edge. Keep both checks, coalescing only identical diagnostics
    // after all proof consumers have observed each failure.
    if diagnostics.len() > 1 {
        let mut reported: HashMap<Span, Vec<Diagnostic>> = HashMap::new();
        diagnostics.retain(|diag| {
            let (Some(Code::E0364), Some(span)) = (diag.code, diag.primary) else {
                return true;
            };
            let at_span = reported.entry(span).or_default();
            if at_span.contains(diag) {
                return false;
            }
            at_span.push(diag.clone());
            true
        });
    }
    let hole_infos: HashMap<Span, super::HoleTypeInfo> = std::mem::take(&mut ck.hole_infos)
        .into_iter()
        .map(|(span, mut info)| {
            info.expected = info
                .expected
                .map(|ty| ck.finalize(&ty))
                .filter(|ty| !matches!(ty, Ty::Unknown | Ty::Infer(_)));
            info.locals = info
                .locals
                .into_iter()
                .map(|(name, ty)| (name, ck.finalize(&ty)))
                .filter(|(_, ty)| !matches!(ty, Ty::Unknown | Ty::Infer(_)))
                .collect();
            (span, info)
        })
        .collect();
    if !hole_infos.is_empty() {
        for diag in &mut diagnostics {
            if diag.code == Some(Code::E0360)
                && let Some(span) = diag.primary
                && let Some(info) = hole_infos.get(&span)
            {
                for note in info.diagnostic_notes(ck.hir) {
                    *diag = diag.clone().with_note(note);
                }
            }
        }
    }
    if !partial && !diagnostics.is_empty() {
        hir.project_diagnostics(&mut diagnostics);
        return (TypedProgram::empty(hir), diagnostics);
    }
    let types = ck
        .types
        .take_owned()
        .into_iter()
        .map(|(span, ty)| (span, ck.finalize(&ty)))
        .collect();
    let subset_types = std::mem::take(&mut ck.subset_types)
        .into_iter()
        .map(|(span, ty)| (span, ck.finalize(&ty)))
        .collect();
    let bindings = ck
        .bindings
        .take_owned()
        .into_iter()
        .map(|(id, ty)| (id, ck.finalize(&ty)))
        .collect();
    let navigation_values = ck
        .navigation_values
        .take_owned()
        .into_iter()
        .map(|(span, ty)| (span, ck.finalize(&ty)))
        .collect();
    let accessor_flattens = ck.accessor_flattens.take_owned();
    let propagation_inputs = std::mem::take(&mut ck.propagation_inputs)
        .into_iter()
        .map(|(span, ty)| (span, ck.finalize(&ty)))
        .collect();
    let nominal_layouts = ck
        .adts
        .nominal_layouts
        .take_owned()
        .into_iter()
        .map(|(id, ty)| (id, ck.finalize(&ty)))
        .collect();
    let sum_variant_payloads = ck
        .adts
        .sum_variant_payloads
        .take_owned()
        .into_iter()
        .map(|(id, variants)| {
            (
                id,
                variants
                    .into_iter()
                    .map(|(name, tys)| (name, tys.into_iter().map(|ty| ck.finalize(&ty)).collect()))
                    .collect(),
            )
        })
        .collect();
    let sum_variant_member_modes = ck.adts.sum_variant_member_modes.take_owned();
    ck.finalize_fn_sct();
    let static_generic_arguments = ck
        .generic_arguments
        .take_owned()
        .into_iter()
        .map(|(span, arguments)| {
            let arguments: HashMap<_, _> = arguments
                .into_iter()
                .map(|(id, arg)| {
                    (
                        id,
                        match arg {
                            GenericValue::Type(ty) => GenericValue::Type(ck.finalize(&ty)),
                            GenericValue::Effects(row) => {
                                GenericValue::Effects(ck.normalize_effect_row(&row))
                            }
                            value => value,
                        },
                    )
                })
                .collect();
            (span, arguments)
        })
        .collect::<HashMap<_, _>>();
    if !ck.adts.dependent_adts.is_empty() {
        ck.populate_dependent_adt_instantiations(&types, &bindings, &static_generic_arguments);
    }
    let instantiated_nominal_layouts = ck
        .adts
        .instantiated_nominal_layouts
        .take_owned()
        .into_iter()
        .map(|(id, entries)| {
            let mut out = Vec::with_capacity(entries.len());
            for (args, rep) in entries {
                let norm_args = ck.finalize_generic_values(&args);
                let norm_rep = ck.finalize(&rep);
                if let Some((_, existing)) = out.iter_mut().find(|(a, _)| *a == norm_args) {
                    *existing = norm_rep;
                } else {
                    out.push((norm_args, norm_rep));
                }
            }
            (id, out)
        })
        .collect();
    let instantiated_sum_variants = ck
        .adts
        .instantiated_sum_variants
        .take_owned()
        .into_iter()
        .map(|(id, entries)| {
            let mut out: super::program::InstantiatedSumVariants =
                Vec::with_capacity(entries.len());
            for (args, variants) in entries {
                let norm_args = ck.finalize_generic_values(&args);
                let norm_variants: BTreeMap<String, Vec<Ty>> = variants
                    .into_iter()
                    .map(|(name, tys)| (name, tys.into_iter().map(|ty| ck.finalize(&ty)).collect()))
                    .collect();
                if let Some((_, existing)) = out.iter_mut().find(|(a, _)| *a == norm_args) {
                    *existing = norm_variants;
                } else {
                    out.push((norm_args, norm_variants));
                }
            }
            (id, out)
        })
        .collect();
    let type_arguments = static_generic_arguments
        .iter()
        .map(|(&span, args)| {
            let args = args
                .iter()
                .filter_map(|(&id, value)| match value {
                    GenericValue::Type(ty) => Some((id, ty.clone())),
                    _ => None,
                })
                .collect();
            (span, args)
        })
        .collect();
    let rest_pattern_skipped = ck
        .rest_pattern_skipped
        .take_owned()
        .into_iter()
        .map(|(span, tys)| (span, tys.into_iter().map(|ty| ck.finalize(&ty)).collect()))
        .collect();
    let Checker {
        callables,
        staging,
        guards,
        proofs,
        effects,
        adts,
        imported,
        budget,
        inspection_scopes,
        subset_tags,
        tuple_payloads,
        packed_tuple_payloads,
        packed_tuple_patterns,
        receptions,
        via_callable_coercions,
        callable_expectations,
        named_call_arguments,
        key_parameters,
        arithmetic_parameters,
        slice_view_coercions,
        closure_consumed_linear,
        defer_targets,
        interrupt_fns,
        static_init_constants,
        locals,
        ..
    } = ck;
    let callables = callables.into_owned();
    let mut staging = staging.into_owned();
    let proofs = proofs.into_owned();
    let mut adts = adts.into_owned();
    let tuple_payloads = tuple_payloads.into_owned();
    let packed_tuple_payloads = packed_tuple_payloads.into_owned();
    let packed_tuple_patterns = packed_tuple_patterns.into_owned();
    let imported = imported.into_owned();
    staging.static_generic_arguments = static_generic_arguments;
    staging.static_budget = budget;
    staging.checked_bodies = guards.checked;
    adts.nominal_layouts = nominal_layouts;
    adts.sum_variant_payloads = sum_variant_payloads;
    adts.sum_variant_member_modes = sum_variant_member_modes;
    adts.instantiated_nominal_layouts = instantiated_nominal_layouts;
    adts.instantiated_sum_variants = instantiated_sum_variants;
    let mut program = TypedProgram {
        hir,
        types,
        type_arguments,
        bindings,
        callables,
        navigation_values,
        accessor_flattens,
        propagation_inputs,
        subset_tags,
        subset_types,
        tuple_payloads,
        packed_tuple_payloads,
        packed_tuple_patterns,
        rest_pattern_skipped,
        receptions,
        via_callable_coercions,
        callable_expectations,
        named_call_arguments,
        key_parameters,
        arithmetic_parameters,
        slice_view_coercions,
        closure_consumed_linear,
        defer_targets,
        interrupt_fns,
        static_init_constants,
        var_bindings: std::collections::HashSet::new(),
        live_mode_defs: locals.live_mode_defs,
        boxed_var_captures: std::collections::BTreeSet::new(),
        hole_infos,
        inspection_scopes,
        staging,
        proofs,
        effects,
        adts,
        imported,
        tir: std::sync::OnceLock::new(),
    };
    if let Err(spec_diags) = program.validate_specializations() {
        for diagnostic in spec_diags {
            if !diagnostics
                .iter()
                .any(|other| other.code == diagnostic.code && other.primary == diagnostic.primary)
            {
                diagnostics.push(diagnostic);
            }
        }
    }
    program.hir.project_diagnostics(&mut diagnostics);
    if !partial && !diagnostics.is_empty() {
        return (program, diagnostics);
    }
    let (var_bindings, boxed_var_captures) =
        super::captures::collect_boxed_var_captures(&program.hir);
    program.var_bindings = var_bindings;
    program.boxed_var_captures = boxed_var_captures;
    program.precompute_adt_predicates();
    (program, diagnostics)
}

#[derive(Default)]
pub(super) struct InferState {
    pub(super) next_infer: u32,
    pub(super) template_parameters: HashMap<(FileId, usize, Span), Ty>,
    pub(super) substitutions: HashMap<u32, Ty>,
    pub(super) effect_infers: Vec<super::EffectRow>,
    pub(super) never_unified: HashSet<u32>,
    pub(super) float_infers: HashSet<u32>,
    pub(super) arithmetic_infers: HashSet<u32>,
    /// A borrowed array guides literals without fixing the representation of
    /// an inferred result. It may still turn out to be bytes or a Sys buffer.
    pub(super) slice_hints: HashMap<u32, Ty>,
}

#[derive(Default)]
pub(super) struct LocalAuthoritySets {
    pub(super) live: HashSet<DefinitionId>,
    pub(super) live_mode_defs: HashSet<DefinitionId>,
    pub(super) formal_callback_params: HashSet<DefinitionId>,
    pub(super) confined_locals: HashSet<DefinitionId>,
    pub(super) unaliased_ref_params: HashSet<DefinitionId>,
    pub(super) exclusive_mut_locals: HashSet<DefinitionId>,
    pub(super) shared_live: HashSet<DefinitionId>,
    pub(super) captured_locals: HashSet<DefinitionId>,
    pub(super) shared_escaped_locals: HashSet<DefinitionId>,
}

#[derive(Default)]
pub(super) struct RecursionGuards<'a> {
    pub(super) resolving: HashSet<DefinitionId>,
    pub(super) rep_active: Vec<Arc<super::Adt>>,
    pub(super) must_consume_active: Vec<Arc<super::Adt>>,
    pub(super) writable_active: Vec<Arc<super::Adt>>,
    checked: HashSet<DefinitionId>,
    checked_base: Option<&'a HashSet<DefinitionId>>,
    pub(super) schemes: HashSet<DefinitionId>,
    pub(super) constants: HashSet<DefinitionId>,
    pub(super) active_metadata: HashSet<Span>,
    pub(super) stack: Vec<DefinitionId>,
}

impl<'a> RecursionGuards<'a> {
    fn for_static_evaluation(checked: &'a HashSet<DefinitionId>) -> Self {
        Self {
            checked_base: Some(checked),
            ..Self::default()
        }
    }

    pub(super) fn mark_checked(&mut self, id: DefinitionId) -> bool {
        if self.checked_base.is_some_and(|base| base.contains(&id)) {
            return false;
        }
        self.checked.insert(id)
    }
}

#[cfg(test)]
#[test]
fn imported_static_dependency_checks_its_transitive_bodies_only() -> Result<(), String> {
    use lang_source::span::SourceFile;
    use lang_syntax::{
        lexer,
        parser::{self, FileKind},
    };

    let file = FileId(1);
    let source = SourceFile::from_bytes(file, "pkg/static.ril".into(), b"use std/bit_layout\n")
        .map_err(|error| error.message)?;
    let tokens = lexer::lex(&source).map_err(|error| error.message)?;
    let ast = parser::parse(&source, &tokens, FileKind::Module).map_err(|error| error.message)?;
    let module = lang_hir::File::new(source, FileKind::Module, ast, tokens);
    let hir = crate::lower(vec![module], file).map_err(|errors| format!("{errors:?}"))?;
    let root = hir
        .standard_layout()
        .map_err(|error| error.message)?
        .planner;
    let relevant = hir.reachable_stdlib_from([root]);
    let checked =
        check_static_dependency(hir, None, root).map_err(|errors| format!("{errors:?}"))?;
    assert!(checked.staging.checked_bodies.contains(&root));
    let mut dependency = false;
    for id in relevant {
        let def = checked.hir.definition(id);
        if def.kind == DefinitionKind::Function
            && id != root
            && let Some(item) = def.stmt
            && let lang_syntax::syntax::StmtKind::Function(declaration) = &checked
                .hir
                .file(def.name.span.file)
                .ast
                .stmt(item)
                .value
                .kind
            && declaration.is_meta
            && declaration.body.is_some()
        {
            dependency = true;
            assert!(
                checked.staging.checked_bodies.contains(&id),
                "{}",
                def.name.value
            );
        }
    }
    assert!(dependency);
    assert!(
        checked
            .hir
            .definitions()
            .any(|(id, def)| def.kind == DefinitionKind::Function
                && def.stmt.is_some()
                && !checked.callables.contains_key(&id))
    );
    Ok(())
}

#[cfg(test)]
#[test]
fn external_static_calls_check_the_body_of_a_signature_only_helper() -> Result<(), String> {
    use lang_source::{span::SourceFile, target::CompileTarget};
    use lang_syntax::{
        lexer,
        parser::{self, FileKind},
    };

    let source = SourceFile::from_bytes(
        FileId(1),
        "pkg/main.ril".into(),
        br#"
meta fn operand(value: int) -> !<(int, int), str> { Ok(value, 2) }
meta fn decode(value: int) -> !<int, str> {
    let (left, right) = ^operand(value)
    Ok(left + right)
}
pub meta fn answer(value: int) -> int {
    let Ok(result) = decode(value) else { return 0 }
    result
}
"#,
    )
    .map_err(|error| error.message)?;
    let tokens = lexer::lex(&source).map_err(|error| error.message)?;
    let ast = parser::parse(&source, &tokens, FileKind::Module).map_err(|error| error.message)?;
    let file = lang_hir::File::new(source, FileKind::Module, ast, tokens);
    let hir = crate::lower_for_target(vec![file], FileId(1), CompileTarget::Native)
        .map_err(|errors| format!("{errors:?}"))?;
    let mut program = crate::check(hir, None).map_err(|errors| format!("{errors:?}"))?;
    let lookup = |name: &str| {
        program
            .hir
            .definitions()
            .find(|(_, def)| def.name.span.file == FileId(1) && def.name.value == name)
            .map(|(id, _)| id)
            .ok_or_else(|| format!("missing {name}"))
    };
    let helper = lookup("operand")?;
    let entry = lookup("answer")?;
    // Recreate the staging tables left by a pruned embedded helper. Retain
    // the declared signature but discard the facts derived from its body.
    assert!(program.callables.contains_key(&helper));
    assert!(program.staging.checked_bodies.remove(&helper));
    program
        .packed_tuple_payloads
        .retain(|span| span.file != FileId(1));
    let caller = Span::new(FileId(1), 0, 0);
    let result = program
        .evaluate_meta_function(caller, entry, vec![Value::Int(40.into())])
        .map_err(|errors| format!("{errors:?}"))?;
    assert_eq!(result, Value::Int(42.into()));
    Ok(())
}

#[derive(Default)]
pub(super) struct CheckerStagingTables<'a> {
    /// The expansion arena is borrowed only for a template's static call.
    pub(super) observation_file: Option<&'a lang_hir::File>,
    pub(super) static_values: CowMap<'a, Span, Value>,
    pub(super) meta_calls: HashMap<Span, super::staging::MetaCall>,
    pub(super) static_folds: HashMap<Span, super::staging::StaticFold>,
    pub(super) static_type_checks: Vec<(Span, super::staging::StaticTypeCheck)>,
    pub(super) static_conditions: HashMap<Span, super::staging::StaticCondition>,
    pub(super) static_matches: HashMap<Span, super::staging::StaticMatch>,
    pub(super) static_mapped: HashMap<Span, super::staging::StaticMapped>,
    pub(super) concrete_mapped: HashMap<Span, Vec<Value>>,
    pub(super) concrete_mapped_records: HashMap<Span, Vec<(String, Value)>>,
    pub(super) static_dynamic_members: HashMap<Span, super::staging::StaticDynamicMember>,
    pub(super) concrete_dynamic_tags: HashMap<Span, String>,
    pub(super) concrete_dynamic_targets: HashMap<Span, DefinitionId>,
    pub(super) static_generic_wraps: HashMap<Span, super::staging::StaticGenericWrap>,
    pub(super) static_match_recurs: HashMap<Span, super::staging::StaticMatchRecur>,
    pub(super) meta_if_decisions: HashMap<Span, bool>,
    pub(super) meta_if_conflicts: HashSet<Span>,
    pub(super) meta_match_decisions: HashMap<Span, usize>,
    pub(super) meta_match_conflicts: HashSet<Span>,
    pub(super) meta_match_bindings: HashMap<Span, BTreeMap<DefinitionId, Ty>>,
    pub(super) unreachable_match_arms: Vec<Span>,
    pub(super) meta_parameters: CowSet<'a, DefinitionId>,
    pub(super) embedded_resources: HashMap<Span, (String, std::sync::Arc<[u8]>)>,
    pub(super) resource_dedup_sizes: BTreeMap<(String, String), usize>,
}

impl<'a> CheckerStagingTables<'a> {
    pub(super) fn record_meta_if(&mut self, span: Span, taken: bool) {
        if self.meta_if_conflicts.contains(&span) {
            return;
        }
        match self.meta_if_decisions.get(&span) {
            Some(&prev) if prev != taken => {
                self.meta_if_decisions.remove(&span);
                self.meta_if_conflicts.insert(span);
            }
            Some(_) => {}
            None => {
                self.meta_if_decisions.insert(span, taken);
            }
        }
    }

    pub(super) fn record_meta_match(&mut self, span: Span, index: usize) {
        if self.meta_match_conflicts.contains(&span) {
            return;
        }
        match self.meta_match_decisions.get(&span) {
            Some(&prev) if prev != index => {
                self.meta_match_decisions.remove(&span);
                self.meta_match_bindings.remove(&span);
                self.meta_match_conflicts.insert(span);
            }
            Some(_) => {}
            None => {
                self.meta_match_decisions.insert(span, index);
            }
        }
    }

    fn borrowed(src: &'a StagingTables) -> Self {
        Self {
            static_values: CowMap::borrowed(&src.static_values),
            meta_parameters: CowSet::borrowed(&src.meta_parameters),
            ..Self::default()
        }
    }

    fn into_owned(self) -> StagingTables {
        StagingTables {
            static_values: self.static_values.into_owned(),
            meta_calls: self.meta_calls,
            static_folds: self.static_folds,
            static_type_checks: self.static_type_checks,
            static_conditions: self.static_conditions,
            static_matches: self.static_matches,
            static_mapped: self.static_mapped,
            concrete_mapped: self.concrete_mapped,
            concrete_mapped_records: self.concrete_mapped_records,
            static_dynamic_members: self.static_dynamic_members,
            concrete_dynamic_tags: self.concrete_dynamic_tags,
            concrete_dynamic_targets: self.concrete_dynamic_targets,
            static_generic_wraps: self.static_generic_wraps,
            static_match_recurs: self.static_match_recurs,
            specialized_match_arms: HashMap::new(),
            meta_if_decisions: self.meta_if_decisions,
            meta_match_decisions: self.meta_match_decisions,
            meta_match_bindings: self.meta_match_bindings,
            unreachable_match_arms: self.unreachable_match_arms,
            static_generic_arguments: HashMap::new(),
            static_budget: 0,
            checked_bodies: HashSet::new(),
            meta_parameters: self.meta_parameters.into_owned(),
            embedded_resources: self.embedded_resources,
        }
    }
}

#[derive(Default)]
pub(super) struct CheckerProofTables<'a> {
    pub(super) execution: crate::execution::ExecutionFacts,
    pub(super) narrowings: CowMap<'a, Span, usize>,
    pub(super) narrow_drops: Vec<super::NarrowDrop>,
    pub(super) proved_ops: HashSet<Span>,
    pub(super) proved_small_shifts: HashSet<Span>,
    pub(super) proved_checked_ops: HashSet<Span>,
    pub(super) proved_conditions: HashMap<Span, bool>,
    pub(super) proved_terminating_loops: HashSet<Span>,
    pub(super) zero_jump_loops: HashSet<Span>,
    pub(super) recur_varying_outer: HashMap<Span, HashSet<Span>>,
    pub(super) drained_containers: HashMap<Span, Vec<Span>>,
    pub(super) drained_after_call: HashMap<Span, Vec<Span>>,
    pub(super) proved_terminating_fns: HashSet<DefinitionId>,
    pub(super) proved_type_acyclic_fns: HashSet<DefinitionId>,
    pub(super) exported_param_proofs: BTreeMap<DefinitionId, Vec<super::proofs::ExportProof>>,
    pub(super) exported_return_proofs: BTreeMap<DefinitionId, Vec<super::proofs::ExportProof>>,
    pub(super) exported_type_invariants: BTreeMap<DefinitionId, Vec<super::proofs::ExportProof>>,
    pub(super) disjoint_index_pairs: HashSet<(Span, Span)>,
    pub(super) via_non_shared_required: HashMap<DefinitionId, HashSet<DefinitionId>>,
    pub(super) expr_int_bounds: CowMap<'a, Span, (i128, i128)>,
    pub(super) param_int_bounds: CowMap<'a, DefinitionId, (i128, i128)>,
    pub(super) cast_relied_on_expected: HashSet<Span>,
    pub(super) redundant_loop_invariants: HashSet<Span>,
    pub(super) redundant_recur_measures: HashSet<Span>,
    pub(super) redundant_where_clauses: HashSet<Span>,
    pub(super) redundant_local_annotations: HashSet<Span>,
    pub(super) redundant_generic_args: HashSet<Span>,
    pub(super) redundant_closure_param_tys: HashSet<Span>,
    pub(super) redundant_private_postconditions: HashSet<Span>,
}

impl<'a> CheckerProofTables<'a> {
    fn borrowed(src: &'a ProofTables) -> Self {
        Self {
            narrowings: CowMap::borrowed(&src.narrowings),
            expr_int_bounds: CowMap::borrowed(&src.expr_int_bounds),
            param_int_bounds: CowMap::borrowed(&src.param_int_bounds),
            ..Self::default()
        }
    }

    fn into_owned(self) -> ProofTables {
        ProofTables {
            execution: self.execution,
            narrowings: self.narrowings.into_owned(),
            narrow_drops: self.narrow_drops,
            proved_ops: self.proved_ops,
            proved_small_shifts: self.proved_small_shifts,
            proved_checked_ops: self.proved_checked_ops,
            proved_conditions: self.proved_conditions,
            proved_terminating_loops: self.proved_terminating_loops,
            zero_jump_loops: self.zero_jump_loops,
            recur_varying_outer: self.recur_varying_outer,
            drained_containers: self.drained_containers,
            drained_after_call: self.drained_after_call,
            proved_terminating_fns: self.proved_terminating_fns,
            proved_type_acyclic_fns: self.proved_type_acyclic_fns,
            exported_param_proofs: self.exported_param_proofs,
            exported_return_proofs: self.exported_return_proofs,
            exported_type_invariants: self.exported_type_invariants,
            disjoint_index_pairs: self.disjoint_index_pairs,
            via_non_shared_required: self.via_non_shared_required,
            expr_int_bounds: self.expr_int_bounds.into_owned(),
            param_int_bounds: self.param_int_bounds.into_owned(),
            cast_relied_on_expected: self.cast_relied_on_expected,
            redundant_loop_invariants: self.redundant_loop_invariants,
            redundant_recur_measures: self.redundant_recur_measures,
            redundant_where_clauses: self.redundant_where_clauses,
            redundant_local_annotations: self.redundant_local_annotations,
            redundant_generic_args: self.redundant_generic_args,
            redundant_closure_param_tys: self.redundant_closure_param_tys,
            redundant_private_postconditions: self.redundant_private_postconditions,
        }
    }
}

#[derive(Default)]
pub(super) struct CheckerAdtTables<'a> {
    pub(super) nominal_layouts: CowMap<'a, DefinitionId, Ty>,
    pub(super) sum_variant_payloads: CowMap<'a, DefinitionId, BTreeMap<String, Vec<Ty>>>,
    pub(super) sum_variant_member_modes:
        CowMap<'a, DefinitionId, BTreeMap<String, Vec<MemberMode>>>,
    pub(super) gadt_sums: CowSet<'a, DefinitionId>,
    pub(super) sum_variant_indices: CowMap<'a, DefinitionId, BTreeMap<String, Vec<GenericValue>>>,
    pub(super) dependent_adts: CowSet<'a, DefinitionId>,
    pub(super) instantiated_nominal_layouts:
        CowMap<'a, DefinitionId, super::program::InstantiatedNominalLayouts>,
    pub(super) instantiated_sum_variants:
        CowMap<'a, DefinitionId, super::program::InstantiatedSumVariants>,
    pub(super) instantiated_sum_variant_modes:
        CowMap<'a, DefinitionId, super::program::InstantiatedSumVariantModes>,
    pub(super) resolved_sum_variants: HashMap<Span, (String, bool)>,
    pub(super) sum_must_consume: HashSet<DefinitionId>,
    pub(super) record_adts: CowSet<'a, DefinitionId>,
    pub(super) field_visibilities:
        CowMap<'a, DefinitionId, BTreeMap<String, syntax::RepVisibility>>,
    pub(super) layout_attrs: CowMap<'a, DefinitionId, crate::LayoutAttrs>,
    pub(super) portability_attrs: CowMap<'a, DefinitionId, crate::PortabilityAttrs>,
    pub(super) target_allowlists: HashMap<Span, Option<Vec<String>>>,
    pub(super) mutable_invariant_adts: HashSet<DefinitionId>,
}

impl<'a> CheckerAdtTables<'a> {
    fn borrowed(src: &'a AdtTables) -> Self {
        Self {
            nominal_layouts: CowMap::borrowed(&src.nominal_layouts),
            sum_variant_payloads: CowMap::borrowed(&src.sum_variant_payloads),
            sum_variant_member_modes: CowMap::borrowed(&src.sum_variant_member_modes),
            gadt_sums: CowSet::borrowed(&src.gadt_sums),
            sum_variant_indices: CowMap::borrowed(&src.sum_variant_indices),
            dependent_adts: CowSet::borrowed(&src.dependent_adts),
            instantiated_nominal_layouts: CowMap::borrowed(&src.instantiated_nominal_layouts),
            instantiated_sum_variants: CowMap::borrowed(&src.instantiated_sum_variants),
            instantiated_sum_variant_modes: CowMap::borrowed(&src.instantiated_sum_variant_modes),
            record_adts: CowSet::borrowed(&src.record_adts),
            field_visibilities: CowMap::borrowed(&src.field_visibilities),
            layout_attrs: CowMap::borrowed(&src.layout_attrs),
            portability_attrs: CowMap::borrowed(&src.portability_attrs),
            ..Self::default()
        }
    }

    fn into_owned(self) -> AdtTables {
        AdtTables {
            nominal_layouts: self.nominal_layouts.into_owned(),
            sum_variant_payloads: self.sum_variant_payloads.into_owned(),
            sum_variant_member_modes: self.sum_variant_member_modes.into_owned(),
            gadt_sums: self.gadt_sums.into_owned(),
            sum_variant_indices: self.sum_variant_indices.into_owned(),
            dependent_adts: self.dependent_adts.into_owned(),
            instantiated_nominal_layouts: self.instantiated_nominal_layouts.into_owned(),
            instantiated_sum_variants: self.instantiated_sum_variants.into_owned(),
            instantiated_sum_variant_modes: self.instantiated_sum_variant_modes.into_owned(),
            resolved_sum_variants: self.resolved_sum_variants,
            sum_must_consume: self.sum_must_consume,
            record_adts: self.record_adts.into_owned(),
            field_visibilities: self.field_visibilities.into_owned(),
            layout_attrs: self.layout_attrs.into_owned(),
            portability_attrs: self.portability_attrs.into_owned(),
            mutable_invariant_adts: self.mutable_invariant_adts,
            non_generic_known: HashSet::new(),
            non_generic_must_consume: HashSet::new(),
            non_generic_may_carry_result: HashSet::new(),
            non_generic_carries_callable: HashSet::new(),
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct RetParamOffset {
    pub(super) formal_idx: usize,
    pub(super) param_is_len: bool,
    pub(super) ret_is_len: bool,
    pub(super) ret_minus_param_ub: Option<i128>,
    pub(super) param_minus_ret_ub: Option<i128>,
}

#[derive(Clone, Debug, Default)]
pub(super) struct PrivateFnSummary {
    pub(super) ret_int_bounds: Option<(i128, i128)>,
    pub(super) ret_len_bounds: Option<(i128, i128)>,
    /// Immutable parameter relations between return value/length and parameter value/length.
    pub(super) ret_param_offsets: Vec<RetParamOffset>,
    /// `(formal_idx, PostLenEffect)` for exclusive `mut` collection params when safe.
    pub(super) mut_param_len_effects: Vec<(usize, super::proofs::PostLenEffect)>,
}

#[derive(Clone, Debug)]
pub(super) struct PrivateExitAccum {
    pub(super) saw_normal_exit: bool,
    pub(super) saw_recursion: bool,
    pub(super) ret_is_int: bool,
    pub(super) ret_has_len: bool,
    pub(super) ret_int_bounds: Option<(i128, i128)>,
    pub(super) ret_len_bounds: Option<(i128, i128)>,
    /// `(formal_idx, def_id, is_len)` for candidate scalar/len params.
    pub(super) scalar_params: Vec<(usize, DefinitionId, bool)>,
    /// Parallel to `scalar_params`: `Option<(Option<i128>, Option<i128>)>` (`ret - p <= hi`, `p - ret <= lo`).
    pub(super) param_offsets: Vec<Option<(Option<i128>, Option<i128>)>>,
    /// `(formal_idx, def_id)` for exclusive `mut` collection params eligible for len summary.
    pub(super) mut_coll_params: Vec<(usize, DefinitionId)>,
    /// Parallel to `mut_coll_params`: `Option<(Option<i128>, Option<i128>)>` (`len - pre_len` in `[lo, hi]`).
    pub(super) mut_len_deltas: Vec<Option<(Option<i128>, Option<i128>)>>,
}

#[derive(Clone)]
pub(super) struct DeferredWriteSite {
    pub(super) expr: syntax::ExprId,
    pub(super) file: FileId,
    pub(super) span: Span,
    pub(super) dbm: crate::narrowing::CowDbm,
}

#[derive(Clone)]
pub(super) struct DeferredContainer {
    pub(super) is_map: bool,
    pub(super) tainted: bool,
    pub(super) writes: Vec<DeferredWriteSite>,
}

#[derive(Default)]
pub(super) struct ProofScratch {
    pub(super) generic_inputs: HashMap<Span, Vec<super::staging::StaticBinding>>,
    pub(super) structural_literals: HashMap<DefinitionId, lang_syntax::syntax::ExprId>,
    pub(super) deferred_tuple_bindings:
        HashMap<DefinitionId, (lang_syntax::syntax::ExprId, crate::narrowing::Refinements)>,
    pub(super) detachable_bindings: HashSet<DefinitionId>,
    pub(super) recur_sct: HashMap<Span, RecurTerminationTrack>,
    pub(super) loop_breaks: HashMap<Span, super::sct::LoopBreakTrack>,
    pub(super) fn_sct_params: HashMap<DefinitionId, Vec<super::sct::FnSctParam>>,
    pub(super) fn_sct_edges: Vec<super::sct::FnSctEdge>,
    pub(super) fn_type_sct_edges: Vec<super::sct::FnSctEdge>,
    pub(super) fn_has_rank: HashSet<DefinitionId>,
    pub(super) fn_rank_invalid: HashSet<DefinitionId>,
    pub(super) lowered_proof_preds:
        HashMap<DefinitionId, Result<super::proofs::LoweredTypeFn, super::proofs::LowerError>>,
    pub(super) narrow_errors: HashMap<Span, (Code, Span)>,
    pub(super) pending_closure_param_proofs: Vec<PendingClosureParamProof>,
    pub(super) pending_closure_sct_safe: bool,
    pub(super) pending_closure_preserve_len_roots: Vec<DefinitionId>,
    pub(super) pending_handler_proofs: Option<PendingHandlerProofs>,
    pub(super) non_reentrant_leaf_cache: HashMap<DefinitionId, bool>,
    pub(super) private_fn_summaries: HashMap<DefinitionId, PrivateFnSummary>,
    pub(super) private_exit_accum: HashMap<DefinitionId, PrivateExitAccum>,
    pub(super) active_summary_fns: Vec<DefinitionId>,
    pub(super) deferred_containers: HashMap<DefinitionId, DeferredContainer>,
}

pub(super) enum PendingInferCheck {
    EmptyArray {
        elem: Ty,
        span: Span,
    },
    EmptyMap {
        key: Ty,
        val: Ty,
        span: Span,
    },
    MapKey {
        env: Box<Env>,
        key: Ty,
        span: Span,
    },
    FloatLiteral {
        ty: Ty,
        literal: syntax::Literal,
        generics: Arc<crate::env::GenericEnv>,
        span: Span,
    },
    NominalGeneric {
        ty: Ty,
        param_name: String,
        span: Span,
    },
}

pub(super) struct Checker<'a> {
    pub(super) hir: &'a Program,
    pub(super) diagnostics: Vec<Diagnostic>,
    pub(super) types: CowMap<'a, Span, Ty>,
    pub(super) generic_arguments: CowMap<'a, Span, HashMap<DefinitionId, GenericValue>>,
    pub(super) bindings: CowMap<'a, DefinitionId, Ty>,
    pub(super) callables: CowBTreeMap<'a, DefinitionId, Arc<Callable>>,
    pub(super) navigation_values: CowMap<'a, Span, Ty>,
    pub(super) accessor_flattens: CowMap<'a, Span, Vec<bool>>,
    pub(super) propagation_inputs: HashMap<Span, Ty>,
    pub(super) subset_tags: HashMap<Span, Vec<String>>,
    pub(super) subset_types: HashMap<Span, Ty>,
    pub(super) tuple_payloads: CowMap<'a, Span, usize>,
    pub(super) packed_tuple_payloads: CowSet<'a, Span>,
    pub(super) packed_tuple_patterns: CowSet<'a, Span>,
    pub(super) rest_pattern_skipped: CowMap<'a, Span, Vec<Ty>>,
    pub(super) receptions: HashMap<Span, Vec<super::reception::Adjustment>>,
    pub(super) via_callable_coercions: HashMap<Span, Vec<Mode>>,
    pub(super) callable_expectations: HashMap<Span, Ty>,
    pub(super) named_call_arguments: HashMap<Span, Vec<Option<lang_syntax::syntax::ExprId>>>,
    pub(super) slice_view_coercions: HashMap<Span, super::SliceViewKind>,
    pub(super) closure_consumed_linear: HashMap<Span, Vec<DefinitionId>>,
    pub(super) defer_targets: HashMap<Span, DefinitionId>,
    pub(super) hole_infos: HashMap<Span, super::HoleTypeInfo>,
    pub(super) inspection_scopes: HashMap<Span, ScopeId>,
    pub(super) staging: CheckerStagingTables<'a>,
    pub(super) proofs: CheckerProofTables<'a>,
    pub(super) effects: EffectTables,
    pub(super) adts: CheckerAdtTables<'a>,
    pub(super) imported: Cow<'a, ImportedTables>,
    pub(super) infer: InferState,
    pub(super) locals: LocalAuthoritySets,
    pub(super) guards: RecursionGuards<'a>,
    pub(super) proof_scratch: ProofScratch,
    pub(super) implicit_exits: Vec<ImplicitExits>,
    pub(super) key_parameters: HashSet<DefinitionId>,
    pub(super) arithmetic_parameters: HashSet<DefinitionId>,
    pub(super) generic_argument_sites: BTreeMap<DefinitionId, Vec<(Span, Ty)>>,
    pub(super) pending_clone_checks: Vec<(Env, Ty, Span)>,
    pub(super) pending_infer_checks: Vec<PendingInferCheck>,
    pub(super) reachable_stdlib: Option<HashSet<DefinitionId>>,
    pub(super) interrupt_fns: BTreeMap<DefinitionId, String>,
    pub(super) interrupt_symbols: HashSet<String>,
    pub(super) static_init_defs: HashMap<DefinitionId, bool>,
    pub(super) static_init_constants: HashSet<DefinitionId>,
    pub(super) allowed_static_init_expr: Option<(FileId, syntax::ExprId)>,
    pub(super) allowed_static_init_const: Option<DefinitionId>,
    pub(super) allowed_with_call_expr: Option<(FileId, syntax::ExprId)>,
    pub(super) with_fn_body_check: Option<(DefinitionId, Span, Vec<String>, Vec<DefinitionId>)>,
    pub(super) sealed_type_match_hit: bool,
    pub(super) budget: u64,
}

#[derive(Default)]
pub(super) struct ImplicitExits {
    pub(super) returns: Vec<(Span, Ty)>,
    pub(super) errors: Vec<Ty>,
    pub(super) none: bool,
}

impl<'a> Checker<'a> {
    pub(super) fn new(hir: &'a Program, budget: Option<u64>, imported: ImportedTables) -> Self {
        Self {
            hir,
            diagnostics: Vec::new(),
            types: CowMap::new(),
            generic_arguments: CowMap::new(),
            key_parameters: imported.key_parameters.clone(),
            arithmetic_parameters: imported.arithmetic_parameters.clone(),
            generic_argument_sites: BTreeMap::new(),
            bindings: CowMap::new(),
            callables: CowBTreeMap::new(),
            navigation_values: CowMap::new(),
            accessor_flattens: CowMap::new(),
            propagation_inputs: HashMap::new(),
            subset_tags: HashMap::new(),
            subset_types: HashMap::new(),
            tuple_payloads: CowMap::new(),
            packed_tuple_payloads: CowSet::new(),
            packed_tuple_patterns: CowSet::new(),
            rest_pattern_skipped: CowMap::new(),
            receptions: HashMap::new(),
            via_callable_coercions: HashMap::new(),
            callable_expectations: HashMap::new(),
            named_call_arguments: HashMap::new(),
            slice_view_coercions: HashMap::new(),
            closure_consumed_linear: HashMap::new(),
            defer_targets: HashMap::new(),
            hole_infos: HashMap::new(),
            inspection_scopes: HashMap::new(),
            staging: CheckerStagingTables::default(),
            proofs: CheckerProofTables::default(),
            effects: EffectTables::default(),
            adts: CheckerAdtTables::default(),
            imported: Cow::Owned(imported),
            infer: InferState::default(),
            locals: LocalAuthoritySets::default(),
            guards: RecursionGuards::default(),
            proof_scratch: ProofScratch::default(),
            implicit_exits: Vec::new(),
            pending_clone_checks: Vec::new(),
            pending_infer_checks: Vec::new(),
            reachable_stdlib: None,
            interrupt_fns: BTreeMap::new(),
            interrupt_symbols: HashSet::new(),
            static_init_defs: HashMap::new(),
            static_init_constants: HashSet::new(),
            allowed_static_init_expr: None,
            allowed_static_init_const: None,
            allowed_with_call_expr: None,
            with_fn_body_check: None,
            sealed_type_match_hit: false,
            budget: budget.unwrap_or(DEFAULT_BUDGET),
        }
    }

    pub(super) fn type_eval_depth_limit(&self) -> u64 {
        self.budget.min(MAX_TYPE_EVAL_DEPTH)
    }

    pub(super) fn type_stack_exceeded(&self) -> bool {
        u64::try_from(self.guards.stack.len()).unwrap_or(u64::MAX) >= self.type_eval_depth_limit()
    }

    /// Orders non-`meta` top-level `fn` statements in a file so private callees are checked
    /// before their callers (keeping all non-function and `meta fn` statements at their exact slots).
    pub(super) fn order_top_level_items_for_summaries(
        &self,
        file: FileId,
        items: &[syntax::StmtId],
    ) -> Vec<syntax::StmtId> {
        let ast = self.ast(file);
        let mut fn_slots: Vec<usize> = Vec::new();
        let mut fn_defs: Vec<(syntax::StmtId, DefinitionId, bool)> = Vec::new();
        let mut def_to_local_idx: HashMap<DefinitionId, usize> = HashMap::new();
        for (slot, &stmt_id) in items.iter().enumerate() {
            let stmt = ast.stmt(stmt_id);
            if let StmtKind::Function(fun) = &stmt.value.kind
                && !fun.is_meta
                && fun.body.is_some()
                && let Some(def_id) = self.resolve(fun.name.span)
            {
                let local_idx = fn_defs.len();
                let is_private = stmt.value.visibility == syntax::Visibility::Private;
                fn_slots.push(slot);
                fn_defs.push((stmt_id, def_id, is_private));
                def_to_local_idx.insert(def_id, local_idx);
            }
        }
        if fn_defs.len() < 2 {
            return items.to_vec();
        }
        let n = fn_defs.len();
        let mut deps: Vec<Vec<usize>> = vec![Vec::new(); n];
        for (i, &(stmt_id, _, _)) in fn_defs.iter().enumerate() {
            let StmtKind::Function(fun) = &ast.stmt(stmt_id).value.kind else {
                continue;
            };
            if let Some(body) = fun.body {
                let body_span = ast.expr(body).span;
                for (_, rid) in self.hir.references_within(body_span) {
                    if let Some(&callee_idx) = def_to_local_idx.get(&rid)
                        && callee_idx != i
                        && fn_defs.get(callee_idx).is_some_and(|t| t.2)
                        && let Some(row) = deps.get_mut(i)
                        && !row.contains(&callee_idx)
                    {
                        row.push(callee_idx);
                    }
                }
            }
        }
        // Post-order DFS placing private callees before their callers, preserving original order on ties/cycles.
        let mut state = vec![0u8; n];
        let mut ordered_indices = Vec::with_capacity(n);
        fn visit(u: usize, deps: &[Vec<usize>], state: &mut [u8], out: &mut Vec<usize>) {
            if state.get(u).copied().unwrap_or(2) != 0 {
                return;
            }
            if let Some(s) = state.get_mut(u) {
                *s = 1;
            }
            if let Some(edges) = deps.get(u) {
                for &v in edges {
                    visit(v, deps, state, out);
                }
            }
            if let Some(s) = state.get_mut(u) {
                *s = 2;
            }
            out.push(u);
        }
        // Visit private functions first so private helpers are summarized before public callers.
        for i in 0..n {
            if fn_defs.get(i).is_some_and(|t| t.2) {
                visit(i, &deps, &mut state, &mut ordered_indices);
            }
        }
        for i in 0..n {
            visit(i, &deps, &mut state, &mut ordered_indices);
        }
        let mut result = items.to_vec();
        for (&slot, &fn_idx) in fn_slots.iter().zip(&ordered_indices) {
            if let (Some(dst), Some(&(stmt_id, _, _))) = (result.get_mut(slot), fn_defs.get(fn_idx))
            {
                *dst = stmt_id;
            }
        }
        result
    }

    pub(super) fn contains_infer(&self, ty: &Ty) -> bool {
        let norm = self.normalize_cow(ty);
        any_ty(&norm, &mut |part| matches!(part, Ty::Infer(_)))
    }

    pub(super) fn drain_pending_infer_checks(&mut self, start: usize) {
        let checks: Vec<_> = self.pending_infer_checks.drain(start..).collect();
        // Pass 1: default unresolved deferred float literals to `f64` BEFORE checking
        // `EmptyArray`/`EmptyMap`/`MapKey`/`NominalGeneric`, and validate `f32` range overflow (`E0326`).
        for check in &checks {
            if let PendingInferCheck::FloatLiteral {
                ty,
                literal,
                generics,
                span,
            } = check
            {
                let mut norm = self.normalize(ty);
                if let Ty::Infer(id) = norm
                    && self.infer.float_infers.contains(&id)
                {
                    self.bind_variable(id, &Ty::F64);
                    norm = Ty::F64;
                }
                let base = norm.erased_base();
                let needs_f32_check = base == Ty::F32
                    || (matches!(base, Ty::Param(_))
                        && self.float_scalar_includes_f32_in(generics, &base));
                if needs_f32_check
                    && matches!(
                        crate::value::literal_f32(literal),
                        Err(crate::LiteralError::Overflow)
                    )
                {
                    self.error(
                        Code::E0326,
                        *span,
                        "floating literal is outside the finite f32 range",
                    );
                }
            }
        }
        // Pass 2: validate remaining deferred inference checks.
        for check in checks {
            match check {
                PendingInferCheck::FloatLiteral { .. } => {}
                PendingInferCheck::EmptyArray { elem, span } => {
                    if self.contains_infer(&elem) {
                        self.error(
                            Code::E0344,
                            span,
                            "empty array requires an expected element type",
                        );
                    }
                }
                PendingInferCheck::EmptyMap { key, val, span } => {
                    if self.contains_infer(&key) || self.contains_infer(&val) {
                        self.error(
                            Code::E0344,
                            span,
                            "empty map requires expected key and value types",
                        );
                    }
                }
                PendingInferCheck::MapKey { env, key, span } => {
                    let norm_k = self.normalize(&key);
                    if !self.contains_infer(&norm_k) && !self.eligible_key(&env, &norm_k) {
                        self.error(Code::E0328, span, "invalid map key type");
                    }
                }
                PendingInferCheck::NominalGeneric {
                    ty,
                    param_name,
                    span,
                } => {
                    if self.contains_infer(&ty) {
                        self.error(
                            Code::E0344,
                            span,
                            format!("could not infer generic parameter {param_name}"),
                        );
                    }
                }
            }
        }
    }

    pub(super) fn field_visibility(
        &self,
        def_id: DefinitionId,
        field: &str,
    ) -> syntax::RepVisibility {
        if let Some(vis) = self
            .adts
            .field_visibilities
            .get(&def_id)
            .and_then(|map| map.get(field).copied())
        {
            return vis;
        }
        // Fallback to AST declaration if type declaration hasn't been visited yet.
        let def = self.hir.definition(def_id);
        let Some(stmt) = def.stmt else {
            return syntax::RepVisibility::Transparent;
        };
        let ast = self.ast(def.name.span.file);
        if let StmtKind::Type(decl) = &ast.stmt(stmt).value.kind
            && let syntax::TypeDefinition::Data(ty_id) = decl.definition
        {
            let inner = match &ast.ty(ty_id).value {
                syntax::Type::Refined(Some(b), _) => *b,
                _ => ty_id,
            };
            if let syntax::Type::Record { fields, .. } = &ast.ty(inner).value
                && let Some(f) = fields.iter().find(|f| f.name.value == field)
            {
                return f.visibility;
            }
        }
        syntax::RepVisibility::Transparent
    }

    pub(super) fn is_field_accessible_in(
        &self,
        adt: &super::Adt,
        field: &str,
        scope: ScopeId,
    ) -> bool {
        if !adt.is_payload_accessible_in(self.hir, scope) {
            return false;
        }
        match self.field_visibility(adt.definition, field) {
            syntax::RepVisibility::Transparent => true,
            syntax::RepVisibility::Package => self.hir.same_package(adt.defining_scope, scope),
            syntax::RepVisibility::Sub => self.hir.is_same_or_ancestor(adt.defining_scope, scope),
        }
    }

    pub(super) fn is_fully_accessible_in(&self, adt: &super::Adt, scope: ScopeId) -> bool {
        if !adt.is_payload_accessible_in(self.hir, scope) {
            return false;
        }
        if self
            .imported
            .type_meta
            .get(&adt.definition)
            .is_some_and(|meta| meta.has_sealed_fields)
        {
            return false;
        }
        if let Some(fields) = self.adts.field_visibilities.get(&adt.definition) {
            for &vis in fields.values() {
                let visible = match vis {
                    syntax::RepVisibility::Transparent => true,
                    syntax::RepVisibility::Package => {
                        self.hir.same_package(adt.defining_scope, scope)
                    }
                    syntax::RepVisibility::Sub => {
                        self.hir.is_same_or_ancestor(adt.defining_scope, scope)
                    }
                };
                if !visible {
                    return false;
                }
            }
            return true;
        }
        // Fallback to AST declaration if type declaration hasn't been visited yet.
        let def = self.hir.definition(adt.definition);
        let Some(stmt) = def.stmt else {
            return true;
        };
        let ast = self.ast(def.name.span.file);
        if let StmtKind::Type(decl) = &ast.stmt(stmt).value.kind
            && let syntax::TypeDefinition::Data(ty_id) = decl.definition
        {
            let inner = match &ast.ty(ty_id).value {
                syntax::Type::Refined(Some(b), _) => *b,
                _ => ty_id,
            };
            if let syntax::Type::Record { fields, .. } = &ast.ty(inner).value {
                for f in fields {
                    let visible = match f.visibility {
                        syntax::RepVisibility::Transparent => true,
                        syntax::RepVisibility::Package => {
                            self.hir.same_package(adt.defining_scope, scope)
                        }
                        syntax::RepVisibility::Sub => {
                            self.hir.is_same_or_ancestor(adt.defining_scope, scope)
                        }
                    };
                    if !visible {
                        return false;
                    }
                }
            }
        }
        true
    }

    pub(super) fn for_static_evaluation(program: &'a TypedProgram) -> Self {
        Self {
            hir: &program.hir,
            diagnostics: Vec::new(),
            types: CowMap::borrowed(&program.types),
            generic_arguments: CowMap::borrowed(&program.staging.static_generic_arguments),
            key_parameters: HashSet::new(),
            arithmetic_parameters: HashSet::new(),
            generic_argument_sites: BTreeMap::new(),
            bindings: CowMap::borrowed(&program.bindings),
            callables: CowBTreeMap::borrowed(&program.callables),
            navigation_values: CowMap::borrowed(&program.navigation_values),
            accessor_flattens: CowMap::borrowed(&program.accessor_flattens),
            propagation_inputs: HashMap::new(),
            subset_tags: HashMap::new(),
            subset_types: HashMap::new(),
            tuple_payloads: CowMap::borrowed(&program.tuple_payloads),
            packed_tuple_payloads: CowSet::borrowed(&program.packed_tuple_payloads),
            packed_tuple_patterns: CowSet::borrowed(&program.packed_tuple_patterns),
            rest_pattern_skipped: CowMap::borrowed(&program.rest_pattern_skipped),
            receptions: HashMap::new(),
            via_callable_coercions: HashMap::new(),
            callable_expectations: HashMap::new(),
            named_call_arguments: HashMap::new(),
            slice_view_coercions: HashMap::new(),
            closure_consumed_linear: HashMap::new(),
            defer_targets: HashMap::new(),
            hole_infos: HashMap::new(),
            inspection_scopes: HashMap::new(),
            staging: CheckerStagingTables::borrowed(&program.staging),
            proofs: CheckerProofTables::borrowed(&program.proofs),
            effects: EffectTables::default(),
            adts: CheckerAdtTables::borrowed(&program.adts),
            imported: Cow::Borrowed(&program.imported),
            infer: InferState::default(),
            locals: LocalAuthoritySets::default(),
            guards: RecursionGuards::for_static_evaluation(&program.staging.checked_bodies),
            proof_scratch: ProofScratch::default(),
            implicit_exits: Vec::new(),
            pending_clone_checks: Vec::new(),
            pending_infer_checks: Vec::new(),
            reachable_stdlib: None,
            interrupt_fns: BTreeMap::new(),
            interrupt_symbols: HashSet::new(),
            static_init_defs: HashMap::new(),
            static_init_constants: HashSet::new(),
            allowed_static_init_expr: None,
            allowed_static_init_const: None,
            allowed_with_call_expr: None,
            with_fn_body_check: None,
            sealed_type_match_hit: false,
            budget: program.staging.static_budget,
        }
    }

    pub(super) fn ast(&self, file: FileId) -> &'a Ast {
        &self.hir.file(file).ast
    }

    pub(crate) fn is_static_init_def(&mut self, def_id: DefinitionId) -> bool {
        if let Some(&cached) = self.static_init_defs.get(&def_id) {
            return cached;
        }
        let def = self.hir.definition(def_id);
        let mut found = false;
        if let Some(stmt_id) = def.stmt {
            let file = def.name.span.file;
            let scope = def.scope;
            let attrs = self.ast(file).stmt(stmt_id).value.attrs.clone();
            if !attrs.is_empty() {
                let attr_env = Env::new(file, scope);
                for expr in attrs {
                    if let Some((ty, _)) = self.metadata(&attr_env, expr)
                        && let Ty::Adt(adt) = self.normalize(&ty)
                        && self.hir.std_type(adt.definition)
                            == Some(lang_hir::StdType::MetaStaticInit)
                    {
                        found = true;
                        break;
                    }
                }
            }
        }
        self.static_init_defs.insert(def_id, found);
        found
    }

    pub(super) fn error(&mut self, code: Code, span: Span, message: impl Into<String>) {
        self.error_diag(Diagnostic::error(code, span, message));
    }

    pub(super) fn error_diag(&mut self, diagnostic: Diagnostic) {
        if !self.diagnostics.iter().any(|existing| {
            existing.code == diagnostic.code && existing.primary == diagnostic.primary
        }) {
            self.diagnostics.push(diagnostic);
        }
    }

    pub(super) fn resolve(&self, span: Span) -> Option<DefinitionId> {
        self.hir.resolve(span).and_then(Resolution::definition)
    }

    pub(super) fn exposes_type(
        &self,
        ty: &Ty,
        mut confined: impl FnMut(DefinitionId) -> bool,
    ) -> bool {
        let norm = self.normalize_cow(ty);
        any_ty(
            &norm,
            &mut |part| matches!(part, Ty::Adt(adt) if confined(adt.definition)),
        )
    }

    pub(super) fn closure_exits(&mut self, index: usize) -> &mut ImplicitExits {
        self.implicit_exits
            .get_mut(index)
            .unwrap_or_else(|| lang_source::ice!("missing inference state for the current closure"))
    }

    pub(super) fn fresh(&mut self) -> Ty {
        let id = self.infer.next_infer;
        self.infer.next_infer += 1;
        Ty::Infer(id)
    }

    pub(super) fn fresh_float(&mut self) -> Ty {
        let id = self.infer.next_infer;
        self.infer.next_infer += 1;
        self.infer.float_infers.insert(id);
        Ty::Infer(id)
    }

    pub(super) fn is_float_infer(&self, id: u32) -> bool {
        self.infer.float_infers.contains(&id)
    }

    pub(super) fn resolve_float_infer_target(&self, env: &Env, ty: &Ty) -> Option<Ty> {
        let norm = self.normalize(ty);
        match &norm {
            Ty::F32 | Ty::F64 | Ty::Unknown | Ty::Never => Some(norm),
            Ty::Infer(_) => Some(norm),
            Ty::Refined(base, _) => self.resolve_float_infer_target(env, base),
            Ty::Literal(Value::F32(_)) => Some(Ty::F32),
            Ty::Literal(Value::F64(_)) => Some(Ty::F64),
            Ty::Param(_) if self.is_float_scalar_in(&env.generics, &norm) => Some(norm),
            _ => None,
        }
    }

    pub(super) fn register_deferred_container(&mut self, id: DefinitionId, is_map: bool) {
        self.proof_scratch.deferred_containers.insert(
            id,
            DeferredContainer {
                is_map,
                tainted: false,
                writes: Vec::new(),
            },
        );
    }

    pub(super) fn record_deferred_container_write(
        &mut self,
        env: &Env,
        container_id: DefinitionId,
        val_expr: syntax::ExprId,
    ) {
        if env.flags.shadow {
            return;
        }
        let span = self.ast(env.ctx.file).expr(val_expr).span;
        if let Some(entry) = self
            .proof_scratch
            .deferred_containers
            .get_mut(&container_id)
        {
            if entry.tainted {
                return;
            }
            if entry.writes.len() >= 32 {
                entry.tainted = true;
                entry.writes.clear();
                return;
            }
            entry.writes.push(DeferredWriteSite {
                expr: val_expr,
                file: env.ctx.file,
                span,
                dbm: env.flow.refinements.dbm.clone(),
            });
        }
    }

    pub(super) fn taint_deferred_container(&mut self, container_id: DefinitionId) {
        if let Some(entry) = self
            .proof_scratch
            .deferred_containers
            .get_mut(&container_id)
        {
            entry.tainted = true;
            entry.writes.clear();
        }
    }

    fn refinement_is_context_independent(&self, ty: &Ty) -> bool {
        match self.normalize(ty) {
            Ty::Literal(_) => true,
            Ty::Refined(base, refs) => {
                self.refinement_is_context_independent(&base)
                    && refs.iter().all(|r| match r {
                        crate::TypeRefinement::IntRange { lo, hi, .. } => {
                            lo.as_ref()
                                .is_none_or(|b| matches!(b, crate::BoundExpr::Const(_)))
                                && hi
                                    .as_ref()
                                    .is_none_or(|b| matches!(b, crate::BoundExpr::Const(_)))
                        }
                        crate::TypeRefinement::FloatRange { lo, hi, .. } => {
                            lo.as_ref()
                                .is_none_or(|b| matches!(b, crate::FloatBound::Const(_)))
                                && hi
                                    .as_ref()
                                    .is_none_or(|b| matches!(b, crate::FloatBound::Const(_)))
                        }
                        crate::TypeRefinement::ValueUnion(ms) => ms.iter().all(|m| match m {
                            crate::ValueUnionMember::Literal(_) => true,
                            crate::ValueUnionMember::IntRange { lo, hi, .. } => {
                                lo.as_ref()
                                    .is_none_or(|b| matches!(b, crate::BoundExpr::Const(_)))
                                    && hi
                                        .as_ref()
                                        .is_none_or(|b| matches!(b, crate::BoundExpr::Const(_)))
                            }
                        }),
                        crate::TypeRefinement::NamedGuard { value_args, .. } => {
                            value_args.is_empty()
                        }
                        _ => false,
                    })
            }
            _ => !Self::ty_contains_refinement(ty),
        }
    }

    pub(super) fn try_promote_deferred_container(
        &mut self,
        env: &Env,
        local_id: DefinitionId,
        actual: &Ty,
        expected: &Ty,
    ) -> Option<Ty> {
        if env.flags.shadow || env.flags.in_live_arg {
            return None;
        }
        let entry = self
            .proof_scratch
            .deferred_containers
            .get(&local_id)?
            .clone();
        if entry.tainted {
            return None;
        }
        let norm_actual = self.normalize(actual);
        let norm_expected = self.normalize(expected);
        let exp_base = match &norm_expected {
            Ty::Refined(b, _) => self.normalize(b),
            other => other.clone(),
        };
        let (exp_elem, promoted_ty) = match (&norm_actual, &exp_base) {
            (Ty::Array(am), Ty::Array(em))
                if !entry.is_map
                    && am.mode == crate::MemberMode::PLAIN
                    && em.mode == crate::MemberMode::PLAIN
                    && !Self::ty_contains_refinement(&am.ty)
                    && Self::ty_contains_refinement(&em.ty)
                    && self.normalize(&am.ty) == self.normalize(&em.ty).erased_base() =>
            {
                (em.ty.clone(), Ty::Array(em.clone()))
            }
            (Ty::Map(ak, am), Ty::Map(ek, em))
                if entry.is_map
                    && am.mode == crate::MemberMode::PLAIN
                    && em.mode == crate::MemberMode::PLAIN
                    && !Self::ty_contains_refinement(&am.ty)
                    && Self::ty_contains_refinement(&em.ty)
                    && self.normalize(&am.ty) == self.normalize(&em.ty).erased_base()
                    && self.normalize(ak) == self.normalize(ek) =>
            {
                (em.ty.clone(), Ty::Map(ek.clone(), em.clone()))
            }
            _ => return None,
        };
        if !self.refinement_is_context_independent(&exp_elem) {
            return None;
        }
        let diag_mark = self.diagnostics.len();
        for w in &entry.writes {
            let mut w_env = env.clone();
            w_env.ctx.file = w.file;
            w_env.flow.refinements.dbm = w.dbm.clone();
            self.verify_ty_refinements(
                &mut w_env,
                w.expr,
                &exp_elem,
                w.span,
                "deferred element does not satisfy refined type",
            );
            if self.diagnostics.len() > diag_mark {
                self.diagnostics.truncate(diag_mark);
                return None;
            }
        }
        Some(promoted_ty)
    }

    pub(super) fn fresh_effect(&mut self) -> usize {
        let id = self.infer.effect_infers.len();
        self.infer.effect_infers.push(super::EffectRow::default());
        id
    }

    pub(super) fn normalize_effect_row(&self, row: &super::EffectRow) -> super::EffectRow {
        let mut out = super::EffectRow {
            concrete: row.concrete.clone(),
            vars: row.vars.clone(),
            infers: Vec::new(),
            open: row.open,
        };
        let mut stack = row.infers.clone();
        let mut seen = HashSet::new();
        while let Some(id) = stack.pop() {
            if !seen.insert(id) {
                continue;
            }
            if let Some(bound) = self.infer.effect_infers.get(id) {
                for eff in &bound.concrete {
                    if !out.concrete.contains(eff) {
                        out.concrete.push(eff.clone());
                    }
                }
                for &v in &bound.vars {
                    if !out.vars.contains(&v) {
                        out.vars.push(v);
                    }
                }
                for &nested in &bound.infers {
                    stack.push(nested);
                }
                out.open |= bound.open;
            }
        }
        out.concrete.sort();
        out.vars.sort();
        out
    }

    pub(super) fn effect_label_has_ctl(&self, effect: &str) -> bool {
        if effect == "io" {
            return false;
        }
        let def = self
            .effects
            .effect_instances
            .get(effect)
            .map(|inst| inst.definition)
            .or_else(|| self.hir.effect_by_label(effect));
        def.is_some_and(|id| self.hir.effect_has_ctl(id))
    }

    pub(super) fn normalize_cow<'b>(&self, ty: &'b Ty) -> Cow<'b, Ty> {
        if self.infer.substitutions.is_empty() {
            return Cow::Borrowed(ty);
        }
        if let Ty::Infer(var) = ty
            && let Some(replace) = self.infer.substitutions.get(var)
        {
            return Cow::Owned(self.normalize(replace));
        }
        match try_transform(ty, &mut |part| match part {
            Ty::Infer(var) if self.infer.substitutions.contains_key(var) => {
                Some(self.normalize(part))
            }
            _ => None,
        }) {
            Some(changed) => Cow::Owned(changed),
            None => Cow::Borrowed(ty),
        }
    }

    pub(super) fn normalize(&self, ty: &Ty) -> Ty {
        self.normalize_cow(ty).into_owned()
    }

    pub(super) fn finalize(&self, ty: &Ty) -> Ty {
        if let Ty::Infer(var) = ty {
            if let Some(replace) = self.infer.substitutions.get(var) {
                return self.finalize(replace);
            }
            if self.infer.float_infers.contains(var) {
                return Ty::F64;
            }
        }
        transform(ty, &mut |ty| match ty {
            Ty::Infer(var) if self.infer.substitutions.contains_key(var) => Some(self.finalize(ty)),
            Ty::Infer(var) if self.infer.float_infers.contains(var) => Some(Ty::F64),
            Ty::Callable(call) if !call.effect_infers.is_empty() => {
                let row = self.normalize_effect_row(&super::EffectRow {
                    concrete: call.effects.clone(),
                    vars: call.effect_vars.clone(),
                    infers: call.effect_infers.clone(),
                    open: call.open_effects,
                });
                Some(Ty::Callable(Arc::new(Callable {
                    parameters: call
                        .parameters
                        .iter()
                        .map(|p| Parameter {
                            ty: self.finalize(&p.ty),
                            ..p.clone()
                        })
                        .collect(),
                    result: self.finalize(&call.result),
                    effects: row.concrete,
                    effect_vars: row.vars,
                    effect_infers: Vec::new(),
                    open_effects: row.open,
                    ..(**call).clone()
                })))
            }
            Ty::Adt(adt)
                if adt
                    .arguments
                    .iter()
                    .any(|a| matches!(a, GenericValue::Effects(r) if !r.infers.is_empty())) =>
            {
                Some(Ty::Adt(Arc::new(super::Adt {
                    arguments: adt
                        .arguments
                        .iter()
                        .map(|arg| match arg {
                            GenericValue::Type(t) => GenericValue::Type(self.finalize(t)),
                            GenericValue::Effects(r) => {
                                GenericValue::Effects(self.normalize_effect_row(r))
                            }
                            other => other.clone(),
                        })
                        .collect(),
                    ..(**adt).clone()
                })))
            }
            _ => None,
        })
    }

    pub(super) fn value_as_slot(value: &Value) -> Option<bool> {
        match value {
            Value::Tag(tag, args) if args.is_empty() => match tag.as_str() {
                "Let" => Some(false),
                "Var" => Some(true),
                _ => None,
            },
            _ => None,
        }
    }

    pub(super) fn value_as_access(value: &Value) -> Option<Mode> {
        match value {
            Value::Tag(tag, args) if args.is_empty() => match tag.as_str() {
                "Immutable" => Some(Mode::Plain),
                "Ref" => Some(Mode::Ref),
                "Mut" => Some(Mode::Mut),
                "SharedMut" => Some(Mode::Shared),
                _ => None,
            },
            _ => None,
        }
    }

    /// If `ty_id` is a bare `Type::Named(path)` resolving to a compile-time `Constant` (`meta let`),
    /// returns `(def_id, path.span)`.
    pub(crate) fn constant_in_type_arg(
        &self,
        file: FileId,
        ty_id: syntax::TypeId,
    ) -> Option<(DefinitionId, Span)> {
        if let syntax::Type::Named(path) = &self.ast(file).ty(ty_id).value
            && path.segments.iter().all(|s| s.arguments.is_empty())
            && let Some(id) = self.resolve(path.span)
            && self.hir.definition(id).kind == DefinitionKind::Constant
        {
            return Some((id, path.span));
        }
        None
    }

    /// Evaluates a `DefinitionKind::Constant` to its `Value`, forcing its declaration check if needed.
    pub(crate) fn eval_constant_def(
        &mut self,
        env: &mut Env,
        id: DefinitionId,
        span: Span,
    ) -> Option<Value> {
        if let Some(val) = self.static_constant_value(id) {
            return Some(val.clone());
        }
        let _ = self.def_type(env, id, span, None, false);
        if let Some(val) = self.static_constant_value(id) {
            return Some(val.clone());
        }
        let def = self.hir.definition(id);
        let stmt = def.stmt?;
        let mut local = Env::new(def.name.span.file, def.scope);
        local.ctx.phase = Phase::MetaValue;
        match &self.ast(local.ctx.file).stmt(stmt).value.kind {
            StmtKind::Binding(binding) => {
                let expr = binding.value?;
                self.eval_root(&local, expr, true)
            }
            _ => None,
        }
    }

    pub(super) fn resolve_mode_path_value(&self, env: &Env, path: &syntax::Path) -> Option<Value> {
        let id = self.resolve(path.span)?;
        if let Some(GenericValue::Data(val)) = env.generics.values.get(&id) {
            return Some(val.clone());
        }
        let def = self.hir.definition(id);
        if let lang_hir::DefinitionKind::Variant(parent) = def.kind
            && matches!(
                self.hir.std_type(parent),
                Some(lang_hir::StdType::Slot | lang_hir::StdType::Access)
            )
        {
            return Some(Value::Tag(def.name.value.clone(), Vec::new()));
        }
        None
    }

    pub(super) fn member_mode(&mut self, env: &Env, storage: &Storage) -> MemberMode {
        let mut variable = storage.variable;
        let mut mode = storage.mode;
        if let Some(path) = &storage.slot_path
            && let Some(val) = self.resolve_mode_path_value(env, path)
            && let Some(is_var) = Self::value_as_slot(&val)
        {
            variable = is_var;
        }
        if let Some(expr) = storage.slot_expr {
            let mut meta_env = env.clone();
            meta_env.ctx.phase = Phase::MetaValue;
            if let Some(val) = self.eval_root(&meta_env, expr, false)
                && let Some(is_var) = Self::value_as_slot(&val)
            {
                variable = is_var;
            }
        }
        if let Some(path) = &storage.mode_path
            && let Some(val) = self.resolve_mode_path_value(env, path)
        {
            if let Some(is_var) = Self::value_as_slot(&val) {
                variable = is_var;
            } else if let Some(acc) = Self::value_as_access(&val) {
                mode = acc;
            }
        }
        if let Some(expr) = storage.access_expr {
            let mut meta_env = env.clone();
            meta_env.ctx.phase = Phase::MetaValue;
            if let Some(val) = self.eval_root(&meta_env, expr, false) {
                if storage.slot_expr.is_none()
                    && storage.slot_path.is_none()
                    && !storage.variable
                    && let Some(is_var) = Self::value_as_slot(&val)
                {
                    variable = is_var;
                } else if let Some(acc) = Self::value_as_access(&val) {
                    mode = acc;
                }
            }
        }
        MemberMode { variable, mode }
    }

    pub(crate) fn carries_inherent_live_authority_ty(
        &mut self,
        env: &Env,
        ty: &Ty,
    ) -> Option<bool> {
        let target = self.normalize(ty);
        match &target {
            Ty::Literal(_)
            | Ty::Unit
            | Ty::Bool
            | Ty::Int
            | Ty::F32
            | Ty::F64
            | Ty::Str
            | Ty::Bytes
            | Ty::Never
            | Ty::TypeFn { .. }
            | Ty::TypeValue(_)
            | Ty::Fragment(..)
            | Ty::SumSpec(_)
            | Ty::Entity(_) => Some(false),
            Ty::Refined(base, _) => self.carries_inherent_live_authority_ty(env, base),
            Ty::Param(id) => {
                if let Some(GenericValue::Type(specialized)) = env.generics.values.get(id).cloned()
                    && specialized != target
                {
                    return self.carries_inherent_live_authority_ty(env, &specialized);
                }
                if let Some(dom) = env.generics.domains.get(id).cloned()
                    && let Some((head, rest)) = dom.split_first()
                {
                    let first = self.carries_inherent_live_authority_ty(env, head)?;
                    for m in rest {
                        if self.carries_inherent_live_authority_ty(env, m)? != first {
                            return None;
                        }
                    }
                    return Some(first);
                }
                None
            }
            Ty::Infer(id) if self.infer.float_infers.contains(id) => Some(false),
            Ty::Infer(_) | Ty::Projection(..) | Ty::Computed(_) | Ty::Unknown => None,
            Ty::Domain(members) => {
                let (head, rest) = members.split_first()?;
                let first = self.carries_inherent_live_authority_ty(env, head)?;
                for m in rest {
                    if self.carries_inherent_live_authority_ty(env, m)? != first {
                        return None;
                    }
                }
                Some(first)
            }
            Ty::Callable(sig) => {
                Some(sig.open_state || sig.state.iter().any(crate::StateClause::is_up))
            }
            Ty::Array(member) => {
                if matches!(
                    member.mode.mode,
                    lang_syntax::syntax::Mode::Ref
                        | lang_syntax::syntax::Mode::Shared
                        | lang_syntax::syntax::Mode::Via
                ) {
                    Some(true)
                } else {
                    self.carries_inherent_live_authority_ty(env, &member.ty)
                }
            }
            Ty::Map(key, val) => {
                if matches!(
                    val.mode.mode,
                    lang_syntax::syntax::Mode::Ref
                        | lang_syntax::syntax::Mode::Shared
                        | lang_syntax::syntax::Mode::Via
                ) {
                    Some(true)
                } else {
                    match (
                        self.carries_inherent_live_authority_ty(env, key),
                        self.carries_inherent_live_authority_ty(env, &val.ty),
                    ) {
                        (Some(true), _) | (_, Some(true)) => Some(true),
                        (None, _) | (_, None) => None,
                        (Some(false), Some(false)) => Some(false),
                    }
                }
            }
            Ty::Set(elem) => self.carries_inherent_live_authority_ty(env, elem),
            Ty::Tuple(items) => {
                if items.iter().any(|m| {
                    matches!(
                        m.mode.mode,
                        lang_syntax::syntax::Mode::Ref
                            | lang_syntax::syntax::Mode::Shared
                            | lang_syntax::syntax::Mode::Via
                    )
                }) {
                    return Some(true);
                }
                let mut saw_unknown = false;
                for item in items {
                    match self.carries_inherent_live_authority_ty(env, &item.ty) {
                        Some(true) => return Some(true),
                        None => saw_unknown = true,
                        Some(false) => {}
                    }
                }
                if saw_unknown { None } else { Some(false) }
            }
            Ty::Record(fields, open) => {
                if *open
                    || fields.values().any(|m| {
                        matches!(
                            m.mode.mode,
                            lang_syntax::syntax::Mode::Ref
                                | lang_syntax::syntax::Mode::Shared
                                | lang_syntax::syntax::Mode::Via
                        )
                    })
                {
                    return Some(true);
                }
                let mut saw_unknown = false;
                for member in fields.values() {
                    match self.carries_inherent_live_authority_ty(env, &member.ty) {
                        Some(true) => return Some(true),
                        None => saw_unknown = true,
                        Some(false) => {}
                    }
                }
                if saw_unknown { None } else { Some(false) }
            }
            Ty::Adt(adt) => match adt.kind {
                super::AdtKind::Sum => {
                    if self.is_pure_tag_sum_adt(adt) {
                        return Some(false);
                    }
                    if self
                        .guards
                        .rep_active
                        .iter()
                        .any(|outer| outer.definition == adt.definition)
                    {
                        return None;
                    }
                    if self
                        .guards
                        .writable_active
                        .iter()
                        .rev()
                        .find(|outer| outer.definition == adt.definition)
                        .is_some_and(|outer| !crate::nested_type_argument(outer, adt))
                    {
                        return Some(false);
                    }
                    self.guards.writable_active.push(Arc::clone(adt));
                    let variants = self.sum_variants(adt);
                    let has_inherent_live_slot = self
                        .adts
                        .sum_variant_member_modes
                        .get(&adt.definition)
                        .is_some_and(|vs| {
                            vs.values().flatten().any(|m| {
                                matches!(
                                    m.mode,
                                    lang_syntax::syntax::Mode::Ref
                                        | lang_syntax::syntax::Mode::Shared
                                        | lang_syntax::syntax::Mode::Via
                                )
                            })
                        });
                    let res = if has_inherent_live_slot {
                        Some(true)
                    } else if !variants.is_empty() {
                        let mut saw_unknown = false;
                        let mut found_true = false;
                        'outer: for payloads in variants.values() {
                            for payload in payloads {
                                match self.carries_inherent_live_authority_ty(env, payload) {
                                    Some(true) => {
                                        found_true = true;
                                        break 'outer;
                                    }
                                    None => saw_unknown = true,
                                    Some(false) => {}
                                }
                            }
                        }
                        if found_true {
                            Some(true)
                        } else if saw_unknown {
                            None
                        } else {
                            Some(false)
                        }
                    } else if let Some(meta) = self.imported.type_meta.get(&adt.definition).cloned()
                    {
                        self.eval_imported_inherent_live_ty(env, &meta, adt)
                    } else {
                        None
                    };
                    self.guards.writable_active.pop();
                    res
                }
                super::AdtKind::Nominal => {
                    if self.hir.unit_constructor(adt.definition) {
                        return Some(false);
                    }
                    if self
                        .guards
                        .rep_active
                        .iter()
                        .any(|outer| outer.definition == adt.definition)
                    {
                        return None;
                    }
                    if self
                        .guards
                        .writable_active
                        .iter()
                        .rev()
                        .find(|outer| outer.definition == adt.definition)
                        .is_some_and(|outer| !crate::nested_type_argument(outer, adt))
                    {
                        return Some(false);
                    }
                    self.guards.writable_active.push(Arc::clone(adt));
                    let res = if let Some(rep) = self.representation(env, adt) {
                        self.carries_inherent_live_authority_ty(env, &rep)
                    } else if let Some(meta) = self.imported.type_meta.get(&adt.definition).cloned()
                    {
                        self.eval_imported_inherent_live_ty(env, &meta, adt)
                    } else {
                        None
                    };
                    self.guards.writable_active.pop();
                    res
                }
            },
        }
    }

    fn eval_imported_inherent_live_ty(
        &mut self,
        env: &Env,
        meta: &crate::ImportedTypeMeta,
        adt: &crate::Adt,
    ) -> Option<bool> {
        match &meta.inherent_live {
            Some(crate::InherentLiveKind::No) => Some(false),
            Some(crate::InherentLiveKind::Yes) => Some(true),
            Some(crate::InherentLiveKind::AnyOf(indices)) => {
                let mut saw_unknown = false;
                for &idx in indices {
                    match adt.arguments.get(idx).cloned() {
                        Some(GenericValue::Type(arg)) => {
                            match self.carries_inherent_live_authority_ty(env, &arg) {
                                Some(true) => return Some(true),
                                None => saw_unknown = true,
                                Some(false) => {}
                            }
                        }
                        _ => saw_unknown = true,
                    }
                }
                if saw_unknown { None } else { Some(false) }
            }
            None => None,
        }
    }

    fn eval_imported_writable_ty(
        &mut self,
        env: &Env,
        meta: &crate::ImportedTypeMeta,
        adt: &crate::Adt,
    ) -> Option<bool> {
        match &meta.writable {
            Some(crate::WritableKind::No) => Some(false),
            Some(crate::WritableKind::Yes) => Some(true),
            Some(crate::WritableKind::Conditional {
                any_writable,
                any_inherent,
            }) => {
                let mut saw_unknown = false;
                for &idx in any_writable {
                    match adt.arguments.get(idx).cloned() {
                        Some(GenericValue::Type(arg)) => match self.is_writable_ty(env, &arg) {
                            Some(true) => return Some(true),
                            None => saw_unknown = true,
                            Some(false) => {}
                        },
                        _ => saw_unknown = true,
                    }
                }
                for &idx in any_inherent {
                    match adt.arguments.get(idx).cloned() {
                        Some(GenericValue::Type(arg)) => {
                            match self.carries_inherent_live_authority_ty(env, &arg) {
                                Some(true) => return Some(true),
                                None => saw_unknown = true,
                                Some(false) => {}
                            }
                        }
                        _ => saw_unknown = true,
                    }
                }
                if saw_unknown { None } else { Some(false) }
            }
            None => None,
        }
    }

    /// Reports whether `ty` contains a live callable (`&up` / `&..`), which cannot be frozen
    /// into a pure data snapshot by a plain `let` binding.
    pub(crate) fn carries_live_callable_ty(&mut self, env: &Env, ty: &Ty) -> bool {
        let target = self.normalize(ty);
        match &target {
            Ty::Refined(base, _) => self.carries_live_callable_ty(env, base),
            Ty::Param(id) => {
                if let Some(GenericValue::Type(specialized)) = env.generics.values.get(id).cloned()
                    && specialized != target
                {
                    return self.carries_live_callable_ty(env, &specialized);
                }
                false
            }
            Ty::Domain(members) => members
                .iter()
                .any(|m| self.carries_live_callable_ty(env, m)),
            Ty::Callable(sig) => sig.open_state || sig.state.iter().any(crate::StateClause::is_up),
            Ty::Array(m) => self.carries_live_callable_ty(env, &m.ty),
            Ty::Map(k, v) => {
                self.carries_live_callable_ty(env, k) || self.carries_live_callable_ty(env, &v.ty)
            }
            Ty::Set(e) => self.carries_live_callable_ty(env, e),
            Ty::Tuple(items) => items
                .iter()
                .any(|m| self.carries_live_callable_ty(env, &m.ty)),
            Ty::Record(fields, _) => fields
                .values()
                .any(|m| self.carries_live_callable_ty(env, &m.ty)),
            Ty::Adt(adt) => {
                if self
                    .guards
                    .rep_active
                    .iter()
                    .any(|outer| outer.definition == adt.definition)
                    || self
                        .guards
                        .writable_active
                        .iter()
                        .rev()
                        .find(|outer| outer.definition == adt.definition)
                        .is_some_and(|outer| !crate::nested_type_argument(outer, adt))
                {
                    return false;
                }
                self.guards.writable_active.push(Arc::clone(adt));
                let res = match adt.kind {
                    super::AdtKind::Sum => self.sum_variants(adt).values().any(|payloads| {
                        payloads
                            .iter()
                            .any(|p| self.carries_live_callable_ty(env, p))
                    }),
                    super::AdtKind::Nominal => self
                        .representation(env, adt)
                        .is_some_and(|rep| self.carries_live_callable_ty(env, &rep)),
                };
                self.guards.writable_active.pop();
                res
            }
            _ => false,
        }
    }

    pub(crate) fn mark_live_mode_if_needed(
        &mut self,
        env: &Env,
        id: DefinitionId,
        mode: lang_syntax::syntax::Mode,
        ty: &Ty,
    ) {
        if mode != lang_syntax::syntax::Mode::Plain || self.carries_live_callable_ty(env, ty) {
            self.locals.live_mode_defs.insert(id);
        }
    }

    pub(crate) fn is_writable_ty(&mut self, env: &Env, ty: &Ty) -> Option<bool> {
        let target = self.normalize(ty);
        match &target {
            Ty::Literal(_)
            | Ty::Unit
            | Ty::Bool
            | Ty::Int
            | Ty::F32
            | Ty::F64
            | Ty::Str
            | Ty::Bytes
            | Ty::Never
            | Ty::TypeFn { .. }
            | Ty::TypeValue(_)
            | Ty::Fragment(..)
            | Ty::SumSpec(_)
            | Ty::Entity(_) => Some(false),
            Ty::Refined(base, _) => self.is_writable_ty(env, base),
            Ty::Param(id) => {
                if let Some(GenericValue::Type(specialized)) = env.generics.values.get(id).cloned()
                    && specialized != target
                {
                    return self.is_writable_ty(env, &specialized);
                }
                if let Some(dom) = env.generics.domains.get(id).cloned()
                    && let Some((head, rest)) = dom.split_first()
                {
                    let first = self.is_writable_ty(env, head)?;
                    for m in rest {
                        if self.is_writable_ty(env, m)? != first {
                            return None;
                        }
                    }
                    return Some(first);
                }
                None
            }
            Ty::Infer(id) if self.infer.float_infers.contains(id) => Some(false),
            Ty::Infer(_) | Ty::Projection(..) | Ty::Computed(_) | Ty::Unknown => None,
            Ty::Domain(members) => {
                let (head, rest) = members.split_first()?;
                let first = self.is_writable_ty(env, head)?;
                for m in rest {
                    if self.is_writable_ty(env, m)? != first {
                        return None;
                    }
                }
                Some(first)
            }
            Ty::Array(_) | Ty::Map(..) | Ty::Set(_) => Some(true),
            Ty::Tuple(items) => {
                if items.iter().any(|m| m.mode != MemberMode::PLAIN) {
                    return Some(true);
                }
                let mut saw_unknown = false;
                for item in items {
                    match self.carries_inherent_live_authority_ty(env, &item.ty) {
                        Some(true) => return Some(true),
                        None => saw_unknown = true,
                        Some(false) => {}
                    }
                }
                if saw_unknown { None } else { Some(false) }
            }
            Ty::Record(fields, open) => {
                if *open || fields.values().any(|m| m.mode != MemberMode::PLAIN) {
                    return Some(true);
                }
                let mut saw_unknown = false;
                for member in fields.values() {
                    match self.carries_inherent_live_authority_ty(env, &member.ty) {
                        Some(true) => return Some(true),
                        None => saw_unknown = true,
                        Some(false) => {}
                    }
                }
                if saw_unknown { None } else { Some(false) }
            }
            Ty::Callable(sig) => {
                Some(sig.open_state || sig.state.iter().any(crate::StateClause::is_up))
            }
            Ty::Adt(adt) => match adt.kind {
                super::AdtKind::Sum => {
                    if self.is_pure_tag_sum_adt(adt) {
                        return Some(false);
                    }
                    if self
                        .guards
                        .rep_active
                        .iter()
                        .any(|outer| outer.definition == adt.definition)
                    {
                        return None;
                    }
                    if self
                        .guards
                        .writable_active
                        .iter()
                        .rev()
                        .find(|outer| outer.definition == adt.definition)
                        .is_some_and(|outer| !crate::nested_type_argument(outer, adt))
                    {
                        return Some(false);
                    }
                    self.guards.writable_active.push(Arc::clone(adt));
                    let variants = self.sum_variants(adt);
                    let has_non_plain_slot = self
                        .adts
                        .sum_variant_member_modes
                        .get(&adt.definition)
                        .is_some_and(|vs| vs.values().flatten().any(|m| *m != MemberMode::PLAIN));
                    let res = if has_non_plain_slot {
                        Some(true)
                    } else if !variants.is_empty() {
                        let mut saw_unknown = false;
                        let mut found_true = false;
                        'outer: for payloads in variants.values() {
                            for payload in payloads {
                                match self.is_writable_ty(env, payload) {
                                    Some(true) => {
                                        found_true = true;
                                        break 'outer;
                                    }
                                    None => saw_unknown = true,
                                    Some(false) => {}
                                }
                            }
                        }
                        if found_true {
                            Some(true)
                        } else if saw_unknown {
                            None
                        } else {
                            Some(false)
                        }
                    } else if let Some(meta) = self.imported.type_meta.get(&adt.definition).cloned()
                    {
                        self.eval_imported_writable_ty(env, &meta, adt)
                    } else {
                        None
                    };
                    self.guards.writable_active.pop();
                    res
                }
                super::AdtKind::Nominal => {
                    if self.hir.unit_constructor(adt.definition) {
                        return Some(false);
                    }
                    if self
                        .guards
                        .rep_active
                        .iter()
                        .any(|outer| outer.definition == adt.definition)
                    {
                        return None;
                    }
                    if self
                        .guards
                        .writable_active
                        .iter()
                        .rev()
                        .find(|outer| outer.definition == adt.definition)
                        .is_some_and(|outer| !crate::nested_type_argument(outer, adt))
                    {
                        return Some(false);
                    }
                    self.guards.writable_active.push(Arc::clone(adt));
                    let res = if let Some(rep) = self.representation(env, adt) {
                        self.is_writable_ty(env, &rep)
                    } else if let Some(meta) = self.imported.type_meta.get(&adt.definition).cloned()
                    {
                        self.eval_imported_writable_ty(env, &meta, adt)
                    } else {
                        None
                    };
                    self.guards.writable_active.pop();
                    res
                }
            },
        }
    }

    pub(crate) fn is_composite_ty(&mut self, env: &Env, ty: &Ty) -> Option<bool> {
        let target = self.normalize(ty);
        match &target {
            Ty::Literal(_)
            | Ty::Unit
            | Ty::Bool
            | Ty::Int
            | Ty::F32
            | Ty::F64
            | Ty::Str
            | Ty::Bytes
            | Ty::Never
            | Ty::Callable(_)
            | Ty::TypeFn { .. }
            | Ty::TypeValue(_)
            | Ty::Fragment(..)
            | Ty::SumSpec(_)
            | Ty::Entity(_) => Some(false),
            Ty::Refined(base, _) => self.is_composite_ty(env, base),
            Ty::Param(id) => {
                if let Some(GenericValue::Type(specialized)) = env.generics.values.get(id).cloned()
                    && specialized != target
                {
                    return self.is_composite_ty(env, &specialized);
                }
                if let Some(dom) = env.generics.domains.get(id).cloned()
                    && let Some((head, rest)) = dom.split_first()
                {
                    let first = self.is_composite_ty(env, head)?;
                    for m in rest {
                        if self.is_composite_ty(env, m)? != first {
                            return None;
                        }
                    }
                    return Some(first);
                }
                None
            }
            Ty::Infer(id) if self.infer.float_infers.contains(id) => Some(false),
            Ty::Infer(_) | Ty::Projection(..) | Ty::Computed(_) | Ty::Unknown => None,
            Ty::Domain(members) => {
                let (head, rest) = members.split_first()?;
                let first = self.is_composite_ty(env, head)?;
                for m in rest {
                    if self.is_composite_ty(env, m)? != first {
                        return None;
                    }
                }
                Some(first)
            }
            Ty::Record(..) | Ty::Array(_) | Ty::Map(..) | Ty::Set(_) => Some(true),
            Ty::Tuple(items) => Some(!items.is_empty()),
            Ty::Adt(adt) => match adt.kind {
                super::AdtKind::Sum => Some(!self.is_pure_tag_sum_adt(adt)),
                super::AdtKind::Nominal => {
                    let underlying = self.unwrap_wrapper(env, &target);
                    match &underlying {
                        Ty::Literal(_) => Some(false),
                        Ty::Refined(base, _) => self.is_composite_ty(env, base),
                        Ty::Param(_)
                        | Ty::Infer(_)
                        | Ty::Projection(..)
                        | Ty::Computed(_)
                        | Ty::Unknown => None,
                        Ty::Record(..) | Ty::Array(_) | Ty::Map(..) | Ty::Set(_) => Some(true),
                        Ty::Tuple(items) => Some(!items.is_empty()),
                        Ty::Adt(inner) if inner.kind == super::AdtKind::Sum => {
                            Some(!self.is_pure_tag_sum_adt(inner))
                        }
                        Ty::Adt(inner) => {
                            if let Some(meta) = self.imported.type_meta.get(&inner.definition) {
                                match meta.composite {
                                    Some(crate::CompositeKind::No) => Some(false),
                                    Some(crate::CompositeKind::Yes) => Some(true),
                                    Some(crate::CompositeKind::Param(idx)) => {
                                        match inner.arguments.get(idx) {
                                            Some(GenericValue::Type(arg)) => {
                                                let arg = arg.clone();
                                                self.is_composite_ty(env, &arg)
                                            }
                                            _ => None,
                                        }
                                    }
                                    None => Some(false),
                                }
                            } else {
                                Some(false)
                            }
                        }
                        _ => Some(false),
                    }
                }
            },
        }
    }

    pub(super) fn adt_layout_attrs(&mut self, def_id: DefinitionId) -> crate::LayoutAttrs {
        if let Some(&cached) = self.adts.layout_attrs.get(&def_id) {
            return cached;
        }
        let mut attrs = crate::LayoutAttrs::default();
        self.adts.layout_attrs.insert(def_id, attrs);
        let def = self.hir.definition(def_id);
        if let Some(stmt_id) = def.stmt
            && def.name.span.file != lang_source::span::FileId::BUILTIN
        {
            let file = def.name.span.file;
            let scope = def.scope;
            let stmt_node = self.ast(file).stmt(stmt_id);
            let exprs: Vec<syntax::ExprId> = stmt_node.value.attrs.clone();
            if !exprs.is_empty() {
                let mut attr_env = Env::new(file, scope);
                if let StmtKind::Type(decl) = &stmt_node.value.kind {
                    let generics = decl.generics.clone();
                    self.generic_env(&mut attr_env, &generics);
                }
                for expr in exprs {
                    let Some((ty, val)) = self.metadata(&attr_env, expr) else {
                        continue;
                    };
                    let Ty::Adt(adt) = self.normalize(&ty) else {
                        continue;
                    };
                    if self.hir.std_type(adt.definition) == Some(lang_hir::StdType::SysLayout)
                        && let Value::Record(fields) = val
                    {
                        if let Some(Value::Bool(c)) = fields.get("c") {
                            attrs.is_c = *c;
                        }
                        if let Some(Value::Bool(p)) = fields.get("packed") {
                            attrs.is_packed = *p;
                        }
                        if let Some(Value::Int(n)) = fields.get("align")
                            && let Some(a) = num_traits::ToPrimitive::to_u64(n)
                            && a > 1
                            && a.is_power_of_two()
                            && a <= 4096
                        {
                            attrs.min_align = Some(a);
                        }
                    }
                }
            }
        }
        self.adts.layout_attrs.insert(def_id, attrs);
        attrs
    }

    pub(super) fn adt_portability_attrs(
        &mut self,
        def_id: DefinitionId,
    ) -> crate::PortabilityAttrs {
        if let Some(cached) = self.adts.portability_attrs.get(&def_id) {
            return cached.clone();
        }
        let mut attrs = crate::PortabilityAttrs::default();
        self.adts.portability_attrs.insert(def_id, attrs.clone());
        let def = self.hir.definition(def_id);
        if let Some(stmt_id) = def.stmt
            && def.name.span.file != lang_source::span::FileId::BUILTIN
        {
            let file = def.name.span.file;
            let scope = def.scope;
            let stmt_node = self.ast(file).stmt(stmt_id);
            let exprs: Vec<syntax::ExprId> = stmt_node.value.attrs.clone();
            if !exprs.is_empty()
                && let StmtKind::Type(decl) = &stmt_node.value.kind
            {
                let generics = decl.generics.clone();
                let param_ids: Vec<Option<DefinitionId>> =
                    generics.iter().map(|p| self.resolve(p.name.span)).collect();
                let mut attr_env = Env::new(file, scope);
                self.generic_env(&mut attr_env, &generics);
                for expr in exprs {
                    let Some((ty, _val)) = self.metadata(&attr_env, expr) else {
                        continue;
                    };
                    let Ty::Adt(adt) = self.normalize(&ty) else {
                        continue;
                    };
                    match self.hir.std_type(adt.definition) {
                        Some(lang_hir::StdType::MetaNonPortable) => {
                            attrs.thread_local = true;
                        }
                        Some(lang_hir::StdType::MetaMustHandle) => {
                            attrs.must_inspect = true;
                        }
                        Some(lang_hir::StdType::MetaOpaque) => {
                            attrs.opaque = true;
                        }
                        Some(lang_hir::StdType::MetaConsumeOnly) => {
                            attrs.no_borrow = true;
                        }
                        Some(lang_hir::StdType::MetaOwns) => {
                            if let Some(crate::GenericValue::Type(arg_ty)) = adt.arguments.first()
                                && let Ty::Param(pid) = self.normalize(arg_ty)
                                && let Some(idx) = param_ids.iter().position(|p| *p == Some(pid))
                                && !attrs.owns_params.contains(&idx)
                            {
                                attrs.owns_params.push(idx);
                            }
                        }
                        _ => {}
                    }
                }
            }
        } else if let Some(meta) = self.imported.type_meta.get(&def_id) {
            attrs.thread_local = meta.thread_local;
            attrs.owns_params.clone_from(&meta.owns_params);
            attrs.must_inspect = meta.must_inspect;
            attrs.opaque = meta.opaque;
            attrs.no_borrow = meta.no_borrow;
        }
        self.adts.portability_attrs.insert(def_id, attrs.clone());
        attrs
    }

    pub(crate) fn is_opaque_def(&mut self, def_id: DefinitionId) -> bool {
        self.hir.is_ffi_handle(def_id) || self.adt_portability_attrs(def_id).opaque
    }

    pub(crate) fn is_no_borrow_def(&mut self, def_id: DefinitionId) -> bool {
        self.hir.is_ctl_type(def_id) || self.adt_portability_attrs(def_id).no_borrow
    }

    pub(crate) fn is_no_borrow_ty(&mut self, env: &Env, ty: &Ty) -> bool {
        let mut cur = self.normalize(ty);
        let mut active: Vec<Arc<crate::Adt>> = Vec::new();
        loop {
            if let Ty::Refined(base, _) = cur {
                cur = self.normalize(&base);
                continue;
            }
            if let Ty::Param(id) = &cur
                && let Some(GenericValue::Type(specialized)) = env.generics.values.get(id)
                && *specialized != cur
            {
                cur = self.normalize(specialized);
                continue;
            }
            if let Ty::Callable(cb) = &cur {
                return cb.is_linear;
            }
            let Ty::Adt(adt) = &cur else {
                return false;
            };
            if self.is_no_borrow_def(adt.definition) {
                return true;
            }
            if adt.kind != AdtKind::Nominal {
                return false;
            }
            if self
                .guards
                .must_consume_active
                .iter()
                .rev()
                .find(|outer| outer.definition == adt.definition)
                .is_some_and(|outer| !crate::nested_type_argument(outer, adt))
            {
                return false;
            }
            if active
                .iter()
                .rev()
                .find(|outer| outer.definition == adt.definition)
                .is_some_and(|outer| !crate::nested_type_argument(outer, adt))
            {
                return false;
            }
            active.push(Arc::clone(adt));
            let Some(inner) = self.representation(env, adt) else {
                return false;
            };
            cur = self.normalize(&inner);
        }
    }

    /// Returns `true` if `id` is an observationally pure bodied `fn` eligible for concrete
    /// dual-phase compile-time evaluation (`Phase::MetaValue`).
    pub(crate) fn is_dual_phase_pure_fn(&self, id: DefinitionId, callable: &Callable) -> bool {
        if self.hir.decl_info(id).is_some() {
            return false;
        }
        let def = self.hir.definition(id);
        let Some(stmt) = def.stmt else {
            return false;
        };
        let StmtKind::Function(fun) = &self.ast(def.name.span.file).stmt(stmt).value.kind else {
            return false;
        };
        if fun.body.is_none() {
            return false;
        }
        if callable.open_effects {
            return false;
        }
        let has_disallowed_effect = callable
            .effects
            .iter()
            .any(|eff| !matches!(eff.as_str(), "gc" | "alloc" | "panic" | "abort" | "diverge"));
        if has_disallowed_effect {
            return false;
        }
        if callable
            .parameters
            .iter()
            .any(|p| p.mode == syntax::Mode::Shared)
        {
            return false;
        }
        let has_disallowed_state = callable.state.iter().any(crate::StateClause::is_up);
        !has_disallowed_state
    }

    pub(super) fn stmt_target_allowlist(
        &mut self,
        file: FileId,
        scope: ScopeId,
        stmt_id: syntax::StmtId,
    ) -> Option<Vec<String>> {
        if file == lang_source::span::FileId::BUILTIN {
            return None;
        }
        let stmt_node = self.ast(file).stmt(stmt_id);
        let key = stmt_node.span;
        if let Some(cached) = self.adts.target_allowlists.get(&key) {
            return cached.clone();
        }
        let exprs: Vec<syntax::ExprId> = stmt_node.value.attrs.clone();
        self.adts.target_allowlists.insert(key, None);
        if exprs.is_empty() {
            return None;
        }
        let attr_env = Env::new(file, scope);
        let mut found: Option<Vec<String>> = None;
        for expr in exprs {
            let Some((ty, val)) = self.metadata(&attr_env, expr) else {
                continue;
            };
            let Ty::Adt(adt) = self.normalize(&ty) else {
                continue;
            };
            if self.hir.std_type(adt.definition) == Some(lang_hir::StdType::PlatformTargets)
                && let Value::Array(items) = val
            {
                let targets: Vec<String> = items
                    .into_iter()
                    .filter_map(|v| match v {
                        Value::Str(s) => Some(s),
                        _ => None,
                    })
                    .collect();
                found = Some(targets);
                break;
            }
        }
        self.adts.target_allowlists.insert(key, found.clone());
        found
    }

    pub(super) fn flat_layout_info_ty(&mut self, env: &Env, ty: &Ty) -> Option<Option<(u64, u64)>> {
        let mut active: Vec<(DefinitionId, Vec<GenericValue>)> = Vec::new();
        self.flat_layout_info_ty_inner(env, ty, &mut active)
    }

    pub(super) fn is_thread_local_ty(
        &mut self,
        env: &Env,
        ty: &Ty,
        active: &mut Vec<DefinitionId>,
    ) -> Option<bool> {
        let norm = self.normalize(ty);
        match &norm {
            Ty::Param(id) => {
                if env
                    .generics
                    .assumed_guards
                    .get(id)
                    .is_some_and(|gs| gs.iter().any(|&g| self.is_portable_guard_def(g)))
                {
                    Some(false)
                } else {
                    None
                }
            }
            Ty::Infer(id) if self.infer.float_infers.contains(id) => Some(false),
            Ty::Infer(_) | Ty::Projection(..) | Ty::Computed(_) | Ty::Unknown => None,
            Ty::Unit
            | Ty::Never
            | Ty::Bool
            | Ty::Int
            | Ty::F32
            | Ty::F64
            | Ty::Str
            | Ty::Bytes
            | Ty::TypeValue(_)
            | Ty::Fragment(..)
            | Ty::SumSpec(_)
            | Ty::Entity(_)
            | Ty::TypeFn { .. }
            | Ty::Domain(_)
            | Ty::Literal(_) => Some(false),
            Ty::Refined(base, _) => self.is_thread_local_ty(env, base, active),
            Ty::Callable(sig) => {
                Some(!((sig.is_no_up() || sig.is_detach()) && !sig.has_live_state()))
            }
            Ty::Array(member) => {
                if matches!(
                    member.mode.mode,
                    lang_syntax::syntax::Mode::Shared | lang_syntax::syntax::Mode::Ref
                ) {
                    return Some(true);
                }
                self.is_thread_local_ty(env, &member.ty, active)
            }
            Ty::Map(key, value) => {
                if matches!(
                    value.mode.mode,
                    lang_syntax::syntax::Mode::Shared | lang_syntax::syntax::Mode::Ref
                ) {
                    return Some(true);
                }
                match (
                    self.is_thread_local_ty(env, key, active),
                    self.is_thread_local_ty(env, &value.ty, active),
                ) {
                    (Some(true), _) | (_, Some(true)) => Some(true),
                    (Some(false), Some(false)) => Some(false),
                    _ => None,
                }
            }
            Ty::Set(elem) => self.is_thread_local_ty(env, elem, active),
            Ty::Tuple(items) => {
                let mut unknown = false;
                for m in items {
                    if matches!(
                        m.mode.mode,
                        lang_syntax::syntax::Mode::Shared | lang_syntax::syntax::Mode::Ref
                    ) {
                        return Some(true);
                    }
                    match self.is_thread_local_ty(env, &m.ty, active) {
                        Some(true) => return Some(true),
                        None => unknown = true,
                        Some(false) => {}
                    }
                }
                if unknown { None } else { Some(false) }
            }
            Ty::Record(fields, _) => {
                let mut unknown = false;
                for m in fields.values() {
                    if matches!(
                        m.mode.mode,
                        lang_syntax::syntax::Mode::Shared | lang_syntax::syntax::Mode::Ref
                    ) {
                        return Some(true);
                    }
                    match self.is_thread_local_ty(env, &m.ty, active) {
                        Some(true) => return Some(true),
                        None => unknown = true,
                        Some(false) => {}
                    }
                }
                if unknown { None } else { Some(false) }
            }
            Ty::Adt(adt) => {
                if let Some(meta) = self.imported.type_meta.get(&adt.definition).cloned() {
                    if meta.thread_local {
                        return Some(true);
                    }
                    if !meta.owns_params.is_empty() {
                        let mut unknown = false;
                        for idx in meta.owns_params {
                            if let Some(crate::GenericValue::Type(inner)) = adt.arguments.get(idx) {
                                match self.is_thread_local_ty(env, inner, active) {
                                    Some(true) => return Some(true),
                                    None => unknown = true,
                                    Some(false) => {}
                                }
                            }
                        }
                        if unknown {
                            return None;
                        }
                    }
                }
                let port = self.adt_portability_attrs(adt.definition);
                if port.thread_local {
                    return Some(true);
                }
                let mut owns_unknown = false;
                for idx in port.owns_params {
                    if let Some(crate::GenericValue::Type(inner)) = adt.arguments.get(idx) {
                        match self.is_thread_local_ty(env, inner, active) {
                            Some(true) => return Some(true),
                            None => owns_unknown = true,
                            Some(false) => {}
                        }
                    }
                }
                if active.contains(&adt.definition) {
                    return if owns_unknown { None } else { Some(false) };
                }
                active.push(adt.definition);
                let res = match adt.kind {
                    super::AdtKind::Nominal => {
                        if let Some(rep) = self.representation(env, adt) {
                            self.is_thread_local_ty(env, &rep, active)
                        } else {
                            Some(false)
                        }
                    }
                    super::AdtKind::Sum => {
                        let mut unknown = false;
                        let mut found_tl = false;
                        let variants = self.sum_variants(adt);
                        for payloads in variants.values() {
                            for pty in payloads {
                                match self.is_thread_local_ty(env, pty, active) {
                                    Some(true) => {
                                        found_tl = true;
                                        break;
                                    }
                                    None => unknown = true,
                                    Some(false) => {}
                                }
                            }
                            if found_tl {
                                break;
                            }
                        }
                        if found_tl {
                            Some(true)
                        } else if unknown {
                            None
                        } else {
                            Some(false)
                        }
                    }
                };
                active.pop();
                match res {
                    Some(true) => Some(true),
                    None => None,
                    Some(false) => {
                        if owns_unknown {
                            None
                        } else {
                            Some(false)
                        }
                    }
                }
            }
        }
    }

    pub(super) fn field_offset_of_ty(
        &mut self,
        env: &Env,
        ty: &Ty,
        key: &str,
        span: Span,
    ) -> Result<Option<Option<u64>>, (Code, Span, &'static str)> {
        let mut cur = self.normalize(ty);
        let mut attrs = crate::LayoutAttrs::default();
        let mut nominal_def: Option<DefinitionId> = None;
        while let Ty::Adt(adt) = &cur {
            if !self.is_fully_accessible_in(adt, env.effective_scope()) {
                return Err((Code::E0308, span, "type representation is sealed"));
            }
            if adt.kind != super::AdtKind::Nominal {
                return Err((
                    Code::E0818,
                    span,
                    "Meta::offset_of requires an accessible flat record type",
                ));
            }
            let a = self.adt_layout_attrs(adt.definition);
            if a != crate::LayoutAttrs::default() || nominal_def.is_none() {
                attrs = a;
                nominal_def = Some(adt.definition);
            }
            let Some(rep) = self.representation(env, adt) else {
                return Ok(Some(None));
            };
            cur = self.normalize(&rep);
        }
        match &cur {
            Ty::Param(_)
            | Ty::Infer(_)
            | Ty::Projection(..)
            | Ty::Computed(_)
            | Ty::Unknown
            | Ty::Domain(_) => Ok(None),
            Ty::Record(fields, false) => {
                if fields.values().any(|m| {
                    matches!(
                        m.mode.mode,
                        lang_syntax::syntax::Mode::Ref | lang_syntax::syntax::Mode::Shared
                    )
                }) {
                    return Ok(Some(None));
                }
                if !fields.contains_key(key) {
                    return Err((Code::E0336, span, "unknown record field key"));
                }
                let ordered_keys: Vec<String> = if attrs.is_c
                    && let Some(def_id) = nominal_def
                    && let Some(order) = crate::program::adt_decl_field_order_hir(self.hir, def_id)
                    && order.len() == fields.len()
                {
                    order
                } else {
                    fields.keys().cloned().collect()
                };
                let mut active: Vec<(DefinitionId, Vec<GenericValue>)> = Vec::new();
                if let Some(def_id) = nominal_def {
                    active.push((def_id, Vec::new()));
                }
                let mut size = 0u64;
                let mut found: Option<u64> = None;
                for fname in &ordered_keys {
                    let Some(member) = fields.get(fname) else {
                        return Ok(Some(None));
                    };
                    let Some((fsz, fal)) =
                        (match self.flat_layout_info_ty_inner(env, &member.ty, &mut active) {
                            None => return Ok(None),
                            Some(opt) => opt,
                        })
                    else {
                        return Ok(Some(None));
                    };
                    let eff_align = if attrs.is_packed { 1 } else { fal.max(1) };
                    let Some(aligned) = crate::TypedProgram::align_up(size, eff_align) else {
                        return Ok(Some(None));
                    };
                    if fname == key {
                        found = Some(aligned);
                    }
                    let Some(next) = aligned.checked_add(fsz) else {
                        return Ok(Some(None));
                    };
                    size = next;
                }
                Ok(Some(found))
            }
            _ => Err((
                Code::E0818,
                span,
                "Meta::offset_of requires an accessible flat record type",
            )),
        }
    }

    fn flat_fields_layout_ty(
        &mut self,
        env: &Env,
        tys: &[Ty],
        attrs: crate::LayoutAttrs,
        active: &mut Vec<(DefinitionId, Vec<GenericValue>)>,
    ) -> Option<Option<(u64, u64)>> {
        let mut size = 0u64;
        let mut max_align = 1u64;
        for fty in tys {
            let Some((fsz, fal)) = self.flat_layout_info_ty_inner(env, fty, active)? else {
                return Some(None);
            };
            let eff_align = if attrs.is_packed { 1 } else { fal.max(1) };
            max_align = max_align.max(eff_align);
            let Some(aligned) = crate::TypedProgram::align_up(size, eff_align) else {
                return Some(None);
            };
            let Some(next) = aligned.checked_add(fsz) else {
                return Some(None);
            };
            size = next;
        }
        Some(crate::TypedProgram::apply_layout_attrs(
            size, max_align, attrs,
        ))
    }

    fn flat_layout_info_ty_inner(
        &mut self,
        env: &Env,
        ty: &Ty,
        active: &mut Vec<(DefinitionId, Vec<GenericValue>)>,
    ) -> Option<Option<(u64, u64)>> {
        let target = self.normalize(ty);
        match &target {
            Ty::Param(_)
            | Ty::Infer(_)
            | Ty::Projection(..)
            | Ty::Computed(_)
            | Ty::Unknown
            | Ty::Domain(_) => None,
            Ty::Unit | Ty::Never => Some(Some((0, 1))),
            Ty::Bool => Some(Some((1, 1))),
            Ty::F32 => Some(Some((4, 4))),
            Ty::F64 => Some(Some((8, 8))),
            Ty::Literal(lit) => match lit {
                crate::Value::Bool(_) => Some(Some((1, 1))),
                crate::Value::Int(n) => {
                    if let Some(v) = num_traits::ToPrimitive::to_i128(n) {
                        if (0..=u8::MAX as i128).contains(&v)
                            || (i8::MIN as i128..=i8::MAX as i128).contains(&v)
                        {
                            Some(Some((1, 1)))
                        } else if (0..=u16::MAX as i128).contains(&v)
                            || (i16::MIN as i128..=i16::MAX as i128).contains(&v)
                        {
                            Some(Some((2, 2)))
                        } else if (0..=u32::MAX as i128).contains(&v)
                            || (i32::MIN as i128..=i32::MAX as i128).contains(&v)
                        {
                            Some(Some((4, 4)))
                        } else if (i64::MIN as i128..=i64::MAX as i128).contains(&v)
                            || (0..=u64::MAX as i128).contains(&v)
                        {
                            Some(Some((8, 8)))
                        } else {
                            Some(None)
                        }
                    } else {
                        Some(None)
                    }
                }
                _ => Some(None),
            },
            Ty::Callable(sig) => {
                if sig.is_no_up() {
                    Some(Some((8, 8)))
                } else {
                    Some(None)
                }
            }
            Ty::Int
            | Ty::Str
            | Ty::Bytes
            | Ty::Map(..)
            | Ty::Set(_)
            | Ty::TypeFn { .. }
            | Ty::TypeValue(_)
            | Ty::Fragment(..)
            | Ty::SumSpec(_)
            | Ty::Entity(_) => Some(None),
            Ty::Refined(base, refs) => {
                if matches!(base.as_ref(), Ty::Int) {
                    let mut lo = i128::MIN;
                    let mut hi = i128::MAX;
                    let mut bounded = false;
                    for r in refs {
                        if let crate::TypeRefinement::IntRange {
                            lo: rlo,
                            hi: rhi,
                            inclusive,
                        } = r
                        {
                            if let Some(crate::BoundExpr::Const(v)) = rlo {
                                lo = lo.max(*v);
                                bounded = true;
                            }
                            if let Some(crate::BoundExpr::Const(v)) = rhi {
                                hi = hi.min(if *inclusive { *v } else { v.saturating_sub(1) });
                                bounded = true;
                            }
                        }
                    }
                    if !bounded || lo > hi {
                        return Some(None);
                    }
                    return Some(
                        if (lo >= 0 && hi <= u8::MAX as i128)
                            || (lo >= i8::MIN as i128 && hi <= i8::MAX as i128)
                        {
                            Some((1, 1))
                        } else if (lo >= 0 && hi <= u16::MAX as i128)
                            || (lo >= i16::MIN as i128 && hi <= i16::MAX as i128)
                        {
                            Some((2, 2))
                        } else if (lo >= 0 && hi <= u32::MAX as i128)
                            || (lo >= i32::MIN as i128 && hi <= i32::MAX as i128)
                        {
                            Some((4, 4))
                        } else if (lo >= i64::MIN as i128 && hi <= i64::MAX as i128)
                            || (lo >= 0 && hi <= u64::MAX as i128)
                        {
                            Some((8, 8))
                        } else {
                            None
                        },
                    );
                }
                if let Ty::Array(elem) = base.as_ref() {
                    if elem.mode.mode != lang_syntax::syntax::Mode::Plain || elem.mode.variable {
                        return Some(None);
                    }
                    let cap = refs.iter().find_map(|r| match r {
                        crate::TypeRefinement::ArrayLen {
                            lo: Some(crate::BoundExpr::Const(lo)),
                            hi: Some(crate::BoundExpr::Const(hi)),
                            inclusive,
                        } => {
                            let hi_inc = if *inclusive {
                                *hi
                            } else {
                                hi.saturating_sub(1)
                            };
                            (*lo == hi_inc && *lo >= 0)
                                .then(|| u64::try_from(*lo).ok())
                                .flatten()
                        }
                        _ => None,
                    });
                    let Some(cap) = cap else {
                        return Some(None);
                    };
                    let Some((esz, eal)) = self.flat_layout_info_ty_inner(env, &elem.ty, active)?
                    else {
                        return Some(None);
                    };
                    let a = eal.max(1);
                    let Some(stride) = esz.checked_add(a - 1).map(|v| (v / a) * a) else {
                        return Some(None);
                    };
                    let Some(total) = stride.checked_mul(cap) else {
                        return Some(None);
                    };
                    return Some(Some((total, eal)));
                }
                self.flat_layout_info_ty_inner(env, base, active)
            }
            Ty::Array(_) => Some(None),
            Ty::Tuple(items) => {
                if items.is_empty() {
                    return Some(Some((0, 1)));
                }
                if items.iter().any(|m| {
                    matches!(
                        m.mode.mode,
                        lang_syntax::syntax::Mode::Ref | lang_syntax::syntax::Mode::Shared
                    )
                }) {
                    return Some(None);
                }
                let tys: Vec<Ty> = items.iter().map(|m| m.ty.clone()).collect();
                self.flat_fields_layout_ty(env, &tys, crate::LayoutAttrs::default(), active)
            }
            Ty::Record(fields, open) => {
                if *open
                    || fields.values().any(|m| {
                        matches!(
                            m.mode.mode,
                            lang_syntax::syntax::Mode::Ref | lang_syntax::syntax::Mode::Shared
                        )
                    })
                {
                    return Some(None);
                }
                let tys: Vec<Ty> = fields.values().map(|m| m.ty.clone()).collect();
                self.flat_fields_layout_ty(env, &tys, crate::LayoutAttrs::default(), active)
            }
            Ty::Adt(adt) => {
                if active
                    .iter()
                    .any(|(d, a)| *d == adt.definition && *a == adt.arguments)
                    || active.iter().filter(|(d, _)| *d == adt.definition).count() >= 8
                {
                    return Some(None);
                }
                let attrs = self.adt_layout_attrs(adt.definition);
                match adt.kind {
                    super::AdtKind::Nominal => {
                        if self.hir.unit_constructor(adt.definition) {
                            return Some(crate::TypedProgram::apply_layout_attrs(0, 1, attrs));
                        }
                        let Some(rep) = self.representation(env, adt) else {
                            return match self
                                .imported
                                .type_meta
                                .get(&adt.definition)
                                .and_then(|m| m.flat_layout)
                            {
                                Some(crate::FlatLayoutMeta::Fixed { size, align, .. }) => {
                                    Some(Some((size, align)))
                                }
                                Some(crate::FlatLayoutMeta::NotFlat) | None => Some(None),
                            };
                        };
                        active.push((adt.definition, adt.arguments.clone()));
                        let rep_norm = self.normalize(&rep);
                        let res = match &rep_norm {
                            Ty::Record(fields, false) => {
                                if fields.values().any(|m| {
                                    matches!(
                                        m.mode.mode,
                                        lang_syntax::syntax::Mode::Ref
                                            | lang_syntax::syntax::Mode::Shared
                                    )
                                }) {
                                    Some(None)
                                } else {
                                    let tys: Vec<Ty> = if attrs.is_c
                                        && let Some(order) =
                                            crate::program::adt_decl_field_order_hir(
                                                self.hir,
                                                adt.definition,
                                            )
                                        && order.len() == fields.len()
                                    {
                                        order
                                            .iter()
                                            .filter_map(|k| fields.get(k).map(|m| m.ty.clone()))
                                            .collect()
                                    } else {
                                        fields.values().map(|m| m.ty.clone()).collect()
                                    };
                                    self.flat_fields_layout_ty(env, &tys, attrs, active)
                                }
                            }
                            Ty::Tuple(items) => {
                                if items.iter().any(|m| {
                                    matches!(
                                        m.mode.mode,
                                        lang_syntax::syntax::Mode::Ref
                                            | lang_syntax::syntax::Mode::Shared
                                    )
                                }) {
                                    Some(None)
                                } else {
                                    let tys: Vec<Ty> = items.iter().map(|m| m.ty.clone()).collect();
                                    self.flat_fields_layout_ty(env, &tys, attrs, active)
                                }
                            }
                            other => match self.flat_layout_info_ty_inner(env, other, active) {
                                None => None,
                                Some(None) => Some(None),
                                Some(Some((sz, al))) => {
                                    Some(crate::TypedProgram::apply_layout_attrs(sz, al, attrs))
                                }
                            },
                        };
                        active.pop();
                        res
                    }
                    super::AdtKind::Sum => {
                        if self.is_pure_tag_sum_adt(adt) {
                            let n = if self.adts.dependent_adts.contains(&adt.definition) {
                                self.sum_variants(adt).len().max(1)
                            } else {
                                self.adts
                                    .sum_variant_payloads
                                    .get(&adt.definition)
                                    .map_or(1, std::collections::BTreeMap::len)
                            };
                            let base = if n <= 256 { (1, 1) } else { (2, 2) };
                            return Some(crate::TypedProgram::apply_layout_attrs(
                                base.0, base.1, attrs,
                            ));
                        }
                        let variants = self.sum_variants(adt);
                        if variants.is_empty() {
                            return match self
                                .imported
                                .type_meta
                                .get(&adt.definition)
                                .and_then(|m| m.flat_layout)
                            {
                                Some(crate::FlatLayoutMeta::Fixed { size, align, .. }) => {
                                    Some(Some((size, align)))
                                }
                                Some(crate::FlatLayoutMeta::NotFlat) | None => Some(None),
                            };
                        }
                        active.push((adt.definition, adt.arguments.clone()));
                        let tag_sz = if variants.len() <= 256 { 1u64 } else { 2u64 };
                        let mut max_payload_sz = 0u64;
                        let mut max_align = if attrs.is_packed { 1 } else { tag_sz };
                        for payloads in variants.values() {
                            match self.flat_fields_layout_ty(env, payloads, attrs, active) {
                                None => {
                                    active.pop();
                                    return None;
                                }
                                Some(None) => {
                                    active.pop();
                                    return Some(None);
                                }
                                Some(Some((psz, pal))) => {
                                    max_payload_sz = max_payload_sz.max(psz);
                                    max_align = max_align.max(pal);
                                }
                            }
                        }
                        active.pop();
                        let payload_align = if attrs.is_packed { 1 } else { max_align };
                        let Some(payload_off) =
                            crate::TypedProgram::align_up(tag_sz, payload_align)
                        else {
                            return Some(None);
                        };
                        let Some(raw_total) = payload_off.checked_add(max_payload_sz) else {
                            return Some(None);
                        };
                        Some(crate::TypedProgram::apply_layout_attrs(
                            raw_total, max_align, attrs,
                        ))
                    }
                }
            }
        }
    }

    pub(super) fn unwrap_raw_ty(&mut self, env: &Env, ty: &Ty, span: Span) -> Ty {
        let norm = self.normalize(ty);
        match &norm {
            Ty::Adt(adt)
                if adt.kind == super::AdtKind::Nominal
                    && !self.is_fully_accessible_in(adt, env.effective_scope()) =>
            {
                self.error(Code::E0308, span, "type representation is sealed");
                Ty::Unknown
            }
            Ty::Adt(adt) if adt.kind == super::AdtKind::Nominal => {
                if self.hir.unit_constructor(adt.definition) {
                    Ty::Unit
                } else {
                    self.representation(env, adt).unwrap_or(Ty::Unknown)
                }
            }
            Ty::Unknown | Ty::Param(_) | Ty::Infer(_) => Ty::Unknown,
            _ => {
                self.error(
                    Code::E0301,
                    span,
                    "'._' requires an accessible nominal wrapper type",
                );
                Ty::Unknown
            }
        }
    }

    pub(super) fn bind_variable(&mut self, id: u32, ty: &Ty) -> bool {
        let occurs = any_ty(ty, &mut |found| *found == Ty::Infer(id));
        if !occurs {
            if let Some(hint) = self.infer.slice_hints.remove(&id)
                && let Ty::Infer(target) = ty
            {
                self.infer.slice_hints.entry(*target).or_insert(hint);
            }
            if let Ty::Infer(target) = ty
                && self.infer.never_unified.contains(&id)
            {
                self.infer.never_unified.insert(*target);
            }
            self.infer.substitutions.insert(id, ty.clone());
        }
        !occurs
    }

    pub(super) fn finalize_generic_values(&self, args: &[GenericValue]) -> Vec<GenericValue> {
        args.iter()
            .map(|arg| match arg {
                GenericValue::Type(ty) => GenericValue::Type(self.finalize(ty)),
                GenericValue::Effects(row) => GenericValue::Effects(self.normalize_effect_row(row)),
                other => other.clone(),
            })
            .collect()
    }

    pub(crate) fn is_pure_tag_sum_adt(&mut self, adt: &super::Adt) -> bool {
        if adt.kind != super::AdtKind::Sum {
            return false;
        }
        if !self.adts.dependent_adts.contains(&adt.definition) {
            return crate::program::is_pure_tag_sum_def(
                self.hir,
                &self.imported.type_meta,
                adt.definition,
            );
        }
        if adt.is_linear
            || !Self::has_concrete_args(&adt.arguments)
            || self
                .guards
                .rep_active
                .iter()
                .any(|outer| outer.definition == adt.definition)
        {
            return false;
        }
        let variants = self.sum_variants(adt);
        !variants.is_empty() && variants.values().all(Vec::is_empty)
    }

    pub(super) fn has_concrete_args(args: &[GenericValue]) -> bool {
        args.iter().all(|arg| match arg {
            GenericValue::Type(ty) => !any_ty(ty, &mut |t| {
                matches!(t, Ty::Param(_) | Ty::Infer(_) | Ty::Unknown)
            }),
            _ => true,
        })
    }

    fn populate_dependent_adt_instantiations(
        &mut self,
        types: &HashMap<Span, Ty>,
        bindings: &HashMap<DefinitionId, Ty>,
        static_generic_arguments: &HashMap<Span, HashMap<DefinitionId, GenericValue>>,
    ) {
        let mut worklist: Vec<Ty> = Vec::new();
        worklist.extend(types.values().cloned());
        worklist.extend(bindings.values().cloned());
        self.callables.for_each_value(|sig| {
            for p in &sig.parameters {
                worklist.push(p.ty.clone());
            }
            worklist.push(sig.result.clone());
        });
        for args in static_generic_arguments.values() {
            for arg in args.values() {
                if let GenericValue::Type(ty) = arg {
                    worklist.push(ty.clone());
                }
            }
        }
        fn ty_size_exceeds(ty: &Ty, limit: usize, count: &mut usize) -> bool {
            *count += 1;
            if *count > limit {
                return true;
            }
            match ty {
                Ty::Refined(b, _) | Ty::Set(b) => ty_size_exceeds(b, limit, count),
                Ty::Array(m) => ty_size_exceeds(&m.ty, limit, count),
                Ty::Map(k, v) => {
                    ty_size_exceeds(k, limit, count) || ty_size_exceeds(&v.ty, limit, count)
                }
                Ty::Tuple(ms) => ms.iter().any(|m| ty_size_exceeds(&m.ty, limit, count)),
                Ty::Record(fs, _) => fs.values().any(|m| ty_size_exceeds(&m.ty, limit, count)),
                Ty::Adt(a) => a.arguments.iter().any(|arg| match arg {
                    GenericValue::Type(t) => ty_size_exceeds(t, limit, count),
                    _ => false,
                }),
                Ty::Callable(c) => {
                    c.parameters
                        .iter()
                        .any(|p| ty_size_exceeds(&p.ty, limit, count))
                        || ty_size_exceeds(&c.result, limit, count)
                }
                Ty::TypeValue(Some(t)) => ty_size_exceeds(t, limit, count),
                _ => false,
            }
        }
        let mut seen: Vec<(DefinitionId, Vec<GenericValue>)> = Vec::new();
        let mut per_def_count: HashMap<DefinitionId, usize> = HashMap::new();
        while let Some(ty) = worklist.pop() {
            let mut found = Vec::new();
            any_ty(&ty, &mut |t| {
                if let Ty::Adt(adt) = t
                    && self.adts.dependent_adts.contains(&adt.definition)
                    && Self::has_concrete_args(&adt.arguments)
                {
                    found.push(Arc::clone(adt));
                }
                false
            });
            for adt in found {
                let norm_args = self.finalize_generic_values(&adt.arguments);
                if seen
                    .iter()
                    .any(|(d, a)| *d == adt.definition && *a == norm_args)
                {
                    continue;
                }
                let entry_count = per_def_count.entry(adt.definition).or_insert(0);
                let mut arg_nodes = 0usize;
                let too_large = norm_args.iter().any(|a| match a {
                    GenericValue::Type(t) => ty_size_exceeds(t, 256, &mut arg_nodes),
                    _ => false,
                });
                if *entry_count >= 64 || too_large {
                    continue;
                }
                *entry_count += 1;
                seen.push((adt.definition, norm_args));
                if adt.kind == AdtKind::Nominal {
                    let def = self.hir.definition(adt.definition);
                    let env = Env::new(def.name.span.file, def.scope);
                    if let Some(rep) = self.representation(&env, &adt) {
                        worklist.push(self.finalize(&rep));
                    }
                } else {
                    let variants = self.sum_variants(&adt);
                    for payload in variants.into_values().flatten() {
                        worklist.push(self.finalize(&payload));
                    }
                }
            }
        }
    }

    pub(super) fn has_type_invariants(&self, def_id: DefinitionId) -> bool {
        let def = self.hir.definition(def_id);
        let Some(stmt) = def.stmt else {
            return false;
        };
        let ast = self.ast(def.name.span.file);
        let has_ast_invariant = match &ast.stmt(stmt).value.kind {
            syntax::StmtKind::Type(decl) => matches!(
                decl.definition,
                syntax::TypeDefinition::Data(ty_id)
                    if matches!(
                        ast.ty(ty_id).value,
                        syntax::Type::Refined(..)
                            | syntax::Type::Range { .. }
                            | syntax::Type::Literal(_)
                            | syntax::Type::TypeSet(_)
                    )
            ),
            _ => false,
        };
        has_ast_invariant
            || self
                .adts
                .nominal_layouts
                .get(&def_id)
                .is_some_and(|rep| matches!(self.normalize(rep), Ty::Refined(..) | Ty::Literal(_)))
            || self
                .adts
                .instantiated_nominal_layouts
                .get(&def_id)
                .is_some_and(|entries| {
                    entries.iter().any(|(_, rep)| {
                        matches!(self.normalize(rep), Ty::Refined(..) | Ty::Literal(_))
                    })
                })
    }

    pub(super) fn contains_live_member_schema_deep(
        &mut self,
        env: &Env,
        ty: &Ty,
        seen: &mut HashSet<DefinitionId>,
    ) -> bool {
        match self.normalize(ty) {
            Ty::Refined(base, _) => self.contains_live_member_schema_deep(env, &base, seen),
            Ty::Array(m) | Ty::Map(_, m) => {
                m.mode.variable
                    || m.mode.mode != Mode::Plain
                    || self.contains_live_member_schema_deep(env, &m.ty, seen)
            }
            Ty::Tuple(ms) => ms.iter().any(|m| {
                m.mode.variable
                    || m.mode.mode != Mode::Plain
                    || self.contains_live_member_schema_deep(env, &m.ty, seen)
            }),
            Ty::Record(fields, _) => fields.values().any(|m| {
                m.mode.variable
                    || m.mode.mode != Mode::Plain
                    || self.contains_live_member_schema_deep(env, &m.ty, seen)
            }),
            Ty::Adt(adt) => {
                if !seen.insert(adt.definition) {
                    return false;
                }
                let res = adt.arguments.iter().any(|arg| match arg {
                    GenericValue::Type(t) => self.contains_live_member_schema_deep(env, t, seen),
                    _ => false,
                }) || match adt.kind {
                    AdtKind::Nominal => {
                        if let Some(rep) = self.representation(env, &adt) {
                            self.contains_live_member_schema_deep(env, &rep, seen)
                        } else {
                            self.imported
                                .type_meta
                                .get(&adt.definition)
                                .is_some_and(|meta| meta.has_live_members)
                        }
                    }
                    AdtKind::Sum => {
                        let variants = self.sum_variants(&adt);
                        if variants.is_empty() {
                            self.imported
                                .type_meta
                                .get(&adt.definition)
                                .is_some_and(|meta| meta.has_live_members)
                        } else {
                            variants.values().flatten().any(|payload| {
                                self.contains_live_member_schema_deep(env, payload, seen)
                            })
                        }
                    }
                };
                if !adt.arguments.is_empty() {
                    seen.remove(&adt.definition);
                }
                res
            }
            _ => false,
        }
    }

    /// GC-cycle-safe structural Inductive Acyclicity check (RFC §4.2):
    /// returns `true` iff `ty` has a mutation-free spine (`!var`, plain immutable members),
    /// strict positivity (no callables on the spine), and no sealed opaque boundary.
    pub(super) fn is_inductively_acyclic(&mut self, env: &Env, ty: &Ty) -> bool {
        let mut seen = HashSet::new();
        self.is_inductively_acyclic_inner(env, ty, &mut seen)
    }

    fn is_inductively_acyclic_inner(
        &mut self,
        env: &Env,
        ty: &Ty,
        seen: &mut HashSet<DefinitionId>,
    ) -> bool {
        let norm = self.normalize(ty);
        match norm {
            Ty::Bool
            | Ty::Int
            | Ty::F32
            | Ty::F64
            | Ty::Str
            | Ty::Bytes
            | Ty::Unit
            | Ty::Never
            | Ty::Literal(_) => true,
            Ty::Refined(base, _) => self.is_inductively_acyclic_inner(env, &base, seen),
            Ty::Tuple(items) => items.iter().all(|m| {
                !m.mode.variable
                    && m.mode.mode == Mode::Plain
                    && self.is_inductively_acyclic_inner(env, &m.ty, seen)
            }),
            Ty::Array(item) => {
                !item.mode.variable
                    && item.mode.mode == Mode::Plain
                    && self.is_inductively_acyclic_inner(env, &item.ty, seen)
            }
            Ty::Map(k, v) => {
                !v.mode.variable
                    && v.mode.mode == Mode::Plain
                    && self.is_inductively_acyclic_inner(env, &k, seen)
                    && self.is_inductively_acyclic_inner(env, &v.ty, seen)
            }
            Ty::Set(e) => self.is_inductively_acyclic_inner(env, &e, seen),
            Ty::Record(fields, open) => {
                !open
                    && fields.values().all(|m| {
                        !m.mode.variable
                            && m.mode.mode == Mode::Plain
                            && self.is_inductively_acyclic_inner(env, &m.ty, seen)
                    })
            }
            Ty::Adt(adt) => {
                if !self.is_fully_accessible_in(&adt, env.effective_scope()) {
                    return false;
                }
                if !seen.insert(adt.definition) {
                    // Already checking this ADT on the current positive spine.
                    return true;
                }
                let args_ok = adt.arguments.iter().all(|arg| match arg {
                    GenericValue::Type(t) => self.is_inductively_acyclic_inner(env, t, seen),
                    _ => true,
                });
                let body_ok = args_ok
                    && match adt.kind {
                        AdtKind::Nominal => self
                            .representation(env, &adt)
                            .is_some_and(|rep| self.is_inductively_acyclic_inner(env, &rep, seen)),
                        AdtKind::Sum => {
                            let variants = self.sum_variants(&adt);
                            variants.values().flatten().all(|payload| {
                                self.is_inductively_acyclic_inner(env, payload, seen)
                            })
                        }
                    };
                if !adt.arguments.is_empty() {
                    seen.remove(&adt.definition);
                }
                body_ok
            }
            Ty::Callable(_)
            | Ty::TypeFn { .. }
            | Ty::Param(_)
            | Ty::Domain(_)
            | Ty::Infer(_)
            | Ty::Projection(..)
            | Ty::Computed(_)
            | Ty::TypeValue(_)
            | Ty::Fragment(..)
            | Ty::SumSpec(_)
            | Ty::Entity(_)
            | Ty::Unknown => false,
        }
    }

    pub(super) fn record_structural_subterms(
        &self,
        env: &mut Env,
        pattern: syntax::PatternId,
        scrutinee: syntax::ExprId,
    ) {
        let ast = self.ast(env.ctx.file);
        let parent_def = match &ast.expr(scrutinee).value {
            syntax::Expr::Path(p) => self.resolve(p.span),
            _ => None,
        };
        let Some(parent) = parent_def else {
            return;
        };
        if self.locals.live.contains(&parent) {
            return;
        }
        self.collect_strict_subterm_bindings(env, pattern, parent, false);
    }

    fn collect_strict_subterm_bindings(
        &self,
        env: &mut Env,
        pattern: syntax::PatternId,
        parent: DefinitionId,
        inside_deconstruct: bool,
    ) {
        let ast = self.ast(env.ctx.file);
        match &ast.pattern(pattern).value {
            syntax::Pattern::Binding(st, name) if inside_deconstruct => {
                if !st.variable
                    && st.mode == Mode::Plain
                    && let Some(id) = self.resolve(name.span)
                {
                    env.frame.structural_parents.insert(id, parent);
                }
            }
            syntax::Pattern::Rest(Some(name)) if inside_deconstruct => {
                if let Some(id) = self.resolve(name.span) {
                    env.frame.structural_parents.insert(id, parent);
                }
            }
            syntax::Pattern::DynamicConstructor {
                payload: Some(p), ..
            } => {
                self.collect_strict_subterm_bindings(env, *p, parent, true);
            }
            syntax::Pattern::Constructor(_, Some(args)) | syntax::Pattern::Wrap(_, args) => {
                for &a in args {
                    self.collect_strict_subterm_bindings(env, a, parent, true);
                }
            }
            syntax::Pattern::Tuple(items)
            | syntax::Pattern::Slice {
                elements: items, ..
            } => {
                for &i in items {
                    self.collect_strict_subterm_bindings(env, i, parent, true);
                }
            }
            syntax::Pattern::Record { fields, .. } => {
                for f in fields {
                    if let Some(p) = f.pattern {
                        self.collect_strict_subterm_bindings(env, p, parent, true);
                    } else if !f.storage.variable
                        && f.storage.mode == Mode::Plain
                        && let Some(id) = self.resolve(f.name.span)
                    {
                        env.frame.structural_parents.insert(id, parent);
                    }
                }
            }
            syntax::Pattern::Subset { binding, .. }
            | syntax::Pattern::Typed {
                pattern: binding, ..
            } => {
                self.collect_strict_subterm_bindings(env, *binding, parent, inside_deconstruct);
            }
            _ => {}
        }
    }

    pub(super) fn is_structural_subterm_of(
        &self,
        env: &Env,
        expr: syntax::ExprId,
        ancestor: DefinitionId,
    ) -> bool {
        let ast = self.ast(env.ctx.file);
        match &ast.expr(expr).value {
            syntax::Expr::Path(p) => {
                let Some(mut cur) = self.resolve(p.span) else {
                    return false;
                };
                let mut steps = 0usize;
                while let Some(&parent) = env.frame.structural_parents.get(&cur) {
                    if parent == ancestor {
                        return true;
                    }
                    cur = parent;
                    steps += 1;
                    if steps > 32 {
                        break;
                    }
                }
                false
            }
            syntax::Expr::Member { base, .. } | syntax::Expr::Raw { base, .. } => {
                if let syntax::Expr::Path(p) = &ast.expr(*base).value
                    && self.resolve(p.span) == Some(ancestor)
                {
                    return true;
                }
                self.is_structural_subterm_of(env, *base, ancestor)
            }
            _ => false,
        }
    }

    pub(super) fn define_name(&mut self, name: &Name, ty: Ty) {
        if let Some(id) = self.resolve(name.span) {
            self.bindings.insert(id, ty);
        }
    }
}

impl Checker<'_> {
    pub(super) fn check_resource_privacy(&mut self) {
        use std::collections::VecDeque;
        let mut queue: VecDeque<(Span, Span)> = VecDeque::new();
        let mut visited: HashSet<DefinitionId> = HashSet::new();

        for (id, def) in self.hir.definitions() {
            if def.visibility != syntax::Visibility::Public
                || def.name.span.file == FileId::BUILTIN
                || self.hir.is_stdlib_file(def.name.span.file)
            {
                continue;
            }
            let file = self.hir.file(def.name.span.file);
            if file.kind != lang_syntax::parser::FileKind::Module {
                continue;
            }
            let Some(stmt_id) = def.stmt else {
                continue;
            };
            let stmt = file.ast.stmt(stmt_id);
            match &stmt.value.kind {
                StmtKind::Function(fun) if fun.is_meta => {
                    visited.insert(id);
                    queue.push_back((stmt.span, def.name.span));
                }
                StmtKind::Function(fun) => {
                    for g in &fun.generics {
                        if let Some(d) = &g.default {
                            let s = match d {
                                syntax::GenericArg::Type(t) => file.ast.ty(*t).span,
                                syntax::GenericArg::Value(e) => file.ast.expr(*e).span,
                                syntax::GenericArg::Mode(_) | syntax::GenericArg::Effect(_, _) => {
                                    continue;
                                }
                            };
                            queue.push_back((s, def.name.span));
                        }
                    }
                    for p in &fun.signature.params {
                        if let Some(d) = p.default {
                            queue.push_back((file.ast.expr(d).span, def.name.span));
                        }
                    }
                }
                StmtKind::Type(decl) if !decl.rep_vis.is_sealed() => {
                    visited.insert(id);
                    queue.push_back((stmt.span, def.name.span));
                }
                StmtKind::Binding(binding) if binding.is_meta => {
                    visited.insert(id);
                    queue.push_back((stmt.span, def.name.span));
                }
                _ => {}
            }
        }

        let span_contains_embedded =
            |stmt_span: Span, embedded: &HashMap<Span, (String, Arc<[u8]>)>| {
                embedded.keys().any(|s| {
                    s.file == stmt_span.file && s.start >= stmt_span.start && s.end <= stmt_span.end
                })
            };

        let macros = self.macro_resources();
        queue.extend(macros.keys().map(|&span| (span, span)));
        let mut reported: HashSet<(Span, DefinitionId)> = HashSet::new();
        while let Some((scan_span, origin_span)) = queue.pop_front() {
            for (ref_span, target_id) in self
                .hir
                .references_within(scan_span)
                .chain(macros.get(&scan_span).into_iter().flatten().copied())
            {
                let target_def = self.hir.definition(target_id);
                if target_def.name.span.file == FileId::BUILTIN
                    || self.hir.is_stdlib_file(target_def.name.span.file)
                {
                    continue;
                }
                let Some(target_stmt_id) = target_def.stmt else {
                    continue;
                };
                let target_file = self.hir.file(target_def.name.span.file);
                let target_stmt = target_file.ast.stmt(target_stmt_id);
                match &target_stmt.value.kind {
                    StmtKind::Function(fun) if fun.is_meta => {
                        if target_def.visibility != syntax::Visibility::Public
                            && span_contains_embedded(
                                target_stmt.span,
                                &self.staging.embedded_resources,
                            )
                            && reported.insert((ref_span, target_id))
                        {
                            self.error(
                                Code::E0201,
                                ref_span,
                                format!(
                                    "exported static declaration cannot reference non-public resource '{}'",
                                    target_def.name.value
                                ),
                            );
                        } else if visited.insert(target_id) {
                            queue.push_back((target_stmt.span, origin_span));
                        }
                    }
                    StmtKind::Type(decl) if !decl.rep_vis.is_sealed() => {
                        if visited.insert(target_id) {
                            queue.push_back((target_stmt.span, origin_span));
                        }
                    }
                    StmtKind::Binding(binding)
                        if binding.is_meta
                            && target_def.visibility != syntax::Visibility::Public =>
                    {
                        if span_contains_embedded(
                            target_stmt.span,
                            &self.staging.embedded_resources,
                        ) {
                            if reported.insert((ref_span, target_id)) {
                                self.error(
                                    Code::E0201,
                                    ref_span,
                                    format!(
                                        "exported static declaration cannot reference non-public resource '{}'",
                                        target_def.name.value
                                    ),
                                );
                            }
                        } else if visited.insert(target_id) {
                            queue.push_back((target_stmt.span, origin_span));
                        }
                    }
                    _ => {}
                }
            }
        }
    }
}
