use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet, HashMap, HashSet},
    sync::{Arc, OnceLock},
};

use lang_hir::{DefinitionId, Program, ScopeId};
use lang_source::span::Span;
use lang_syntax::syntax::{Mode, RepVisibility, StmtKind, Type, TypeDefinition, TypeKind, Variant};

use crate::{
    Adt, AdtKind, Callable, CompositeKind, GenericValue, ImportedTypeMeta, InherentLiveKind,
    MemberMode, Parameter, StateClause, Ty, Value, WritableKind, check, effects,
    nested_type_argument, proofs, reception, staging,
};

pub(crate) fn is_pure_tag_sum_def(
    hir: &Program,
    imported_meta: &HashMap<DefinitionId, ImportedTypeMeta>,
    id: DefinitionId,
) -> bool {
    fn walk(
        hir: &Program,
        imported_meta: &HashMap<DefinitionId, ImportedTypeMeta>,
        id: DefinitionId,
        active: &mut HashSet<DefinitionId>,
    ) -> bool {
        let def = hir.definition(id);
        let Some(stmt) = def.stmt else {
            return imported_meta
                .get(&id)
                .is_some_and(|meta| meta.composite == Some(CompositeKind::No));
        };
        let ast = &hir.file(def.name.span.file).ast;
        let StmtKind::Type(decl) = &ast.stmt(stmt).value.kind else {
            return false;
        };
        if decl.is_linear {
            return false;
        }
        if decl.kind == TypeKind::Alias
            && let TypeDefinition::Data(ty_id) = &decl.definition
            && let Type::Named(path) = &ast.ty(*ty_id).value
            && let Some(target_id) = hir
                .resolve(path.span)
                .and_then(lang_hir::Resolution::definition)
        {
            if !active.insert(id) {
                return false;
            }
            let ok = walk(hir, imported_meta, target_id, active);
            active.remove(&id);
            return ok;
        }
        let TypeDefinition::Sum(variants) = &decl.definition else {
            return false;
        };
        if variants.is_empty() {
            return imported_meta
                .get(&id)
                .is_some_and(|meta| meta.composite == Some(CompositeKind::No));
        }
        if !active.insert(id) {
            return false;
        }
        let mut saw_any = false;
        let ok = variants.iter().all(|variant| match variant {
            Variant::Constructor { payload, .. } => {
                saw_any = true;
                payload.is_none()
            }
            Variant::Spread(ty_id) => {
                let Type::Named(path) = &ast.ty(*ty_id).value else {
                    return false;
                };
                let Some(target_id) = hir
                    .resolve(path.span)
                    .and_then(lang_hir::Resolution::definition)
                else {
                    return false;
                };
                saw_any = true;
                walk(hir, imported_meta, target_id, active)
            }
        });
        active.remove(&id);
        ok && saw_any
    }
    walk(hir, imported_meta, id, &mut HashSet::new())
}

pub(crate) fn adt_decl_field_order_hir(hir: &Program, def_id: DefinitionId) -> Option<Vec<String>> {
    let def = hir.definition(def_id);
    let stmt = def.stmt?;
    let ast = &hir.file(def.name.span.file).ast;
    let StmtKind::Type(decl) = &ast.stmt(stmt).value.kind else {
        return None;
    };
    let TypeDefinition::Data(rep) = &decl.definition else {
        return None;
    };
    let peeled = lang_hir::Program::peel_refined_ty(ast, *rep);
    if let Type::Record { fields, .. } = &ast.ty(peeled).value {
        Some(fields.iter().map(|f| f.name.value.clone()).collect())
    } else {
        None
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SliceViewKind {
    BytesToU8Slice,
    SysBufToSlice,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NarrowDropCause {
    OverlappingWrite,
    OpenStateCall,
    AliasingMut,
}

impl NarrowDropCause {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::OverlappingWrite => "overlapping_write",
            Self::OpenStateCall => "open_state_call",
            Self::AliasingMut => "aliasing_mut",
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NarrowDrop {
    pub span: Span,
    pub path: String,
    pub cause: NarrowDropCause,
}

/// Compile-time staging plans, static evaluation caches, and meta-branch decisions.
#[derive(Default)]
pub struct StagingTables {
    pub static_values: HashMap<Span, Value>,
    pub(crate) meta_calls: HashMap<Span, staging::MetaCall>,
    pub(crate) static_folds: HashMap<Span, staging::StaticFold>,
    pub(crate) static_type_checks: Vec<(Span, staging::StaticTypeCheck)>,
    pub(crate) static_conditions: HashMap<Span, staging::StaticCondition>,
    pub(crate) static_matches: HashMap<Span, staging::StaticMatch>,
    pub(crate) static_mapped: HashMap<Span, staging::StaticMapped>,
    pub concrete_mapped: HashMap<Span, Vec<Value>>,
    pub concrete_mapped_records: HashMap<Span, Vec<(String, Value)>>,
    pub(crate) static_dynamic_members: HashMap<Span, staging::StaticDynamicMember>,
    pub concrete_dynamic_tags: HashMap<Span, String>,
    pub concrete_dynamic_targets: HashMap<Span, DefinitionId>,
    pub(crate) static_generic_wraps: HashMap<Span, staging::StaticGenericWrap>,
    pub(crate) static_match_recurs: HashMap<Span, staging::StaticMatchRecur>,
    pub specialized_match_arms: HashMap<Span, Vec<Vec<staging::SpecializedMatchArm>>>,
    pub meta_if_decisions: HashMap<Span, bool>,
    pub meta_match_decisions: HashMap<Span, usize>,
    pub meta_match_bindings: HashMap<Span, BTreeMap<DefinitionId, Ty>>,
    pub unreachable_match_arms: Vec<Span>,
    pub(crate) static_generic_arguments: HashMap<Span, HashMap<DefinitionId, GenericValue>>,
    pub(crate) static_budget: u64,
    /// Only checked bodies have expression facts such as tuple payload packing.
    /// Embedded functions may have a declared signature but no checked body.
    pub(crate) checked_bodies: HashSet<DefinitionId>,
    pub meta_parameters: HashSet<DefinitionId>,
    /// Embedded resource resolutions keyed by the `path` argument span of `Meta::embed_text` /
    /// `Meta::embed_bytes`, storing `(normalized_rel_or_blob_uri, payload_bytes)`.
    pub embedded_resources: HashMap<Span, (String, Arc<[u8]>)>,
}

/// Static proof, narrowing, termination, and exported proof facts.
#[derive(Default)]
pub struct ProofTables {
    pub execution: crate::execution::ExecutionFacts,
    pub narrowings: HashMap<Span, usize>,
    pub narrow_drops: Vec<NarrowDrop>,
    pub proved_ops: HashSet<Span>,
    pub proved_small_shifts: HashSet<Span>,
    pub proved_checked_ops: HashSet<Span>,
    pub proved_conditions: HashMap<Span, bool>,
    pub proved_terminating_loops: HashSet<Span>,
    pub zero_jump_loops: HashSet<Span>,
    pub recur_varying_outer: HashMap<Span, HashSet<Span>>,
    pub drained_containers: HashMap<Span, Vec<Span>>,
    /// Whole mutable linear containers proved empty upon returning from a call.
    pub drained_after_call: HashMap<Span, Vec<Span>>,
    pub proved_terminating_fns: HashSet<DefinitionId>,
    pub proved_type_acyclic_fns: HashSet<DefinitionId>,
    pub exported_param_proofs: BTreeMap<DefinitionId, Vec<proofs::ExportProof>>,
    pub exported_return_proofs: BTreeMap<DefinitionId, Vec<proofs::ExportProof>>,
    pub exported_type_invariants: BTreeMap<DefinitionId, Vec<proofs::ExportProof>>,
    pub disjoint_index_pairs: HashSet<(Span, Span)>,
    pub via_non_shared_required: HashMap<DefinitionId, HashSet<DefinitionId>>,
    /// Proven integer interval `(lo, hi)` for runtime `int` expressions, used by `@gc` analysis
    /// and MIR unboxed machine-width lowering.
    pub expr_int_bounds: HashMap<Span, (i128, i128)>,
    /// Proven entry integer interval `(lo, hi)` for runtime `int` parameters after seeding
    /// parameter `|>` refinements and signature `where` invariants.
    pub param_int_bounds: HashMap<DefinitionId, (i128, i128)>,
    /// `Expr::Cast` spans whose inner value relied on `Some(&target)` expected type propagation.
    pub cast_relied_on_expected: HashSet<Span>,
    /// Loop `where` invariant clause spans provably redundant (entailed by unseeded widening).
    pub redundant_loop_invariants: HashSet<Span>,
    /// `where recur(...)` measure spans redundant because automatic SCT already proves termination.
    pub redundant_recur_measures: HashSet<Span>,
    /// Entry `where` precondition spans redundant because parameter types/prior clauses entail them.
    pub redundant_where_clauses: HashSet<Span>,
    /// Local `let x: T = rhs` type annotation spans unambiguously identical to `rhs`.
    pub redundant_local_annotations: HashSet<Span>,
    /// Call/wrap explicit generic argument spans inferable from value arguments.
    pub redundant_generic_args: HashSet<Span>,
    /// Closure parameter `: Type` annotation spans inferable from contextual callable type.
    pub redundant_closure_param_tys: HashSet<Span>,
    /// Private helper `where ->` postcondition spans entailed by automatic summary.
    pub redundant_private_postconditions: HashSet<Span>,
}

/// Flattened operation binding recorded for a whole-effect handler (`with Eff = record`).
#[derive(Clone)]
pub struct EffectHandlerOp {
    pub operation: DefinitionId,
    pub field: String,
    pub effect_label: String,
    pub instance: effects::Instance,
}

/// Outer container of a structured call. Record labels are kept in
/// evaluation order. A stored record already uses canonical field order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum JoinShape {
    Unit,
    Tuple,
    Record(Vec<String>),
    Array,
}

/// A structural join remains a one-argument call. The callback contract is
/// per slot so independent effects and result origins are never conflated.
/// A literal exposes its branches directly to access checking before storage.
#[derive(Clone)]
pub struct JoinCall {
    pub shape: JoinShape,
    pub input: lang_syntax::syntax::ExprId,
    pub literal: Option<Vec<lang_syntax::syntax::Argument>>,
    /// Original branch expressions of a literal or a known immutable
    /// binding. These provide evidence only. They are never re-evaluated.
    pub origins: Option<Vec<lang_syntax::syntax::ExprId>>,
    pub branches: Arc<Callable>,
    pub worker: Option<DefinitionId>,
}

/// Resolved effect instances, operations, and polymorphic effect applications.
#[derive(Default)]
pub struct EffectTables {
    pub joins: HashMap<Span, JoinCall>,
    pub effect_instances: BTreeMap<String, effects::Instance>,
    pub(crate) effect_instance_variants: HashMap<String, Vec<effects::Instance>>,
    pub operation_effects: HashMap<Span, String>,
    pub operation_instances: HashMap<Span, effects::Instance>,
    pub effect_handler_ops: HashMap<Span, Vec<EffectHandlerOp>>,
    pub effect_handler_labels: HashMap<Span, Vec<String>>,
    pub effect_clause_expansions: HashMap<Span, (Vec<String>, Vec<DefinitionId>)>,
    pub effect_applications: HashMap<Span, Vec<String>>,
    /// Declared labels in signature order, before union with row arguments.
    pub instantiated_labels: HashMap<Span, Vec<String>>,
    /// Formal callback types with explicit effect labels specialized at the
    /// call site. Preserve their declared order and keep row variables separate.
    pub callback_types: HashMap<(Span, DefinitionId, usize), Ty>,
    pub effect_var_applications: HashMap<Span, Vec<DefinitionId>>,
    pub with_call_effects: HashMap<Span, Vec<String>>,
    pub with_call_effect_vars: HashMap<Span, Vec<DefinitionId>>,
}

pub(crate) type SumVariantMap = BTreeMap<String, Vec<Ty>>;
pub(crate) type SumVariantModeMap = BTreeMap<String, Vec<MemberMode>>;
pub(crate) type InstantiatedNominalLayouts = Vec<(Vec<GenericValue>, Ty)>;
pub(crate) type InstantiatedSumVariants = Vec<(Vec<GenericValue>, SumVariantMap)>;
pub(crate) type InstantiatedSumVariantModes = Vec<(Vec<GenericValue>, SumVariantModeMap)>;

/// Parsed `Sys::Layout` attribute on a nominal/sum declaration.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct LayoutAttrs {
    pub is_c: bool,
    pub is_packed: bool,
    pub min_align: Option<u64>,
}

/// Parsed compiler-recognized metadata attributes on a nominal/sum declaration
/// (`Meta::NonPortable`, `Meta::Owns<T>`, `Meta::MustHandle`, `Meta::Opaque`, `Meta::ConsumeOnly`).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct PortabilityAttrs {
    pub thread_local: bool,
    pub owns_params: Vec<usize>,
    pub must_inspect: bool,
    pub opaque: bool,
    pub no_borrow: bool,
}

pub(crate) struct GadtUnifyResult {
    pub(crate) decl_subst: HashMap<DefinitionId, GenericValue>,
    pub(crate) outer_eqs: BTreeMap<DefinitionId, Ty>,
}

fn resolve_eqs(ty: &Ty, outer_eqs: &BTreeMap<DefinitionId, Ty>) -> Ty {
    let mut cur = ty.clone();
    let mut steps = 0usize;
    while let Ty::Param(p) = cur {
        let Some(next) = outer_eqs.get(&p) else {
            break;
        };
        if *next == cur || steps >= 16 {
            break;
        }
        cur = next.clone();
        steps += 1;
    }
    cur
}

fn gadt_ty_compatible(domain_member: &Ty, candidate: &Ty) -> bool {
    if domain_member == candidate
        || matches!(domain_member, Ty::Unknown | Ty::Infer(_) | Ty::Param(_))
        || matches!(candidate, Ty::Unknown | Ty::Infer(_) | Ty::Param(_))
    {
        return true;
    }
    match (domain_member, candidate) {
        (Ty::Refined(db, _), Ty::Refined(cb, _)) => gadt_ty_compatible(db, cb),
        (Ty::Adt(a), Ty::Adt(b)) => {
            a.definition == b.definition
                && a.arguments.len() == b.arguments.len()
                && a.arguments
                    .iter()
                    .zip(&b.arguments)
                    .all(|(x, y)| match (x, y) {
                        (GenericValue::Type(xt), GenericValue::Type(yt)) => {
                            gadt_ty_compatible(xt, yt)
                        }
                        _ => x == y,
                    })
        }
        (Ty::Tuple(a), Ty::Tuple(b)) => {
            a.len() == b.len()
                && a.iter()
                    .zip(b)
                    .all(|(x, y)| x.mode == y.mode && gadt_ty_compatible(&x.ty, &y.ty))
        }
        (Ty::Array(a), Ty::Array(b)) => a.mode == b.mode && gadt_ty_compatible(&a.ty, &b.ty),
        (Ty::Map(ak, av), Ty::Map(bk, bv)) => {
            av.mode == bv.mode && gadt_ty_compatible(ak, bk) && gadt_ty_compatible(&av.ty, &bv.ty)
        }
        (Ty::Set(a), Ty::Set(b)) => gadt_ty_compatible(a, b),
        (Ty::Record(a, ao), Ty::Record(b, bo)) => {
            ao == bo
                && a.len() == b.len()
                && a.iter().all(|(k, av)| {
                    b.get(k)
                        .is_some_and(|bv| av.mode == bv.mode && gadt_ty_compatible(&av.ty, &bv.ty))
                })
        }
        _ => false,
    }
}

fn unify_gadt_ty(
    r: &Ty,
    s: &Ty,
    outer_eqs: &mut BTreeMap<DefinitionId, Ty>,
    env_domains: Option<&HashMap<DefinitionId, Vec<Ty>>>,
) -> bool {
    let r = resolve_eqs(r, outer_eqs);
    let s = resolve_eqs(s, outer_eqs);
    if r == s {
        return true;
    }
    if matches!(r, Ty::Infer(_) | Ty::Unknown) || matches!(s, Ty::Infer(_) | Ty::Unknown) {
        return true;
    }
    match (&r, &s) {
        (Ty::Param(p), Ty::Param(q)) => {
            // Prefer mapping the right-hand param `q` to `p` so declaration-order params stay canonical.
            let target = Ty::Param(*p);
            let mut single = HashMap::new();
            single.insert(*q, GenericValue::Type(target.clone()));
            for val in outer_eqs.values_mut() {
                *val = check::substitute(val, &single);
            }
            outer_eqs.insert(*q, target);
            true
        }
        (Ty::Param(p), other) | (other, Ty::Param(p)) => {
            if check::any_ty(other, &mut |t| matches!(t, Ty::Param(q) if q == p)) {
                return false;
            }
            if let Some(domains) = env_domains
                && let Some(dom) = domains.get(p)
                && !dom.is_empty()
                && !dom.iter().any(|m| gadt_ty_compatible(m, other))
            {
                return false;
            }
            let mut single = HashMap::new();
            single.insert(*p, GenericValue::Type(other.clone()));
            for val in outer_eqs.values_mut() {
                *val = check::substitute(val, &single);
            }
            outer_eqs.insert(*p, other.clone());
            true
        }
        (Ty::Adt(a), Ty::Adt(b)) => {
            a.definition == b.definition
                && a.arguments.len() == b.arguments.len()
                && a.arguments
                    .iter()
                    .zip(&b.arguments)
                    .all(|(aa, ba)| match (aa, ba) {
                        (GenericValue::Type(at), GenericValue::Type(bt)) => {
                            unify_gadt_ty(at, bt, outer_eqs, env_domains)
                        }
                        _ => aa == ba,
                    })
        }
        (Ty::Array(a), Ty::Array(b)) => {
            a.mode == b.mode && unify_gadt_ty(&a.ty, &b.ty, outer_eqs, env_domains)
        }
        (Ty::Map(ak, av), Ty::Map(bk, bv)) => {
            av.mode == bv.mode
                && unify_gadt_ty(ak, bk, outer_eqs, env_domains)
                && unify_gadt_ty(&av.ty, &bv.ty, outer_eqs, env_domains)
        }
        (Ty::Set(a), Ty::Set(b)) => unify_gadt_ty(a, b, outer_eqs, env_domains),
        (Ty::Tuple(a), Ty::Tuple(b)) => {
            a.len() == b.len()
                && a.iter().zip(b).all(|(x, y)| {
                    x.mode == y.mode && unify_gadt_ty(&x.ty, &y.ty, outer_eqs, env_domains)
                })
        }
        (Ty::Record(a, ao), Ty::Record(b, bo)) => {
            ao == bo
                && a.len() == b.len()
                && a.iter().all(|(k, av)| {
                    b.get(k).is_some_and(|bv| {
                        av.mode == bv.mode && unify_gadt_ty(&av.ty, &bv.ty, outer_eqs, env_domains)
                    })
                })
        }
        (Ty::Callable(a), Ty::Callable(b)) => {
            a.parameters.len() == b.parameters.len()
                && a.result_mode == b.result_mode
                && a.parameters.iter().zip(&b.parameters).all(|(x, y)| {
                    x.mode == y.mode && unify_gadt_ty(&x.ty, &y.ty, outer_eqs, env_domains)
                })
                && unify_gadt_ty(&a.result, &b.result, outer_eqs, env_domains)
        }
        (Ty::Refined(ab, ar), Ty::Refined(bb, br)) => {
            ar == br && unify_gadt_ty(ab, bb, outer_eqs, env_domains)
        }
        (Ty::Literal(a), Ty::Literal(b)) => a == b,
        (Ty::TypeValue(Some(a)), Ty::TypeValue(Some(b))) => {
            unify_gadt_ty(a, b, outer_eqs, env_domains)
        }
        _ => false,
    }
}

/// Unifies a GADT variant's result index arguments (`variant_indices`, written in terms of
/// `decl_param_ids`) against a scrutinee ADT's arguments (`scrutinee_args`).
///
/// Returns `None` when the variant is statically unreachable for `scrutinee_args`.
pub(crate) fn unify_gadt_variant(
    decl_param_ids: &[DefinitionId],
    variant_indices: &[GenericValue],
    scrutinee_args: &[GenericValue],
    env_domains: Option<&HashMap<DefinitionId, Vec<Ty>>>,
) -> Option<GadtUnifyResult> {
    if variant_indices.len() != scrutinee_args.len() {
        return None;
    }
    let mut decl_subst: HashMap<DefinitionId, GenericValue> = HashMap::new();
    let mut outer_eqs: BTreeMap<DefinitionId, Ty> = BTreeMap::new();
    for (v_arg, s_arg) in variant_indices.iter().zip(scrutinee_args) {
        if let GenericValue::Type(Ty::Param(pid)) = v_arg
            && decl_param_ids.contains(pid)
        {
            if let Some(existing) = decl_subst.get(pid).cloned() {
                match (&existing, s_arg) {
                    (GenericValue::Type(et), GenericValue::Type(st)) => {
                        if !unify_gadt_ty(et, st, &mut outer_eqs, env_domains) {
                            return None;
                        }
                    }
                    (e, s) => {
                        if e != s {
                            return None;
                        }
                    }
                }
            } else {
                decl_subst.insert(*pid, s_arg.clone());
            }
            continue;
        }
        match (v_arg, s_arg) {
            (GenericValue::Type(vt), GenericValue::Type(st)) => {
                if !unify_gadt_ty(vt, st, &mut outer_eqs, env_domains) {
                    return None;
                }
            }
            (GenericValue::Data(vd), GenericValue::Type(Ty::Literal(sd)))
            | (GenericValue::Type(Ty::Literal(vd)), GenericValue::Data(sd)) => {
                if vd != sd {
                    return None;
                }
            }
            (
                GenericValue::Data(_),
                GenericValue::Type(Ty::Param(_) | Ty::Infer(_) | Ty::Unknown),
            )
            | (
                GenericValue::Type(Ty::Param(_) | Ty::Infer(_) | Ty::Unknown),
                GenericValue::Data(_),
            ) => {}
            (a, b) => {
                if a != b {
                    return None;
                }
            }
        }
    }
    let non_decl_eqs: HashMap<DefinitionId, GenericValue> = outer_eqs
        .iter()
        .filter(|(k, _)| !decl_param_ids.contains(k))
        .map(|(&k, v)| (k, GenericValue::Type(v.clone())))
        .collect();
    if !non_decl_eqs.is_empty() {
        for val in decl_subst.values_mut() {
            if let GenericValue::Type(ty) = val {
                *ty = check::substitute(ty, &non_decl_eqs);
            }
        }
    }
    Some(GadtUnifyResult {
        decl_subst,
        outer_eqs,
    })
}

/// Nominal/sum/record ADT layout tables.
#[derive(Default)]
pub struct AdtTables {
    pub nominal_layouts: HashMap<DefinitionId, Ty>,
    pub sum_variant_payloads: HashMap<DefinitionId, SumVariantMap>,
    pub sum_variant_member_modes: HashMap<DefinitionId, BTreeMap<String, Vec<MemberMode>>>,
    pub gadt_sums: HashSet<DefinitionId>,
    pub sum_variant_indices: HashMap<DefinitionId, BTreeMap<String, Vec<GenericValue>>>,
    pub dependent_adts: HashSet<DefinitionId>,
    pub(crate) instantiated_nominal_layouts: HashMap<DefinitionId, InstantiatedNominalLayouts>,
    pub(crate) instantiated_sum_variants: HashMap<DefinitionId, InstantiatedSumVariants>,
    pub(crate) instantiated_sum_variant_modes: HashMap<DefinitionId, InstantiatedSumVariantModes>,
    /// Statically resolved variant `(tag, is_unit)` for `type fn -> type sum` or aliased sum paths.
    pub resolved_sum_variants: HashMap<Span, (String, bool)>,
    pub sum_must_consume: HashSet<DefinitionId>,
    pub(crate) record_adts: HashSet<DefinitionId>,
    pub field_visibilities: HashMap<DefinitionId, BTreeMap<String, RepVisibility>>,
    pub layout_attrs: HashMap<DefinitionId, LayoutAttrs>,
    pub portability_attrs: HashMap<DefinitionId, PortabilityAttrs>,
    pub mutable_invariant_adts: HashSet<DefinitionId>,
    pub non_generic_known: HashSet<DefinitionId>,
    pub non_generic_must_consume: HashSet<DefinitionId>,
    pub non_generic_may_carry_result: HashSet<DefinitionId>,
    pub non_generic_carries_callable: HashSet<DefinitionId>,
}

/// Cross-package `.rili` imported type metadata passed before type checking.
#[derive(Clone, Default)]
pub struct ImportedTables {
    pub key_parameters: HashSet<DefinitionId>,
    /// Generic parameters used as the result type of arithmetic operators.
    pub arithmetic_parameters: HashSet<DefinitionId>,
    pub must_consume: HashSet<DefinitionId>,
    pub must_consume_params: HashMap<DefinitionId, Vec<usize>>,
    pub type_meta: HashMap<DefinitionId, ImportedTypeMeta>,
}

pub struct TypedProgram {
    pub hir: Program,
    /// Generic parameters used as map keys or set elements, including through callees.
    pub key_parameters: HashSet<DefinitionId>,
    /// Generic parameters used as the result type of arithmetic operators.
    pub arithmetic_parameters: HashSet<DefinitionId>,
    pub types: HashMap<Span, Ty>,
    pub type_arguments: HashMap<Span, BTreeMap<DefinitionId, Ty>>,
    pub bindings: HashMap<DefinitionId, Ty>,
    pub callables: BTreeMap<DefinitionId, Arc<Callable>>,
    pub navigation_values: HashMap<Span, Ty>,
    pub accessor_flattens: HashMap<Span, Vec<bool>>,
    pub propagation_inputs: HashMap<Span, Ty>,
    pub subset_tags: HashMap<Span, Vec<String>>,
    pub subset_types: HashMap<Span, Ty>,
    pub tuple_payloads: HashMap<Span, usize>,
    pub packed_tuple_payloads: HashSet<Span>,
    pub packed_tuple_patterns: HashSet<Span>,
    pub rest_pattern_skipped: HashMap<Span, Vec<Ty>>,
    pub receptions: HashMap<Span, Vec<reception::Adjustment>>,
    pub via_callable_coercions: HashMap<Span, Vec<Mode>>,
    /// Contextual callable contracts to discharge after collecting behavior facts.
    pub callable_expectations: HashMap<Span, Ty>,
    /// Named calls in parameter order, retaining holes for omitted default arguments.
    pub named_call_arguments: HashMap<Span, Vec<Option<lang_syntax::syntax::ExprId>>>,
    pub slice_view_coercions: HashMap<Span, SliceViewKind>,
    pub closure_consumed_linear: HashMap<Span, Vec<DefinitionId>>,
    /// The unique by-value capture of a conditional cleanup. The access
    /// pass separately proves complete consumption on every normal exit.
    pub defer_targets: HashMap<Span, DefinitionId>,
    pub interrupt_fns: BTreeMap<DefinitionId, String>,
    pub static_init_constants: HashSet<DefinitionId>,
    pub var_bindings: HashSet<DefinitionId>,
    pub live_mode_defs: HashSet<DefinitionId>,
    pub boxed_var_captures: BTreeSet<DefinitionId>,
    pub hole_infos: HashMap<Span, crate::HoleTypeInfo>,
    pub(crate) inspection_scopes: HashMap<Span, ScopeId>,
    pub staging: StagingTables,
    pub proofs: ProofTables,
    pub effects: EffectTables,
    pub adts: AdtTables,
    pub imported: ImportedTables,
    pub(crate) tir: OnceLock<crate::tir::TirProgram>,
}

impl TypedProgram {
    /// Returns the canonical desugared `TirProgram` for this typed program, building it
    /// lazily on first access and caching it for all downstream consumers (`lang-mir`, etc.).
    pub fn tir(&self) -> &crate::tir::TirProgram {
        self.tir.get_or_init(|| crate::tir::TirProgram::build(self))
    }

    /// Specializes `ty` under concrete `types` and static `statics`, reducing `Ty::Projection`.
    pub fn specialize_ty(
        &self,
        ty: &Ty,
        statics: &BTreeMap<DefinitionId, Value>,
        types: &BTreeMap<DefinitionId, Ty>,
    ) -> Ty {
        fn project_concrete(program: &TypedProgram, base: &Ty, key: &Value) -> Option<Ty> {
            let mut cur = base.clone();
            while let Ty::Refined(inner, _) = cur {
                cur = *inner;
            }
            match (&cur, key) {
                (Ty::Record(fields, _), Value::Str(name)) => fields.get(name).map(|m| m.ty.clone()),
                (Ty::Tuple(items), Value::Int(idx)) => {
                    use num_traits::ToPrimitive as _;
                    idx.to_usize()
                        .and_then(|i| items.get(i))
                        .map(|m| m.ty.clone())
                }
                (Ty::Adt(adt), _) if adt.kind == AdtKind::Nominal => program
                    .nominal_layout_ref(adt)
                    .and_then(|rep| project_concrete(program, &rep, key)),
                (Ty::Adt(adt), Value::Str(tag)) if adt.kind == AdtKind::Sum => {
                    program.sum_variants_ref(adt).and_then(|variants| {
                        variants.get(tag).map(|payload| {
                            let modes = program.sum_variant_modes_ref(adt).and_then(|m| m.get(tag));
                            match payload.as_slice() {
                                [] => Ty::Unit,
                                [one] => one.clone(),
                                many => Ty::Tuple(
                                    many.iter()
                                        .enumerate()
                                        .map(|(i, ty)| crate::Member {
                                            mode: modes
                                                .and_then(|ms| ms.get(i))
                                                .copied()
                                                .unwrap_or(MemberMode::PLAIN),
                                            ty: ty.clone(),
                                        })
                                        .collect(),
                                ),
                            }
                        })
                    })
                }
                _ => None,
            }
        }
        let substituted = ty.specialize(types);
        if statics.is_empty() {
            return substituted;
        }
        check::transform(&substituted, &mut |candidate| match candidate {
            Ty::Computed(block) => {
                let mut checker = check::Checker::for_static_evaluation(self);
                let mut inputs: HashMap<_, _> = statics
                    .iter()
                    .map(|(&id, v)| (id, crate::GenericValue::Data(v.clone())))
                    .chain(
                        types
                            .iter()
                            .map(|(&id, ty)| (id, crate::GenericValue::Type(ty.clone()))),
                    )
                    .collect();
                if let Some(site) = block.application {
                    // Forwarded expressions and dependent defaults are evaluated
                    // in the precise call environment, including renamed inputs.
                    let Ok(values) = self.static_arguments(site, statics, types) else {
                        return None;
                    };
                    inputs.extend(
                        values
                            .into_iter()
                            .map(|(id, value)| (id, crate::GenericValue::Data(value))),
                    );
                }
                let span = block.source.span(checker.ast(block.file));
                Some(checker.reduce_computed_type(block, &inputs, &BTreeMap::new(), span))
            }
            Ty::Projection(base, key_id) => {
                let reduced_base = self.specialize_ty(base, statics, types);
                if let Some(key_val) = statics.get(key_id)
                    && let Some(projected) = project_concrete(self, &reduced_base, key_val)
                {
                    return Some(self.specialize_ty(&projected, statics, types));
                }
                Some(Ty::Projection(Box::new(reduced_base), *key_id))
            }
            _ => None,
        })
    }

    pub(crate) fn empty(hir: Program) -> Self {
        Self {
            hir,
            types: HashMap::new(),
            type_arguments: HashMap::new(),
            key_parameters: HashSet::new(),
            arithmetic_parameters: HashSet::new(),
            bindings: HashMap::new(),
            callables: BTreeMap::new(),
            navigation_values: HashMap::new(),
            accessor_flattens: HashMap::new(),
            propagation_inputs: HashMap::new(),
            subset_tags: HashMap::new(),
            subset_types: HashMap::new(),
            tuple_payloads: HashMap::new(),
            packed_tuple_payloads: HashSet::new(),
            packed_tuple_patterns: HashSet::new(),
            rest_pattern_skipped: HashMap::new(),
            receptions: HashMap::new(),
            via_callable_coercions: HashMap::new(),
            callable_expectations: HashMap::new(),
            named_call_arguments: HashMap::new(),
            slice_view_coercions: HashMap::new(),
            closure_consumed_linear: HashMap::new(),
            defer_targets: HashMap::new(),
            interrupt_fns: BTreeMap::new(),
            static_init_constants: HashSet::new(),
            var_bindings: HashSet::new(),
            live_mode_defs: HashSet::new(),
            boxed_var_captures: BTreeSet::new(),
            hole_infos: HashMap::new(),
            inspection_scopes: HashMap::new(),
            staging: StagingTables::default(),
            proofs: ProofTables::default(),
            effects: EffectTables::default(),
            adts: AdtTables::default(),
            imported: ImportedTables::default(),
            tir: OnceLock::new(),
        }
    }

    pub fn has_type_invariants(&self, def_id: DefinitionId) -> bool {
        let def = self.hir.definition(def_id);
        let Some(stmt) = def.stmt else {
            return false;
        };
        let ast = &self.hir.file(def.name.span.file).ast;
        let has_ast_invariant = matches!(
            &ast.stmt(stmt).value.kind,
            lang_syntax::syntax::StmtKind::Type(decl)
                if matches!(
                    decl.definition,
                    lang_syntax::syntax::TypeDefinition::Data(ty_id)
                        if matches!(
                            ast.ty(ty_id).value,
                            lang_syntax::syntax::Type::Refined(..)
                                | lang_syntax::syntax::Type::Range { .. }
                                | lang_syntax::syntax::Type::Literal(_)
                                | lang_syntax::syntax::Type::TypeSet(_)
                        )
                )
        );
        has_ast_invariant
            || self
                .adts
                .nominal_layouts
                .get(&def_id)
                .is_some_and(|rep| matches!(rep, Ty::Refined(..) | Ty::Literal(_)))
            || self
                .adts
                .instantiated_nominal_layouts
                .get(&def_id)
                .is_some_and(|entries| {
                    entries
                        .iter()
                        .any(|(_, rep)| matches!(rep, Ty::Refined(..) | Ty::Literal(_)))
                })
    }

    pub fn is_mutable_invariant_adt(&self, def_id: DefinitionId) -> bool {
        self.adts.mutable_invariant_adts.contains(&def_id)
    }

    pub fn inspection_scope(&self, span: Span) -> Option<ScopeId> {
        self.inspection_scopes.get(&span).copied()
    }

    pub fn is_nominal_record(&self, id: DefinitionId) -> bool {
        self.adts.record_adts.contains(&id)
    }

    pub fn field_visibility(&self, def_id: DefinitionId, field: &str) -> RepVisibility {
        self.adts
            .field_visibilities
            .get(&def_id)
            .and_then(|map| map.get(field).copied())
            .unwrap_or(RepVisibility::Transparent)
    }

    pub fn is_field_accessible_in(&self, adt: &Adt, field: &str, scope: ScopeId) -> bool {
        if !adt.is_payload_accessible_in(&self.hir, scope) {
            return false;
        }
        match self.field_visibility(adt.definition, field) {
            RepVisibility::Transparent => true,
            RepVisibility::Package => self.hir.same_package(adt.defining_scope, scope),
            RepVisibility::Sub => self.hir.is_same_or_ancestor(adt.defining_scope, scope),
        }
    }

    pub fn is_fully_accessible_in(&self, adt: &Adt, scope: ScopeId) -> bool {
        if !adt.is_payload_accessible_in(&self.hir, scope) {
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
                    RepVisibility::Transparent => true,
                    RepVisibility::Package => self.hir.same_package(adt.defining_scope, scope),
                    RepVisibility::Sub => self.hir.is_same_or_ancestor(adt.defining_scope, scope),
                };
                if !visible {
                    return false;
                }
            }
        }
        true
    }

    pub fn unwrap_wrapper(&self, ty: &Ty) -> Ty {
        let mut cur = ty.clone();
        let mut active: Vec<Arc<Adt>> = Vec::new();
        while let Ty::Adt(adt) = &cur {
            if adt.kind != AdtKind::Nominal {
                break;
            }
            if active
                .iter()
                .rev()
                .find(|outer| outer.definition == adt.definition)
                .is_some_and(|outer| !nested_type_argument(outer, adt))
            {
                break;
            }
            active.push(Arc::clone(adt));
            if self.hir.unit_constructor(adt.definition) {
                return Ty::Unit;
            }
            let Some(rep) = self.nominal_layout(adt) else {
                break;
            };
            cur = rep;
        }
        cur
    }

    pub fn is_pure_tag_sum(&self, id: DefinitionId) -> bool {
        is_pure_tag_sum_def(&self.hir, &self.imported.type_meta, id)
    }

    pub fn is_pure_tag_sum_adt(&self, adt: &Adt) -> bool {
        if adt.is_linear || adt.kind != AdtKind::Sum {
            return false;
        }
        if let Some(variants) = self.sum_variants_ref(adt) {
            return !variants.is_empty() && variants.values().all(Vec::is_empty);
        }
        self.is_pure_tag_sum(adt.definition)
    }

    pub fn is_value(&self, ty: &Ty) -> bool {
        let unwrapped = self.unwrap_wrapper(ty);
        if unwrapped.is_primitive_value() {
            return true;
        }
        if let Ty::Adt(adt) = unwrapped.erased_base() {
            if adt.kind == AdtKind::Sum {
                return !adt.is_linear && self.is_pure_tag_sum_adt(&adt);
            }
            if adt.kind == AdtKind::Nominal
                && !self.hir.unit_constructor(adt.definition)
                && self.nominal_layout(&adt).is_none()
                && let Some(meta) = self.imported.type_meta.get(&adt.definition)
            {
                return match meta.composite {
                    Some(CompositeKind::No) => matches!(meta.writable, Some(WritableKind::No)),
                    Some(CompositeKind::Yes) => false,
                    Some(CompositeKind::Param(idx)) => matches!(
                        adt.arguments.get(idx),
                        Some(GenericValue::Type(arg)) if self.is_value(arg)
                    ),
                    None => false,
                };
            }
        }
        false
    }

    /// Reports whether `ty` carries live authority that does not depend on an enclosing
    /// mutable slot (capturing/open callables, collections with live element modes, open/live-mode
    /// records/tuples, or composites containing them). Plain own-slot `var` fields and plain
    /// `[]T` collections are excluded because an enclosing plain record/tuple freezes them.
    pub fn carries_inherent_live_authority(&self, ty: &Ty) -> Option<bool> {
        self.carries_inherent_live_authority_inner(ty, &mut Vec::new())
    }

    fn carries_inherent_live_authority_inner(
        &self,
        ty: &Ty,
        active: &mut Vec<Arc<Adt>>,
    ) -> Option<bool> {
        match ty {
            Ty::Refined(base, _) => self.carries_inherent_live_authority_inner(base, active),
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
            Ty::Param(_) | Ty::Infer(_) | Ty::Projection(..) | Ty::Computed(_) | Ty::Unknown => {
                None
            }
            Ty::Domain(members) => {
                let (head, rest) = members.split_first()?;
                let first = self.carries_inherent_live_authority_inner(head, active)?;
                for m in rest {
                    if self.carries_inherent_live_authority_inner(m, active)? != first {
                        return None;
                    }
                }
                Some(first)
            }
            Ty::Callable(sig) => Some(sig.open_state || sig.state.iter().any(StateClause::is_up)),
            Ty::Array(member) => {
                if matches!(member.mode.mode, Mode::Ref | Mode::Shared | Mode::Via) {
                    Some(true)
                } else {
                    self.carries_inherent_live_authority_inner(&member.ty, active)
                }
            }
            Ty::Map(key, val) => {
                if matches!(val.mode.mode, Mode::Ref | Mode::Shared | Mode::Via) {
                    Some(true)
                } else {
                    match (
                        self.carries_inherent_live_authority_inner(key, active),
                        self.carries_inherent_live_authority_inner(&val.ty, active),
                    ) {
                        (Some(true), _) | (_, Some(true)) => Some(true),
                        (None, _) | (_, None) => None,
                        (Some(false), Some(false)) => Some(false),
                    }
                }
            }
            Ty::Set(elem) => self.carries_inherent_live_authority_inner(elem, active),
            Ty::Tuple(items) => {
                if items
                    .iter()
                    .any(|m| matches!(m.mode.mode, Mode::Ref | Mode::Shared | Mode::Via))
                {
                    return Some(true);
                }
                let mut saw_unknown = false;
                for item in items {
                    match self.carries_inherent_live_authority_inner(&item.ty, active) {
                        Some(true) => return Some(true),
                        None => saw_unknown = true,
                        Some(false) => {}
                    }
                }
                if saw_unknown { None } else { Some(false) }
            }
            Ty::Record(fields, open) => {
                if *open
                    || fields
                        .values()
                        .any(|m| matches!(m.mode.mode, Mode::Ref | Mode::Shared | Mode::Via))
                {
                    return Some(true);
                }
                let mut saw_unknown = false;
                for member in fields.values() {
                    match self.carries_inherent_live_authority_inner(&member.ty, active) {
                        Some(true) => return Some(true),
                        None => saw_unknown = true,
                        Some(false) => {}
                    }
                }
                if saw_unknown { None } else { Some(false) }
            }
            Ty::Adt(adt) => match adt.kind {
                AdtKind::Sum => {
                    if self.is_pure_tag_sum_adt(adt) {
                        return Some(false);
                    }
                    if crate::is_active_adt_cycle(active, adt) {
                        return Some(false);
                    }
                    let variants = self.sum_variants_ref(adt);
                    if self.sum_variant_modes_ref(adt).is_some_and(|mode_map| {
                        mode_map.iter().any(|(k, ms)| {
                            variants.as_ref().is_none_or(|vs| vs.contains_key(k))
                                && ms
                                    .iter()
                                    .any(|m| matches!(m.mode, Mode::Ref | Mode::Shared | Mode::Via))
                        })
                    }) {
                        return Some(true);
                    }
                    active.push(Arc::clone(adt));
                    let res = if let Some(variants) = variants
                        && !variants.is_empty()
                    {
                        let mut saw_unknown = false;
                        let mut found_true = false;
                        'outer: for payloads in variants.values() {
                            for payload in payloads {
                                match self.carries_inherent_live_authority_inner(payload, active) {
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
                    } else if let Some(meta) = self.imported.type_meta.get(&adt.definition) {
                        self.eval_imported_inherent_live(meta, adt, active)
                    } else {
                        None
                    };
                    active.pop();
                    res
                }
                AdtKind::Nominal => {
                    if self.hir.unit_constructor(adt.definition) {
                        return Some(false);
                    }
                    if active
                        .iter()
                        .rev()
                        .find(|outer| outer.definition == adt.definition)
                        .is_some_and(|outer| !nested_type_argument(outer, adt))
                    {
                        return Some(false);
                    }
                    active.push(Arc::clone(adt));
                    let res = if let Some(rep) = self.nominal_layout_ref(adt) {
                        self.carries_inherent_live_authority_inner(&rep, active)
                    } else if let Some(meta) = self.imported.type_meta.get(&adt.definition) {
                        self.eval_imported_inherent_live(meta, adt, active)
                    } else {
                        None
                    };
                    active.pop();
                    res
                }
            },
        }
    }

    fn eval_imported_inherent_live(
        &self,
        meta: &ImportedTypeMeta,
        adt: &Adt,
        active: &mut Vec<Arc<Adt>>,
    ) -> Option<bool> {
        match &meta.inherent_live {
            Some(InherentLiveKind::No) => Some(false),
            Some(InherentLiveKind::Yes) => Some(true),
            Some(InherentLiveKind::AnyOf(indices)) => {
                let mut saw_unknown = false;
                for &idx in indices {
                    match adt.arguments.get(idx) {
                        Some(GenericValue::Type(arg)) => {
                            match self.carries_inherent_live_authority_inner(arg, active) {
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

    fn eval_imported_writable(
        &self,
        meta: &ImportedTypeMeta,
        adt: &Adt,
        active: &mut Vec<Arc<Adt>>,
    ) -> Option<bool> {
        match &meta.writable {
            Some(WritableKind::No) => Some(false),
            Some(WritableKind::Yes) => Some(true),
            Some(WritableKind::Conditional {
                any_writable,
                any_inherent,
            }) => {
                let mut saw_unknown = false;
                for &idx in any_writable {
                    match adt.arguments.get(idx) {
                        Some(GenericValue::Type(arg)) => {
                            match self.is_writable_inner(arg, active) {
                                Some(true) => return Some(true),
                                None => saw_unknown = true,
                                Some(false) => {}
                            }
                        }
                        _ => saw_unknown = true,
                    }
                }
                for &idx in any_inherent {
                    match adt.arguments.get(idx) {
                        Some(GenericValue::Type(arg)) => {
                            match self.carries_inherent_live_authority_inner(arg, active) {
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

    /// Reports whether `ty` is structurally writable: a mutable collection (`[]U`, `[K: V]`,
    /// `Set<U>`), an open or live-field record, a live-slot tuple, a plain record/tuple carrying
    /// inherent live authority (`&up` callables or live-element collections), a capturing/open
    /// callable, a sum with any writable variant payload, or a nominal wrapping a writable
    /// representation.
    pub fn is_writable(&self, ty: &Ty) -> Option<bool> {
        self.is_writable_inner(ty, &mut Vec::new())
    }

    fn is_writable_inner(&self, ty: &Ty, active: &mut Vec<Arc<Adt>>) -> Option<bool> {
        match ty {
            Ty::Refined(base, _) => self.is_writable_inner(base, active),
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
            Ty::Param(_) | Ty::Infer(_) | Ty::Projection(..) | Ty::Computed(_) | Ty::Unknown => {
                None
            }
            Ty::Domain(members) => {
                let (head, rest) = members.split_first()?;
                let first = self.is_writable_inner(head, active)?;
                for m in rest {
                    if self.is_writable_inner(m, active)? != first {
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
                    match self.carries_inherent_live_authority_inner(&item.ty, active) {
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
                    match self.carries_inherent_live_authority_inner(&member.ty, active) {
                        Some(true) => return Some(true),
                        None => saw_unknown = true,
                        Some(false) => {}
                    }
                }
                if saw_unknown { None } else { Some(false) }
            }
            Ty::Callable(sig) => Some(sig.open_state || sig.state.iter().any(StateClause::is_up)),
            Ty::Adt(adt) => match adt.kind {
                AdtKind::Sum => {
                    if self.is_pure_tag_sum_adt(adt) {
                        return Some(false);
                    }
                    if crate::is_active_adt_cycle(active, adt) {
                        return Some(false);
                    }
                    let variants = self.sum_variants_ref(adt);
                    if self.sum_variant_modes_ref(adt).is_some_and(|mode_map| {
                        mode_map.iter().any(|(k, ms)| {
                            variants.as_ref().is_none_or(|vs| vs.contains_key(k))
                                && ms.iter().any(|m| *m != MemberMode::PLAIN)
                        })
                    }) {
                        return Some(true);
                    }
                    active.push(Arc::clone(adt));
                    let res = if let Some(variants) = variants
                        && !variants.is_empty()
                    {
                        let mut saw_unknown = false;
                        let mut found_true = false;
                        'outer: for payloads in variants.values() {
                            for payload in payloads {
                                match self.is_writable_inner(payload, active) {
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
                    } else if let Some(meta) = self.imported.type_meta.get(&adt.definition) {
                        self.eval_imported_writable(meta, adt, active)
                    } else {
                        None
                    };
                    active.pop();
                    res
                }
                AdtKind::Nominal => {
                    if self.hir.unit_constructor(adt.definition) {
                        return Some(false);
                    }
                    if active
                        .iter()
                        .rev()
                        .find(|outer| outer.definition == adt.definition)
                        .is_some_and(|outer| !nested_type_argument(outer, adt))
                    {
                        return Some(false);
                    }
                    active.push(Arc::clone(adt));
                    let res = if let Some(rep) = self.nominal_layout_ref(adt) {
                        self.is_writable_inner(&rep, active)
                    } else if let Some(meta) = self.imported.type_meta.get(&adt.definition) {
                        self.eval_imported_writable(meta, adt, active)
                    } else {
                        None
                    };
                    active.pop();
                    res
                }
            },
        }
    }

    /// Reports whether `ty` is a composite data structure (records, nonempty tuples, arrays,
    /// maps, payload sums, and nominals wrapping them). Governs `derive`.
    pub fn is_composite(&self, ty: &Ty) -> Option<bool> {
        let mut cur = ty.clone();
        let mut active: Vec<Arc<Adt>> = Vec::new();
        loop {
            match &cur {
                Ty::Refined(base, _) => {
                    cur = (**base).clone();
                }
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
                | Ty::Entity(_) => return Some(false),
                Ty::Param(_)
                | Ty::Infer(_)
                | Ty::Projection(..)
                | Ty::Computed(_)
                | Ty::Unknown => return None,
                Ty::Domain(members) => {
                    let (head, rest) = members.split_first()?;
                    let first = self.is_composite(head)?;
                    for m in rest {
                        if self.is_composite(m)? != first {
                            return None;
                        }
                    }
                    return Some(first);
                }
                Ty::Record(..) | Ty::Array(_) | Ty::Map(..) | Ty::Set(_) => return Some(true),
                Ty::Tuple(items) => return Some(!items.is_empty()),
                Ty::Adt(adt) => match adt.kind {
                    AdtKind::Sum => return Some(!self.is_pure_tag_sum_adt(adt)),
                    AdtKind::Nominal => {
                        if self.hir.unit_constructor(adt.definition) {
                            return Some(false);
                        }
                        if active
                            .iter()
                            .rev()
                            .find(|outer| outer.definition == adt.definition)
                            .is_some_and(|outer| !nested_type_argument(outer, adt))
                        {
                            return None;
                        }
                        active.push(Arc::clone(adt));
                        if let Some(rep) = self.nominal_layout(adt) {
                            cur = rep;
                        } else {
                            let meta = self.imported.type_meta.get(&adt.definition)?;
                            return match meta.composite {
                                Some(CompositeKind::No) => Some(false),
                                Some(CompositeKind::Yes) => Some(true),
                                Some(CompositeKind::Param(idx)) => match adt.arguments.get(idx) {
                                    Some(GenericValue::Type(arg)) => self.is_composite(arg),
                                    _ => None,
                                },
                                None => None,
                            };
                        }
                    }
                },
            }
        }
    }

    pub fn is_detachable_immutable(&self, ty: &Ty) -> bool {
        self.is_writable(ty) == Some(false)
            && self.is_pure_data_inner(ty, false, &mut Vec::new(), &mut HashSet::new())
    }

    pub fn is_pure_data_for_export(&self, ty: &Ty) -> bool {
        self.is_pure_data_inner(ty, true, &mut Vec::new(), &mut HashSet::new())
    }

    fn is_pure_data_inner(
        &self,
        ty: &Ty,
        allow_params: bool,
        active: &mut Vec<Arc<Adt>>,
        visited: &mut HashSet<DefinitionId>,
    ) -> bool {
        match ty {
            Ty::Refined(base, _) => self.is_pure_data_inner(base, allow_params, active, visited),
            Ty::Unit
            | Ty::Bool
            | Ty::Int
            | Ty::F32
            | Ty::F64
            | Ty::Str
            | Ty::Bytes
            | Ty::Never
            | Ty::Literal(_) => true,
            Ty::Param(_) => allow_params,
            Ty::Infer(_)
            | Ty::Projection(..)
            | Ty::Computed(_)
            | Ty::Unknown
            | Ty::Callable(_)
            | Ty::TypeFn { .. }
            | Ty::TypeValue(_)
            | Ty::Fragment(..)
            | Ty::SumSpec(_)
            | Ty::Entity(_)
            | Ty::Domain(_) => false,
            Ty::Array(m) => {
                m.mode == MemberMode::PLAIN
                    && self.is_pure_data_inner(&m.ty, allow_params, active, visited)
            }
            Ty::Map(k, v) => {
                v.mode == MemberMode::PLAIN
                    && self.is_pure_data_inner(k, allow_params, active, visited)
                    && self.is_pure_data_inner(&v.ty, allow_params, active, visited)
            }
            Ty::Set(e) => self.is_pure_data_inner(e, allow_params, active, visited),
            Ty::Tuple(items) => items.iter().all(|m| {
                m.mode == MemberMode::PLAIN
                    && self.is_pure_data_inner(&m.ty, allow_params, active, visited)
            }),
            Ty::Record(fields, open) => {
                !open
                    && fields.values().all(|m| {
                        m.mode == MemberMode::PLAIN
                            && self.is_pure_data_inner(&m.ty, allow_params, active, visited)
                    })
            }
            Ty::Adt(adt) => {
                if adt.is_linear
                    || self.imported.must_consume.contains(&adt.definition)
                    || self.adts.sum_must_consume.contains(&adt.definition)
                    || self.is_must_inspect_def(adt.definition)
                {
                    return false;
                }
                if adt.arguments.is_empty() && !visited.insert(adt.definition) {
                    return true;
                }
                if crate::is_active_adt_cycle(active, adt) {
                    return true;
                }
                if let Some(meta) = self.imported.type_meta.get(&adt.definition) {
                    if !meta.pure_data {
                        return false;
                    }
                    let args_ok = adt.arguments.iter().all(|arg| match arg {
                        GenericValue::Type(t) => {
                            self.is_pure_data_inner(t, allow_params, active, visited)
                        }
                        _ => true,
                    });
                    if !args_ok {
                        return false;
                    }
                    let opaque = (adt.kind == AdtKind::Nominal
                        && self.nominal_layout_ref(adt).is_none())
                        || (adt.kind == AdtKind::Sum
                            && self.sum_variants_ref(adt).is_none_or(|v| v.is_empty()));
                    if opaque {
                        return true;
                    }
                }
                active.push(Arc::clone(adt));
                let res = match adt.kind {
                    AdtKind::Nominal => {
                        if self.hir.unit_constructor(adt.definition) {
                            true
                        } else if let Some(rep) = self.nominal_layout_ref(adt) {
                            self.is_pure_data_inner(&rep, allow_params, active, visited)
                        } else {
                            false
                        }
                    }
                    AdtKind::Sum => {
                        if self.is_pure_tag_sum_adt(adt) {
                            true
                        } else if let Some(variants) = self.sum_variants_ref(adt) {
                            !variants.is_empty()
                                && variants.values().flatten().all(|p| {
                                    self.is_pure_data_inner(p, allow_params, active, visited)
                                })
                        } else {
                            false
                        }
                    }
                };
                active.pop();
                res
            }
        }
    }

    pub fn extract_ctl_callable<'a>(&self, mut ty: &'a Ty) -> Option<&'a Callable> {
        while let Ty::Refined(base, _) = ty {
            ty = base;
        }
        let Ty::Adt(adt) = ty else {
            return None;
        };
        if !self.hir.is_ctl_type(adt.definition) {
            return None;
        }
        let Some(GenericValue::Type(inner_ty)) = adt.arguments.first() else {
            return None;
        };
        let mut inner: &Ty = inner_ty;
        while let Ty::Refined(base, _) = inner {
            inner = base;
        }
        match inner {
            Ty::Callable(cb) => Some(cb.as_ref()),
            _ => None,
        }
    }

    /// Returns `true` if `def_id` carries `meta(Meta::MustHandle)` (including `Result<T, E>`).
    pub fn is_must_inspect_def(&self, def_id: DefinitionId) -> bool {
        self.hir.std_type(def_id) == Some(lang_hir::StdType::Result)
            || self
                .adts
                .portability_attrs
                .get(&def_id)
                .is_some_and(|a| a.must_inspect)
            || self
                .imported
                .type_meta
                .get(&def_id)
                .is_some_and(|m| m.must_inspect)
    }

    /// Returns `true` if `ty` (peeling refinements) is a `meta(Meta::MustHandle)` type.
    pub fn is_must_inspect(&self, mut ty: &Ty) -> bool {
        while let Ty::Refined(base, _) = ty {
            ty = base;
        }
        matches!(ty, Ty::Adt(adt) if self.is_must_inspect_def(adt.definition))
    }

    /// Returns `true` if `def_id` carries `meta(Meta::Opaque)` (forbidding `==`, `clone`, `derive`).
    pub fn is_opaque_def(&self, def_id: DefinitionId) -> bool {
        self.hir.is_ffi_handle(def_id)
            || self
                .adts
                .portability_attrs
                .get(&def_id)
                .is_some_and(|a| a.opaque)
            || self
                .imported
                .type_meta
                .get(&def_id)
                .is_some_and(|m| m.opaque)
    }

    /// Returns `true` if `def_id` carries `meta(Meta::ConsumeOnly)` (including `Ctl<F>`).
    pub fn is_no_borrow_def(&self, def_id: DefinitionId) -> bool {
        self.hir.is_ctl_type(def_id)
            || self
                .adts
                .portability_attrs
                .get(&def_id)
                .is_some_and(|a| a.no_borrow)
            || self
                .imported
                .type_meta
                .get(&def_id)
                .is_some_and(|m| m.no_borrow)
    }

    /// Returns `true` if `ty` unwraps through nominal wrappers to a `meta(Meta::ConsumeOnly)` type.
    pub fn is_no_borrow_ty(&self, ty: &Ty) -> bool {
        let mut cur = ty.clone();
        let mut active: Vec<DefinitionId> = Vec::new();
        loop {
            if let Ty::Refined(base, _) = cur {
                cur = *base;
                continue;
            }
            if let Ty::Callable(cb) = &cur {
                return cb.is_linear;
            }
            let Ty::Adt(adt) = cur else {
                return false;
            };
            if self.is_no_borrow_def(adt.definition) {
                return true;
            }
            if adt.kind != AdtKind::Nominal || active.contains(&adt.definition) {
                return false;
            }
            active.push(adt.definition);
            let Some(inner) = self.nominal_layout(&adt) else {
                return false;
            };
            cur = inner;
        }
    }

    pub fn is_ctl_ty(&self, ty: &Ty) -> bool {
        let mut cur = ty.clone();
        let mut active: Vec<DefinitionId> = Vec::new();
        loop {
            if let Ty::Refined(base, _) = cur {
                cur = *base;
                continue;
            }
            let Ty::Adt(adt) = cur else {
                return false;
            };
            if self.hir.is_ctl_type(adt.definition) {
                return true;
            }
            if adt.kind != AdtKind::Nominal || active.contains(&adt.definition) {
                return false;
            }
            active.push(adt.definition);
            let Some(inner) = self.nominal_layout(&adt) else {
                return false;
            };
            cur = inner;
        }
    }

    /// Returns `Some(true)` if `ty` is thread-local and cannot safely cross OS thread boundaries
    /// (`Sys::Arena::Arena`, `Sys::RegionToken`, `Ffi::Handle`, `ctl(...)`, `^mut` fields/elements,
    /// capturing/open callables, or composites containing any thread-local type).
    pub fn is_thread_local(&self, ty: &Ty) -> Option<bool> {
        let mut active = Vec::new();
        self.is_thread_local_inner(ty, &mut active)
    }

    fn is_thread_local_inner(
        &self,
        ty: &Ty,
        active: &mut Vec<(DefinitionId, Vec<GenericValue>)>,
    ) -> Option<bool> {
        match ty {
            Ty::Param(_) | Ty::Infer(_) | Ty::Projection(..) | Ty::Computed(_) | Ty::Unknown => {
                None
            }
            Ty::Unit | Ty::Never | Ty::Bool | Ty::Int | Ty::F32 | Ty::F64 | Ty::Str | Ty::Bytes => {
                Some(false)
            }
            Ty::Refined(base, _) => self.is_thread_local_inner(base, active),
            Ty::TypeValue(_)
            | Ty::Fragment(..)
            | Ty::SumSpec(_)
            | Ty::Entity(_)
            | Ty::TypeFn { .. }
            | Ty::Domain(_)
            | Ty::Literal(_) => Some(false),
            Ty::Callable(sig) => {
                Some(!((sig.is_no_up() || sig.is_detach()) && !sig.has_live_state()))
            }
            Ty::Array(member) => {
                if matches!(member.mode.mode, Mode::Shared | Mode::Ref) {
                    return Some(true);
                }
                self.is_thread_local_inner(&member.ty, active)
            }
            Ty::Map(key, value) => {
                if matches!(value.mode.mode, Mode::Shared | Mode::Ref) {
                    return Some(true);
                }
                match (
                    self.is_thread_local_inner(key, active),
                    self.is_thread_local_inner(&value.ty, active),
                ) {
                    (Some(true), _) | (_, Some(true)) => Some(true),
                    (Some(false), Some(false)) => Some(false),
                    _ => None,
                }
            }
            Ty::Set(elem) => self.is_thread_local_inner(elem, active),
            Ty::Tuple(items) => {
                let mut unknown = false;
                for m in items {
                    if matches!(m.mode.mode, Mode::Shared | Mode::Ref) {
                        return Some(true);
                    }
                    match self.is_thread_local_inner(&m.ty, active) {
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
                    if matches!(m.mode.mode, Mode::Shared | Mode::Ref) {
                        return Some(true);
                    }
                    match self.is_thread_local_inner(&m.ty, active) {
                        Some(true) => return Some(true),
                        None => unknown = true,
                        Some(false) => {}
                    }
                }
                if unknown { None } else { Some(false) }
            }
            Ty::Adt(adt) => {
                if let Some(meta) = self.imported.type_meta.get(&adt.definition) {
                    if meta.thread_local {
                        return Some(true);
                    }
                    if !meta.owns_params.is_empty() {
                        let mut unknown = false;
                        for &idx in &meta.owns_params {
                            if let Some(GenericValue::Type(inner)) = adt.arguments.get(idx) {
                                match self.is_thread_local_inner(inner, active) {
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
                let mut owns_unknown = false;
                if let Some(port) = self.adts.portability_attrs.get(&adt.definition) {
                    if port.thread_local {
                        return Some(true);
                    }
                    for &idx in &port.owns_params {
                        if let Some(GenericValue::Type(inner)) = adt.arguments.get(idx) {
                            match self.is_thread_local_inner(inner, active) {
                                Some(true) => return Some(true),
                                None => owns_unknown = true,
                                Some(false) => {}
                            }
                        }
                    }
                }
                if active
                    .iter()
                    .any(|(d, a)| *d == adt.definition && *a == adt.arguments)
                    || active.iter().filter(|(d, _)| *d == adt.definition).count() >= 8
                {
                    return if owns_unknown { None } else { Some(false) };
                }
                active.push((adt.definition, adt.arguments.clone()));
                let res = match adt.kind {
                    AdtKind::Nominal => {
                        if let Some(rep) = self.nominal_layout(adt) {
                            self.is_thread_local_inner(&rep, active)
                        } else {
                            Some(false)
                        }
                    }
                    AdtKind::Sum => {
                        let mut unknown = false;
                        let mut found_tl = false;
                        if let Some(variants) = self.sum_variants_instantiated(adt) {
                            for payloads in variants.values() {
                                for pty in payloads {
                                    match self.is_thread_local_inner(pty, active) {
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

    /// Summarizes thread-locality of a declared type for `.rili` export:
    /// returns `(always_thread_local, owning_param_indices)`.
    pub fn thread_local_summary(
        &self,
        self_ty: &Ty,
        param_ids: &[Option<DefinitionId>],
    ) -> (bool, Vec<usize>) {
        let mut all_portable: BTreeMap<DefinitionId, Ty> = BTreeMap::new();
        for pid in param_ids.iter().flatten() {
            all_portable.insert(*pid, Ty::Int);
        }
        let base_ty = if all_portable.is_empty() {
            self_ty.clone()
        } else {
            self_ty.specialize(&all_portable)
        };
        if self.is_thread_local(&base_ty) == Some(true) {
            return (true, Vec::new());
        }
        let tl_sentinel = Ty::Array(Box::new(crate::Member {
            ty: Ty::Int,
            mode: MemberMode {
                mode: Mode::Shared,
                variable: false,
            },
        }));
        let mut owns_params = Vec::new();
        for (idx, param_opt) in param_ids.iter().enumerate() {
            let Some(pid) = param_opt else {
                continue;
            };
            let mut map = all_portable.clone();
            map.insert(*pid, tl_sentinel.clone());
            let inst = self_ty.specialize(&map);
            if self.is_thread_local(&inst) == Some(true) {
                owns_params.push(idx);
            }
        }
        (false, owns_params)
    }

    /// Returns declaration-order field names for a nominal record ADT, if defined in this crate.
    pub fn adt_decl_field_order(&self, def_id: DefinitionId) -> Option<Vec<String>> {
        adt_decl_field_order_hir(&self.hir, def_id)
    }

    /// Returns parsed `Sys::Layout` attributes attached to `def_id`.
    pub fn layout_attrs(&self, def_id: DefinitionId) -> LayoutAttrs {
        self.adts
            .layout_attrs
            .get(&def_id)
            .copied()
            .unwrap_or_default()
    }

    pub fn is_linear_root(&self, ty: &Ty) -> bool {
        if self.is_ctl_ty(ty) {
            return true;
        }
        let mut cur = ty.clone();
        let mut active: Vec<Arc<Adt>> = Vec::new();
        loop {
            if let Ty::Refined(base, _) = cur {
                cur = *base;
                continue;
            }
            if let Ty::Callable(cb) = &cur {
                return cb.is_linear;
            }
            let Ty::Adt(adt) = cur else {
                break;
            };
            if adt.is_linear || self.imported.must_consume.contains(&adt.definition) {
                return true;
            }
            if adt.kind != AdtKind::Nominal {
                break;
            }
            if active
                .iter()
                .rev()
                .find(|outer| outer.definition == adt.definition)
                .is_some_and(|outer| !nested_type_argument(outer, &adt))
            {
                break;
            }
            active.push(Arc::clone(&adt));
            if self.hir.unit_constructor(adt.definition) {
                return false;
            }
            let Some(rep) = self.nominal_layout(&adt) else {
                break;
            };
            cur = rep;
        }
        false
    }

    pub fn collect_type_params(&self, ty: &Ty, out: &mut std::collections::BTreeSet<DefinitionId>) {
        self.collect_type_params_inner(ty, out, &mut HashSet::new());
    }

    fn collect_type_params_inner(
        &self,
        ty: &Ty,
        out: &mut std::collections::BTreeSet<DefinitionId>,
        seen: &mut HashSet<DefinitionId>,
    ) {
        match ty {
            Ty::Param(id) => {
                out.insert(*id);
            }
            Ty::Refined(base, _) => self.collect_type_params_inner(base, out, seen),
            Ty::Array(item) => self.collect_type_params_inner(&item.ty, out, seen),
            Ty::Map(k, v) => {
                self.collect_type_params_inner(k, out, seen);
                self.collect_type_params_inner(&v.ty, out, seen);
            }
            Ty::Set(e) => self.collect_type_params_inner(e, out, seen),
            Ty::Tuple(items) => {
                for item in items {
                    self.collect_type_params_inner(&item.ty, out, seen);
                }
            }
            Ty::Record(fields, _) => {
                for field in fields.values() {
                    self.collect_type_params_inner(&field.ty, out, seen);
                }
            }
            Ty::Callable(c) => {
                for p in &c.parameters {
                    self.collect_type_params_inner(&p.ty, out, seen);
                }
                self.collect_type_params_inner(&c.result, out, seen);
            }
            Ty::Adt(adt) => {
                for arg in &adt.arguments {
                    if let GenericValue::Type(inner) = arg {
                        self.collect_type_params_inner(inner, out, seen);
                    }
                }
                if seen.insert(adt.definition) {
                    if let Some(rep) = self.nominal_layout_ref(adt) {
                        self.collect_type_params_inner(&rep, out, seen);
                    }
                    if !adt.arguments.is_empty() {
                        seen.remove(&adt.definition);
                    }
                }
            }
            _ => {}
        }
    }

    pub fn is_must_consume(&self, ty: &Ty) -> bool {
        self.is_must_consume_inner(ty, &mut Vec::new(), &mut HashSet::new())
    }

    pub fn type_param_in_must_consume_position(&self, ty: &Ty, target: DefinitionId) -> bool {
        fn walk(
            program: &TypedProgram,
            ty: &Ty,
            target: DefinitionId,
            active: &mut Vec<Arc<Adt>>,
            visited: &mut HashSet<DefinitionId>,
        ) -> bool {
            match ty {
                Ty::Param(id) => *id == target,
                Ty::Refined(base, _) => walk(program, base, target, active, visited),
                Ty::Callable(_) => false,
                Ty::Array(item) => walk(program, &item.ty, target, active, visited),
                Ty::Map(k, v) => {
                    walk(program, k, target, active, visited)
                        || walk(program, &v.ty, target, active, visited)
                }
                Ty::Set(e) => walk(program, e, target, active, visited),
                Ty::Tuple(items) => items
                    .iter()
                    .any(|m| walk(program, &m.ty, target, active, visited)),
                Ty::Record(fields, _) => fields
                    .values()
                    .any(|m| walk(program, &m.ty, target, active, visited)),
                Ty::Adt(adt) => {
                    if adt.arguments.is_empty() && !visited.insert(adt.definition) {
                        return false;
                    }
                    if active
                        .iter()
                        .rev()
                        .find(|outer| outer.definition == adt.definition)
                        .is_some_and(|outer| !nested_type_argument(outer, adt))
                    {
                        return false;
                    }
                    active.push(Arc::clone(adt));
                    let res = if let Some(indices) =
                        program.imported.must_consume_params.get(&adt.definition)
                    {
                        indices.iter().any(|&i| {
                            matches!(
                                adt.arguments.get(i),
                                Some(GenericValue::Type(inner))
                                    if walk(program, inner, target, active, visited)
                            )
                        })
                    } else if adt.kind == AdtKind::Nominal {
                        program
                            .nominal_layout_ref(adt)
                            .is_some_and(|rep| walk(program, &rep, target, active, visited))
                    } else if let Some(variants) = program.sum_variants_ref(adt) {
                        variants
                            .values()
                            .flatten()
                            .any(|payload| walk(program, payload, target, active, visited))
                    } else {
                        false
                    };
                    active.pop();
                    res
                }
                _ => false,
            }
        }
        walk(self, ty, target, &mut Vec::new(), &mut HashSet::new())
    }

    fn is_must_consume_inner(
        &self,
        ty: &Ty,
        active: &mut Vec<Arc<Adt>>,
        visited: &mut HashSet<DefinitionId>,
    ) -> bool {
        match ty {
            Ty::Callable(cb) => cb.is_linear,
            Ty::Adt(adt) => {
                if adt.is_linear
                    || self.imported.must_consume.contains(&adt.definition)
                    || self.adts.sum_must_consume.contains(&adt.definition)
                {
                    return true;
                }
                if adt.arguments.is_empty() && self.adts.non_generic_known.contains(&adt.definition)
                {
                    return self.adts.non_generic_must_consume.contains(&adt.definition);
                }
                if adt.arguments.is_empty() && !visited.insert(adt.definition) {
                    return false;
                }
                if crate::is_active_adt_cycle(active, adt) {
                    return false;
                }
                active.push(Arc::clone(adt));
                let result =
                    if let Some(indices) = self.imported.must_consume_params.get(&adt.definition) {
                        indices.iter().any(|&i| {
                            matches!(
                                adt.arguments.get(i),
                                Some(GenericValue::Type(inner))
                                    if self.is_must_consume_inner(inner, active, visited)
                            )
                        })
                    } else if adt.kind == AdtKind::Nominal {
                        self.nominal_layout_ref(adt)
                            .is_some_and(|rep| self.is_must_consume_inner(&rep, active, visited))
                    } else if let Some(variants) = self.sum_variants_ref(adt) {
                        variants
                            .values()
                            .flatten()
                            .any(|payload| self.is_must_consume_inner(payload, active, visited))
                    } else {
                        false
                    };
                active.pop();
                result
            }
            Ty::Refined(base, _) => self.is_must_consume_inner(base, active, visited),
            Ty::Array(item) => self.is_must_consume_inner(&item.ty, active, visited),
            Ty::Map(key, item) => {
                self.is_must_consume_inner(key, active, visited)
                    || self.is_must_consume_inner(&item.ty, active, visited)
            }
            Ty::Set(elem) => self.is_must_consume_inner(elem, active, visited),
            Ty::Tuple(items) => items
                .iter()
                .any(|item| self.is_must_consume_inner(&item.ty, active, visited)),
            Ty::Record(fields, _) => fields
                .values()
                .any(|item| self.is_must_consume_inner(&item.ty, active, visited)),
            _ => false,
        }
    }

    pub fn sum_variants_ref(&self, adt: &Adt) -> Option<Cow<'_, BTreeMap<String, Vec<Ty>>>> {
        if let Some(entries) = self.adts.instantiated_sum_variants.get(&adt.definition)
            && let Some((_, variants)) = entries.iter().find(|(args, _)| *args == adt.arguments)
        {
            return Some(Cow::Borrowed(variants));
        }
        let variants = self.adts.sum_variant_payloads.get(&adt.definition)?;
        if adt.arguments.is_empty() {
            return Some(Cow::Borrowed(variants));
        }
        self.sum_variants_instantiated(adt).map(Cow::Owned)
    }

    pub fn sum_variants_instantiated(&self, adt: &Adt) -> Option<BTreeMap<String, Vec<Ty>>> {
        if let Some(entries) = self.adts.instantiated_sum_variants.get(&adt.definition)
            && let Some((_, variants)) = entries.iter().find(|(args, _)| *args == adt.arguments)
        {
            return Some(variants.clone());
        }
        let variants = self.adts.sum_variant_payloads.get(&adt.definition)?;
        if adt.arguments.is_empty() {
            return Some(variants.clone());
        }
        let definition = self.hir.definition(adt.definition);
        let ast = &self.hir.file(definition.name.span.file).ast;
        let lang_syntax::syntax::StmtKind::Type(decl) = &ast.stmt(definition.stmt?).value.kind
        else {
            return None;
        };
        let decl_param_ids: Vec<DefinitionId> = decl
            .type_params()
            .iter()
            .filter_map(|param| self.hir.resolve(param.name.span)?.definition())
            .collect();
        if self.adts.gadt_sums.contains(&adt.definition)
            && let Some(indices_map) = self.adts.sum_variant_indices.get(&adt.definition)
        {
            let mut out = BTreeMap::new();
            for (name, payloads) in variants {
                let default_indices;
                let v_indices = match indices_map.get(name) {
                    Some(idxs) => idxs.as_slice(),
                    None => {
                        default_indices = decl_param_ids
                            .iter()
                            .map(|&pid| GenericValue::Type(Ty::Param(pid)))
                            .collect::<Vec<_>>();
                        default_indices.as_slice()
                    }
                };
                if let Some(unified) =
                    unify_gadt_variant(&decl_param_ids, v_indices, &adt.arguments, None)
                {
                    out.insert(
                        name.clone(),
                        payloads
                            .iter()
                            .map(|ty| check::substitute(ty, &unified.decl_subst))
                            .collect(),
                    );
                }
            }
            return Some(out);
        }
        let arguments = decl_param_ids
            .iter()
            .zip(&adt.arguments)
            .map(|(&id, value)| (id, value.clone()))
            .collect();
        Some(
            variants
                .iter()
                .map(|(name, payloads)| {
                    (
                        name.clone(),
                        payloads
                            .iter()
                            .map(|ty| check::substitute(ty, &arguments))
                            .collect(),
                    )
                })
                .collect(),
        )
    }

    pub fn is_unit_variant(&self, variant_id: DefinitionId) -> bool {
        let def = self.hir.definition(variant_id);
        let lang_hir::DefinitionKind::Variant(owner) = def.kind else {
            return false;
        };
        self.adts
            .sum_variant_payloads
            .get(&owner)
            .and_then(|variants| variants.get(&def.name.value))
            .is_some_and(Vec::is_empty)
    }

    pub fn sum_variant_modes_ref(&self, adt: &Adt) -> Option<&BTreeMap<String, Vec<MemberMode>>> {
        if let Some(entries) = self
            .adts
            .instantiated_sum_variant_modes
            .get(&adt.definition)
            && let Some((_, variants)) = entries.iter().find(|(args, _)| *args == adt.arguments)
        {
            return Some(variants);
        }
        self.adts.sum_variant_member_modes.get(&adt.definition)
    }

    pub fn sum_variant_slot_mode(&self, ty: &Ty, variant: &str, index: usize) -> MemberMode {
        let Ty::Adt(adt) = ty.base_ty() else {
            return MemberMode::PLAIN;
        };
        if adt.kind != AdtKind::Sum {
            return MemberMode::PLAIN;
        }
        self.sum_variant_modes_ref(adt)
            .and_then(|variants| variants.get(variant))
            .and_then(|modes| modes.get(index))
            .copied()
            .unwrap_or(MemberMode::PLAIN)
    }

    pub fn sum_variant_has_live_slot(&self, ty: &Ty, variant: &str) -> bool {
        let Ty::Adt(adt) = ty.base_ty() else {
            return false;
        };
        if adt.kind != AdtKind::Sum {
            return false;
        }
        self.sum_variant_modes_ref(adt)
            .and_then(|variants| variants.get(variant))
            .is_some_and(|modes| modes.iter().any(|m| *m != MemberMode::PLAIN))
    }

    pub fn sum_variant_payloads_instantiated(&self, adt: &Adt) -> Option<Vec<Ty>> {
        Some(
            self.sum_variants_instantiated(adt)?
                .into_values()
                .flatten()
                .collect(),
        )
    }

    pub fn parameter_callable_mode(&self, param: &Parameter) -> Mode {
        let non_writable = self.is_writable(&param.ty) == Some(false)
            && !(self.is_linear_root(&param.ty) && !self.is_no_borrow_ty(&param.ty));
        param.callable_mode_with(non_writable)
    }

    pub fn nominal_layout_ref(&self, adt: &Adt) -> Option<Cow<'_, Ty>> {
        if let Some(entries) = self.adts.instantiated_nominal_layouts.get(&adt.definition)
            && let Some((_, rep)) = entries.iter().find(|(args, _)| *args == adt.arguments)
        {
            return Some(Cow::Borrowed(rep));
        }
        let layout = self.adts.nominal_layouts.get(&adt.definition)?;
        if adt.arguments.is_empty() {
            return Some(Cow::Borrowed(layout));
        }
        self.nominal_layout(adt).map(Cow::Owned)
    }

    pub fn nominal_layout(&self, adt: &Adt) -> Option<Ty> {
        if let Some(entries) = self.adts.instantiated_nominal_layouts.get(&adt.definition)
            && let Some((_, rep)) = entries.iter().find(|(args, _)| *args == adt.arguments)
        {
            return Some(rep.clone());
        }
        let layout = self.adts.nominal_layouts.get(&adt.definition)?;
        if adt.arguments.is_empty() {
            return Some(layout.clone());
        }
        let definition = self.hir.definition(adt.definition);
        let ast = &self.hir.file(definition.name.span.file).ast;
        let lang_syntax::syntax::StmtKind::Type(decl) = &ast.stmt(definition.stmt?).value.kind
        else {
            return None;
        };
        let arguments = decl
            .type_params()
            .iter()
            .zip(&adt.arguments)
            .filter_map(|(parameter, argument)| {
                match (self.hir.resolve(parameter.name.span), argument) {
                    (Some(lang_hir::Resolution::Definition(id)), GenericValue::Type(ty)) => {
                        Some((id, ty.clone()))
                    }
                    _ => None,
                }
            })
            .collect();
        Some(layout.specialize(&arguments))
    }

    pub fn has_generic_arguments(&self, span: Span) -> bool {
        self.staging.static_generic_arguments.contains_key(&span)
    }

    pub fn value_arguments(&self, span: Span) -> impl Iterator<Item = (DefinitionId, &Value)> {
        self.staging
            .static_generic_arguments
            .get(&span)
            .into_iter()
            .flatten()
            .filter_map(|(&id, value)| match value {
                GenericValue::Data(value) => Some((id, value)),
                _ => None,
            })
    }

    pub fn effect_argument(
        &self,
        site: Span,
        parameter: DefinitionId,
    ) -> Option<&crate::EffectRow> {
        let GenericValue::Effects(row) = self
            .staging
            .static_generic_arguments
            .get(&site)?
            .get(&parameter)?
        else {
            return None;
        };
        Some(row)
    }

    pub fn effect_definition(&self, label: &str) -> Option<DefinitionId> {
        self.effects
            .effect_instances
            .get(label)
            .map(|instance| instance.definition)
            .or_else(|| self.hir.effect_by_label(label))
    }

    /// Shorten the effect owner without splitting qualified type arguments.
    pub fn display_effect(&self, label: &str) -> String {
        let Some(id) = self.effect_definition(label) else {
            return label.to_owned();
        };
        let base = self.hir.effect_label(id);
        let Some(suffix) = label.strip_prefix(&base) else {
            return label.to_owned();
        };
        format!("{}{suffix}", self.hir.definition(id).name.value)
    }

    /// An indirect call can retain its generic declaration while its row
    /// has already been applied. Include every possible template of the
    /// same effect, without conflating distinct concrete instances.
    pub fn effect_may_instantiate_as(&self, template: &str, applied: &str) -> bool {
        if template == applied {
            return true;
        }
        let Some(definition) = self.effect_definition(applied) else {
            return false;
        };
        if self.effect_definition(template) != Some(definition) {
            // An interface can describe an action of a private generic
            // implementation whose local parameter names are not imported.
            return template
                .strip_prefix(&self.hir.effect_label(definition))
                .is_some_and(|suffix| suffix.starts_with('<'));
        }
        [template, applied].iter().any(|label| {
            self.effects
                .effect_instance_variants
                .get(*label)
                .into_iter()
                .flatten()
                .chain(self.effects.effect_instances.get(*label))
                .any(effects::Instance::is_parametric)
        })
    }

    pub fn effect_has_ctl(&self, label: &str) -> bool {
        self.effect_definition(label)
            .is_some_and(|id| self.hir.effect_has_ctl(id))
    }

    pub fn effect_covers(&self, covering: &str, actual: &str) -> bool {
        covering == actual
    }

    pub(crate) fn precompute_adt_predicates(&mut self) {
        let mut candidates: Vec<DefinitionId> = self
            .adts
            .nominal_layouts
            .keys()
            .chain(self.adts.sum_variant_payloads.keys())
            .copied()
            .collect();
        candidates.sort_unstable();
        candidates.dedup();
        let non_generic: Vec<(DefinitionId, bool)> = candidates
            .into_iter()
            .filter_map(|id| {
                let def = self.hir.definition(id);
                let stmt = def.stmt?;
                match &self.hir.file(def.name.span.file).ast.stmt(stmt).value.kind {
                    lang_syntax::syntax::StmtKind::Type(decl) if decl.type_params().is_empty() => {
                        Some((id, decl.is_linear))
                    }
                    _ => None,
                }
            })
            .collect();
        let mut must_consume = HashSet::new();
        let mut may_carry_result = HashSet::new();
        let mut carries_callable = HashSet::new();
        for &(id, is_linear) in &non_generic {
            let dummy = Adt {
                definition: id,
                kind: if self.adts.nominal_layouts.contains_key(&id) {
                    AdtKind::Nominal
                } else {
                    AdtKind::Sum
                },
                rep_vis: RepVisibility::Transparent,
                is_linear,
                defining_scope: self.hir.definition(id).scope,
                visibility: lang_syntax::syntax::Visibility::Public,
                arguments: Vec::new(),
            };
            let ty = Ty::Adt(Arc::new(dummy));
            if self.is_must_consume(&ty) {
                must_consume.insert(id);
            }
            if self.ty_may_carry_result_any_scope(&ty, &mut HashSet::new()) {
                may_carry_result.insert(id);
            }
            if self.ty_may_carry_callable(&ty, &mut HashSet::new()) {
                carries_callable.insert(id);
            }
        }
        self.adts.non_generic_must_consume = must_consume;
        self.adts.non_generic_may_carry_result = may_carry_result;
        self.adts.non_generic_carries_callable = carries_callable;
        self.adts.non_generic_known = non_generic.into_iter().map(|(id, _)| id).collect();
    }

    fn ty_may_carry_result_any_scope(&self, ty: &Ty, visited: &mut HashSet<DefinitionId>) -> bool {
        if self.is_must_inspect(ty) {
            return true;
        }
        match ty {
            Ty::Refined(base, _) => self.ty_may_carry_result_any_scope(base, visited),
            Ty::Array(m) => self.ty_may_carry_result_any_scope(&m.ty, visited),
            Ty::Map(k, m) => {
                self.ty_may_carry_result_any_scope(k, visited)
                    || self.ty_may_carry_result_any_scope(&m.ty, visited)
            }
            Ty::Set(e) => self.ty_may_carry_result_any_scope(e, visited),
            Ty::Tuple(ms) => ms
                .iter()
                .any(|m| self.ty_may_carry_result_any_scope(&m.ty, visited)),
            Ty::Record(fs, _) => fs
                .values()
                .any(|m| self.ty_may_carry_result_any_scope(&m.ty, visited)),
            Ty::Adt(adt) if visited.insert(adt.definition) => {
                let res = if let Some(layout) = self.nominal_layout_ref(adt) {
                    self.ty_may_carry_result_any_scope(&layout, visited)
                } else if let Some(variants) = self.sum_variants_ref(adt) {
                    variants
                        .values()
                        .flatten()
                        .any(|p| self.ty_may_carry_result_any_scope(p, visited))
                } else {
                    false
                };
                if !adt.arguments.is_empty() {
                    visited.remove(&adt.definition);
                }
                res
            }
            _ => false,
        }
    }

    fn ty_may_carry_callable(&self, ty: &Ty, visited: &mut HashSet<DefinitionId>) -> bool {
        match ty {
            Ty::Callable(_)
            | Ty::Param(_)
            | Ty::Infer(_)
            | Ty::Projection(..)
            | Ty::Computed(_)
            | Ty::Unknown => true,
            Ty::Record(fs, open) => {
                *open
                    || fs
                        .values()
                        .any(|f| self.ty_may_carry_callable(&f.ty, visited))
            }
            Ty::Tuple(fs) => fs
                .iter()
                .any(|f| self.ty_may_carry_callable(&f.ty, visited)),
            Ty::Array(m) => self.ty_may_carry_callable(&m.ty, visited),
            Ty::Map(k, m) => {
                self.ty_may_carry_callable(k, visited) || self.ty_may_carry_callable(&m.ty, visited)
            }
            Ty::Set(e) => self.ty_may_carry_callable(e, visited),
            Ty::Refined(inner, _) => self.ty_may_carry_callable(inner, visited),
            Ty::Adt(adt) => {
                if !visited.insert(adt.definition) {
                    return false;
                }
                let res = if let Some(layout) = self.nominal_layout_ref(adt) {
                    self.ty_may_carry_callable(&layout, visited)
                } else if let Some(variants) = self.sum_variants_ref(adt) {
                    variants
                        .values()
                        .flatten()
                        .any(|p| self.ty_may_carry_callable(p, visited))
                } else {
                    true
                };
                if !adt.arguments.is_empty() {
                    visited.remove(&adt.definition);
                }
                res
            }
            _ => false,
        }
    }

    pub fn operation_evidence(
        &self,
        operation: DefinitionId,
        occurrence: Span,
        types: &BTreeMap<DefinitionId, Ty>,
    ) -> Option<String> {
        if let Some(instance) = self.effects.operation_instances.get(&occurrence) {
            let label = instance.native_label(&self.hir, types);
            Some(format!(
                "{label}::{}",
                self.hir.definition(operation).name.value
            ))
        } else {
            self.hir.operation_label(operation)
        }
    }

    pub fn whole_effect_evidence(
        &self,
        occurrence: Span,
        types: &BTreeMap<DefinitionId, Ty>,
    ) -> Option<Vec<(String, String)>> {
        let ops = self.effects.effect_handler_ops.get(&occurrence)?;
        Some(
            ops.iter()
                .map(|op| {
                    let eff_label = op.instance.native_label(&self.hir, types);
                    (op.field.clone(), format!("{eff_label}::{}", op.field))
                })
                .collect(),
        )
    }
}
