use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet, HashMap, HashSet},
    sync::Arc,
};

use lang_hir::{DefinitionId, Program, ScopeId};
use lang_source::span::Span;
use lang_syntax::syntax::{Mode, RepVisibility};

use crate::{
    Adt, AdtKind, Callable, GenericValue, ImportedTypeMeta, Parameter, SharedObjectKind, Ty, Value,
    check, effects, nested_type_argument, proofs, reception, staging,
};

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
    pub(crate) static_conditions: HashMap<Span, staging::StaticCondition>,
    pub(crate) static_matches: HashMap<Span, staging::StaticMatch>,
    pub(crate) static_mapped: HashMap<Span, staging::StaticMapped>,
    pub concrete_mapped: HashMap<Span, Vec<Value>>,
    pub(crate) static_dynamic_members: HashMap<Span, staging::StaticDynamicMember>,
    pub concrete_dynamic_tags: HashMap<Span, String>,
    pub concrete_dynamic_targets: HashMap<Span, DefinitionId>,
    pub(crate) static_generic_wraps: HashMap<Span, staging::StaticGenericWrap>,
    pub(crate) static_sum_dispatches: HashMap<Span, staging::StaticSumDispatch>,
    pub concrete_sum_dispatches: HashMap<Span, Vec<(String, usize)>>,
    pub meta_if_decisions: HashMap<Span, bool>,
    pub meta_match_decisions: HashMap<Span, usize>,
    pub unreachable_match_arms: Vec<Span>,
    pub(crate) static_generic_arguments: HashMap<Span, HashMap<DefinitionId, GenericValue>>,
    pub(crate) static_budget: u64,
    pub meta_parameters: HashSet<DefinitionId>,
}

/// Static proof, narrowing, termination, and exported proof facts.
#[derive(Default)]
pub struct ProofTables {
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
    pub proved_terminating_fns: HashSet<DefinitionId>,
    pub exported_param_proofs: BTreeMap<DefinitionId, Vec<proofs::ExportProof>>,
    pub exported_return_proofs: BTreeMap<DefinitionId, Vec<proofs::ExportProof>>,
    pub exported_type_invariants: BTreeMap<DefinitionId, Vec<proofs::ExportProof>>,
    pub disjoint_index_pairs: HashSet<(Span, Span)>,
    pub via_non_shared_required: HashMap<DefinitionId, HashSet<DefinitionId>>,
}

/// Resolved effect instances, operations, and polymorphic effect applications.
#[derive(Default)]
pub struct EffectTables {
    pub effect_instances: BTreeMap<String, effects::Instance>,
    pub operation_effects: HashMap<Span, String>,
    pub operation_instances: HashMap<Span, effects::Instance>,
    pub effect_applications: HashMap<Span, Vec<String>>,
    pub effect_var_applications: HashMap<Span, Vec<DefinitionId>>,
}

/// Nominal/sum/record ADT layout tables.
#[derive(Default)]
pub struct AdtTables {
    pub(crate) nominal_layouts: HashMap<DefinitionId, Ty>,
    pub(crate) sum_variant_payloads: HashMap<DefinitionId, BTreeMap<String, Vec<Ty>>>,
    pub sum_must_consume: HashSet<DefinitionId>,
    pub(crate) record_adts: HashSet<DefinitionId>,
    pub field_visibilities: HashMap<DefinitionId, BTreeMap<String, RepVisibility>>,
    pub mutable_invariant_adts: HashSet<DefinitionId>,
    pub non_generic_known: HashSet<DefinitionId>,
    pub non_generic_must_consume: HashSet<DefinitionId>,
    pub non_generic_may_carry_result: HashSet<DefinitionId>,
    pub non_generic_carries_callable: HashSet<DefinitionId>,
}

/// Cross-package `.rili` imported type metadata passed before type checking.
#[derive(Clone, Default)]
pub struct ImportedTables {
    pub must_consume: HashSet<DefinitionId>,
    pub must_consume_params: HashMap<DefinitionId, Vec<usize>>,
    pub type_meta: HashMap<DefinitionId, ImportedTypeMeta>,
}

pub struct TypedProgram {
    pub hir: Program,
    pub types: HashMap<Span, Ty>,
    pub type_arguments: HashMap<Span, BTreeMap<DefinitionId, Ty>>,
    pub bindings: HashMap<DefinitionId, Ty>,
    pub callables: BTreeMap<DefinitionId, Arc<Callable>>,
    pub navigation_values: HashMap<Span, Ty>,
    pub propagation_inputs: HashMap<Span, Ty>,
    pub subset_tags: HashMap<Span, Vec<String>>,
    pub subset_types: HashMap<Span, Ty>,
    pub tuple_payloads: HashMap<Span, usize>,
    pub packed_tuple_payloads: HashSet<Span>,
    pub packed_tuple_patterns: HashSet<Span>,
    pub receptions: HashMap<Span, Vec<reception::Adjustment>>,
    pub boxed_var_captures: BTreeSet<DefinitionId>,
    pub(crate) inspection_scopes: HashMap<Span, ScopeId>,
    pub staging: StagingTables,
    pub proofs: ProofTables,
    pub effects: EffectTables,
    pub adts: AdtTables,
    pub imported: ImportedTables,
}

impl TypedProgram {
    pub(crate) fn empty(hir: Program) -> Self {
        Self {
            hir,
            types: HashMap::new(),
            type_arguments: HashMap::new(),
            bindings: HashMap::new(),
            callables: BTreeMap::new(),
            navigation_values: HashMap::new(),
            propagation_inputs: HashMap::new(),
            subset_tags: HashMap::new(),
            subset_types: HashMap::new(),
            tuple_payloads: HashMap::new(),
            packed_tuple_payloads: HashSet::new(),
            packed_tuple_patterns: HashSet::new(),
            receptions: HashMap::new(),
            boxed_var_captures: BTreeSet::new(),
            inspection_scopes: HashMap::new(),
            staging: StagingTables::default(),
            proofs: ProofTables::default(),
            effects: EffectTables::default(),
            adts: AdtTables::default(),
            imported: ImportedTables::default(),
        }
    }
    pub fn has_type_invariants(&self, def_id: DefinitionId) -> bool {
        let def = self.hir.definition(def_id);
        let Some(stmt) = def.stmt else {
            return false;
        };
        let ast = &self.hir.file(def.name.span.file).ast;
        let has_guards = matches!(
            &ast.stmt(stmt).value.kind,
            lang_syntax::syntax::StmtKind::Type(decl) if !decl.guards.is_empty()
        );
        has_guards
            || self
                .adts
                .nominal_layouts
                .get(&def_id)
                .is_some_and(|rep| matches!(rep, Ty::Refined(..) | Ty::Literal(_)))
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
            RepVisibility::Sub => adt.defining_scope == scope,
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
                    RepVisibility::Sub => adt.defining_scope == scope,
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

    pub fn is_value(&self, ty: &Ty) -> bool {
        if let Ty::Adt(adt) = ty.erased_base()
            && adt.kind == AdtKind::Nominal
            && !self.hir.unit_constructor(adt.definition)
            && self.nominal_layout(&adt).is_none()
            && let Some(meta) = self.imported.type_meta.get(&adt.definition)
        {
            return match meta.shared_object {
                Some(SharedObjectKind::Value) => true,
                Some(SharedObjectKind::Shared) => false,
                Some(SharedObjectKind::Param(idx)) => matches!(
                    adt.arguments.get(idx),
                    Some(GenericValue::Type(arg)) if self.is_value(arg)
                ),
                None => false,
            };
        }
        self.unwrap_wrapper(ty).is_primitive_value()
    }

    pub fn is_shared_object(&self, ty: &Ty) -> Option<bool> {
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
                | Ty::F64
                | Ty::Str
                | Ty::Bytes
                | Ty::Never
                | Ty::Callable(_)
                | Ty::TypeFn { .. }
                | Ty::Draft(_)
                | Ty::TypeValue(_) => return Some(false),
                Ty::Param(_) | Ty::Infer(_) | Ty::Projection(..) | Ty::Unknown | Ty::Domain(_) => {
                    return None;
                }
                Ty::Record(..) | Ty::Array(_) | Ty::Map(..) => return Some(true),
                Ty::Tuple(items) => return Some(!items.is_empty()),
                Ty::Adt(adt) => match adt.kind {
                    AdtKind::Sum => return Some(true),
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
                            return match meta.shared_object {
                                Some(SharedObjectKind::Value) => Some(false),
                                Some(SharedObjectKind::Shared) => Some(true),
                                Some(SharedObjectKind::Param(idx)) => {
                                    match adt.arguments.get(idx) {
                                        Some(GenericValue::Type(arg)) => self.is_shared_object(arg),
                                        _ => None,
                                    }
                                }
                                None => None,
                            };
                        }
                    }
                },
            }
        }
    }

    pub fn is_ctl_ty(&self, ty: &Ty) -> bool {
        matches!(self.unwrap_wrapper(ty), Ty::Callable(c) if c.is_ctl)
    }

    pub fn is_linear_root(&self, ty: &Ty) -> bool {
        if self.is_ctl_ty(ty) {
            return true;
        }
        let mut cur = ty.clone();
        let mut active: Vec<Arc<Adt>> = Vec::new();
        while let Ty::Adt(adt) = &cur {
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
                .is_some_and(|outer| !nested_type_argument(outer, adt))
            {
                break;
            }
            active.push(Arc::clone(adt));
            if self.hir.unit_constructor(adt.definition) {
                return false;
            }
            let Some(rep) = self.nominal_layout(adt) else {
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
            Ty::Array(item) => self.collect_type_params_inner(&item.ty, out, seen),
            Ty::Map(k, v) => {
                self.collect_type_params_inner(k, out, seen);
                self.collect_type_params_inner(&v.ty, out, seen);
            }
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
            Ty::Draft(inner) => self.collect_type_params_inner(inner, out, seen),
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
                Ty::Callable(_) => false,
                Ty::Array(item) => walk(program, &item.ty, target, active, visited),
                Ty::Map(k, v) => {
                    walk(program, k, target, active, visited)
                        || walk(program, &v.ty, target, active, visited)
                }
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
            Ty::Callable(c) => c.is_ctl,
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
                if active
                    .iter()
                    .rev()
                    .find(|outer| outer.definition == adt.definition)
                    .is_some_and(|outer| !nested_type_argument(outer, adt))
                {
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
        let variants = self.adts.sum_variant_payloads.get(&adt.definition)?;
        if adt.arguments.is_empty() {
            return Some(Cow::Borrowed(variants));
        }
        self.sum_variants_instantiated(adt).map(Cow::Owned)
    }

    pub fn sum_variants_instantiated(&self, adt: &Adt) -> Option<BTreeMap<String, Vec<Ty>>> {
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
        let arguments = decl
            .generics
            .iter()
            .zip(&adt.arguments)
            .filter_map(|(param, value)| {
                let id = self.hir.resolve(param.name.span)?.definition()?;
                Some((id, value.clone()))
            })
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

    pub fn sum_variant_payloads_instantiated(&self, adt: &Adt) -> Option<Vec<Ty>> {
        Some(
            self.sum_variants_instantiated(adt)?
                .into_values()
                .flatten()
                .collect(),
        )
    }

    pub fn parameter_callable_mode(&self, param: &Parameter) -> Mode {
        let is_value = self.is_value(&param.ty)
            && !(self.is_linear_root(&param.ty) && !self.is_ctl_ty(&param.ty));
        param.callable_mode_with(is_value)
    }

    pub fn nominal_layout_ref(&self, adt: &Adt) -> Option<Cow<'_, Ty>> {
        let layout = self.adts.nominal_layouts.get(&adt.definition)?;
        if adt.arguments.is_empty() {
            return Some(Cow::Borrowed(layout));
        }
        self.nominal_layout(adt).map(Cow::Owned)
    }

    pub fn nominal_layout(&self, adt: &Adt) -> Option<Ty> {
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
            .generics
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

    pub fn effect_definition(&self, label: &str) -> Option<DefinitionId> {
        self.effects
            .effect_instances
            .get(label)
            .map(|instance| instance.definition)
            .or_else(|| self.hir.effect_by_label(label))
    }

    pub fn effect_has_ctl(&self, label: &str) -> bool {
        self.effect_definition(label)
            .is_some_and(|id| self.hir.effect_has_ctl(id))
    }

    pub fn effect_covers(&self, covering: &str, actual: &str) -> bool {
        covering == actual
            || self.effects.effect_instances.get(covering).map_or_else(
                || self.hir.effect_covers(covering, actual),
                |instance| instance.includes.contains(actual),
            )
    }

    pub fn expand_pure_spread_effect(&self, label: &str) -> Vec<String> {
        let Some(def_id) = self.effect_definition(label) else {
            return vec![label.to_owned()];
        };
        if !effects::is_pure_spread_effect(&self.hir, def_id) {
            return vec![label.to_owned()];
        }
        let leaves: Vec<String> = if let Some(instance) = self.effects.effect_instances.get(label) {
            instance
                .includes
                .iter()
                .filter(|inc| {
                    self.effect_definition(inc)
                        .is_none_or(|id| !effects::is_pure_spread_effect(&self.hir, id))
                })
                .cloned()
                .collect()
        } else {
            self.hir
                .included_effects(def_id)
                .filter(|&id| id != def_id && !effects::is_pure_spread_effect(&self.hir, id))
                .map(|id| self.hir.effect_label(id))
                .collect()
        };
        if leaves.is_empty() {
            vec![label.to_owned()]
        } else {
            leaves
        }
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
                    lang_syntax::syntax::StmtKind::Type(decl) if decl.generics.is_empty() => {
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
        if ty.is_result(&self.hir) {
            return true;
        }
        match ty {
            Ty::Refined(base, _) => self.ty_may_carry_result_any_scope(base, visited),
            Ty::Array(m) => self.ty_may_carry_result_any_scope(&m.ty, visited),
            Ty::Map(k, m) => {
                self.ty_may_carry_result_any_scope(k, visited)
                    || self.ty_may_carry_result_any_scope(&m.ty, visited)
            }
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
            Ty::Callable(_) | Ty::Param(_) | Ty::Infer(_) | Ty::Projection(..) | Ty::Unknown => {
                true
            }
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
            Ty::Draft(inner) | Ty::Refined(inner, _) => self.ty_may_carry_callable(inner, visited),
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
}
