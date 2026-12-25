use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet, HashMap, HashSet},
    sync::{Arc, OnceLock},
};

use lang_hir::{DefinitionId, Program, ScopeId};
use lang_source::span::Span;
use lang_syntax::syntax::{Mode, RepVisibility, StmtKind, Type, TypeDefinition, TypeKind, Variant};

use crate::{
    Adt, AdtKind, Callable, GenericValue, ImportedTypeMeta, MemberMode, Parameter,
    SharedObjectKind, Ty, Value, check, effects, nested_type_argument, proofs, reception, staging,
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
                .is_some_and(|meta| meta.shared_object == Some(SharedObjectKind::Value));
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
            && let Some(lang_hir::Resolution::Definition(target_id)) = hir.resolve(path.span)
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
                .is_some_and(|meta| meta.shared_object == Some(SharedObjectKind::Value));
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
                let Some(lang_hir::Resolution::Definition(target_id)) = hir.resolve(path.span)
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
    pub concrete_mapped_records: HashMap<Span, Vec<(String, Value)>>,
    pub(crate) static_dynamic_members: HashMap<Span, staging::StaticDynamicMember>,
    pub concrete_dynamic_tags: HashMap<Span, String>,
    pub concrete_dynamic_targets: HashMap<Span, DefinitionId>,
    pub(crate) static_generic_wraps: HashMap<Span, staging::StaticGenericWrap>,
    pub(crate) static_sum_dispatches: HashMap<Span, staging::StaticSumDispatch>,
    pub concrete_sum_dispatches: HashMap<Span, Vec<(String, usize)>>,
    pub meta_if_decisions: HashMap<Span, bool>,
    pub meta_match_decisions: HashMap<Span, usize>,
    pub meta_match_bindings: HashMap<Span, BTreeMap<DefinitionId, Ty>>,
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
    /// Proven integer interval `(lo, hi)` for runtime `int` expressions, used by `@gc` analysis
    /// and MIR unboxed machine-width lowering.
    pub expr_int_bounds: HashMap<Span, (i128, i128)>,
    /// Proven entry integer interval `(lo, hi)` for runtime `int` parameters after seeding
    /// parameter `|>` refinements and signature `where` invariants.
    pub param_int_bounds: HashMap<DefinitionId, (i128, i128)>,
}

/// Flattened operation binding recorded for a whole-effect handler (`with Eff = record`).
#[derive(Clone)]
pub struct EffectHandlerOp {
    pub operation: DefinitionId,
    pub field: String,
    pub effect_label: String,
    pub instance: effects::Instance,
}

/// Resolved effect instances, operations, and polymorphic effect applications.
#[derive(Default)]
pub struct EffectTables {
    pub effect_instances: BTreeMap<String, effects::Instance>,
    pub operation_effects: HashMap<Span, String>,
    pub operation_instances: HashMap<Span, effects::Instance>,
    pub effect_handler_ops: HashMap<Span, Vec<EffectHandlerOp>>,
    pub effect_applications: HashMap<Span, Vec<String>>,
    pub effect_var_applications: HashMap<Span, Vec<DefinitionId>>,
}

pub(crate) type SumVariantMap = BTreeMap<String, Vec<Ty>>;
pub(crate) type InstantiatedNominalLayouts = Vec<(Vec<GenericValue>, Ty)>;
pub(crate) type InstantiatedSumVariants = Vec<(Vec<GenericValue>, SumVariantMap)>;

/// Parsed `Sys::Layout::{C, Align, Packed}` attributes on a nominal/sum declaration.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct LayoutAttrs {
    pub is_c: bool,
    pub is_packed: bool,
    pub min_align: Option<u64>,
}

/// Nominal/sum/record ADT layout tables.
#[derive(Default)]
pub struct AdtTables {
    pub nominal_layouts: HashMap<DefinitionId, Ty>,
    pub sum_variant_payloads: HashMap<DefinitionId, SumVariantMap>,
    pub(crate) dependent_adts: HashSet<DefinitionId>,
    pub(crate) instantiated_nominal_layouts: HashMap<DefinitionId, InstantiatedNominalLayouts>,
    pub(crate) instantiated_sum_variants: HashMap<DefinitionId, InstantiatedSumVariants>,
    pub sum_must_consume: HashSet<DefinitionId>,
    pub(crate) record_adts: HashSet<DefinitionId>,
    pub field_visibilities: HashMap<DefinitionId, BTreeMap<String, RepVisibility>>,
    pub layout_attrs: HashMap<DefinitionId, LayoutAttrs>,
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
    pub var_bindings: HashSet<DefinitionId>,
    pub boxed_var_captures: BTreeSet<DefinitionId>,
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
                        variants.get(tag).map(|payload| match payload.as_slice() {
                            [] => Ty::Unit,
                            [one] => one.clone(),
                            many => {
                                Ty::Tuple(many.iter().cloned().map(crate::Member::plain).collect())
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
            var_bindings: HashSet::new(),
            boxed_var_captures: BTreeSet::new(),
            inspection_scopes: HashMap::new(),
            staging: StagingTables::default(),
            proofs: ProofTables::default(),
            effects: EffectTables::default(),
            adts: AdtTables::default(),
            imported: ImportedTables::default(),
            tir: OnceLock::new(),
        }
    }

    /// Returns the unique same-block non-reassignable linear local `DefinitionId` if `defer_expr`
    /// is a pure atomic single-linear cleanup call (e.g. `defer Buf::free(buf)` or
    /// `defer { Buf::free(buf) }`), eligible for pure-static auto-disarm when consumed or moved out.
    pub fn single_linear_defer_target(
        &self,
        file: lang_source::span::FileId,
        defer_expr: lang_syntax::syntax::ExprId,
        block_span: Span,
    ) -> Option<DefinitionId> {
        use lang_syntax::syntax::{Expr, Mode, StmtKind};
        let ast = &self.hir.file(file).ast;
        let mut cur = defer_expr;
        loop {
            match &ast.expr(cur).value {
                Expr::Block {
                    statements,
                    helpers,
                } if helpers.is_empty() => {
                    if let [only] = statements.as_slice()
                        && let StmtKind::Expr(inner) = ast.stmt(*only).value.kind
                    {
                        cur = inner;
                    } else {
                        return None;
                    }
                }
                _ => break,
            }
        }
        let mut arg_modes_and_exprs: Vec<(Mode, lang_syntax::syntax::ExprId)> = Vec::new();
        match &ast.expr(cur).value {
            Expr::Call { callee, args } => {
                if !matches!(ast.expr(*callee).value, Expr::Path(_)) {
                    return None;
                }
                for a in args {
                    arg_modes_and_exprs.push((a.mode, a.value));
                }
            }
            Expr::Pipeline {
                value,
                target,
                propagate: false,
                ..
            } => {
                arg_modes_and_exprs.push((Mode::Plain, *value));
                match &ast.expr(*target).value {
                    Expr::Path(_) => {}
                    Expr::Call { callee, args } => {
                        if !matches!(ast.expr(*callee).value, Expr::Path(_)) {
                            return None;
                        }
                        for a in args {
                            arg_modes_and_exprs.push((a.mode, a.value));
                        }
                    }
                    _ => return None,
                }
            }
            _ => return None,
        }
        let mut linear_target: Option<DefinitionId> = None;
        for (mode, expr_id) in arg_modes_and_exprs {
            let node = ast.expr(expr_id);
            match &node.value {
                Expr::Literal(_) | Expr::Unit => {
                    if mode != Mode::Plain {
                        return None;
                    }
                }
                Expr::Path(path) => {
                    let def_id = self.hir.resolve(path.span).and_then(|r| r.definition())?;
                    let is_linear = self
                        .bindings
                        .get(&def_id)
                        .is_some_and(|ty| self.is_must_consume(ty));
                    if is_linear {
                        if mode != Mode::Plain || linear_target.is_some() {
                            return None;
                        }
                        let def = self.hir.definition(def_id);
                        let def_span = def.name.span;
                        let same_block = def_span.file == block_span.file
                            && def_span.start >= block_span.start
                            && def_span.end <= block_span.end;
                        let is_param_or_arm_binding = def.stmt.is_none()
                            && def_span.file == block_span.file
                            && def_span.end <= block_span.start;
                        if def.kind != lang_hir::DefinitionKind::Local
                            || self.var_bindings.contains(&def_id)
                            || (!same_block && !is_param_or_arm_binding)
                        {
                            return None;
                        }
                        linear_target = Some(def_id);
                    } else if !matches!(mode, Mode::Plain | Mode::Ref) {
                        return None;
                    }
                }
                _ => return None,
            }
        }
        linear_target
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

    pub fn is_value(&self, ty: &Ty) -> bool {
        let unwrapped = self.unwrap_wrapper(ty);
        if unwrapped.is_primitive_value() {
            return true;
        }
        if let Ty::Adt(adt) = unwrapped.erased_base() {
            if adt.kind == AdtKind::Sum {
                return !adt.is_linear && self.is_pure_tag_sum(adt.definition);
            }
            if adt.kind == AdtKind::Nominal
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
        }
        false
    }

    pub fn is_let_type(&self, ty: &Ty) -> bool {
        let mut cur = ty.clone();
        let mut active: Vec<Arc<Adt>> = Vec::new();
        loop {
            match &cur {
                Ty::Refined(base, _) => {
                    cur = (**base).clone();
                }
                Ty::Adt(adt) => {
                    if adt.is_let {
                        return true;
                    }
                    match adt.kind {
                        AdtKind::Sum => {
                            return self
                                .imported
                                .type_meta
                                .get(&adt.definition)
                                .is_some_and(|meta| meta.is_let_type);
                        }
                        AdtKind::Nominal => {
                            if self.hir.unit_constructor(adt.definition) {
                                return false;
                            }
                            let def = self.hir.definition(adt.definition);
                            if let Some(stmt) = def.stmt
                                && let StmtKind::Type(decl) =
                                    &self.hir.file(def.name.span.file).ast.stmt(stmt).value.kind
                            {
                                if decl.is_let {
                                    return true;
                                }
                                match &decl.definition {
                                    TypeDefinition::Data(ty_id) => {
                                        let ast = &self.hir.file(def.name.span.file).ast;
                                        let peeled =
                                            lang_hir::Program::peel_refined_ty(ast, *ty_id);
                                        if !matches!(ast.ty(peeled).value, Type::Named(_)) {
                                            return false;
                                        }
                                    }
                                    TypeDefinition::Unit | TypeDefinition::Sum(_) => return false,
                                    TypeDefinition::Sealed
                                    | TypeDefinition::Function(..)
                                    | TypeDefinition::BuiltinFunction(..) => {}
                                }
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
                            if let Some(rep) = self.nominal_layout(adt) {
                                cur = rep;
                            } else if let Some(meta) = self.imported.type_meta.get(&adt.definition)
                            {
                                if meta.is_let_type {
                                    return true;
                                }
                                if let Some(idx) = meta.let_type_param {
                                    return matches!(
                                        adt.arguments.get(idx),
                                        Some(GenericValue::Type(arg)) if self.is_let_type(arg)
                                    );
                                }
                                return false;
                            } else {
                                return false;
                            }
                        }
                    }
                }
                _ => return false,
            }
        }
    }

    pub fn is_detachable_let_type(&self, ty: &Ty) -> bool {
        self.is_let_type(ty)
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
            | Ty::Unknown
            | Ty::Callable(_)
            | Ty::TypeFn { .. }
            | Ty::TypeValue(_)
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
                    || ty.is_result(&self.hir)
                {
                    return false;
                }
                if adt.arguments.is_empty() && !visited.insert(adt.definition) {
                    return true;
                }
                if active
                    .iter()
                    .rev()
                    .find(|outer| outer.definition == adt.definition)
                    .is_some_and(|outer| !nested_type_argument(outer, adt))
                {
                    return true;
                }
                if let Some(meta) = self.imported.type_meta.get(&adt.definition) {
                    if !meta.pure_data_let_type {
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
                        if self.is_pure_tag_sum(adt.definition) {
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
                | Ty::F32
                | Ty::F64
                | Ty::Str
                | Ty::Bytes
                | Ty::Never
                | Ty::Callable(_)
                | Ty::TypeFn { .. }
                | Ty::TypeValue(_) => return Some(false),
                Ty::Param(_) | Ty::Infer(_) | Ty::Projection(..) | Ty::Unknown | Ty::Domain(_) => {
                    return None;
                }
                Ty::Record(..) | Ty::Array(_) | Ty::Map(..) => return Some(true),
                Ty::Tuple(items) => return Some(!items.is_empty()),
                Ty::Adt(adt) => match adt.kind {
                    AdtKind::Sum => return Some(!self.is_pure_tag_sum(adt.definition)),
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

    /// Computes `(byte_size, byte_align)` if `ty` has a deterministic zero-GC flat value/inline
    /// layout, or `Some(None)` if `ty` is non-flat (GC-allocated / dynamic / recursive), or
    /// `None` if `ty` contains unresolved type parameters or inference variables.
    ///
    /// Decoupled from surface `is_shared_object` / `-> new` so all existing `-> new ?T` /
    /// Maximum byte budget for zero-GC stack/sret flat composite return & local values.
    pub const MAX_FLAT_SRET_BYTES: u64 = 512;

    /// Returns the total byte budget required to store `ty` as a flat zero-GC stack/`sret`
    /// value graph (`Some(0)` for immediate 64-bit scalars/unit tags; `Some(1..=512)` for flat
    /// `Record`/`Tuple`/`Nominal`/`Sum` graphs; `None` for non-flat types, boxed `f64` inside
    /// `Tuple`/`Tag`, recursive ADTs, or composites exceeding `MAX_FLAT_SRET_BYTES`).
    pub fn flat_sret_bytes(&self, ty: &Ty) -> Option<u64> {
        let mut active = Vec::new();
        let bytes = self.flat_sret_bytes_inner(ty, true, &mut active)?;
        (bytes <= Self::MAX_FLAT_SRET_BYTES).then_some(bytes)
    }

    /// Returns a 64-bit bitmask for the fields of a flat composite (`Record`, `Tuple`, or
    /// `Sum` variant payload) where bit `i` is `1` iff field `i` may hold a nested flat
    /// composite pointer (non-immediate scalar).
    pub fn flat_field_ptr_mask<'a>(&self, field_tys: impl Iterator<Item = &'a Ty>) -> u64 {
        let mut mask = 0u64;
        for (i, fty) in field_tys.enumerate().take(64) {
            if !self.is_immediate_nogc_scalar(fty) {
                mask |= 1u64 << i;
            }
        }
        mask
    }

    fn flat_sret_bytes_inner(
        &self,
        ty: &Ty,
        allow_unboxed_f64: bool,
        active: &mut Vec<DefinitionId>,
    ) -> Option<u64> {
        match ty {
            Ty::Param(_)
            | Ty::Infer(_)
            | Ty::Projection(..)
            | Ty::Unknown
            | Ty::Domain(_)
            | Ty::Str
            | Ty::Bytes
            | Ty::Array(_)
            | Ty::Map(..)
            | Ty::Callable(_)
            | Ty::TypeFn { .. }
            | Ty::TypeValue(_) => None,
            Ty::Unit | Ty::Never | Ty::Bool | Ty::Int | Ty::F32 => Some(0),
            Ty::F64 => Some(if allow_unboxed_f64 { 0 } else { 24 }),
            Ty::Literal(crate::Value::Bool(_)) => Some(0),
            Ty::Literal(crate::Value::Int(n)) => num_traits::ToPrimitive::to_i128(n)
                .filter(|v| (-(1i128 << 62)..=(1i128 << 62) - 1).contains(v))
                .map(|_| 0),
            Ty::Literal(_) => None,
            Ty::Refined(base, refs) => {
                if matches!(base.as_ref(), Ty::Int) {
                    self.is_immediate_nogc_scalar(ty).then_some(0)
                } else {
                    let _ = refs;
                    self.flat_sret_bytes_inner(base, allow_unboxed_f64, active)
                }
            }
            Ty::Tuple(items) => {
                if items.is_empty() {
                    return Some(0);
                }
                if items.len() > 64
                    || items
                        .iter()
                        .any(|m| m.mode.mode != lang_syntax::syntax::Mode::Plain || m.mode.variable)
                {
                    return None;
                }
                let mut child_sum = 0u64;
                let mut has_nested = false;
                for m in items {
                    let c = self.flat_sret_bytes_inner(&m.ty, false, active)?;
                    if c > 0 {
                        has_nested = true;
                        child_sum = child_sum.checked_add(c)?;
                    }
                }
                let hdr = if has_nested { 32u64 } else { 24u64 };
                hdr.checked_add((items.len() as u64).checked_mul(8)?)?
                    .checked_add(child_sum)
            }
            Ty::Record(fields, open) => {
                if *open
                    || fields.len() > 64
                    || fields
                        .values()
                        .any(|m| m.mode.mode != lang_syntax::syntax::Mode::Plain)
                {
                    return None;
                }
                let mut child_sum = 0u64;
                let mut has_nested = false;
                for m in fields.values() {
                    // Record stores `f64` fields unboxed (`RecordSetF64`), so `allow_unboxed_f64 = true`.
                    let c = self.flat_sret_bytes_inner(&m.ty, true, active)?;
                    if c > 0 {
                        has_nested = true;
                        child_sum = child_sum.checked_add(c)?;
                    }
                }
                let hdr = if has_nested { 32u64 } else { 24u64 };
                hdr.checked_add((fields.len() as u64).checked_mul(8)?)?
                    .checked_add(child_sum)
            }
            Ty::Adt(adt) => {
                if active.contains(&adt.definition) {
                    return None;
                }
                match adt.kind {
                    AdtKind::Nominal => {
                        if self.hir.unit_constructor(adt.definition)
                            || self.hir.is_sys_buffer(adt.definition)
                            || self.hir.is_sys_region_token(adt.definition)
                            || self.hir.is_ffi_owned_handle(adt.definition)
                            || self.hir.is_ffi_cfn(adt.definition)
                            || self.hir.is_sys_atomic(adt.definition)
                            || self.hir.is_sync_mutex_lock(adt.definition)
                            || self.hir.is_sync_chan_tx(adt.definition)
                            || self.hir.is_sync_chan_rx(adt.definition)
                            || (self
                                .hir
                                .is_stdlib_file(self.hir.definition(adt.definition).name.span.file)
                                && self.hir.definition(adt.definition).name.value == "Region")
                        {
                            return Some(0);
                        }
                        if self.hir.is_ffi_handle(adt.definition) {
                            return Some(40);
                        }
                        let rep = self.nominal_layout(adt)?;
                        active.push(adt.definition);
                        let res = self.flat_sret_bytes_inner(&rep, allow_unboxed_f64, active);
                        active.pop();
                        res
                    }
                    AdtKind::Sum => {
                        if self.is_pure_tag_sum(adt.definition) {
                            return Some(0);
                        }
                        let variants = self.sum_variants_instantiated(adt)?;
                        active.push(adt.definition);
                        let mut max_bytes = 0u64;
                        for payload_tys in variants.values() {
                            if payload_tys.is_empty() {
                                continue;
                            }
                            if payload_tys.len() > 64 {
                                active.pop();
                                return None;
                            }
                            let mut child_sum = 0u64;
                            let mut has_nested = false;
                            for pt in payload_tys {
                                let Some(c) = self.flat_sret_bytes_inner(pt, false, active) else {
                                    active.pop();
                                    return None;
                                };
                                if c > 0 {
                                    has_nested = true;
                                    child_sum = match child_sum.checked_add(c) {
                                        Some(v) => v,
                                        None => {
                                            active.pop();
                                            return None;
                                        }
                                    };
                                }
                            }
                            let node = match payload_tys.len() {
                                1 => 24u64,
                                2 => 32u64,
                                n => 24u64 + (n as u64) * 8,
                            };
                            let prefix = if has_nested { 8u64 } else { 0u64 };
                            let Some(total) = prefix
                                .checked_add(node)
                                .and_then(|v| v.checked_add(child_sum))
                            else {
                                active.pop();
                                return None;
                            };
                            max_bytes = max_bytes.max(total);
                        }
                        active.pop();
                        Some(max_bytes)
                    }
                }
            }
        }
    }

    /// `-> new !<T, E>` signatures, generic `via`, and `derive` on `let type` remain unchanged.
    pub fn flat_layout_info(&self, ty: &Ty) -> Option<Option<(u64, u64)>> {
        let mut active: Vec<DefinitionId> = Vec::new();
        self.flat_layout_info_inner(ty, &mut active)
    }

    pub fn is_flat_nogc_layout(&self, ty: &Ty) -> Option<bool> {
        self.flat_layout_info(ty).map(|opt| opt.is_some())
    }

    /// Returns `Some(true)` if `ty` (including a record literal with inline `var`/`mut` flat fields,
    /// such as a nominal constructor's payload) can be allocated inline inside `Sys::Arena`.
    pub fn is_flat_arena_layout(&self, ty: &Ty) -> Option<bool> {
        let mut active = Vec::new();
        self.flat_layout_info_inner_nominal_rep(ty, None, LayoutAttrs::default(), &mut active)
            .map(|opt| opt.is_some())
    }

    /// Returns `Some(true)` if `ty` is thread-local and cannot safely cross OS thread boundaries
    /// (`Sys::Region`, `Sys::RegionToken`, `Ffi::Handle`, `ctl(...)`, `^mut` fields/elements,
    /// capturing/open callables, or composites containing any thread-local type).
    pub fn is_thread_local(&self, ty: &Ty) -> Option<bool> {
        let mut active = Vec::new();
        self.is_thread_local_inner(ty, &mut active)
    }

    fn is_thread_local_inner(&self, ty: &Ty, active: &mut Vec<DefinitionId>) -> Option<bool> {
        match ty {
            Ty::Param(_) | Ty::Infer(_) | Ty::Projection(..) | Ty::Unknown => None,
            Ty::Unit | Ty::Never | Ty::Bool | Ty::Int | Ty::F32 | Ty::F64 | Ty::Str | Ty::Bytes => {
                Some(false)
            }
            Ty::Refined(base, _) => self.is_thread_local_inner(base, active),
            Ty::TypeValue(_) | Ty::TypeFn { .. } | Ty::Domain(_) | Ty::Literal(_) => Some(false),
            Ty::Callable(sig) => {
                let tl = sig.is_ctl
                    || sig.open_state
                    || sig.state.iter().any(|s| {
                        matches!(
                            s,
                            crate::StateClause::Share
                                | crate::StateClause::Capture
                                | crate::StateClause::Up
                        )
                    });
                Some(tl)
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
                if self.hir.is_ffi_handle(adt.definition)
                    || self.hir.is_sys_region_token(adt.definition)
                    || (self
                        .hir
                        .is_stdlib_file(self.hir.definition(adt.definition).name.span.file)
                        && self.hir.definition(adt.definition).name.value == "Region")
                {
                    return Some(true);
                }
                if self.hir.is_ffi_owned_handle(adt.definition)
                    || self.hir.is_ffi_cfn(adt.definition)
                    || self.hir.is_sys_atomic(adt.definition)
                {
                    return Some(false);
                }
                if self.hir.is_sys_buffer(adt.definition)
                    || self.hir.is_sync_mutex_lock(adt.definition)
                    || self.hir.is_sync_chan_tx(adt.definition)
                    || self.hir.is_sync_chan_rx(adt.definition)
                {
                    return match adt.arguments.first() {
                        Some(crate::GenericValue::Type(inner)) => {
                            self.is_thread_local_inner(inner, active)
                        }
                        _ => Some(false),
                    };
                }
                if active.contains(&adt.definition) {
                    return Some(false);
                }
                active.push(adt.definition);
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
                res
            }
        }
    }

    fn int_refinement_fits_machine_width(refs: &[crate::TypeRefinement]) -> Option<(u64, u64)> {
        let mut lo = i128::MIN;
        let mut hi = i128::MAX;
        let mut bounded = false;
        for r in refs {
            match r {
                crate::TypeRefinement::IntRange {
                    lo: rlo,
                    hi: rhi,
                    inclusive,
                } => {
                    if let Some(crate::BoundExpr::Const(v)) = rlo {
                        lo = lo.max(*v);
                        bounded = true;
                    }
                    if let Some(crate::BoundExpr::Const(v)) = rhi {
                        let bound = if *inclusive { *v } else { v.saturating_sub(1) };
                        hi = hi.min(bound);
                        bounded = true;
                    }
                }
                crate::TypeRefinement::ValueUnion(members) => {
                    let mut u_lo = i128::MAX;
                    let mut u_hi = i128::MIN;
                    let mut all_int = !members.is_empty();
                    for m in members {
                        match m {
                            crate::ValueUnionMember::Literal(crate::Value::Int(n))
                                if let Some(v) = num_traits::ToPrimitive::to_i128(n) =>
                            {
                                u_lo = u_lo.min(v);
                                u_hi = u_hi.max(v);
                            }
                            crate::ValueUnionMember::IntRange {
                                lo: Some(crate::BoundExpr::Const(rl)),
                                hi: Some(crate::BoundExpr::Const(rh)),
                                inclusive,
                            } => {
                                u_lo = u_lo.min(*rl);
                                u_hi = u_hi.max(if *inclusive {
                                    *rh
                                } else {
                                    rh.saturating_sub(1)
                                });
                            }
                            _ => {
                                all_int = false;
                                break;
                            }
                        }
                    }
                    if all_int {
                        lo = lo.max(u_lo);
                        hi = hi.min(u_hi);
                        bounded = true;
                    }
                }
                _ => {}
            }
        }
        if !bounded || lo > hi {
            return None;
        }
        if (lo >= 0 && hi <= u8::MAX as i128) || (lo >= i8::MIN as i128 && hi <= i8::MAX as i128) {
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
        }
    }

    fn array_const_len(refs: &[crate::TypeRefinement]) -> Option<u64> {
        for r in refs {
            if let crate::TypeRefinement::ArrayLen {
                lo: Some(crate::BoundExpr::Const(lo)),
                hi: Some(crate::BoundExpr::Const(hi)),
                inclusive,
            } = r
            {
                let hi_inc = if *inclusive {
                    *hi
                } else {
                    hi.saturating_sub(1)
                };
                if *lo == hi_inc && *lo >= 0 {
                    return u64::try_from(*lo).ok();
                }
            }
        }
        None
    }

    pub(crate) fn align_up(offset: u64, align: u64) -> Option<u64> {
        let a = align.max(1);
        offset.checked_add(a - 1).map(|v| (v / a) * a)
    }

    pub(crate) fn apply_layout_attrs(
        size: u64,
        align: u64,
        attrs: LayoutAttrs,
    ) -> Option<(u64, u64)> {
        let mut final_align = if attrs.is_packed { 1 } else { align.max(1) };
        if let Some(ma) = attrs.min_align {
            final_align = final_align.max(ma);
        }
        let total = Self::align_up(size, final_align)?;
        Some((total, final_align))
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

    fn flat_fields_layout<'a>(
        &self,
        tys: impl Iterator<Item = &'a Ty>,
        attrs: LayoutAttrs,
        active: &mut Vec<DefinitionId>,
    ) -> Option<Option<(u64, u64)>> {
        let mut size = 0u64;
        let mut max_align = 1u64;
        for fty in tys {
            let Some((fsz, fal)) = self.flat_layout_info_inner(fty, active)? else {
                return Some(None);
            };
            let eff_align = if attrs.is_packed { 1 } else { fal.max(1) };
            max_align = max_align.max(eff_align);
            let Some(aligned) = Self::align_up(size, eff_align) else {
                return Some(None);
            };
            let Some(next) = aligned.checked_add(fsz) else {
                return Some(None);
            };
            size = next;
        }
        Some(Self::apply_layout_attrs(size, max_align, attrs))
    }

    fn flat_layout_info_inner(
        &self,
        ty: &Ty,
        active: &mut Vec<DefinitionId>,
    ) -> Option<Option<(u64, u64)>> {
        match ty {
            Ty::Param(_) | Ty::Infer(_) | Ty::Projection(..) | Ty::Unknown | Ty::Domain(_) => None,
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
            Ty::Int
            | Ty::Str
            | Ty::Bytes
            | Ty::Map(..)
            | Ty::Callable(_)
            | Ty::TypeFn { .. }
            | Ty::TypeValue(_) => Some(None),
            Ty::Refined(base, refs) => {
                if matches!(base.as_ref(), Ty::Int) {
                    return Some(Self::int_refinement_fits_machine_width(refs));
                }
                if let Ty::Array(elem) = base.as_ref() {
                    if elem.mode.mode != lang_syntax::syntax::Mode::Plain || elem.mode.variable {
                        return Some(None);
                    }
                    let Some(cap) = Self::array_const_len(refs) else {
                        return Some(None);
                    };
                    let Some((esz, eal)) = self.flat_layout_info_inner(&elem.ty, active)? else {
                        return Some(None);
                    };
                    let Some(stride) = Self::align_up(esz, eal) else {
                        return Some(None);
                    };
                    let Some(total) = stride.checked_mul(cap) else {
                        return Some(None);
                    };
                    return Some(Some((total, eal)));
                }
                self.flat_layout_info_inner(base, active)
            }
            Ty::Array(_) => Some(None),
            Ty::Tuple(items) => {
                if items.is_empty() {
                    return Some(Some((0, 1)));
                }
                if items
                    .iter()
                    .any(|m| m.mode.mode != lang_syntax::syntax::Mode::Plain || m.mode.variable)
                {
                    return Some(None);
                }
                self.flat_fields_layout(items.iter().map(|m| &m.ty), LayoutAttrs::default(), active)
            }
            Ty::Record(fields, open) => {
                if *open
                    || fields
                        .values()
                        .any(|m| m.mode.mode != lang_syntax::syntax::Mode::Plain || m.mode.variable)
                {
                    return Some(None);
                }
                self.flat_fields_layout(
                    fields.values().map(|m| &m.ty),
                    LayoutAttrs::default(),
                    active,
                )
            }
            Ty::Adt(adt) => {
                if active.contains(&adt.definition) {
                    // Recursive ADT has infinite inline size -> heap-allocated.
                    return Some(None);
                }
                let attrs = self.layout_attrs(adt.definition);
                match adt.kind {
                    AdtKind::Nominal => {
                        if self.hir.is_ffi_handle(adt.definition)
                            || self.hir.is_ffi_owned_handle(adt.definition)
                            || self.hir.is_ffi_cfn(adt.definition)
                            || self.hir.is_sys_buffer(adt.definition)
                            || self.hir.is_sys_region_token(adt.definition)
                            || self.hir.is_sys_atomic(adt.definition)
                            || self.hir.is_sync_mutex_lock(adt.definition)
                            || self.hir.is_sync_chan_tx(adt.definition)
                            || self.hir.is_sync_chan_rx(adt.definition)
                            || (self
                                .hir
                                .is_stdlib_file(self.hir.definition(adt.definition).name.span.file)
                                && self.hir.definition(adt.definition).name.value == "Region")
                        {
                            return Some(Self::apply_layout_attrs(8, 8, attrs));
                        }
                        if self.hir.unit_constructor(adt.definition) {
                            return Some(Self::apply_layout_attrs(0, 1, attrs));
                        }
                        if let Some(rep) = self.nominal_layout(adt) {
                            // Pure value wrappers, `let type`, `linear type`, and mutable
                            // stack-container nominals (e.g. `FrameBuf` over `[256]U8`) with
                            // flat inline fields all have deterministic flat layout.
                            active.push(adt.definition);
                            let res = self.flat_layout_info_inner_nominal_rep(
                                &rep,
                                Some(adt.definition),
                                attrs,
                                active,
                            );
                            active.pop();
                            res
                        } else {
                            Some(None)
                        }
                    }
                    AdtKind::Sum => {
                        if self.is_pure_tag_sum(adt.definition) {
                            let n = self
                                .adts
                                .sum_variant_payloads
                                .get(&adt.definition)
                                .map_or(1, BTreeMap::len);
                            let base = if n <= 256 { (1, 1) } else { (2, 2) };
                            return Some(Self::apply_layout_attrs(base.0, base.1, attrs));
                        }
                        let Some(variants) = self.sum_variants_instantiated(adt) else {
                            return Some(None);
                        };
                        active.push(adt.definition);
                        let tag_sz = if variants.len() <= 256 { 1u64 } else { 2u64 };
                        let mut max_payload_sz = 0u64;
                        let mut max_align = if attrs.is_packed { 1 } else { tag_sz };
                        for payloads in variants.values() {
                            match self.flat_fields_layout(payloads.iter(), attrs, active) {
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
                        let Some(payload_off) = Self::align_up(tag_sz, payload_align) else {
                            return Some(None);
                        };
                        let Some(raw_total) = payload_off.checked_add(max_payload_sz) else {
                            return Some(None);
                        };
                        Some(Self::apply_layout_attrs(raw_total, max_align, attrs))
                    }
                }
            }
        }
    }

    fn flat_layout_info_inner_nominal_rep(
        &self,
        rep: &Ty,
        adt_def: Option<DefinitionId>,
        attrs: LayoutAttrs,
        active: &mut Vec<DefinitionId>,
    ) -> Option<Option<(u64, u64)>> {
        // Inside a nominal record like `FrameBuf(.{ sub mut data: [256]U8, sub var len: int = 0 })`
        // or `Sys::Buf<T>(sub .{ ptr: I64, len: I64 })`, `var` / `mut` on inline flat fields does
        // not require GC indirection (only `ref` / `^mut` live references forbid flat inline layout).
        match rep {
            Ty::Record(fields, false) => {
                if fields.values().any(|m| {
                    matches!(
                        m.mode.mode,
                        lang_syntax::syntax::Mode::Ref | lang_syntax::syntax::Mode::Shared
                    )
                }) {
                    return Some(None);
                }
                if attrs.is_c
                    && let Some(def_id) = adt_def
                    && let Some(order) = self.adt_decl_field_order(def_id)
                {
                    let ordered: Vec<&Ty> = order
                        .iter()
                        .filter_map(|k| fields.get(k).map(|m| &m.ty))
                        .collect();
                    if ordered.len() == fields.len() {
                        return self.flat_fields_layout(ordered.into_iter(), attrs, active);
                    }
                }
                self.flat_fields_layout(fields.values().map(|m| &m.ty), attrs, active)
            }
            Ty::Tuple(items) => {
                if items.iter().any(|m| {
                    matches!(
                        m.mode.mode,
                        lang_syntax::syntax::Mode::Ref | lang_syntax::syntax::Mode::Shared
                    )
                }) {
                    return Some(None);
                }
                self.flat_fields_layout(items.iter().map(|m| &m.ty), attrs, active)
            }
            other => {
                let Some((sz, al)) = self.flat_layout_info_inner(other, active)? else {
                    return Some(None);
                };
                Some(Self::apply_layout_attrs(sz, al, attrs))
            }
        }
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
        if !adt.arguments.is_empty()
            && let Some(entries) = self.adts.instantiated_sum_variants.get(&adt.definition)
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
        if !adt.arguments.is_empty()
            && let Some(entries) = self.adts.instantiated_sum_variants.get(&adt.definition)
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
        if !adt.arguments.is_empty()
            && let Some(entries) = self.adts.instantiated_nominal_layouts.get(&adt.definition)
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
        if !adt.arguments.is_empty()
            && let Some(entries) = self.adts.instantiated_nominal_layouts.get(&adt.definition)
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
        let non_generic: Vec<(DefinitionId, bool, bool)> = candidates
            .into_iter()
            .filter_map(|id| {
                let def = self.hir.definition(id);
                let stmt = def.stmt?;
                match &self.hir.file(def.name.span.file).ast.stmt(stmt).value.kind {
                    lang_syntax::syntax::StmtKind::Type(decl) if decl.generics.is_empty() => {
                        Some((id, decl.is_linear, decl.is_let))
                    }
                    _ => None,
                }
            })
            .collect();
        let mut must_consume = HashSet::new();
        let mut may_carry_result = HashSet::new();
        let mut carries_callable = HashSet::new();
        for &(id, is_linear, is_let) in &non_generic {
            let dummy = Adt {
                definition: id,
                kind: if self.adts.nominal_layouts.contains_key(&id) {
                    AdtKind::Nominal
                } else {
                    AdtKind::Sum
                },
                rep_vis: RepVisibility::Transparent,
                is_linear,
                is_let,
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
        self.adts.non_generic_known = non_generic.into_iter().map(|(id, _, _)| id).collect();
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
