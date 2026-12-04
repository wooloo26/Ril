use std::collections::{HashMap, HashSet};

use lang_hir::DefinitionId;
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{
    Ast, Expr, ExprId, MatchArm, Mode, Pattern, PatternId, StmtKind, Type, TypeDefinition, TypeId,
};

pub fn text_slice_fragment(ast: &Ast, items: &[PatternId]) -> Option<String> {
    let mut fragment = String::new();
    for &item in items {
        let Pattern::Literal(literal) = &ast.pattern(item).value else {
            return None;
        };
        let Value::Str(value) = super::literal(literal).ok()? else {
            return None;
        };
        if value.is_empty() {
            return None;
        }
        fragment.push_str(&value);
    }
    Some(fragment)
}

use super::{
    AdtKind, GenericValue, Member, Ty, Value,
    check::{Checker, Env},
    literal,
};

#[derive(Clone, Default)]
pub(super) struct MatchedValues {
    pub locals: HashMap<DefinitionId, Value>,
    pub paths: HashMap<DefinitionId, (Vec<Value>, Mode)>,
}

impl MatchedValues {
    fn bind(&mut self, id: DefinitionId, value: &Value, place: Option<&[Value]>, mode: Mode) {
        self.locals.insert(id, value.clone());
        if let Some(place) = place {
            self.paths.insert(id, (place.to_vec(), mode));
        }
    }
}

fn next_coordinate(place: Option<&[Value]>, key: impl FnOnce() -> Value) -> Option<Vec<Value>> {
    let mut path = place?.to_vec();
    path.push(key());
    Some(path)
}

impl Checker<'_> {
    pub(super) fn pattern(&mut self, env: &mut Env, id: PatternId, input: &Ty) {
        let ast = self.ast(env.file);
        let node = ast.pattern(id);
        let mut normalized = self.normalize(input);
        self.types.insert(node.span, normalized.clone());
        if !matches!(node.value, Pattern::Binding(..) | Pattern::Wildcard)
            && let Ty::Draft(representation) = normalized
        {
            normalized = *representation;
        }
        match &node.value {
            Pattern::Binding(_, name) | Pattern::Rest(Some(name)) => {
                self.define_name(name, normalized);
            }
            Pattern::Unit => {
                self.require(env, node.span, &Ty::Unit, &normalized);
            }
            Pattern::Wildcard | Pattern::Rest(None) => {}
            Pattern::Literal(syntax) => {
                let ty = self.literal_type(syntax, node.span);
                self.require(env, node.span, &ty, &normalized);
            }
            Pattern::RangeBind { .. } => {
                self.error(
                    Code::E0301,
                    node.span,
                    "range destructuring pattern 'lo..hi' is only valid in a 'recur' header",
                );
            }
            Pattern::Range {
                start,
                end,
                inclusive,
            } => {
                let base = normalized.erased_base();
                let elem_ty = match base {
                    Ty::F64 => Ty::F64,
                    Ty::Int | Ty::Unknown | Ty::Never | Ty::Infer(_) => Ty::Int,
                    _ => {
                        self.error(Code::E0348, node.span, "range patterns require int or f64");
                        Ty::Int
                    }
                };
                for &bound in start.iter().chain(end) {
                    let bspan = ast.expr(bound).span;
                    let mut bound_env = env.clone();
                    bound_env.clear_effects_seen();
                    self.expect(&mut bound_env, bound, &elem_ty);
                    if bound_env.has_effects_seen() {
                        self.error(
                            Code::E0409,
                            bspan,
                            "range pattern bound expression must be pure",
                        );
                    }
                    if env.phase == super::check::Phase::Runtime {
                        for (ref_span, def_id) in self.hir.references_within(bspan) {
                            if self.hir.is_erased_index(def_id) {
                                self.error(
                                    Code::E0817,
                                    ref_span,
                                    "cannot reference erased static index in runtime range pattern",
                                );
                            }
                        }
                    }
                }
                if elem_ty == Ty::Int
                    && let (Some(lo_expr), Some(hi_expr)) = (*start, *end)
                {
                    let lo_const = match &ast.expr(lo_expr).value {
                        Expr::Literal(lit) => literal(lit).ok(),
                        _ => self.evaluate_static(env, lo_expr).ok(),
                    };
                    let hi_const = match &ast.expr(hi_expr).value {
                        Expr::Literal(lit) => literal(lit).ok(),
                        _ => self.evaluate_static(env, hi_expr).ok(),
                    };
                    if let (Some(Value::Int(a)), Some(Value::Int(b))) = (lo_const, hi_const)
                        && (a > b || (a == b && !inclusive))
                    {
                        self.error(Code::E0348, node.span, "range pattern is empty");
                    }
                }
                self.require(env, node.span, &elem_ty, &normalized);
            }
            Pattern::Or(items) => {
                let mut domain: Option<HashMap<String, (bool, Mode)>> = None;
                let binders = self.hir.bindings_within(node.span);
                let mut types = HashMap::new();
                for &item in items {
                    let names = self.pattern_binding_modes(env, item);
                    if domain.as_ref().is_some_and(|expected| expected != &names) {
                        self.error(
                            Code::E0346,
                            ast.pattern(item).span,
                            "alternative patterns must bind the same names with matching modes",
                        );
                    }
                    domain = Some(names);
                    self.pattern(env, item, input);
                    for &binder in &binders {
                        let Some(ty) = self.bindings.get(&binder).cloned() else {
                            continue;
                        };
                        if let Some(prior) = types.get(&binder) {
                            self.require(env, ast.pattern(item).span, &ty, prior);
                            self.bindings.insert(binder, prior.clone());
                        } else {
                            types.insert(binder, ty);
                        }
                    }
                }
            }
            Pattern::Tuple(items) => {
                if let Ty::Tuple(components) = &normalized {
                    if items.len() != components.len() {
                        self.error(Code::E0314, node.span, "tuple pattern has the wrong arity");
                    }
                    for (&item, ty) in items.iter().zip(components) {
                        self.pattern(env, item, &ty.ty);
                    }
                } else if matches!(normalized, Ty::Unknown | Ty::Infer(_)) {
                    let shape: Vec<_> = items.iter().map(|_| Member::plain(self.fresh())).collect();
                    self.fits(env, &Ty::Tuple(shape.clone()), &normalized);
                    for (&item, ty) in items.iter().zip(shape) {
                        self.pattern(env, item, &ty.ty);
                    }
                } else {
                    self.error(Code::E0301, node.span, "tuple pattern requires a tuple");
                }
            }
            Pattern::Slice { text, elements } => {
                if *text && elements.is_empty() {
                    self.error(
                        Code::E0349,
                        node.span,
                        "empty string slice pattern is invalid",
                    );
                }
                let element = if *text {
                    self.require(env, node.span, &normalized, &Ty::Str);
                    Ty::Str
                } else if let Ty::Array(element) = &normalized {
                    element.ty.clone()
                } else if matches!(normalized, Ty::Infer(_) | Ty::Unknown) {
                    self.fresh()
                } else {
                    self.error(Code::E0301, node.span, "array pattern requires an array");
                    Ty::Unknown
                };
                let mut rest = false;
                for &item in elements {
                    if matches!(ast.pattern(item).value, Pattern::Rest(_)) {
                        if rest {
                            self.error(
                                Code::E0349,
                                ast.pattern(item).span,
                                "only one rest element is allowed",
                            );
                        }
                        rest = true;
                        self.pattern(env, item, &normalized);
                    } else if *text
                        && text_slice_fragment(ast, std::slice::from_ref(&item)).is_none()
                    {
                        self.error(
                            Code::E0349,
                            ast.pattern(item).span,
                            "string slice fragments require nonempty string literals",
                        );
                    } else {
                        self.pattern(env, item, &element);
                    }
                }
            }
            Pattern::Constructor(path, items) => {
                if items.is_none()
                    && let Some(subset) = self.bare_subset_type(env, path)
                {
                    self.check_subset_pattern(env, node.span, &subset, &normalized, None);
                    return;
                }
                let resolved_ctor = self.resolve(path.span);
                if let Some(id) = resolved_ctor
                    && self.hir.definition(id).kind == lang_hir::DefinitionKind::Type
                    && (items.is_some() || !self.hir.unit_constructor(id))
                {
                    self.error(
                        Code::E0349,
                        node.span,
                        "nominal pattern requires 'Name::(...)' syntax",
                    );
                    for &item in items.iter().flatten() {
                        self.pattern(env, item, &Ty::Unknown);
                    }
                    return;
                }
                let name = resolved_ctor
                    .map(|id| self.hir.definition(id).name.value.as_str())
                    .unwrap_or_else(|| {
                        path.segments
                            .last()
                            .map_or("", |part| part.name.value.as_str())
                    });
                let payload =
                    self.pattern_payload(env, name, resolved_ctor, &normalized, node.span);
                let unit_payload =
                    payload.as_slice() == [Ty::Unit] && items.as_ref().is_some_and(Vec::is_empty);
                if !unit_payload && payload.len() != items.as_ref().map_or(0, Vec::len) {
                    self.error(
                        Code::E0314,
                        node.span,
                        "constructor pattern has the wrong payload arity",
                    );
                }
                for (&item, ty) in items.iter().flatten().zip(payload) {
                    self.pattern(env, item, &ty);
                }
            }
            Pattern::Wrap(path, items) => {
                let resolved_ctor = self.resolve(path.span);
                if let Some(id) = resolved_ctor
                    && self.hir.definition(id).kind != lang_hir::DefinitionKind::Type
                {
                    self.error(
                        Code::E0349,
                        node.span,
                        "'::(...)' pattern is only valid for nominal or opaque wrapper types",
                    );
                    for &item in items {
                        self.pattern(env, item, &Ty::Unknown);
                    }
                    return;
                }
                let name = resolved_ctor
                    .map(|id| self.hir.definition(id).name.value.as_str())
                    .unwrap_or_else(|| {
                        path.segments
                            .last()
                            .map_or("", |part| part.name.value.as_str())
                    });
                let payload =
                    self.wrap_pattern_payload(env, name, resolved_ctor, &normalized, node.span);
                let unit_payload = payload.as_slice() == [Ty::Unit] && items.is_empty();
                if !unit_payload && payload.len() != items.len() {
                    self.error(
                        Code::E0314,
                        node.span,
                        "nominal pattern has the wrong payload arity",
                    );
                }
                for (&item, ty) in items.iter().zip(payload) {
                    self.pattern(env, item, &ty);
                }
            }
            Pattern::Record { fields, rest } => {
                if let Ty::Record(known, open) = normalized {
                    let mut seen_fields = HashSet::new();
                    for field in fields {
                        if !seen_fields.insert(field.name.value.as_str()) {
                            self.error(
                                Code::E0210,
                                field.name.span,
                                "duplicate record field in pattern",
                            );
                        }
                    }
                    if !rest && !open && seen_fields.len() != known.len() {
                        self.error(
                            Code::E0307,
                            node.span,
                            "record pattern requires every field or a rest",
                        );
                    }
                    for field in fields {
                        let ty = known
                            .get(&field.name.value)
                            .map(|m| &m.ty)
                            .unwrap_or(&Ty::Unknown);
                        if ty == &Ty::Unknown && !open {
                            self.error(
                                Code::E0336,
                                field.name.span,
                                "unknown record field in pattern",
                            );
                        }
                        if let Some(pattern) = field.pattern {
                            self.pattern(env, pattern, ty);
                        } else {
                            self.define_name(&field.name, ty.clone());
                        }
                    }
                } else if normalized != Ty::Unknown {
                    self.error(Code::E0301, node.span, "record pattern requires a record");
                }
            }
            Pattern::Subset { ty, binding } => {
                let subset = self.type_expr(env, *ty);
                self.check_subset_pattern(env, node.span, &subset, &normalized, Some(*binding));
            }
            Pattern::Typed { pattern, ty } => {
                self.reject_colon_refinement_or_range(env, *ty);
                let target_ty = self.type_expr(env, *ty);
                self.check_typed_refinement_pattern(
                    env,
                    node.span,
                    *pattern,
                    *ty,
                    &target_ty,
                    &normalized,
                );
            }
            Pattern::Type(ty) => {
                self.check_type_pattern_syntax(env, *ty);
                if let Ty::TypeValue(Some(inner)) = &normalized {
                    self.match_type_pattern(env, *ty, inner);
                } else if !matches!(normalized, Ty::Unknown | Ty::TypeValue(None)) {
                    self.error(Code::E0301, node.span, "type pattern requires a type value");
                }
            }
            Pattern::TypeBinding(name) => self.define_name(name, normalized),
        }
    }

    fn pattern_binding_modes(&self, env: &Env, id: PatternId) -> HashMap<String, (bool, Mode)> {
        let mut out = HashMap::new();
        self.collect_pattern_binding_modes(env, id, &mut out);
        out
    }

    fn collect_pattern_binding_modes(
        &self,
        env: &Env,
        id: PatternId,
        out: &mut HashMap<String, (bool, Mode)>,
    ) {
        let ast = self.ast(env.file);
        match &ast.pattern(id).value {
            Pattern::Binding(storage, name) => {
                out.insert(name.value.clone(), (storage.variable, storage.mode));
            }
            Pattern::Rest(Some(name)) | Pattern::TypeBinding(name) => {
                out.insert(name.value.clone(), (false, Mode::Plain));
            }
            Pattern::Tuple(items)
            | Pattern::Slice {
                elements: items, ..
            }
            | Pattern::Or(items) => {
                for &item in items {
                    self.collect_pattern_binding_modes(env, item, out);
                }
            }
            Pattern::Constructor(_, payload) => {
                for &item in payload.iter().flatten() {
                    self.collect_pattern_binding_modes(env, item, out);
                }
            }
            Pattern::Wrap(_, payload) => {
                for &item in payload {
                    self.collect_pattern_binding_modes(env, item, out);
                }
            }
            Pattern::Record { fields, .. } => {
                for field in fields {
                    if let Some(pattern) = field.pattern {
                        self.collect_pattern_binding_modes(env, pattern, out);
                    } else {
                        out.insert(
                            field.name.value.clone(),
                            (field.storage.variable, field.storage.mode),
                        );
                    }
                }
            }
            Pattern::Subset { binding, .. }
            | Pattern::Typed {
                pattern: binding, ..
            } => {
                self.collect_pattern_binding_modes(env, *binding, out);
            }
            _ => {}
        }
    }

    fn pattern_payload(
        &mut self,
        env: &Env,
        name: &str,
        resolved: Option<DefinitionId>,
        ty: &Ty,
        span: Span,
    ) -> Vec<Ty> {
        let variant_parent = resolved.and_then(|id| match self.hir.definition(id).kind {
            lang_hir::DefinitionKind::Variant(parent) => Some(parent),
            _ => None,
        });
        match (name, ty) {
            (_, Ty::Adt(adt))
                if matches!(adt.kind, AdtKind::Opaque | AdtKind::OpaqueSum)
                    && !adt.is_transparent_in(self.hir, env.scope) =>
            {
                self.error(Code::E0308, span, "opaque representation is sealed");
                Vec::new()
            }
            (_, Ty::Adt(adt)) if matches!(adt.kind, AdtKind::Sum | AdtKind::OpaqueSum) => {
                if let Some(parent) = variant_parent
                    && parent != adt.definition
                {
                    let parent_def = self.hir.definition(parent);
                    let parent_is_linear = parent_def.stmt.is_some_and(|stmt| {
                        matches!(
                            &self.ast(parent_def.name.span.file).stmt(stmt).value.kind,
                            StmtKind::Type(decl) if decl.is_linear
                        )
                    });
                    let parent_adt = Ty::Adt(std::sync::Arc::new(super::Adt {
                        definition: parent,
                        kind: AdtKind::Sum,
                        pkg_opaque: false,
                        is_linear: parent_is_linear,
                        defining_scope: parent_def.scope,
                        visibility: parent_def.visibility,
                        arguments: adt.arguments.clone(),
                    }));
                    if !self.sum_subset(env, &parent_adt, ty) {
                        self.error(
                            Code::E0301,
                            span,
                            format!(
                                "constructor {name} does not belong to {}",
                                ty.display(self.hir)
                            ),
                        );
                        return Vec::new();
                    }
                }
                self.sum_variants(adt).remove(name).unwrap_or_else(|| {
                    self.error(
                        Code::E0301,
                        span,
                        format!(
                            "constructor {name} never appears in {}",
                            ty.display(self.hir)
                        ),
                    );
                    Vec::new()
                })
            }
            (_, Ty::Adt(adt))
                if resolved.is_some_and(|id| id == adt.definition)
                    || (resolved.is_none()
                        && self.hir.definition(adt.definition).name.value == name) =>
            {
                if self.hir.unit_constructor(adt.definition) {
                    Vec::new()
                } else {
                    self.error(
                        Code::E0349,
                        span,
                        "nominal pattern requires 'Name::(...)' syntax",
                    );
                    Vec::new()
                }
            }
            (_, Ty::Unknown | Ty::Infer(_)) => Vec::new(),
            _ => {
                self.error(
                    Code::E0301,
                    span,
                    format!(
                        "constructor {name} is incompatible with {}",
                        ty.display(self.hir)
                    ),
                );
                Vec::new()
            }
        }
    }

    fn wrap_pattern_payload(
        &mut self,
        env: &Env,
        name: &str,
        resolved: Option<DefinitionId>,
        ty: &Ty,
        span: Span,
    ) -> Vec<Ty> {
        match ty {
            Ty::Adt(adt)
                if matches!(adt.kind, AdtKind::Opaque | AdtKind::OpaqueSum)
                    && !adt.is_transparent_in(self.hir, env.scope) =>
            {
                self.error(Code::E0308, span, "opaque representation is sealed");
                Vec::new()
            }
            Ty::Adt(adt) if matches!(adt.kind, AdtKind::Sum | AdtKind::OpaqueSum) => {
                self.error(
                    Code::E0349,
                    span,
                    "sum variants do not use nominal '::(...)' pattern syntax",
                );
                Vec::new()
            }
            Ty::Adt(adt)
                if resolved.is_some_and(|id| id == adt.definition)
                    || (resolved.is_none()
                        && self.hir.definition(adt.definition).name.value == name) =>
            {
                if self.hir.unit_constructor(adt.definition) {
                    self.error(
                        Code::E0349,
                        span,
                        "unit nominal type does not use '::(...)' pattern syntax",
                    );
                    return Vec::new();
                }
                match self.representation(env, adt) {
                    Some(Ty::Tuple(items)) => items.into_iter().map(|m| m.ty).collect(),
                    Some(inner) => vec![inner],
                    None => Vec::new(),
                }
            }
            Ty::Unknown | Ty::Infer(_) => Vec::new(),
            _ => {
                self.error(
                    Code::E0301,
                    span,
                    format!(
                        "nominal pattern {name}::(...) is incompatible with {}",
                        ty.display(self.hir)
                    ),
                );
                Vec::new()
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_match(
        &mut self,
        env: &mut Env,
        is_meta: bool,
        arms: &[MatchArm],
        (value, input): (ExprId, &Ty),
        expected: Option<&Ty>,
        span: Span,
        check_tail: bool,
    ) -> Ty {
        let normalized_input = self.normalize(input);
        if is_meta {
            if env.phase != super::check::Phase::Runtime {
                self.error(
                    Code::E0810,
                    span,
                    "'meta match' is only allowed in runtime functions; compile-time code uses plain 'match'",
                );
            }
            let mut concrete = env.clone();
            concrete.phase = super::check::Phase::MetaValue;
            concrete.require_concrete_types = true;
            match self.evaluate_static(&concrete, value) {
                Ok(val) => {
                    if !matches!(val, Value::Type(_)) {
                        let val_span = self.ast(env.file).expr(value).span;
                        self.static_values.insert(val_span, val.clone());
                    }
                    let mut dependent = false;
                    for (index, arm) in arms.iter().enumerate() {
                        let mut local = env.clone();
                        let mut bindings = Default::default();
                        match self.value_pattern(&mut local, arm.pattern, &val, &mut bindings) {
                            Ok(true) => {}
                            Ok(false) => continue,
                            Err(super::eval::Signal::Dependent(_)) => {
                                dependent = true;
                                break;
                            }
                            Err(failure) => {
                                let diag = failure
                                    .diagnostic(self.ast(env.file).pattern(arm.pattern).span);
                                self.diagnostics.push(diag);
                                return Ty::Unknown;
                            }
                        }
                        if let Some(guard) = &arm.guard {
                            let mut guard_eval = local.clone();
                            guard_eval.phase = super::check::Phase::MetaValue;
                            match self.evaluate_condition_with_bindings(
                                &mut guard_eval,
                                guard,
                                &mut bindings,
                            ) {
                                Ok(true) => {
                                    local.generics = guard_eval.generics;
                                }
                                Ok(false) => continue,
                                Err(super::eval::Signal::Dependent(_)) => {
                                    dependent = true;
                                    break;
                                }
                                Err(failure) => {
                                    let diag = failure.diagnostic(guard.span);
                                    self.diagnostics.push(diag);
                                    return Ty::Unknown;
                                }
                            }
                        }
                        self.meta_match_decisions.insert(span, index);
                        self.pattern(&mut local, arm.pattern, input);
                        self.refine_type_arm(&mut local, arm.pattern, input, &HashSet::new());
                        if let Some(guard) = &arm.guard {
                            let mut guard_env = local.clone();
                            guard_env.phase = super::check::Phase::MetaValue;
                            if env.phase == super::check::Phase::Runtime {
                                let arm_span = self
                                    .ast(env.file)
                                    .pattern(arm.pattern)
                                    .span
                                    .join(guard.span);
                                guard_env.static_boundary = Some(arm_span);
                            }
                            let _ =
                                self.check_condition_chain(&local, &mut guard_env, guard, false);
                            local.refinements = guard_env.refinements;
                        }
                        if check_tail {
                            local.checking_fn_tail = true;
                        }
                        let found = self.expr(&mut local, arm.body, expected);
                        env.merge_effects_from(&local);
                        return found;
                    }
                    // No arm matched (unless a dependent pattern/guard broke out above).
                    if !dependent && !arms.iter().any(|a| a.guard.is_some()) {
                        self.error(
                            Code::E0303,
                            span,
                            "meta match does not cover the compile-time value",
                        );
                        return Ty::Unknown;
                    }
                }
                Err(super::eval::Signal::Dependent(_)) => {}
                Err(failure) => {
                    let diag = failure.diagnostic(self.ast(env.file).expr(value).span);
                    self.diagnostics.push(diag);
                }
            }
        } else if env.phase == super::check::Phase::Runtime {
            let has_type_pat = arms
                .iter()
                .any(|arm| self.pattern_contains_type(env, arm.pattern));
            if matches!(normalized_input, Ty::TypeValue(_)) || has_type_pat {
                self.error(
                    Code::E0816,
                    span,
                    "matching a type value in runtime code requires 'meta match'",
                );
            }
        }

        let mut prior = Vec::new();
        let mut covered = HashSet::new();
        let mut result = Ty::Never;
        let staged = is_meta && self.stage_match(env, span, value, arms);
        let mut remaining_env = env.clone();
        let mut merged_dbm: Option<super::dbm::Dbm> = None;
        for (index, arm) in arms.iter().enumerate() {
            let mut local = remaining_env.clone();
            if staged {
                local.staging_gates.push(super::staging::StaticGate::Match {
                    span,
                    expected: index,
                });
            }
            self.pattern(&mut local, arm.pattern, input);
            self.seed_pattern_proofs(&mut local, arm.pattern, value);
            self.record_structural_subterms(&mut local, arm.pattern, value);
            if is_meta || env.phase != super::check::Phase::Runtime {
                self.refine_type_arm(&mut local, arm.pattern, input, &covered);
            }
            let (_, pattern_tags) = self.pattern_tags(env, arm.pattern, input);
            let shape = self.pattern_shape(env, arm.pattern, input);
            if !self.useful(env, &prior, shape.clone(), input) && !env.shadow {
                self.unreachable_match_arms
                    .push(self.ast(env.file).pattern(arm.pattern).span);
            }
            if let Some(guard) = &arm.guard {
                if is_meta {
                    let mut guard_env = local.clone();
                    guard_env.phase = super::check::Phase::MetaValue;
                    if env.phase == super::check::Phase::Runtime {
                        let arm_span = self
                            .ast(env.file)
                            .pattern(arm.pattern)
                            .span
                            .join(guard.span);
                        guard_env.static_boundary = Some(arm_span);
                    }
                    let _ = self.check_condition_chain(&local, &mut guard_env, guard, false);
                    local.refinements = guard_env.refinements;
                } else {
                    let base = local.clone();
                    let _ = self.check_condition_chain(&base, &mut local, guard, false);
                }
            } else {
                covered.extend(pattern_tags);
                prior.push(shape);
                self.negate_pattern_proofs(&mut remaining_env, arm.pattern, value);
            }
            if let Some(coll_place) = self.pop_callee_collection_place(env, value)
                && let Pattern::Constructor(path, _) =
                    &self.ast(env.file).pattern(arm.pattern).value
                && path.segments.last().is_some_and(|s| s.name.value == "None")
            {
                local.refinements.dbm.add_eq(
                    super::dbm::Atom::Len(coll_place),
                    super::dbm::Atom::Zero,
                    0,
                );
            }
            self.record_drained_containers(
                &local.refinements.dbm,
                self.ast(env.file).expr(arm.body).span,
            );
            if check_tail {
                local.checking_fn_tail = true;
            }
            let found = self.expr(&mut local, arm.body, expected);
            env.merge_effects_from(&local);
            if found != Ty::Never {
                merged_dbm = Some(match merged_dbm {
                    None => local.refinements.dbm,
                    Some(cur) => super::dbm::Dbm::join(&cur, &local.refinements.dbm),
                });
            }
            result = self.join(env, span, result, found);
        }
        if let Some(dbm) = merged_dbm {
            env.refinements.dbm = dbm;
        }
        let is_ext_extensible = matches!(
            input,
            Ty::Adt(adt) if matches!(adt.kind, AdtKind::Sum | AdtKind::OpaqueSum)
                && self.match_domain(env, input).is_none()
        );
        let dbm_exhaustive = !is_meta && remaining_env.refinements.dbm.unsat && !is_ext_extensible;
        if !dbm_exhaustive
            && self.useful(env, &prior, super::coverage::Shape::Any, input)
            && !matches!(input, Ty::Unknown | Ty::Never | Ty::Infer(_))
        {
            self.error(
                Code::E0303,
                span,
                "match does not cover every possible value",
            );
        }
        result
    }

    fn pattern_contains_type(&self, env: &Env, pattern: PatternId) -> bool {
        match &self.ast(env.file).pattern(pattern).value {
            Pattern::Type(_) | Pattern::TypeBinding(_) => true,
            Pattern::Or(items) | Pattern::Tuple(items) | Pattern::Wrap(_, items) => items
                .iter()
                .any(|&item| self.pattern_contains_type(env, item)),
            _ => false,
        }
    }

    pub(super) fn match_domain(&mut self, _env: &Env, input: &Ty) -> Option<HashSet<String>> {
        Some(match input {
            Ty::Bool => ["true", "false"].into_iter().map(str::to_owned).collect(),
            Ty::Unit => HashSet::from(["()".into()]),
            Ty::Adt(adt) if matches!(adt.kind, AdtKind::Sum | AdtKind::OpaqueSum) => {
                self.sum_variants(adt).into_keys().collect()
            }
            _ => return None,
        })
    }

    pub(super) fn bare_subset_type(
        &mut self,
        env: &Env,
        path: &lang_syntax::syntax::Path,
    ) -> Option<Ty> {
        let id = self.resolve(path.span)?;
        let def = self.hir.definition(id);
        match def.kind {
            lang_hir::DefinitionKind::Sum(_) => Some(self.named_type(&mut env.clone(), path)),
            lang_hir::DefinitionKind::Type => {
                let is_alias_or_fn = def.stmt.is_some_and(|stmt| {
                    matches!(
                        &self.ast(def.name.span.file).stmt(stmt).value.kind,
                        StmtKind::Type(decl)
                            if decl.kind == lang_syntax::syntax::TypeKind::Alias
                                || matches!(decl.definition, TypeDefinition::Function(..))
                    )
                });
                if !is_alias_or_fn {
                    return None;
                }
                let ty = self.named_type(&mut env.clone(), path);
                matches!(
                    &ty,
                    Ty::Adt(adt) if matches!(adt.kind, AdtKind::Sum | AdtKind::OpaqueSum)
                )
                .then_some(ty)
            }
            _ => None,
        }
    }

    fn check_subset_pattern(
        &mut self,
        env: &mut Env,
        span: Span,
        subset: &Ty,
        normalized: &Ty,
        binding: Option<PatternId>,
    ) {
        let input_sealed = matches!(
            normalized,
            Ty::Adt(adt) if adt.kind == AdtKind::OpaqueSum && !adt.is_transparent_in(self.hir, env.scope)
        );
        let subset_sealed = matches!(
            subset,
            Ty::Adt(adt) if adt.kind == AdtKind::OpaqueSum && !adt.is_transparent_in(self.hir, env.scope)
        );
        if input_sealed || subset_sealed {
            self.error(Code::E0308, span, "opaque representation is sealed");
            if let Some(binding) = binding {
                self.pattern(env, binding, subset);
            }
            return;
        }
        if !matches!(normalized, Ty::Unknown | Ty::Never)
            && !self.sum_subset(env, subset, normalized)
        {
            self.error(
                Code::E0301,
                span,
                "subset pattern requires a sum included in the input",
            );
        }
        if let Ty::Adt(adt) = subset {
            let tags = self.sum_variants(adt).into_keys().collect();
            self.subset_tags.insert(span, tags);
            self.subset_types.insert(span, subset.clone());
        }
        if let Some(binding) = binding {
            self.pattern(env, binding, subset);
        }
    }

    fn pattern_tags(
        &mut self,
        env: &Env,
        pattern: PatternId,
        input: &Ty,
    ) -> (bool, HashSet<String>) {
        match &self.ast(env.file).pattern(pattern).value {
            Pattern::Binding(..) | Pattern::Wildcard => (true, HashSet::new()),
            Pattern::Unit => (input == &Ty::Unit, HashSet::from(["()".into()])),
            Pattern::Literal(literal) => (false, HashSet::from([literal.text.clone()])),
            Pattern::Constructor(path, parts)
                if parts
                    .iter()
                    .flatten()
                    .all(|&part| self.irrefutable(env, part)) =>
            {
                if parts.is_none()
                    && let Some(Ty::Adt(subset)) = self.bare_subset_type(env, path)
                {
                    if subset.kind == AdtKind::OpaqueSum
                        && !subset.is_transparent_in(self.hir, env.scope)
                    {
                        return (false, HashSet::new());
                    }
                    return (false, self.sum_variants(&subset).into_keys().collect());
                }
                let tag = self
                    .resolve(path.span)
                    .map(|id| self.hir.definition(id).name.value.clone())
                    .or_else(|| path.segments.last().map(|s| s.name.value.clone()));
                (
                    false,
                    tag.map_or_else(HashSet::new, |name| HashSet::from([name])),
                )
            }
            Pattern::Wrap(_, parts) if parts.iter().all(|&part| self.irrefutable(env, part)) => {
                (true, HashSet::new())
            }
            Pattern::Tuple(_) | Pattern::Record { .. } if self.irrefutable(env, pattern) => {
                (true, HashSet::new())
            }
            Pattern::Or(items) => {
                let mut all = false;
                let mut tags = HashSet::new();
                for &item in items {
                    let (covers, known) = self.pattern_tags(env, item, input);
                    all |= covers;
                    tags.extend(known);
                }
                (all, tags)
            }
            Pattern::Type(id) => {
                let mut local = env.clone();
                local.allow_domain = true;
                if let Ty::TypeValue(Some(inner)) = input {
                    if matches!(**inner, Ty::Param(_)) && !self.is_pattern_only_type(env, *id) {
                        let ty = self.type_expr(&mut local, *id);
                        let keys = match self.normalize(&ty) {
                            Ty::Domain(members) => members
                                .into_iter()
                                .map(|m| m.display(self.hir).to_string())
                                .collect(),
                            other => HashSet::from([other.display(self.hir).to_string()]),
                        };
                        (false, keys)
                    } else {
                        (false, HashSet::new())
                    }
                } else {
                    (false, HashSet::new())
                }
            }
            _ => (false, HashSet::new()),
        }
    }

    fn irrefutable(&self, env: &Env, pattern: PatternId) -> bool {
        match &self.ast(env.file).pattern(pattern).value {
            Pattern::Wildcard | Pattern::Binding(..) | Pattern::Unit => true,
            Pattern::Tuple(items) | Pattern::Wrap(_, items) => {
                items.iter().all(|&item| self.irrefutable(env, item))
            }
            Pattern::Record { fields, .. } => fields
                .iter()
                .all(|field| field.pattern.is_none_or(|p| self.irrefutable(env, p))),
            Pattern::Or(items) => items.iter().any(|&item| self.irrefutable(env, item)),
            _ => false,
        }
    }

    fn refine_type_arm(
        &mut self,
        local: &mut Env,
        pattern: PatternId,
        input: &Ty,
        covered: &HashSet<String>,
    ) {
        let Ty::TypeValue(Some(target)) = input else {
            return;
        };
        let Ty::Param(parameter) = **target else {
            return;
        };
        let ast = self.ast(local.file);
        let expand_type = |checker: &mut Self, env: &mut Env, ty_id: TypeId| -> Vec<Ty> {
            let prev = env.allow_domain;
            env.allow_domain = true;
            let ty = checker.type_expr(env, ty_id);
            env.allow_domain = prev;
            match checker.normalize(&ty) {
                Ty::Domain(members) => members,
                Ty::Never => Vec::new(),
                other => vec![other],
            }
        };
        let facts: Vec<_> = match &ast.pattern(pattern).value {
            Pattern::Type(ty) if !self.is_pattern_only_type(local, *ty) => {
                expand_type(self, local, *ty)
            }
            Pattern::Type(ty_id) => {
                if let Type::TypeFn {
                    any_params: false,
                    params,
                    result,
                } = ast.ty(*ty_id).value.clone()
                {
                    let mut refined_params = Vec::with_capacity(params.len());
                    for p in params {
                        let pt = match &self.ast(local.file).ty(p).value {
                            Type::PatternWildcard => Ty::Unknown,
                            Type::PatternBinding(name) => {
                                self.resolve(name.span).map_or(Ty::Unknown, Ty::Param)
                            }
                            _ if !self.is_pattern_only_type(local, p) => self.type_expr(local, p),
                            _ => Ty::Unknown,
                        };
                        refined_params.push(pt);
                    }
                    let refined_res = match &self.ast(local.file).ty(result).value {
                        Type::PatternWildcard => Ty::Unknown,
                        Type::PatternBinding(name) => {
                            self.resolve(name.span).map_or(Ty::Unknown, Ty::Param)
                        }
                        _ if !self.is_pattern_only_type(local, result) => {
                            self.type_expr(local, result)
                        }
                        _ => Ty::Unknown,
                    };
                    vec![Ty::TypeFn {
                        params: refined_params,
                        result: Box::new(refined_res),
                    }]
                } else {
                    Vec::new()
                }
            }
            Pattern::Or(items) => {
                let ids: Vec<_> = items
                    .iter()
                    .filter_map(|&item| match ast.pattern(item).value {
                        Pattern::Type(id) if !self.is_pattern_only_type(local, id) => Some(id),
                        _ => None,
                    })
                    .collect();
                let mut out = Vec::new();
                for id in ids {
                    out.extend(expand_type(self, local, id));
                }
                out
            }
            _ => local
                .domains
                .get(&parameter)
                .into_iter()
                .flatten()
                .filter(|ty| !covered.contains(&ty.display(self.hir).to_string()))
                .cloned()
                .collect(),
        };
        if let [ty] = facts.as_slice() {
            if !matches!(ty, Ty::Unknown | Ty::Param(_)) {
                local
                    .generics
                    .insert(parameter, GenericValue::Type(ty.clone()));
            }
        } else if !facts.is_empty() {
            local.domains.insert(parameter, facts);
        }
        // Re-evaluate dependent generic bounds (e.g. `To: NextState<From>`) after narrowing.
        if !local.dependent_bounds.is_empty() {
            let deps = local.dependent_bounds.clone();
            for (dep_id, bound_ids) in deps {
                if local.generics.contains_key(&dep_id) {
                    continue;
                }
                if let Some(dom) = self.resolve_domain_bound(local, &bound_ids)
                    && !dom.iter().any(|t| matches!(t, Ty::Unknown))
                {
                    local.domains.insert(dep_id, dom);
                }
            }
        }
    }

    pub(super) fn is_pattern_only_type(&self, env: &Env, id: TypeId) -> bool {
        use lang_syntax::syntax::GenericArg;
        match &self.ast(env.file).ty(id).value {
            Type::TupleAny
            | Type::CallablePattern { .. }
            | Type::PatternBinding(_)
            | Type::PatternWildcard
            | Type::PatternLiteral(_) => true,
            Type::Option(inner) => self.is_pattern_only_type(env, *inner),
            Type::TypeSet(members) => members.iter().any(|&m| self.is_pattern_only_type(env, m)),
            Type::Result(ok, err) => {
                self.is_pattern_only_type(env, *ok) || self.is_pattern_only_type(env, *err)
            }
            Type::Array(storage, item) => {
                storage.bind_mode || self.is_pattern_only_type(env, *item)
            }
            Type::Map(key, storage, val) => {
                storage.bind_mode
                    || self.is_pattern_only_type(env, *key)
                    || self.is_pattern_only_type(env, *val)
            }
            Type::Tuple(items) => items
                .iter()
                .any(|(storage, item)| storage.bind_mode || self.is_pattern_only_type(env, *item)),
            Type::Record { fields, tail } => {
                tail.is_some()
                    || fields.iter().any(|field| {
                        field.storage.bind_mode || self.is_pattern_only_type(env, field.ty)
                    })
            }
            Type::NominalPattern { .. } | Type::SumPattern { .. } => true,
            Type::TypeFn {
                any_params,
                params,
                result,
            } => {
                *any_params
                    || params.iter().any(|&p| self.is_pattern_only_type(env, p))
                    || self.is_pattern_only_type(env, *result)
            }
            Type::Named(path) => {
                if let Some(def_id) = self.resolve(path.span)
                    && self.hir.std_type(def_id) == Some(lang_hir::StdType::KeyOf)
                {
                    return true;
                }
                path.segments.last().is_some_and(|seg| {
                    seg.arguments.iter().any(|arg| match arg {
                        GenericArg::Type(ty) => self.is_pattern_only_type(env, *ty),
                        GenericArg::Mode(storage) => storage.bind_mode || storage.bind_slot,
                        GenericArg::Value(_) | GenericArg::Effect(..) => false,
                    })
                })
            }
            _ => false,
        }
    }

    fn is_bare_wildcard_slot(
        &self,
        env: &Env,
        storage: &lang_syntax::syntax::Storage,
        ty_id: TypeId,
    ) -> bool {
        !storage.variable
            && storage.mode == Mode::Plain
            && storage.mode_path.is_none()
            && !storage.bind_mode
            && storage.keyword_span.is_none()
            && storage.mode_span.is_none()
            && matches!(self.ast(env.file).ty(ty_id).value, Type::PatternWildcard)
    }

    pub(super) fn type_pattern_shape_key(&mut self, env: &Env, id: TypeId) -> String {
        use lang_syntax::syntax::{FieldTail, GenericArg};
        if !self.is_pattern_only_type(env, id) {
            return self
                .type_expr(&mut env.clone(), id)
                .display(self.hir)
                .to_string();
        }
        let format_storage = |storage: &lang_syntax::syntax::Storage| -> String {
            let mut out = String::new();
            if storage.bind_slot {
                out.push_str("_ ");
            } else if storage.variable {
                out.push_str("var ");
            }
            if storage.bind_mode {
                out.push('_');
            } else {
                match storage.mode {
                    Mode::Plain => {}
                    Mode::Ref => out.push_str("ref"),
                    Mode::Mut => out.push_str("mut"),
                    Mode::Shared => out.push_str("^mut"),
                    Mode::New => out.push_str("new"),
                    Mode::Via => out.push_str("via"),
                    Mode::Infer => out.push_str("infer"),
                }
            }
            out.trim().to_owned()
        };
        match &self.ast(env.file).ty(id).value {
            Type::PatternWildcard | Type::PatternBinding(_) => "_".into(),
            Type::PatternLiteral(lit) => lit.text.clone(),
            Type::Unit => "()".into(),
            Type::TupleAny => "(..)".into(),
            Type::TypeFn {
                any_params,
                params,
                result,
            } => {
                let p = if *any_params {
                    "..".to_owned()
                } else {
                    params
                        .iter()
                        .map(|&ty| self.type_pattern_shape_key(env, ty))
                        .collect::<Vec<_>>()
                        .join(", ")
                };
                format!("type({p}) -> {}", self.type_pattern_shape_key(env, *result))
            }
            Type::CallablePattern {
                is_ctl,
                any_params,
                params,
                obligations,
                result_mode,
                result,
            } => {
                let kind = if *is_ctl { "ctl" } else { "fn" };
                let p = if *any_params {
                    "..".to_owned()
                } else {
                    params
                        .iter()
                        .map(|(mode, ty)| {
                            let m = match mode {
                                Mode::Ref => "ref ",
                                Mode::Mut => "mut ",
                                Mode::Shared => "^mut ",
                                Mode::New => "new ",
                                Mode::Via => "via ",
                                _ => "",
                            };
                            format!("{m}{}", self.type_pattern_shape_key(env, *ty))
                        })
                        .collect::<Vec<_>>()
                        .join(", ")
                };
                let mut ob_env = env.clone();
                let effect_row = self.effect_row_from_paths(&mut ob_env, &obligations.effects);
                let mut eff_parts: Vec<String> = effect_row
                    .concrete
                    .iter()
                    .map(|e| format!("@{e}"))
                    .chain(
                        effect_row
                            .vars
                            .iter()
                            .map(|v| format!("@{}", self.hir.definition(*v).name.value)),
                    )
                    .collect();
                eff_parts.sort();
                eff_parts.dedup();
                if obligations.direct_open_effects || effect_row.direct_open {
                    eff_parts.push("@fn".into());
                }
                if obligations.open_effects || effect_row.open {
                    eff_parts.push("@".into());
                }
                if obligations.open_state {
                    eff_parts.push("&".into());
                }
                let mut state_parts = self.state_clauses_from_obligations(&mut ob_env, obligations);
                state_parts.sort();
                state_parts.dedup();
                for s in state_parts {
                    eff_parts.push(format!("&{s}"));
                }
                let ob_str = if eff_parts.is_empty() {
                    String::new()
                } else {
                    format!(" {}", eff_parts.join(" "))
                };
                let rm = match result_mode {
                    Some(Mode::New) => "new ",
                    Some(Mode::Ref) => "ref ",
                    Some(Mode::Shared) => "^mut ",
                    _ => "",
                };
                format!(
                    "{kind}({p}){ob_str} -> {rm}{}",
                    self.type_pattern_shape_key(env, *result)
                )
            }
            Type::Option(inner) => format!("?{}", self.type_pattern_shape_key(env, *inner)),
            Type::Result(ok, err) => format!(
                "!<{}, {}>",
                self.type_pattern_shape_key(env, *ok),
                self.type_pattern_shape_key(env, *err)
            ),
            Type::Array(storage, item) => {
                let m = if self.is_bare_wildcard_slot(env, storage, *item) {
                    "_".to_owned()
                } else {
                    format_storage(storage)
                };
                format!("[{m}]{}", self.type_pattern_shape_key(env, *item))
            }
            Type::Map(key, storage, val) => {
                let m = if self.is_bare_wildcard_slot(env, storage, *val) {
                    "_".to_owned()
                } else {
                    format_storage(storage)
                };
                format!(
                    "[{}: {m} {}]",
                    self.type_pattern_shape_key(env, *key),
                    self.type_pattern_shape_key(env, *val)
                )
            }
            Type::Tuple(items) => {
                let parts: Vec<_> = items
                    .iter()
                    .map(|(_, item)| self.type_pattern_shape_key(env, *item))
                    .collect();
                format!("({})", parts.join(", "))
            }
            Type::Record { fields, tail } => {
                let mut parts: Vec<_> = fields
                    .iter()
                    .map(|field| {
                        let m = if self.is_bare_wildcard_slot(env, &field.storage, field.ty) {
                            "_".to_owned()
                        } else {
                            format_storage(&field.storage)
                        };
                        let t = self.type_pattern_shape_key(env, field.ty);
                        if m.is_empty() {
                            format!("{}: {t}", field.name.value)
                        } else {
                            format!("{m} {}: {t}", field.name.value)
                        }
                    })
                    .collect();
                parts.sort();
                if matches!(tail, Some(FieldTail::Open | FieldTail::Named(_))) {
                    parts.push("..".into());
                }
                format!(".{{ {} }}", parts.join(", "))
            }
            Type::NominalPattern { payload, .. } => {
                format!("_::({})", self.type_pattern_shape_key(env, *payload))
            }
            Type::SumPattern { variants, rest, .. } => {
                let mut parts: Vec<_> = variants
                    .iter()
                    .map(|variant| match &variant.payload {
                        None => variant.name.value.clone(),
                        Some(items) => {
                            let rendered: Vec<_> = items
                                .iter()
                                .map(|&item| self.type_pattern_shape_key(env, item))
                                .collect();
                            format!("{}({})", variant.name.value, rendered.join(", "))
                        }
                    })
                    .collect();
                parts.sort();
                if *rest {
                    parts.push("..".into());
                }
                format!("_::{{ {} }}", parts.join(", "))
            }
            Type::Named(path) => {
                let name = self
                    .resolve(path.span)
                    .map(|def_id| self.hir.definition(def_id).name.value.clone())
                    .or_else(|| path.segments.last().map(|s| s.name.value.clone()))
                    .unwrap_or_default();
                let args = path
                    .segments
                    .last()
                    .map_or(&[][..], |seg| seg.arguments.as_slice());
                if args.is_empty() {
                    name
                } else {
                    let rendered: Vec<_> = args
                        .iter()
                        .map(|arg| match arg {
                            GenericArg::Type(ty) => self.type_pattern_shape_key(env, *ty),
                            GenericArg::Mode(storage) => format_storage(storage),
                            GenericArg::Effect(paths, _) => {
                                if paths.is_empty() {
                                    "@()".into()
                                } else {
                                    paths
                                        .iter()
                                        .map(|p| format!("@{}", super::check::path_name(p)))
                                        .collect::<Vec<_>>()
                                        .join(" ")
                                }
                            }
                            GenericArg::Value(expr) => {
                                format!("val:{}", self.ast(env.file).expr(*expr).span.start)
                            }
                        })
                        .collect();
                    format!("{name}<{}>", rendered.join(", "))
                }
            }
            _ => "_".into(),
        }
    }

    fn check_type_pattern_syntax(&mut self, env: &mut Env, id: TypeId) {
        use lang_syntax::syntax::GenericArg;
        let node = self.ast(env.file).ty(id);
        match &node.value {
            Type::Option(inner) => self.check_type_pattern_syntax(env, *inner),
            Type::Result(ok, err) => {
                self.check_type_pattern_syntax(env, *ok);
                self.check_type_pattern_syntax(env, *err);
            }
            Type::Array(_, item) => self.check_type_pattern_syntax(env, *item),
            Type::Map(key, _, val) => {
                self.check_type_pattern_syntax(env, *key);
                self.check_type_pattern_syntax(env, *val);
            }
            Type::Tuple(items) => {
                for &(_, item) in items {
                    self.check_type_pattern_syntax(env, item);
                }
            }
            Type::Record { fields, .. } => {
                for field in fields {
                    self.check_type_pattern_syntax(env, field.ty);
                }
            }
            Type::CallablePattern {
                params,
                obligations,
                result,
                ..
            } => {
                for &(_, ty) in params {
                    self.check_type_pattern_syntax(env, ty);
                }
                for clause in &obligations.state {
                    let invalid = match clause.kind {
                        lang_syntax::syntax::StateKind::Return => true,
                        lang_syntax::syntax::StateKind::Environment => clause
                            .bindings
                            .iter()
                            .any(|(_, path)| !path.segments.is_empty()),
                        _ => false,
                    };
                    if invalid {
                        self.error(
                            Code::E0538,
                            clause.span,
                            "callable type pattern cannot name '&up(...)' bindings or '&return(...)' clauses",
                        );
                    }
                }
                self.check_type_pattern_syntax(env, *result);
            }
            Type::NominalPattern { payload, .. } => {
                self.check_type_pattern_syntax(env, *payload);
            }
            Type::TypeFn { params, result, .. } => {
                for &p in params {
                    self.check_type_pattern_syntax(env, p);
                }
                self.check_type_pattern_syntax(env, *result);
            }
            Type::SumPattern { variants, .. } => {
                for variant in variants {
                    for &ty in variant.payload.iter().flatten() {
                        self.check_type_pattern_syntax(env, ty);
                    }
                }
            }
            Type::Named(path) => {
                let args = path
                    .segments
                    .last()
                    .map_or(&[][..], |seg| seg.arguments.as_slice());
                for arg in args {
                    if let GenericArg::Type(ty) = arg {
                        self.check_type_pattern_syntax(env, *ty);
                    }
                }
            }
            _ => {}
        }
    }

    fn match_member_mode(
        &mut self,
        env: &mut Env,
        storage: &lang_syntax::syntax::Storage,
        actual: crate::ty::MemberMode,
    ) -> bool {
        if storage.bind_slot || storage.bind_mode {
            let slot_val = Value::Tag(
                if actual.variable { "Var" } else { "Let" }.into(),
                Vec::new(),
            );
            let access_val = Value::Tag(
                match actual.mode {
                    Mode::Ref => "Ref",
                    Mode::Mut => "Mut",
                    Mode::Shared => "SharedMut",
                    _ => "Immut",
                }
                .into(),
                Vec::new(),
            );
            if storage.bind_slot
                && let Some(path) = &storage.slot_path
                && let Some(id) = self.resolve(path.span)
            {
                env.generics.insert(id, GenericValue::Data(slot_val));
            }
            if storage.bind_mode
                && let Some(path) = &storage.mode_path
                && let Some(id) = self.resolve(path.span)
            {
                env.generics.insert(id, GenericValue::Data(access_val));
            }
            return true;
        }
        let expected = self.member_mode(env, storage);
        expected == actual
    }

    pub(super) fn match_type_pattern(
        &mut self,
        env: &mut Env,
        pattern: TypeId,
        target: &Ty,
    ) -> bool {
        self.match_type_pattern_inner(env, pattern, target, false)
            .unwrap_or(true)
    }

    fn match_type_pattern_eval(
        &mut self,
        env: &mut Env,
        pattern: TypeId,
        target: &Ty,
    ) -> super::eval::Eval<bool> {
        self.match_type_pattern_inner(env, pattern, target, true)
    }

    fn match_type_pattern_inner(
        &mut self,
        env: &mut Env,
        pattern: TypeId,
        target: &Ty,
        strict_eval: bool,
    ) -> super::eval::Eval<bool> {
        use lang_hir::{DefinitionKind, StdType};
        use lang_syntax::syntax::{FieldTail, GenericArg};
        let target = self.normalize(target);
        let pattern_span = self.ast(env.file).ty(pattern).span;
        match (&self.ast(env.file).ty(pattern).value, &target) {
            (Type::PatternWildcard, _) => Ok(true),
            (Type::PatternBinding(name), _) => {
                if let Some(id) = self.resolve(name.span) {
                    env.generics.insert(id, GenericValue::Type(target.clone()));
                }
                Ok(true)
            }
            (_, Ty::Param(_) | Ty::Infer(_) | Ty::Projection(..) | Ty::Unknown) => {
                if strict_eval {
                    Err(super::eval::Signal::Dependent(pattern_span))
                } else {
                    Ok(true)
                }
            }
            (Type::Option(item), target) => match target.as_option(self.hir).cloned() {
                Some(inner) => self.match_type_pattern_inner(env, *item, &inner, strict_eval),
                None => Ok(false),
            },
            (Type::Result(ok, err), target) => {
                match target
                    .as_result(self.hir)
                    .map(|(a, b)| (a.clone(), b.clone()))
                {
                    Some((a, b)) => Ok(self.match_type_pattern_inner(env, *ok, &a, strict_eval)?
                        && self.match_type_pattern_inner(env, *err, &b, strict_eval)?),
                    None => Ok(false),
                }
            }
            (Type::Array(storage, item), Ty::Array(target)) => {
                if self.is_bare_wildcard_slot(env, storage, *item) {
                    Ok(true)
                } else {
                    Ok(self.match_member_mode(env, storage, target.mode)
                        && self.match_type_pattern_inner(env, *item, &target.ty, strict_eval)?)
                }
            }
            (pat_kind, Ty::Refined(base, _))
                if !matches!(
                    pat_kind,
                    Type::Refined(..) | Type::SizedArray { .. } | Type::Range { .. }
                ) =>
            {
                self.match_type_pattern_inner(env, pattern, base, strict_eval)
            }
            (Type::Map(key, storage, val), Ty::Map(tk, tv)) => {
                if self.is_bare_wildcard_slot(env, storage, *val) {
                    self.match_type_pattern_inner(env, *key, tk, strict_eval)
                } else {
                    Ok(self.match_type_pattern_inner(env, *key, tk, strict_eval)?
                        && self.match_member_mode(env, storage, tv.mode)
                        && self.match_type_pattern_inner(env, *val, &tv.ty, strict_eval)?)
                }
            }
            (Type::TupleAny, Ty::Tuple(_)) => Ok(true),
            (
                Type::TypeFn {
                    any_params,
                    params,
                    result,
                },
                Ty::TypeFn {
                    params: target_params,
                    result: target_result,
                },
            ) => {
                if !*any_params {
                    if params.len() != target_params.len() {
                        return Ok(false);
                    }
                    for (&pat_p, target_p) in params.iter().zip(target_params) {
                        if !self.match_type_pattern_inner(env, pat_p, target_p, strict_eval)? {
                            return Ok(false);
                        }
                    }
                }
                self.match_type_pattern_inner(env, *result, target_result, strict_eval)
            }
            (
                Type::CallablePattern {
                    is_ctl,
                    any_params,
                    params,
                    obligations,
                    result_mode,
                    result,
                },
                Ty::Callable(target_call),
            ) => {
                if *is_ctl != target_call.is_ctl {
                    return Ok(false);
                }
                if !*any_params {
                    if params.len() != target_call.parameters.len() {
                        return Ok(false);
                    }
                    for ((pat_mode, pat_ty), target_param) in
                        params.iter().zip(&target_call.parameters)
                    {
                        if *pat_mode != Mode::Plain && *pat_mode != target_param.mode {
                            return Ok(false);
                        }
                        if !self.match_type_pattern_inner(
                            env,
                            *pat_ty,
                            &target_param.ty,
                            strict_eval,
                        )? {
                            return Ok(false);
                        }
                    }
                }
                let expected_row = self.effect_row_from_paths(env, &obligations.effects);
                let pat_open = obligations.open_effects || expected_row.open;
                let pat_direct = obligations.direct_open_effects || expected_row.direct_open;
                for req in &expected_row.concrete {
                    if !target_call
                        .effects
                        .iter()
                        .any(|e| self.effect_covers(e, req))
                    {
                        return Ok(false);
                    }
                }
                for req_var in &expected_row.vars {
                    if !target_call.effect_vars.contains(req_var) {
                        return Ok(false);
                    }
                }
                if pat_open {
                    // '@' matches any remaining effects.
                } else if pat_direct {
                    if target_call.open_effects {
                        return Ok(false);
                    }
                    let extra_ctl = target_call.effects.iter().any(|eff| {
                        !expected_row
                            .concrete
                            .iter()
                            .any(|req| self.effect_covers(eff, req))
                            && self.effect_label_has_ctl(eff)
                    }) || target_call.effect_vars.iter().any(|v| {
                        !expected_row.vars.contains(v) && !self.hir.is_direct_effect_param(*v)
                    });
                    if extra_ctl {
                        return Ok(false);
                    }
                } else if expected_row.concrete.is_empty()
                    && expected_row.vars.is_empty()
                    && (target_call.open_effects
                        || target_call.direct_open_effects
                        || !target_call.effects.is_empty()
                        || !target_call.effect_vars.is_empty()
                        || !target_call.effect_infers.is_empty())
                {
                    return Ok(false);
                }
                let expected_state = self.state_clauses_from_obligations(env, obligations);
                for req in &expected_state {
                    if !target_call
                        .state
                        .iter()
                        .any(|actual| Self::state_clause_fits(std::slice::from_ref(req), actual))
                    {
                        return Ok(false);
                    }
                }
                if !obligations.open_state
                    && expected_state.is_empty()
                    && (target_call.open_state || !target_call.state.is_empty())
                {
                    return Ok(false);
                }
                if let Some(rm) = result_mode
                    && *rm != target_call.result_mode
                {
                    return Ok(false);
                }
                self.match_type_pattern_inner(env, *result, &target_call.result, strict_eval)
            }
            (Type::Tuple(items), Ty::Tuple(targets)) => {
                if items.len() != targets.len() {
                    return Ok(false);
                }
                for ((_, id), target) in items.iter().zip(targets) {
                    if !self.match_type_pattern_inner(env, *id, &target.ty, strict_eval)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            (Type::Record { fields, tail }, Ty::Record(target, open)) => {
                if tail.is_none() && fields.len() != target.len() {
                    return Ok(false);
                }
                let mut matched = HashSet::new();
                for field in fields {
                    let Some(member) = target.get(&field.name.value) else {
                        return Ok(false);
                    };
                    if !self.is_bare_wildcard_slot(env, &field.storage, field.ty)
                        && (!self.match_member_mode(env, &field.storage, member.mode)
                            || !self.match_type_pattern_inner(
                                env,
                                field.ty,
                                &member.ty,
                                strict_eval,
                            )?)
                    {
                        return Ok(false);
                    }
                    matched.insert(field.name.value.as_str());
                }
                if let Some(FieldTail::Named(name)) = tail
                    && let Some(id) = self.resolve(name.span)
                {
                    let rest: std::collections::BTreeMap<_, _> = target
                        .iter()
                        .filter(|(k, _)| !matched.contains(k.as_str()))
                        .map(|(k, v)| (k.clone(), v.clone()))
                        .collect();
                    env.generics
                        .insert(id, GenericValue::Type(Ty::Record(rest, *open)));
                }
                Ok(true)
            }
            (Type::NominalPattern { outer, payload }, _) => {
                let Ty::Adt(adt) = &target else {
                    return Ok(false);
                };
                let accessible = adt.kind == AdtKind::Nominal
                    || (adt.kind == AdtKind::Opaque
                        && adt.is_transparent_in(self.hir, env.effective_scope()));
                if !accessible {
                    return Ok(false);
                }
                let rep = if self.hir.unit_constructor(adt.definition) {
                    Ty::Unit
                } else if let Some(rep) = self.representation(env, adt) {
                    rep
                } else {
                    return Ok(false);
                };
                if let Some(name) = outer
                    && let Some(id) = self.resolve(name.span)
                {
                    env.generics.insert(id, GenericValue::Type(target.clone()));
                }
                self.match_type_pattern_inner(env, *payload, &rep, strict_eval)
            }
            (
                Type::SumPattern {
                    outer,
                    variants,
                    rest,
                },
                _,
            ) => {
                let Ty::Adt(adt) = &target else {
                    return Ok(false);
                };
                let accessible = adt.kind == AdtKind::Sum
                    || (adt.kind == AdtKind::OpaqueSum
                        && adt.is_transparent_in(self.hir, env.effective_scope()));
                if !accessible {
                    return Ok(false);
                }
                let actual_variants = self.sum_variants(adt);
                if !*rest && variants.len() != actual_variants.len() {
                    return Ok(false);
                }
                for pat_variant in variants {
                    let Some(actual_payload) = actual_variants.get(&pat_variant.name.value) else {
                        return Ok(false);
                    };
                    match (&pat_variant.payload, actual_payload.as_slice()) {
                        (None, []) => {}
                        (Some(pat_args), [Ty::Unit]) if pat_args.is_empty() => {}
                        (Some(pat_args), actual_args) if pat_args.len() == actual_args.len() => {
                            for (&pat_arg, actual_arg) in pat_args.iter().zip(actual_args) {
                                if !self.match_type_pattern_inner(
                                    env,
                                    pat_arg,
                                    actual_arg,
                                    strict_eval,
                                )? {
                                    return Ok(false);
                                }
                            }
                        }
                        _ => return Ok(false),
                    }
                }
                if let Some(name) = outer
                    && let Some(id) = self.resolve(name.span)
                {
                    env.generics.insert(id, GenericValue::Type(target.clone()));
                }
                Ok(true)
            }
            (Type::Named(path), _)
                if path
                    .segments
                    .last()
                    .is_some_and(|seg| !seg.arguments.is_empty()) =>
            {
                let Some(id) = self.resolve(path.span) else {
                    return Ok(false);
                };
                let args = path
                    .segments
                    .last()
                    .map_or(&[][..], |s| s.arguments.as_slice());
                if let Some(std_ty) = self.hir.std_type(id)
                    && std_ty == StdType::Derived
                {
                    return match (args, &target) {
                        ([GenericArg::Type(p)], Ty::Draft(t)) => {
                            self.match_type_pattern_inner(env, *p, t, strict_eval)
                        }
                        _ => Ok(false),
                    };
                }
                if matches!(self.hir.definition(id).kind, DefinitionKind::Primitive(_))
                    && self.hir.definition(id).name.value == "Type"
                {
                    return match (args, &target) {
                        ([GenericArg::Type(p)], Ty::TypeValue(Some(t))) => {
                            self.match_type_pattern_inner(env, *p, t, strict_eval)
                        }
                        _ => Ok(false),
                    };
                }
                let Ty::Adt(adt) = &target else {
                    return Ok(false);
                };
                if adt.definition != id || args.len() != adt.arguments.len() {
                    return Ok(false);
                }
                for (pat_arg, target_arg) in args.iter().zip(&adt.arguments) {
                    let ok = match (pat_arg, target_arg) {
                        (GenericArg::Type(pat_ty), GenericValue::Type(target_ty)) => {
                            self.match_type_pattern_inner(env, *pat_ty, target_ty, strict_eval)?
                        }
                        (GenericArg::Type(pat_ty), GenericValue::Data(target_val)) => {
                            match &self.ast(env.file).ty(*pat_ty).value {
                                Type::PatternWildcard => true,
                                Type::PatternBinding(name) => {
                                    if let Some(bid) = self.resolve(name.span) {
                                        env.generics
                                            .insert(bid, GenericValue::Data(target_val.clone()));
                                    }
                                    true
                                }
                                Type::PatternLiteral(lit) => literal(lit)
                                    .is_ok_and(|v| super::value::ieee_equal(&v, target_val)),
                                Type::Named(path) => self
                                    .resolve_mode_path_value(env, path)
                                    .is_some_and(|v| super::value::ieee_equal(&v, target_val)),
                                _ => false,
                            }
                        }
                        (GenericArg::Mode(storage), GenericValue::Data(target_val)) => {
                            let mm = self.member_mode(env, storage);
                            if let Some(is_var) = Self::value_as_slot(target_val) {
                                mm.variable == is_var && mm.mode == Mode::Plain
                            } else if let Some(acc) = Self::value_as_access(target_val) {
                                !mm.variable && mm.mode == acc
                            } else {
                                false
                            }
                        }
                        (GenericArg::Value(expr), GenericValue::Data(target_val)) => self
                            .eval_root(env, *expr, false)
                            .is_some_and(|v| super::value::ieee_equal(&v, target_val)),
                        _ => false,
                    };
                    if !ok {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            (Type::TypeSet(members), _) => {
                let members = members.clone();
                for member in members {
                    let mut attempt = env.clone();
                    if self.match_type_pattern_inner(&mut attempt, member, &target, strict_eval)? {
                        *env = attempt;
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            _ => {
                let prev = env.allow_domain;
                env.allow_domain = true;
                let pat_ty = self.type_expr(env, pattern);
                env.allow_domain = prev;
                let pat_ty = self.normalize(&pat_ty);
                match (&pat_ty, &target) {
                    (Ty::Domain(members), Ty::Domain(_)) => {
                        Ok(pat_ty == target
                            || members.len() == 1 && members.first() == Some(&target))
                    }
                    (Ty::Domain(members), _) => Ok(members.iter().any(|m| m == &target)),
                    _ => Ok(pat_ty == target),
                }
            }
        }
    }

    pub(super) fn map_static_bindings(&mut self, env: &mut Env, pattern: PatternId, value: &Value) {
        let mut bindings = HashMap::new();
        if self
            .value_pattern(env, pattern, value, &mut bindings)
            .unwrap_or(false)
        {
            for (def, value) in bindings {
                env.generics.insert(def, GenericValue::Data(value));
            }
        }
    }

    pub(super) fn value_pattern(
        &mut self,
        env: &mut Env,
        pattern: PatternId,
        value: &Value,
        bindings: &mut HashMap<DefinitionId, Value>,
    ) -> super::eval::Eval<bool> {
        let mut matched = MatchedValues {
            locals: std::mem::take(bindings),
            paths: HashMap::new(),
        };
        let result = self.value_pattern_at(env, pattern, value, &mut matched, None);
        *bindings = matched.locals;
        result
    }

    pub(super) fn value_pattern_at(
        &mut self,
        env: &mut Env,
        pattern: PatternId,
        value: &Value,
        bindings: &mut MatchedValues,
        place: Option<&[Value]>,
    ) -> super::eval::Eval<bool> {
        let ast = self.ast(env.file);
        let node = ast.pattern(pattern);
        match (&node.value, value) {
            (Pattern::Wildcard | Pattern::Rest(None), _) => Ok(true),
            (Pattern::Binding(storage, name), value) => {
                if let Some(id) = self.resolve(name.span) {
                    bindings.bind(id, value, place, storage.mode);
                }
                Ok(true)
            }
            (Pattern::Rest(Some(name)), value) => {
                if let Some(id) = self.resolve(name.span) {
                    bindings.bind(id, value, None, Mode::Plain);
                }
                Ok(true)
            }
            (Pattern::Unit, Value::Unit) => Ok(true),
            (Pattern::Literal(pattern), value) => {
                Ok(literal(pattern).is_ok_and(|pattern| super::value::ieee_equal(&pattern, value)))
            }
            (Pattern::Tuple(items), Value::Tuple(values)) => {
                if items.len() != values.len() {
                    return Ok(false);
                }
                for (index, (&id, value)) in items.iter().zip(values).enumerate() {
                    let child = next_coordinate(place, || Value::Int(index.into()));
                    if !self.value_pattern_at(env, id, value, bindings, child.as_deref())? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            (
                Pattern::Slice {
                    text: false,
                    elements,
                },
                Value::Array(values),
            ) => {
                let (before, rest, after) = ast.slice_parts(elements);
                let Some(end) = values.len().checked_sub(after.len()) else {
                    return Ok(false);
                };
                let Some(middle) = values.get(before.len()..end) else {
                    return Ok(false);
                };
                if rest.is_none() && !middle.is_empty() {
                    return Ok(false);
                }
                for (id, index) in before
                    .iter()
                    .copied()
                    .zip(0..before.len())
                    .chain(after.iter().copied().zip(end..values.len()))
                {
                    let child = next_coordinate(place, || Value::Int(index.into()));
                    let Some(value) = values.get(index) else {
                        return Ok(false);
                    };
                    if !self.value_pattern_at(env, id, value, bindings, child.as_deref())? {
                        return Ok(false);
                    }
                }
                if let Some(id) = rest {
                    return self.value_pattern_at(
                        env,
                        id,
                        &Value::Array(middle.to_vec()),
                        bindings,
                        None,
                    );
                }
                Ok(true)
            }
            (
                Pattern::Slice {
                    text: true,
                    elements,
                },
                Value::Str(text),
            ) => {
                let (before, rest, after) = ast.slice_parts(elements);
                let Some(prefix) = text_slice_fragment(ast, before) else {
                    return Ok(false);
                };
                let Some(suffix) = text_slice_fragment(ast, after) else {
                    return Ok(false);
                };
                let Some(middle) = text
                    .strip_prefix(&prefix)
                    .and_then(|tail| tail.strip_suffix(&suffix))
                else {
                    return Ok(false);
                };
                match rest {
                    None => Ok(middle.is_empty()),
                    Some(id) => {
                        self.value_pattern_at(env, id, &Value::Str(middle.into()), bindings, None)
                    }
                }
            }
            (Pattern::Wrap(_, parts), value) => match parts.as_slice() {
                [] => Ok(matches!(value, Value::Unit)),
                [inner] => self.value_pattern_at(env, *inner, value, bindings, place),
                many => {
                    let Value::Tuple(values) = value else {
                        return Ok(false);
                    };
                    if many.len() != values.len() {
                        return Ok(false);
                    }
                    for (index, (&id, value)) in many.iter().zip(values).enumerate() {
                        let child = next_coordinate(place, || Value::Int(index.into()));
                        if !self.value_pattern_at(env, id, value, bindings, child.as_deref())? {
                            return Ok(false);
                        }
                    }
                    Ok(true)
                }
            },
            (Pattern::Constructor(path, None), Value::Unit)
                if self
                    .resolve(path.span)
                    .is_some_and(|id| self.hir.unit_constructor(id)) =>
            {
                Ok(true)
            }
            (Pattern::Constructor(path, parts), Value::Tag(tag, values)) => {
                if parts.is_none() {
                    let subset_match = if let Some(tags) = self.subset_tags.get(&node.span) {
                        Some(tags.contains(tag))
                    } else if let Some(Ty::Adt(subset)) = self.bare_subset_type(env, path) {
                        if subset.kind == AdtKind::OpaqueSum
                            && !subset.is_transparent_in(self.hir, env.scope)
                        {
                            Some(false)
                        } else {
                            Some(self.sum_variants(&subset).contains_key(tag))
                        }
                    } else {
                        None
                    };
                    if let Some(matched) = subset_match {
                        return Ok(matched);
                    }
                }
                let expected = self
                    .resolve(path.span)
                    .map(|id| self.hir.definition(id).name.value.as_str())
                    .or_else(|| {
                        path.segments
                            .last()
                            .map(|segment| segment.name.value.as_str())
                    });
                if expected != Some(tag.as_str())
                    || parts.as_ref().map_or(0, Vec::len) != values.len()
                {
                    return Ok(false);
                }
                for (index, (&id, value)) in parts.iter().flatten().zip(values).enumerate() {
                    let child = next_coordinate(place, || Value::Int(index.into()));
                    if !self.value_pattern_at(env, id, value, bindings, child.as_deref())? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            (Pattern::Typed { pattern, ty }, value) => {
                let target = self.type_expr(&mut env.clone(), *ty);
                if self.eval_value_matches_ty(env, value, &target) {
                    self.value_pattern_at(env, *pattern, value, bindings, place)
                } else {
                    Ok(false)
                }
            }
            (Pattern::Subset { ty, binding }, Value::Tag(tag, _)) => {
                let matched = if let Some(tags) = self.subset_tags.get(&node.span) {
                    tags.contains(tag)
                } else if let Ty::Adt(subset) = self.type_expr(&mut env.clone(), *ty) {
                    (subset.kind != AdtKind::OpaqueSum
                        || subset.is_transparent_in(self.hir, env.scope))
                        && self.sum_variants(&subset).contains_key(tag)
                } else {
                    false
                };
                if !matched {
                    return Ok(false);
                }
                self.value_pattern_at(env, *binding, value, bindings, place)
            }
            (Pattern::Or(items), value) => {
                for &id in items {
                    let mut local_bindings = bindings.clone();
                    let mut local_env = env.clone();
                    if self.value_pattern_at(
                        &mut local_env,
                        id,
                        value,
                        &mut local_bindings,
                        place,
                    )? {
                        *bindings = local_bindings;
                        *env = local_env;
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            (Pattern::Record { fields, .. }, Value::Record(record)) => {
                for field in fields {
                    let Some(value) = record.get(&field.name.value) else {
                        return Ok(false);
                    };
                    let child = next_coordinate(place, || Value::Str(field.name.value.clone()));
                    if let Some(id) = field.pattern {
                        if !self.value_pattern_at(env, id, value, bindings, child.as_deref())? {
                            return Ok(false);
                        }
                    } else if let Some(id) = self.resolve(field.name.span) {
                        bindings.bind(id, value, child.as_deref(), field.storage.mode);
                    }
                }
                Ok(true)
            }
            (
                Pattern::Range {
                    start,
                    end,
                    inclusive,
                },
                Value::Int(value),
            ) => {
                if let Some(lo_expr) = start {
                    match self.evaluate_static(env, *lo_expr)? {
                        Value::Int(a) => {
                            if value < &a {
                                return Ok(false);
                            }
                        }
                        _ => return Ok(false),
                    }
                }
                if let Some(hi_expr) = end {
                    match self.evaluate_static(env, *hi_expr)? {
                        Value::Int(b) => {
                            if !(value < &b || (*inclusive && value == &b)) {
                                return Ok(false);
                            }
                        }
                        _ => return Ok(false),
                    }
                }
                Ok(true)
            }
            (
                Pattern::Range {
                    start,
                    end,
                    inclusive,
                },
                Value::F64(value_bits),
            ) => {
                let value = f64::from_bits(*value_bits);
                if value.is_nan() {
                    return Ok(false);
                }
                if let Some(lo_expr) = start {
                    match self.evaluate_static(env, *lo_expr)? {
                        Value::F64(a_bits) => {
                            if !matches!(
                                value.partial_cmp(&f64::from_bits(a_bits)),
                                Some(std::cmp::Ordering::Greater | std::cmp::Ordering::Equal)
                            ) {
                                return Ok(false);
                            }
                        }
                        _ => return Ok(false),
                    }
                }
                if let Some(hi_expr) = end {
                    match self.evaluate_static(env, *hi_expr)? {
                        Value::F64(b_bits) => {
                            let b = f64::from_bits(b_bits);
                            let ok = if *inclusive { value <= b } else { value < b };
                            if !ok {
                                return Ok(false);
                            }
                        }
                        _ => return Ok(false),
                    }
                }
                Ok(true)
            }
            (Pattern::Type(pattern), Value::Type(ty)) => {
                self.match_type_pattern_eval(env, *pattern, ty)
            }
            _ => Ok(false),
        }
    }

    pub(super) fn check_typed_refinement_pattern(
        &mut self,
        env: &mut Env,
        pat_span: Span,
        inner_pat: PatternId,
        ty_id: lang_syntax::syntax::TypeId,
        target_ty: &Ty,
        scrutinee_ty: &Ty,
    ) {
        let ty_span = self.ast(env.file).ty(ty_id).span;
        // 1. Forbid erased 0-quantity indices in runtime refinement patterns (`E0817`).
        if env.phase == crate::ty::check::Phase::Runtime && !env.shadow {
            for (ref_span, def_id) in self.hir.references_within(ty_span) {
                if self.hir.is_erased_index(def_id) {
                    let name = self.hir.definition(def_id).name.value.clone();
                    self.error(
                        Code::E0817,
                        ref_span,
                        format!(
                            "erased index '{name}' cannot be used in a runtime refinement pattern; bind a runtime value (e.g. 'len(xs)') first"
                        ),
                    );
                }
            }
        }
        let target_norm = self.normalize(target_ty);
        let scrut_norm = self.normalize(scrutinee_ty);
        // 2. Check base type compatibility (including nominal invariant wrapper `Port(1..=65535)` over `int`).
        let mut is_nominal_wrap = false;
        if let Ty::Adt(adt) = &target_norm
            && matches!(adt.kind, AdtKind::Nominal | AdtKind::Opaque)
            && adt.is_transparent_in(self.hir, env.effective_scope())
            && let Some(rep) = self.representation(env, adt)
            && self.fits(env, &scrut_norm.erased_base(), &rep.erased_base())
            && !self.fits(env, &scrut_norm.erased_base(), &target_norm.erased_base())
        {
            is_nominal_wrap = true;
        }
        if !is_nominal_wrap
            && !self.fits(env, &scrut_norm.erased_base(), &target_norm.erased_base())
        {
            self.error(
                Code::E0301,
                pat_span,
                format!(
                    "refinement pattern type {} does not match scrutinee type {}",
                    target_norm.display(self.hir),
                    scrut_norm.display(self.hir)
                ),
            );
        }
        // 3. Lower decidable runtime check (`E0364` if non-decidable).
        if !env.shadow {
            match self.lower_ty_to_decidable_check(env, &target_norm, ty_span) {
                Ok(check) => {
                    self.pattern_checks.insert(pat_span, check);
                }
                Err(code) => {
                    self.error(
                        code,
                        ty_span,
                        "refinement pattern predicate is not O(1) runtime-decidable",
                    );
                }
            }
        }
        // 4. Bind inner pattern with target refined type and seed its refinements into DBM!
        self.pattern(env, inner_pat, &target_norm);
        if let Pattern::Binding(_, name) = &self.ast(env.file).pattern(inner_pat).value
            && let Some(def_id) = self.resolve(name.span)
        {
            let place = super::dbm::Place::local(def_id);
            self.seed_ty_refinements(env, &place, &target_norm);
        }
    }

    fn eval_bound_const(&mut self, env: &Env, bound: &super::BoundExpr) -> Option<i128> {
        use num_traits::ToPrimitive;
        let lookup_val = |id: lang_hir::DefinitionId| -> Option<Value> {
            match env.generics.get(&id) {
                Some(GenericValue::Data(v)) => Some(v.clone()),
                _ => self.static_constant_value(id).cloned(),
            }
        };
        match bound {
            super::BoundExpr::Const(c) => Some(*c),
            super::BoundExpr::Place(p, off) if p.path.is_empty() => {
                if let Value::Int(n) = lookup_val(p.root)? {
                    n.to_i128()?.checked_add(*off)
                } else {
                    None
                }
            }
            super::BoundExpr::Len(p, off) if p.path.is_empty() => {
                let len = match lookup_val(p.root)? {
                    Value::Array(items) => items.len() as i128,
                    Value::Str(s) => s.len() as i128,
                    Value::Bytes(b) => b.len() as i128,
                    Value::Map(m) => m.len() as i128,
                    _ => return None,
                };
                len.checked_add(*off)
            }
            super::BoundExpr::Expr(file, expr) => {
                let mut eval_env = env.clone();
                eval_env.file = *file;
                eval_env.phase = super::check::Phase::MetaValue;
                if let Some(Value::Int(n)) = self.eval_root(&eval_env, *expr, true) {
                    n.to_i128()
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn eval_float_bound_const(&mut self, env: &Env, bound: &super::FloatBound) -> Option<f64> {
        let lookup_val = |id: lang_hir::DefinitionId| -> Option<Value> {
            if let Some(GenericValue::Data(v)) = env.generics.get(&id) {
                return Some(v.clone());
            }
            self.static_constant_value(id).cloned()
        };
        match bound {
            super::FloatBound::Const(bits) => Some(f64::from_bits(*bits)),
            super::FloatBound::Place(p) if p.path.is_empty() => {
                if let Value::F64(bits) = lookup_val(p.root)? {
                    Some(f64::from_bits(bits))
                } else {
                    None
                }
            }
            super::FloatBound::Expr(file, expr) => {
                let mut eval_env = env.clone();
                eval_env.file = *file;
                eval_env.phase = super::check::Phase::MetaValue;
                if let Some(Value::F64(bits)) = self.eval_root(&eval_env, *expr, true) {
                    Some(f64::from_bits(bits))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn eval_value_matches_ty(&mut self, env: &Env, value: &Value, target: &Ty) -> bool {
        use num_traits::ToPrimitive;
        let norm = self.normalize(target);
        match &norm {
            Ty::Literal(expected) => value == expected,
            Ty::Adt(adt)
                if matches!(adt.kind, super::AdtKind::Nominal | super::AdtKind::Opaque) =>
            {
                if let Some(rep) = self.representation(env, adt)
                    && !self.eval_value_matches_ty(env, value, &rep)
                {
                    return false;
                }
                let def = self.hir.definition(adt.definition);
                if let Some(stmt) = def.stmt {
                    let def_file = def.name.span.file;
                    let guards = match &self.ast(def_file).stmt(stmt).value.kind {
                        lang_syntax::syntax::StmtKind::Type(decl) => decl.guards.clone(),
                        _ => Vec::new(),
                    };
                    for g in &guards {
                        if let Some(tf_id) = self.hir.resolve_static_proof_guard(g) {
                            let angle_args = g
                                .segments
                                .last()
                                .map(|s| s.arguments.as_slice())
                                .unwrap_or(&[]);
                            let value_args = self
                                .extract_static_proof_angle_args(def_file, tf_id, angle_args)
                                .unwrap_or_default();
                            if !self.eval_named_guard_on_value(
                                env,
                                tf_id,
                                def_file,
                                &value_args,
                                value,
                            ) {
                                return false;
                            }
                        }
                    }
                }
                true
            }
            Ty::Refined(base, refs) => {
                if !self.eval_value_matches_ty(env, value, base) {
                    return false;
                }
                for r in refs {
                    match r {
                        super::TypeRefinement::IntRange { lo, hi, inclusive } => {
                            let Value::Int(n) = value else { return false };
                            let Some(v) = n.to_i128() else { return false };
                            if let Some(lo_b) = lo
                                && let Some(l) = self.eval_bound_const(env, lo_b)
                                && v < l
                            {
                                return false;
                            }
                            if let Some(hi_b) = hi
                                && let Some(h) = self.eval_bound_const(env, hi_b)
                            {
                                if *inclusive {
                                    if v > h {
                                        return false;
                                    }
                                } else if v >= h {
                                    return false;
                                }
                            }
                        }
                        super::TypeRefinement::FloatRange { lo, hi, inclusive } => {
                            let Value::F64(bits) = *value else {
                                return false;
                            };
                            let v = f64::from_bits(bits);
                            if v.is_nan() {
                                return false;
                            }
                            if let Some(lo_b) = lo
                                && let Some(l) = self.eval_float_bound_const(env, lo_b)
                                && !matches!(
                                    v.partial_cmp(&l),
                                    Some(std::cmp::Ordering::Greater | std::cmp::Ordering::Equal)
                                )
                            {
                                return false;
                            }
                            if let Some(hi_b) = hi
                                && let Some(h) = self.eval_float_bound_const(env, hi_b)
                            {
                                let ok = if *inclusive {
                                    matches!(
                                        v.partial_cmp(&h),
                                        Some(std::cmp::Ordering::Less | std::cmp::Ordering::Equal)
                                    )
                                } else {
                                    matches!(v.partial_cmp(&h), Some(std::cmp::Ordering::Less))
                                };
                                if !ok {
                                    return false;
                                }
                            }
                        }
                        super::TypeRefinement::ArrayLen { lo, hi, inclusive } => {
                            let len = match value {
                                Value::Array(items) => items.len() as i128,
                                Value::Str(s) => s.len() as i128,
                                Value::Bytes(b) => b.len() as i128,
                                Value::Map(m) => m.len() as i128,
                                _ => return false,
                            };
                            if let Some(lo_b) = lo
                                && let Some(l) = self.eval_bound_const(env, lo_b)
                                && len < l
                            {
                                return false;
                            }
                            if let Some(hi_b) = hi
                                && let Some(h) = self.eval_bound_const(env, hi_b)
                            {
                                if *inclusive {
                                    if len > h {
                                        return false;
                                    }
                                } else if len >= h {
                                    return false;
                                }
                            }
                        }
                        super::TypeRefinement::SingletonExpr(bound) => {
                            let Value::Int(n) = value else { return false };
                            let Some(v) = n.to_i128() else { return false };
                            if let Some(c) = self.eval_bound_const(env, bound)
                                && v != c
                            {
                                return false;
                            }
                        }
                        super::TypeRefinement::ValueUnion(members) => {
                            let matched = members.iter().any(|m| match m {
                                super::ValueUnionMember::Literal(lit) => value == lit,
                                super::ValueUnionMember::IntRange { lo, hi, inclusive } => {
                                    let Value::Int(n) = value else { return false };
                                    let Some(v) = n.to_i128() else { return false };
                                    let lo_ok = match lo {
                                        Some(lo_b) => {
                                            self.eval_bound_const(env, lo_b).is_some_and(|l| v >= l)
                                        }
                                        None => true,
                                    };
                                    let hi_ok = match hi {
                                        Some(hi_b) => {
                                            self.eval_bound_const(env, hi_b).is_some_and(|h| {
                                                if *inclusive { v <= h } else { v < h }
                                            })
                                        }
                                        None => true,
                                    };
                                    lo_ok && hi_ok
                                }
                            });
                            if !matched {
                                return false;
                            }
                        }
                        super::TypeRefinement::NamedGuard {
                            tf_id,
                            file,
                            value_args,
                            ..
                        } if !self
                            .eval_named_guard_on_value(env, *tf_id, *file, value_args, value) =>
                        {
                            return false;
                        }
                        _ => {}
                    }
                }
                true
            }
            _ => true,
        }
    }

    fn eval_named_guard_on_value(
        &mut self,
        env: &Env,
        tf_id: lang_hir::DefinitionId,
        file: lang_source::span::FileId,
        value_args: &[Option<super::ProofAstArg>],
        subject: &Value,
    ) -> bool {
        let mut args = Vec::with_capacity(1 + value_args.len());
        args.push(subject.clone());
        let mut eval_env = env.clone();
        eval_env.file = file;
        eval_env.phase = super::check::Phase::MetaValue;
        for opt in value_args {
            match opt {
                Some(super::ProofAstArg::Expr(e)) => {
                    let Some(v) = self.eval_root(&eval_env, *e, true) else {
                        return false;
                    };
                    args.push(v);
                }
                Some(super::ProofAstArg::TypeFnRef(id)) => {
                    args.push(Value::TypeFnRef(*id));
                }
                None => args.push(Value::Int(0.into())),
            }
        }
        let span = self.hir.definition(tf_id).name.span;
        let prev_diags = self.diagnostics.len();
        let ok = self.eval_type_fn_const(env, tf_id, args, span, span, "", Code::E0323);
        self.diagnostics.truncate(prev_diags);
        ok
    }
}
