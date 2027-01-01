mod match_expr;
mod type_match;
mod type_shape;
mod value_patterns;

pub(crate) use value_patterns::MatchedValues;

use std::collections::{HashMap, HashSet};

use lang_hir::DefinitionId;
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{Ast, Expr, Mode, Pattern, PatternId, StmtKind};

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
    AdtKind, Member, Ty, Value,
    check::{Checker, Env},
    literal,
};

impl Checker<'_> {
    pub(crate) fn mark_pattern_live_mode(&mut self, env: &Env, pattern: PatternId, mode: Mode) {
        let mut defs = Vec::new();
        self.collect_pattern_defs(env, pattern, &mut defs);
        for id in defs {
            if let Some(ty) = self.bindings.get(&id).cloned() {
                if mode != Mode::Plain {
                    if !self.is_non_writable_ty(env, &ty) {
                        self.locals.live_mode_defs.insert(id);
                    }
                } else if self.carries_live_callable_ty(env, &ty) {
                    self.locals.live_mode_defs.insert(id);
                }
            }
        }
    }

    pub(super) fn pattern(&mut self, env: &mut Env, id: PatternId, input: &Ty) {
        let ast = self.ast(env.ctx.file);
        let node = ast.pattern(id);
        let normalized = self.normalize(input);
        self.types.insert(node.span, normalized.clone());
        match &node.value {
            Pattern::Binding(own, name) => {
                let bound_ty = if own.mode == Mode::Mut || own.variable {
                    Self::strip_top_flow_guards(&normalized)
                } else {
                    normalized
                };
                self.define_name(name, bound_ty.clone());
                if let Some(id) = self.resolve(name.span) {
                    self.mark_live_mode_if_needed(env, id, own.mode, &bound_ty);
                }
            }
            Pattern::Rest(Some(name)) => {
                self.define_name(name, normalized);
            }
            Pattern::Unit => {
                self.require(env, node.span, &Ty::Unit, &normalized);
            }
            Pattern::Macro(_) => {
                self.error(Code::E0810, node.span, "expected a fully expanded pattern");
            }
            Pattern::Wildcard | Pattern::Rest(None) => {}
            Pattern::Literal(syntax) => {
                let ty = self.literal_type(env, syntax, Some(&normalized), node.span);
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
                    Ty::F32 => Ty::F32,
                    Ty::F64 => Ty::F64,
                    Ty::Int | Ty::Unknown | Ty::Never | Ty::Infer(_) => Ty::Int,
                    _ => {
                        self.error(
                            Code::E0349,
                            node.span,
                            "range patterns require int, f32, or f64",
                        );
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
                    if env.ctx.phase == super::check::Phase::Runtime {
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
                        self.error(Code::E0349, node.span, "range pattern is empty");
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
                if let Ty::Tuple(components) = normalized.base_ty() {
                    let slots: Vec<Ty> = components.iter().map(|m| m.ty.clone()).collect();
                    self.check_positional_items(
                        env,
                        items,
                        &slots,
                        node.span,
                        "tuple pattern has the wrong arity",
                    );
                } else if matches!(normalized, Ty::Unknown | Ty::Infer(_)) {
                    let has_rest = items
                        .iter()
                        .any(|&item| matches!(ast.pattern(item).value, Pattern::Rest(_)));
                    if has_rest {
                        self.error(
                            Code::E0344,
                            node.span,
                            "tuple rest pattern '..' requires a known tuple arity",
                        );
                        let mut seen_rest = false;
                        for &item in items {
                            if matches!(ast.pattern(item).value, Pattern::Rest(_)) {
                                if seen_rest {
                                    self.error(
                                        Code::E0349,
                                        ast.pattern(item).span,
                                        "only one rest pattern '..' is allowed",
                                    );
                                }
                                seen_rest = true;
                                self.types.insert(ast.pattern(item).span, Ty::Unknown);
                                self.rest_pattern_skipped
                                    .insert(ast.pattern(item).span, Vec::new());
                            } else {
                                self.pattern(env, item, &Ty::Unknown);
                            }
                        }
                    } else {
                        let shape: Vec<_> =
                            items.iter().map(|_| Member::plain(self.fresh())).collect();
                        self.fits(env, &Ty::Tuple(shape.clone()), &normalized);
                        for (&item, ty) in items.iter().zip(shape) {
                            self.pattern(env, item, &ty.ty);
                        }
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
                } else if let Ty::Array(element) = normalized.base_ty() {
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
                if resolved_ctor.is_none()
                    && path.segments.len() >= 2
                    && let Some((_, prefix_segs)) = path.segments.split_last()
                    && let Some(prefix_last) = prefix_segs.last()
                {
                    let prefix_span = prefix_last.name.span;
                    let prefix_path = lang_syntax::syntax::Path {
                        segments: prefix_segs.to_vec(),
                        span: prefix_span,
                    };
                    let mut base_scrut = &normalized;
                    while let Ty::Refined(inner, _) = base_scrut {
                        base_scrut = inner;
                    }
                    let prefix_ty = if prefix_last.arguments.is_empty()
                        && let Ty::Adt(adt) = base_scrut
                        && self
                            .resolve(prefix_span)
                            .is_some_and(|id| id == adt.definition)
                    {
                        normalized.clone()
                    } else {
                        self.named_type(env, &prefix_path)
                    };
                    let prefix_norm = self.normalize(&prefix_ty);
                    let prefix_base = match &prefix_norm {
                        Ty::Refined(inner, _) => inner.as_ref(),
                        other => other,
                    };
                    if let (Ty::Adt(prefix_adt), Ty::Adt(scrut_adt)) = (prefix_base, base_scrut)
                        && prefix_adt.definition != scrut_adt.definition
                    {
                        self.error(
                            Code::E0301,
                            node.span,
                            format!(
                                "constructor {name} does not belong to {}",
                                normalized.display(self.hir)
                            ),
                        );
                        for &item in items.iter().flatten() {
                            self.pattern(env, item, &Ty::Unknown);
                        }
                        return;
                    }
                }
                let payload =
                    self.pattern_payload(env, name, resolved_ctor, &normalized, node.span);
                let unit_payload =
                    payload.as_slice() == [Ty::Unit] && items.as_ref().is_some_and(Vec::is_empty);
                if let [only_payload] = payload.as_slice()
                    && let Some(parts) = items.as_ref()
                    && parts.len() >= 2
                {
                    let inner = self.normalize(only_payload);
                    if let Ty::Tuple(elems) = inner.base_ty() {
                        let (before, rest, after_raw) = ast.slice_parts(parts);
                        let after_len = after_raw
                            .iter()
                            .filter(|&&id| !matches!(ast.pattern(id).value, Pattern::Rest(_)))
                            .count();
                        let fits = if rest.is_some() {
                            before.len() + after_len <= elems.len()
                        } else {
                            parts.len() == elems.len()
                        };
                        if fits {
                            self.packed_tuple_patterns.insert(node.span);
                            let slots: Vec<Ty> = elems.iter().map(|m| m.ty.clone()).collect();
                            self.check_positional_items(
                                env,
                                parts,
                                &slots,
                                node.span,
                                "constructor pattern has the wrong payload arity",
                            );
                            return;
                        }
                    }
                }
                if !unit_payload {
                    if let Some(parts) = items.as_ref() {
                        if payload.is_empty()
                            && parts
                                .iter()
                                .any(|&id| matches!(ast.pattern(id).value, Pattern::Rest(_)))
                        {
                            self.error(
                                Code::E0314,
                                node.span,
                                "constructor pattern has the wrong payload arity",
                            );
                            for &item in parts {
                                if matches!(ast.pattern(item).value, Pattern::Rest(_)) {
                                    self.types.insert(ast.pattern(item).span, Ty::Unknown);
                                    self.rest_pattern_skipped
                                        .insert(ast.pattern(item).span, Vec::new());
                                } else {
                                    self.pattern(env, item, &Ty::Unknown);
                                }
                            }
                        } else {
                            self.check_positional_items(
                                env,
                                parts,
                                &payload,
                                node.span,
                                "constructor pattern has the wrong payload arity",
                            );
                        }
                    } else if !payload.is_empty() {
                        self.error(
                            Code::E0314,
                            node.span,
                            "constructor pattern has the wrong payload arity",
                        );
                    }
                }
            }
            Pattern::DynamicConstructor { path, tag, payload } => {
                if !env.flags.shadow {
                    self.staging.static_dynamic_members.insert(
                        node.span,
                        crate::staging::StaticDynamicMember {
                            caller: crate::env::StagingEnv::from_env(env),
                            path: path.clone(),
                            tag: *tag,
                            pending: None,
                        },
                    );
                }
                let mut tag_env = env.clone();
                tag_env.ctx.phase = crate::check::Phase::MetaValue;
                self.expect(&mut tag_env, *tag, &Ty::Str);
                let tag_eval = self.evaluate_static(&tag_env, *tag);

                let target_ty = if let Some(def_id) = self.resolve(path.span)
                    && self.hir.definition(def_id).kind == lang_hir::DefinitionKind::Generic
                {
                    match env.generics.values.get(&def_id).cloned() {
                        Some(crate::GenericValue::Type(t)) => self.normalize(&t),
                        _ => Ty::Param(def_id),
                    }
                } else {
                    let parent = match &tag_eval {
                        Ok(crate::Value::Str(s)) => self
                            .hir
                            .sum_selector(path.span, env.effective_scope(), s)
                            .map(|(id, _)| id),
                        _ => None,
                    };
                    self.selected_sum_type(env, path, parent, Some(&normalized))
                };
                let norm_target = self.normalize(&target_ty);
                self.types.insert(path.span, norm_target.clone());
                let mut expected_norm = normalized.clone();
                while let Ty::Refined(inner, _) = expected_norm {
                    expected_norm = self.normalize(&inner);
                }
                if !matches!(norm_target, Ty::Unknown | Ty::Param(_)) {
                    self.require(env, node.span, &norm_target, &expected_norm);
                }

                let tag_str = match tag_eval {
                    Ok(crate::Value::Str(s)) => Some(
                        self.hir
                            .sum_selector(path.span, env.effective_scope(), &s)
                            .map_or(s, |(_, name)| name.to_owned()),
                    ),
                    Err(crate::eval::Signal::Dependent(_)) => None,
                    Ok(_) => {
                        self.error(
                            Code::E0301,
                            node.span,
                            "dynamic variant selector must evaluate to str",
                        );
                        if let Some(p) = payload {
                            self.pattern(env, *p, &Ty::Unknown);
                        }
                        return;
                    }
                    Err(failure) => {
                        self.diagnostics.push(failure.diagnostic(node.span));
                        if let Some(p) = payload {
                            self.pattern(env, *p, &Ty::Unknown);
                        }
                        return;
                    }
                };

                let (Ty::Adt(adt), Some(tag_str)) = (&norm_target, tag_str) else {
                    if !matches!(
                        norm_target,
                        Ty::Adt(_) | Ty::Param(_) | Ty::Unknown | Ty::Infer(_)
                    ) {
                        self.error(
                            Code::E0301,
                            node.span,
                            "dynamic variant pattern '::[...]' requires a sum type",
                        );
                    }
                    if let Some(p) = payload {
                        self.pattern(env, *p, &Ty::Unknown);
                    }
                    return;
                };
                if adt.kind != AdtKind::Sum {
                    self.error(
                        Code::E0301,
                        node.span,
                        "dynamic variant pattern '::[...]' requires a sum type",
                    );
                    if let Some(p) = payload {
                        self.pattern(env, *p, &Ty::Unknown);
                    }
                    return;
                }
                if !self.is_fully_accessible_in(adt, env.effective_scope()) {
                    self.error(Code::E0308, node.span, "sum variants are sealed");
                    if let Some(p) = payload {
                        self.pattern(env, *p, &Ty::Unknown);
                    }
                    return;
                }
                let variants = self.sum_variants(adt);
                let Some(payloads) = variants.get(&tag_str) else {
                    self.error(
                        Code::E0336,
                        node.span,
                        format!("unknown sum variant {tag_str}"),
                    );
                    if let Some(p) = payload {
                        self.pattern(env, *p, &Ty::Unknown);
                    }
                    return;
                };
                if !env.flags.shadow {
                    self.staging
                        .concrete_dynamic_tags
                        .insert(node.span, tag_str);
                }
                match payload {
                    None => {
                        if !payloads.is_empty() {
                            self.error(
                                Code::E0314,
                                node.span,
                                "payload variant pattern requires '(...)'",
                            );
                        }
                    }
                    Some(pat_id) => {
                        let canonical_ty = match payloads.as_slice() {
                            [] => Ty::Unit,
                            [one] => one.clone(),
                            many => {
                                Ty::Tuple(many.iter().cloned().map(crate::Member::plain).collect())
                            }
                        };
                        self.pattern(env, *pat_id, &canonical_ty);
                    }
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
                        "'::(...)' pattern is only valid for nominal wrapper types",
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
                let partial_record_item = match items.as_slice() {
                    [only] => match &self.ast(env.ctx.file).pattern(*only).value {
                        Pattern::Record { fields, rest } if rest.is_present() => {
                            Some((fields.clone(), rest.clone()))
                        }
                        _ => None,
                    },
                    _ => None,
                };
                if let Ty::Adt(adt) = normalized.base_ty()
                    && adt.kind == AdtKind::Nominal
                    && !self.is_fully_accessible_in(adt, env.ctx.scope)
                {
                    if let Some((rec_fields, rec_rest)) = &partial_record_item
                        && adt.is_payload_accessible_in(self.hir, env.ctx.scope)
                    {
                        let mut matched = HashSet::new();
                        for field in rec_fields {
                            matched.insert(field.name.value.as_str());
                            if !self.is_field_accessible_in(adt, &field.name.value, env.ctx.scope) {
                                self.error(Code::E0308, field.name.span, "field is sealed");
                            }
                        }
                        if let Some(rest_name) = rec_rest.binding()
                            && let Some(rep) = self.representation(env, adt)
                            && let Ty::Record(rep_fields, _) = self.normalize(&rep).base_ty()
                        {
                            for fname in rep_fields.keys() {
                                if !matched.contains(fname.as_str())
                                    && !self.is_field_accessible_in(adt, fname, env.ctx.scope)
                                {
                                    self.error(
                                        Code::E0308,
                                        rest_name.span,
                                        "rest pattern cannot capture sealed fields",
                                    );
                                    break;
                                }
                            }
                        }
                    } else {
                        self.error(Code::E0308, node.span, "type representation is sealed");
                        for &item in items {
                            self.pattern(env, item, &Ty::Unknown);
                        }
                        return;
                    }
                }
                let payload =
                    self.wrap_pattern_payload(env, name, resolved_ctor, &normalized, node.span);
                let unit_payload = payload.as_slice() == [Ty::Unit] && items.is_empty();
                if !unit_payload {
                    if payload.is_empty()
                        && items
                            .iter()
                            .any(|&id| matches!(ast.pattern(id).value, Pattern::Rest(_)))
                    {
                        self.error(
                            Code::E0314,
                            node.span,
                            "nominal pattern has the wrong payload arity",
                        );
                        for &item in items {
                            if matches!(ast.pattern(item).value, Pattern::Rest(_)) {
                                self.types.insert(ast.pattern(item).span, Ty::Unknown);
                                self.rest_pattern_skipped
                                    .insert(ast.pattern(item).span, Vec::new());
                            } else {
                                self.pattern(env, item, &Ty::Unknown);
                            }
                        }
                    } else {
                        self.check_positional_items(
                            env,
                            items,
                            &payload,
                            node.span,
                            "nominal pattern has the wrong payload arity",
                        );
                    }
                }
            }
            Pattern::Record { fields, rest } => {
                if let Ty::Record(known, open) = normalized.base_ty().clone() {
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
                    if !rest.is_present() && !open && seen_fields.len() != known.len() {
                        self.error(
                            Code::E0307,
                            node.span,
                            "record pattern requires every field or a rest",
                        );
                    }
                    for field in fields {
                        let ty = match known.get(&field.name.value) {
                            Some(m) => &m.ty,
                            None => {
                                if !open {
                                    self.error(
                                        Code::E0336,
                                        field.name.span,
                                        "unknown record field in pattern",
                                    );
                                }
                                &Ty::Unknown
                            }
                        };
                        if let Some(pattern) = field.pattern {
                            self.pattern(env, pattern, ty);
                        } else {
                            self.define_name(&field.name, ty.clone());
                            if let Some(id) = self.resolve(field.name.span) {
                                self.mark_live_mode_if_needed(env, id, field.storage.mode, ty);
                            }
                        }
                    }
                    if let Some(rest_name) = rest.binding() {
                        let remaining = known
                            .iter()
                            .filter(|(k, _)| !seen_fields.contains(k.as_str()))
                            .map(|(k, v)| (k.clone(), v.clone()))
                            .collect();
                        self.define_name(rest_name, Ty::Record(remaining, open));
                    }
                } else if normalized != Ty::Unknown {
                    self.error(Code::E0301, node.span, "record pattern requires a record");
                }
            }
            Pattern::Subset { ty, binding } => {
                let subset = self.type_expr(env, *ty);
                self.check_subset_pattern(env, node.span, &subset, &normalized, Some(*binding));
            }
            Pattern::Typed { pattern, ty: _ } => {
                self.error(
                    Code::E0810,
                    node.span,
                    "typed or static refinement pattern cannot be tested at runtime; use a range pattern, 'in(...)', or a runtime predicate function",
                );
                self.pattern(env, *pattern, &normalized);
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

    fn check_positional_items(
        &mut self,
        env: &mut Env,
        items: &[PatternId],
        slots: &[Ty],
        node_span: Span,
        arity_msg: &str,
    ) {
        let ast = self.ast(env.ctx.file);
        let mut rest_count = 0usize;
        for &item in items {
            if matches!(ast.pattern(item).value, Pattern::Rest(_)) {
                rest_count += 1;
                if rest_count > 1 {
                    self.error(
                        Code::E0349,
                        ast.pattern(item).span,
                        "only one rest pattern '..' is allowed",
                    );
                }
            }
        }
        let (before, rest, after_raw) = ast.slice_parts(items);
        let after: Vec<PatternId> = after_raw
            .iter()
            .copied()
            .filter(|&id| !matches!(ast.pattern(id).value, Pattern::Rest(_)))
            .collect();
        if let Some(rest_id) = rest {
            let rest_span = ast.pattern(rest_id).span;
            self.types.insert(rest_span, Ty::Unknown);
            if before.len() + after.len() > slots.len() {
                self.error(Code::E0314, node_span, arity_msg);
                self.rest_pattern_skipped.insert(rest_span, Vec::new());
                for (&item, ty) in before.iter().zip(slots) {
                    self.pattern(env, item, ty);
                }
                for &item in before.iter().skip(slots.len()) {
                    self.pattern(env, item, &Ty::Unknown);
                }
                for &item in &after {
                    self.pattern(env, item, &Ty::Unknown);
                }
            } else {
                let tail_start = slots.len() - after.len();
                let skipped = slots
                    .get(before.len()..tail_start)
                    .map_or_else(Vec::new, <[Ty]>::to_vec);
                self.rest_pattern_skipped.insert(rest_span, skipped);
                for (&item, ty) in before.iter().zip(slots.get(..before.len()).unwrap_or(&[])) {
                    self.pattern(env, item, ty);
                }
                for (&item, ty) in after.iter().zip(slots.get(tail_start..).unwrap_or(&[])) {
                    self.pattern(env, item, ty);
                }
            }
        } else {
            if items.len() != slots.len() {
                self.error(Code::E0314, node_span, arity_msg);
            }
            for (&item, ty) in items.iter().zip(slots) {
                self.pattern(env, item, ty);
            }
            for &item in items.iter().skip(slots.len()) {
                self.pattern(env, item, &Ty::Unknown);
            }
        }
    }

    pub(super) fn pattern_binding_modes(
        &self,
        env: &Env,
        id: PatternId,
    ) -> HashMap<String, (bool, Mode)> {
        let mut out = HashMap::new();
        self.collect_pattern_binding_modes(env, id, &mut out);
        out
    }

    pub(super) fn collect_pattern_binding_modes(
        &self,
        env: &Env,
        id: PatternId,
        out: &mut HashMap<String, (bool, Mode)>,
    ) {
        let ast = self.ast(env.ctx.file);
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
            Pattern::DynamicConstructor {
                payload: Some(p), ..
            } => {
                self.collect_pattern_binding_modes(env, *p, out);
            }
            Pattern::Wrap(_, payload) => {
                for &item in payload {
                    self.collect_pattern_binding_modes(env, item, out);
                }
            }
            Pattern::Record { fields, rest } => {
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
                if let Some(rest_name) = rest.binding() {
                    out.insert(rest_name.value.clone(), (false, Mode::Plain));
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

    pub(super) fn pattern_payload(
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
        let mut base_ty = ty;
        while let Ty::Refined(inner, _) = base_ty {
            base_ty = inner;
        }
        match (name, base_ty) {
            (_, Ty::Adt(adt)) if !adt.is_payload_accessible_in(self.hir, env.ctx.scope) => {
                self.error(Code::E0308, span, "type representation is sealed");
                Vec::new()
            }
            (_, Ty::Adt(adt)) if adt.kind == AdtKind::Sum => {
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
                        rep_vis: lang_syntax::syntax::RepVisibility::Transparent,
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

    pub(super) fn wrap_pattern_payload(
        &mut self,
        env: &Env,
        name: &str,
        resolved: Option<DefinitionId>,
        ty: &Ty,
        span: Span,
    ) -> Vec<Ty> {
        let mut base_ty = ty;
        while let Ty::Refined(inner, _) = base_ty {
            base_ty = inner;
        }
        match base_ty {
            Ty::Adt(adt) if !adt.is_payload_accessible_in(self.hir, env.ctx.scope) => {
                self.error(Code::E0308, span, "type representation is sealed");
                Vec::new()
            }
            Ty::Adt(adt) if adt.kind == AdtKind::Sum => {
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
                match self.representation(env, adt).map(|r| self.normalize(&r)) {
                    Some(inner) => match inner.base_ty() {
                        Ty::Tuple(items) => items.iter().map(|m| m.ty.clone()).collect(),
                        _ => vec![inner],
                    },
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
}
