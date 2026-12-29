use std::collections::{BTreeMap, HashSet};

use lang_hir::DefinitionId;
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{self, StmtKind, TypeDefinition};

use crate::{
    Adt, AdtKind, Ty,
    check::{Checker, Env},
};

impl<'a> Checker<'a> {
    pub(crate) fn sum_subset(&mut self, env: &Env, actual: &Ty, target: &Ty) -> bool {
        let (Ty::Adt(actual), Ty::Adt(target)) = (self.normalize(actual), self.normalize(target))
        else {
            return false;
        };
        self.sum_includes(env, &actual, &target, &mut HashSet::new())
    }

    fn sum_includes(
        &mut self,
        env: &Env,
        actual: &Adt,
        target: &Adt,
        active: &mut HashSet<DefinitionId>,
    ) -> bool {
        if target.kind != AdtKind::Sum {
            return false;
        }
        if actual.definition == target.definition {
            return actual.arguments == target.arguments;
        }
        if !target.is_payload_accessible_in(self.hir, env.ctx.scope)
            || !active.insert(target.definition)
        {
            return false;
        }
        let mut local = self.instantiate_adt(target);
        let includes = self.sum_declaration(target).is_some_and(|variants| {
            variants.iter().any(|variant| {
                let syntax::Variant::Spread(ty) = variant else {
                    return false;
                };
                let Ty::Adt(subset) = self.type_expr(&mut local, *ty) else {
                    return false;
                };
                self.sum_includes(&local, actual, &subset, active)
            })
        });
        active.remove(&target.definition);
        includes
    }

    fn sum_declaration(&self, adt: &Adt) -> Option<&'a [syntax::Variant]> {
        let definition = self.hir.definition(adt.definition);
        let stmt = definition.stmt?;
        let StmtKind::Type(decl) = &self.ast(definition.name.span.file).stmt(stmt).value.kind
        else {
            return None;
        };
        match &decl.definition {
            TypeDefinition::Sum(variants) => Some(variants),
            _ => None,
        }
    }

    pub(crate) fn sum_variants(&mut self, adt: &Adt) -> BTreeMap<String, Vec<Ty>> {
        let is_dependent = self.adts.dependent_adts.contains(&adt.definition);
        if is_dependent {
            let norm_args = self.finalize_generic_values(&adt.arguments);
            if let Some(entries) = self.adts.instantiated_sum_variants.get(&adt.definition)
                && let Some((_, cached)) = entries.iter().find(|(args, _)| *args == norm_args)
            {
                return cached.clone();
            }
        } else if let Some(cached) = self.adts.sum_variant_payloads.get(&adt.definition) {
            if adt.arguments.is_empty() {
                return cached.clone();
            }
            let def = self.hir.definition(adt.definition);
            if let Some(stmt) = def.stmt
                && let StmtKind::Type(decl) = &self.ast(def.name.span.file).stmt(stmt).value.kind
                && adt
                    .arguments
                    .iter()
                    .all(|a| matches!(a, crate::GenericValue::Type(_)))
            {
                let args: std::collections::HashMap<DefinitionId, crate::GenericValue> = decl
                    .generics
                    .iter()
                    .zip(&adt.arguments)
                    .filter_map(|(param, value)| {
                        let id = self.hir.resolve(param.name.span)?.definition()?;
                        Some((id, value.clone()))
                    })
                    .collect();
                return cached
                    .iter()
                    .map(|(name, payloads)| {
                        (
                            name.clone(),
                            payloads
                                .iter()
                                .map(|ty| crate::check::substitute(ty, &args))
                                .collect(),
                        )
                    })
                    .collect();
            }
        }
        let span = self.hir.definition(adt.definition).name.span;
        let shapes = self.sum_variant_shapes(adt, &mut HashSet::new(), span);
        let mut out: BTreeMap<String, Vec<Ty>> = BTreeMap::new();
        let mut modes: BTreeMap<String, Vec<crate::MemberMode>> = BTreeMap::new();
        for (name, payload) in shapes {
            let members = payload.unwrap_or_default();
            modes.insert(name.clone(), members.iter().map(|m| m.mode).collect());
            out.insert(name, members.into_iter().map(|m| m.ty).collect());
        }
        if !is_dependent {
            if !self
                .adts
                .sum_variant_member_modes
                .contains_key(&adt.definition)
            {
                self.adts
                    .sum_variant_member_modes
                    .insert(adt.definition, modes);
            }
        } else if crate::check::Checker::has_concrete_args(&adt.arguments) {
            let norm_args = self.finalize_generic_values(&adt.arguments);
            let mut entries = self
                .adts
                .instantiated_sum_variants
                .get(&adt.definition)
                .cloned()
                .unwrap_or_default();
            if let Some((_, existing)) = entries.iter_mut().find(|(a, _)| *a == norm_args) {
                *existing = out.clone();
            } else {
                entries.push((norm_args.clone(), out.clone()));
            }
            self.adts
                .instantiated_sum_variants
                .insert(adt.definition, entries);
            let mut mode_entries = self
                .adts
                .instantiated_sum_variant_modes
                .get(&adt.definition)
                .cloned()
                .unwrap_or_default();
            if let Some((_, existing)) = mode_entries.iter_mut().find(|(a, _)| *a == norm_args) {
                *existing = modes;
            } else {
                mode_entries.push((norm_args, modes));
            }
            self.adts
                .instantiated_sum_variant_modes
                .insert(adt.definition, mode_entries);
        }
        out
    }

    pub(crate) fn sum_variant_modes_for(
        &self,
        adt: &Adt,
    ) -> BTreeMap<String, Vec<crate::MemberMode>> {
        if self.adts.dependent_adts.contains(&adt.definition)
            && let Some(entries) = self
                .adts
                .instantiated_sum_variant_modes
                .get(&adt.definition)
        {
            let norm_args = self.finalize_generic_values(&adt.arguments);
            if let Some((_, modes)) = entries.iter().find(|(a, _)| *a == norm_args) {
                return modes.clone();
            }
        }
        self.adts
            .sum_variant_member_modes
            .get(&adt.definition)
            .cloned()
            .unwrap_or_default()
    }

    fn sum_variant_shapes(
        &mut self,
        adt: &Adt,
        active: &mut HashSet<DefinitionId>,
        at: Span,
    ) -> BTreeMap<String, Option<Vec<crate::Member>>> {
        if !active.insert(adt.definition) {
            self.error(Code::E0313, at, "cyclic sum spread");
            return BTreeMap::new();
        }
        let def = self.hir.definition(adt.definition);
        let mut local = Env::new(def.name.span.file, def.scope);
        let mut fn_sum_body = None;
        if let Some(stmt) = def.stmt
            && let StmtKind::Type(decl) = &self.ast(local.ctx.file).stmt(stmt).value.kind
        {
            let type_params = decl.type_params();
            if adt
                .arguments
                .iter()
                .any(|a| matches!(a, crate::GenericValue::Type(Ty::Param(_))))
            {
                self.generic_env(&mut local, type_params);
            }
            for (param, arg) in type_params.iter().zip(&adt.arguments) {
                if let Some(id) = self.resolve(param.name.span) {
                    local.generics_mut().values.insert(id, arg.clone());
                }
            }
            if let TypeDefinition::Function(_, syntax::TypeFnReturn::Sum, body) = decl.definition {
                fn_sum_body = Some((body, decl.rep_vis.is_sealed(), decl.is_linear));
            }
        }
        if let Some((body, is_sealed, is_linear)) = fn_sum_body {
            let mut all = BTreeMap::new();
            let has_unresolved = adt.arguments.iter().any(
                |v| matches!(v, crate::GenericValue::Type(ty) if ty.has_unresolved_static_type()),
            );
            if !has_unresolved {
                local.ctx.phase = crate::check::Phase::TypeEval;
                local.flags.allow_sum_literal = true;
                match self.evaluate_static(&local, body) {
                    Ok(crate::Value::Type(ty)) => {
                        if let Ty::SumSpec(spec) = *ty {
                            for (name, members) in spec {
                                let payload = if members.is_empty() {
                                    None
                                } else {
                                    Some(members)
                                };
                                all.insert(name, payload);
                            }
                        }
                    }
                    other => {
                        let _ = self.finish_eval_unrecorded(at, other, true);
                    }
                }
            }
            if is_sealed
                && !is_linear
                && all
                    .values()
                    .flatten()
                    .flatten()
                    .any(|m| self.is_must_consume_ty(&local, &m.ty))
            {
                self.error(
                    Code::E0625,
                    at,
                    "sealed sum containing a must-consume payload must be declared 'linear type sum'",
                );
            }
            active.remove(&adt.definition);
            return all;
        }
        let variants = self.sum_declaration(adt).unwrap_or_default();
        let mut all = BTreeMap::new();
        for variant in variants {
            match variant {
                syntax::Variant::Constructor {
                    name,
                    payload,
                    attrs,
                } => {
                    self.check_attr_specs(&local, attrs, Some("SumCase"));
                    let payload = payload.as_ref().map(|items| {
                        items
                            .iter()
                            .map(|(storage, ty)| {
                                let member = self.member(&mut local, storage, *ty);
                                if member.mode.variable {
                                    self.error(
                                        Code::E0356,
                                        self.ast(local.ctx.file).ty(*ty).span,
                                        "variant payload elements cannot be var",
                                    );
                                }
                                member
                            })
                            .collect()
                    });
                    self.merge_sum_variant(&mut all, name.value.clone(), payload, name.span);
                }
                syntax::Variant::Spread(ty) => {
                    let span = self.ast(local.ctx.file).ty(*ty).span;
                    match self.type_expr(&mut local, *ty) {
                        Ty::Adt(subset) if subset.kind == AdtKind::Sum && !subset.is_sealed() => {
                            for (name, payload) in self.sum_variant_shapes(&subset, active, span) {
                                self.merge_sum_variant(&mut all, name, payload, span);
                            }
                        }
                        Ty::Adt(subset) if subset.kind == AdtKind::Sum && subset.is_sealed() => {
                            self.error(Code::E0308, span, "a sealed sum cannot be spread");
                        }
                        Ty::Unknown | Ty::Param(_) => {}
                        _ => self.error(Code::E0306, span, "spread target must be a sum type"),
                    }
                }
            }
        }
        active.remove(&adt.definition);
        all
    }

    fn merge_sum_variant(
        &mut self,
        variants: &mut BTreeMap<String, Option<Vec<crate::Member>>>,
        name: String,
        payload: Option<Vec<crate::Member>>,
        span: Span,
    ) {
        match variants.entry(name) {
            std::collections::btree_map::Entry::Occupied(previous)
                if previous.get() != &payload =>
            {
                self.error(
                    Code::E0213,
                    span,
                    format!("conflicting payload for {}", previous.key()),
                );
            }
            std::collections::btree_map::Entry::Vacant(slot) => {
                slot.insert(payload);
            }
            _ => {}
        }
    }
}
