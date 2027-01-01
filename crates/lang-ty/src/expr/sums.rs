use std::{
    collections::{BTreeMap, HashSet},
    sync::Arc,
};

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
        self.any_included_sum(env, &target, &mut HashSet::new(), &mut |candidate| {
            actual.definition == candidate.definition && actual.arguments == candidate.arguments
        })
    }

    /// A subset pattern tests membership only. Moving a value into its
    /// containing sum must also preserve the original consumption obligation,
    /// including an implicit transfer from a failing propagation.
    pub(crate) fn can_widen_sum(&mut self, env: &Env, source: &Ty, target: &Ty) -> bool {
        (self.sum_subset(env, source, target)
            || matches!(target, Ty::Adt(parent) if self.infer_sum_subset(env,source,parent)))
            && (!self.is_must_consume_ty(env, source) || self.is_must_consume_ty(env, target))
    }

    /// A payload-free constructor may leave type arguments unknown. Infer
    /// those only if all paths through the target agree on one instantiation.
    fn infer_sum_subset(&mut self, env: &Env, source: &Ty, target: &Arc<Adt>) -> bool {
        let Ty::Adt(actual) = source else {
            return false;
        };
        if !self.contains_infer(source) {
            return false;
        }
        let mut found = None;
        let ambiguous = self.any_included_sum(env, target, &mut HashSet::new(), &mut |candidate| {
            if actual.definition == candidate.definition {
                if let Some(previous) = &found {
                    return previous != candidate;
                }
                found = Some(Arc::clone(candidate));
            }
            false
        });
        !ambiguous && found.is_some_and(|candidate| self.equiv(env, source, &Ty::Adt(candidate)))
    }

    fn any_included_sum(
        &mut self,
        env: &Env,
        target: &Arc<Adt>,
        active: &mut HashSet<DefinitionId>,
        predicate: &mut impl FnMut(&Arc<Adt>) -> bool,
    ) -> bool {
        if target.kind != AdtKind::Sum {
            return false;
        }
        if predicate(target) {
            return true;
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
                self.any_included_sum(env, &subset, active, predicate)
            })
        });
        active.remove(&target.definition);
        includes
    }

    pub(super) fn has_sum_spread(&self, ty: &Ty) -> bool {
        matches!(ty.base_ty(), Ty::Adt(adt) if adt.kind == AdtKind::Sum
            && self.sum_declaration(adt).is_some_and(|variants|
                variants.iter().any(|variant| matches!(variant, syntax::Variant::Spread(_)))))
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
        if !is_dependent || !crate::check::Checker::has_concrete_args(&adt.arguments) {
            if !self
                .adts
                .sum_variant_member_modes
                .contains_key(&adt.definition)
            {
                self.adts
                    .sum_variant_member_modes
                    .insert(adt.definition, modes);
            }
        } else {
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
        let is_gadt = self.adts.gadt_sums.contains(&adt.definition)
            || variants.iter().any(|v| {
                matches!(
                    v,
                    syntax::Variant::Constructor {
                        result: Some(_),
                        ..
                    }
                )
            });
        let decl_param_ids: Vec<DefinitionId> = if is_gadt
            && let Some(stmt) = def.stmt
            && let StmtKind::Type(decl) = &self.ast(local.ctx.file).stmt(stmt).value.kind
        {
            decl.type_params()
                .iter()
                .filter_map(|p| self.resolve(p.name.span))
                .collect()
        } else {
            Vec::new()
        };
        let mut all = BTreeMap::new();
        for variant in variants {
            match variant {
                syntax::Variant::Constructor {
                    name,
                    payload,
                    result,
                    attrs,
                } => {
                    let mut variant_env_storage;
                    let variant_env = if is_gadt {
                        let v_indices = self.gadt_variant_indices_for(
                            adt.definition,
                            &name.value,
                            *result,
                            &decl_param_ids,
                        );
                        let Some(unified) = crate::program::unify_gadt_variant(
                            &decl_param_ids,
                            &v_indices,
                            &adt.arguments,
                            None,
                        ) else {
                            continue;
                        };
                        variant_env_storage = Env::new(def.name.span.file, def.scope);
                        variant_env_storage.generics_mut().values = unified.decl_subst;
                        &mut variant_env_storage
                    } else {
                        &mut local
                    };
                    self.check_attr_specs(variant_env, attrs, Some("SumCase"));
                    let payload = payload.as_ref().map(|items| {
                        items
                            .iter()
                            .map(|(storage, ty)| {
                                let member = self.member(variant_env, storage, *ty);
                                if member.ty.contains_fragment() {
                                    self.error(
                                        Code::E0816,
                                        self.ast(variant_env.ctx.file).ty(*ty).span,
                                        "a sum payload cannot store a code fragment",
                                    );
                                }
                                if member.mode.variable {
                                    self.error(
                                        Code::E0356,
                                        self.ast(variant_env.ctx.file).ty(*ty).span,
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
                        Ty::Adt(subset)
                            if subset.kind == AdtKind::Sum
                                && self.adts.gadt_sums.contains(&subset.definition) =>
                        {
                            self.error(Code::E0366, span, "GADT sum cannot be spread");
                        }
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

    pub(crate) fn gadt_variant_indices_for(
        &mut self,
        sum_id: DefinitionId,
        variant_name: &str,
        result: Option<syntax::TypeId>,
        decl_param_ids: &[DefinitionId],
    ) -> Vec<crate::GenericValue> {
        if let Some(cached) = self
            .adts
            .sum_variant_indices
            .get(&sum_id)
            .and_then(|m| m.get(variant_name))
        {
            return cached.clone();
        }
        let default_args: Vec<crate::GenericValue> = decl_param_ids
            .iter()
            .map(|&pid| crate::GenericValue::Type(Ty::Param(pid)))
            .collect();
        let Some(res_ty_id) = result else {
            return default_args;
        };
        let def = self.hir.definition(sum_id);
        let Some(stmt) = def.stmt else {
            return default_args;
        };
        let StmtKind::Type(decl) = &self.ast(def.name.span.file).stmt(stmt).value.kind else {
            return default_args;
        };
        let syntax::Type::Named(path) = &self.ast(def.name.span.file).ty(res_ty_id).value else {
            return default_args;
        };
        if self.resolve(path.span) != Some(sum_id) {
            return default_args;
        }
        let last_args = path
            .segments
            .last()
            .map_or(&[][..], |s| s.arguments.as_slice());
        let mut check_env = Env::new(def.name.span.file, def.scope);
        check_env.flags.shadow = true;
        self.generic_env(&mut check_env, &decl.generics);
        let (resolved_args, _) =
            self.type_arguments(&mut check_env, sum_id, &decl.generics, last_args, path.span);
        resolved_args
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
                    Code::E0210,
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
