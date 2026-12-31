use std::{collections::HashSet, sync::Arc};

use lang_hir::{DefinitionId, Intrinsic};
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{self, Argument, Expr, Mode};

use crate::{
    Adt, AdtKind, GenericValue, Ty,
    check::{Checker, Env},
};

#[derive(Default)]
struct CloneProof {
    active: Vec<Arc<Adt>>,
    visited: HashSet<DefinitionId>,
    unresolved: bool,
}

impl Checker<'_> {
    pub(crate) fn primitive_type(
        &mut self,
        _env: &Env,
        name: &str,
        span: Span,
        callee: bool,
    ) -> Ty {
        match name {
            "bool" | "int" | "f64" | "str" | "bytes" | "never" | "Set" if !callee => {
                self.error(Code::E0319, span, "type value requires angle quotation");
                Ty::Unknown
            }
            _ => Ty::Unknown,
        }
    }

    pub(crate) fn check_derive_expr(
        &mut self,
        env: &mut Env,
        base: syntax::ExprId,
        draft: &syntax::Name,
        body: syntax::ExprId,
        expected: Option<&Ty>,
        span: Span,
    ) -> Ty {
        let base_ty = self.expr(env, base, expected);
        self.check_derive_root(env, &base_ty, span);
        let prev_defers = env.frame.active_defers.len();
        let prev_drafts = env.fn_ctx.draft_params.len();
        let mut body_env = env.clone();
        let draft_id = if draft.value != "_" {
            self.hir.def_by_name_span(draft.span)
        } else {
            None
        };
        if let Some(id) = draft_id {
            self.bindings.insert(id, base_ty.clone());
            self.types.insert(draft.span, base_ty.clone());
            self.locals.live.insert(id);
            self.locals.live_mode_defs.insert(id);
            self.locals.exclusive_mut_locals.insert(id);
            if !self.locals.captured_locals.contains(&id) {
                self.locals.confined_locals.insert(id);
            }
            let mut dbm = body_env.flow.refinements.dbm.clone();
            let draft_place = crate::solver::Place::local(id);
            if let Some(base_place) = self.resolve_place_in(env.ctx.file, base) {
                dbm.copy_place_subtree(&base_place, &draft_place);
            }
            let target = crate::solver::Atom::Len(draft_place.clone());
            self.constrain_len_expr(env.dbm_ctx(), &mut dbm, &target, base);
            body_env.flow.refinements.dbm = dbm;
            self.seed_type_invariants(&mut body_env, &draft_place, &base_ty);
            body_env
                .fn_ctx_mut()
                .draft_params
                .push((id, base_ty.clone()));
        }
        let body_ty = self.expr(&mut body_env, body, Some(&Ty::Unit));
        let body_span = self.ast(env.ctx.file).expr(body).span;
        if self.normalize(&body_ty) != Ty::Never {
            self.require(&body_env, body_span, &body_ty, &Ty::Unit);
        }
        if !body_env.flags.shadow && !body_env.flow.refinements.dbm.unsat {
            if let Some(inner_defers) = body_env.frame.active_defers.get(prev_defers..) {
                let inner_defers: Vec<_> = inner_defers.to_vec();
                for defer_expr in inner_defers.into_iter().rev() {
                    self.invalidate_loop_mutations(&mut body_env, defer_expr);
                }
            }
            if let Some(added) = body_env.fn_ctx.draft_params.get(prev_drafts..) {
                let added: Vec<_> = added.to_vec();
                self.verify_draft_param_invariants(&mut body_env, &added, body_span);
            }
        }
        body_env.frame.active_defers.truncate(prev_defers);
        body_env.fn_ctx_mut().draft_params.truncate(prev_drafts);
        if !env.flags.shadow {
            env.merge_effects_from(&body_env);
        }
        // A `derive` block is not a closure, so it may directly mutate outer `let mut` locals
        // or perform effects. Invalidate BOTH `dbm` and `options` precisely for mutated outer
        // places (plus `EffectOnly`/`AnyLive` escalation) instead of blanket `OpenStateCall`.
        let mut muts = crate::narrowing::invalidate::LoopMutations::default();
        self.collect_loop_mutations_detailed_in(env.ctx.file, body, &mut muts);
        self.invalidate_loop_mutations(env, body);
        for place in muts
            .mutated_places
            .iter()
            .chain(&muts.resized_places)
            .chain(&muts.indexed_places)
        {
            if draft_id != Some(place.root) {
                self.invalidate_option_place(env, place, span);
                if self.locals.shared_live.contains(&place.root) {
                    self.invalidate_live(
                        env,
                        Code::E0310,
                        span,
                        crate::NarrowDropCause::OverlappingWrite,
                    );
                }
            }
        }
        match muts.open_mut {
            crate::narrowing::invalidate::OpenMutation::None => {}
            crate::narrowing::invalidate::OpenMutation::EffectOnly => {
                let empty_defs = HashSet::new();
                let empty_places = HashSet::new();
                self.invalidate_live_effect_call(
                    env,
                    Code::E0310,
                    span,
                    crate::NarrowDropCause::OpenStateCall,
                    true,
                    &empty_defs,
                    &empty_places,
                );
            }
            crate::narrowing::invalidate::OpenMutation::AnyLive => {
                self.invalidate_live(
                    env,
                    Code::E0310,
                    span,
                    crate::NarrowDropCause::OpenStateCall,
                );
            }
        }
        base_ty
    }

    pub(crate) fn active_draft_ty(&self, env: &Env, expr: syntax::ExprId) -> Option<Ty> {
        if env.fn_ctx.draft_params.is_empty() {
            return None;
        }
        let ast = self.ast(env.ctx.file);
        let Expr::Path(path) = &ast.expr(expr).value else {
            return None;
        };
        let id = self.resolve(path.span)?;
        env.fn_ctx
            .draft_params
            .iter()
            .rev()
            .find(|(d, _)| *d == id)
            .map(|(_, ty)| ty.clone())
    }

    fn check_derive_root(&mut self, env: &Env, ty: &Ty, span: Span) {
        let mut ty = self.normalize(ty);
        if self.contains_opaque_ty(env, &ty, &mut HashSet::new()) {
            self.error(
                Code::E0536,
                span,
                "derive cannot operate on a type containing an opaque handle",
            );
            return;
        }
        if self.is_must_consume_ty(env, &ty) {
            self.error(
                Code::E0536,
                span,
                "derive cannot operate on a must-consume type",
            );
            return;
        }
        if self.is_composite_ty(env, &ty) == Some(false) {
            self.error(Code::E0536, span, "derive requires a composite snapshot");
            return;
        }
        let mut active: Vec<Arc<Adt>> = Vec::new();
        while let Ty::Adt(adt) = &ty {
            if self.has_type_invariants(adt.definition) {
                let can_recheck = self.is_fully_accessible_in(adt, env.ctx.scope)
                    && self.representation(env, adt).is_some();
                if !can_recheck {
                    self.error(
                        Code::E0536,
                        span,
                        "derive cannot mutate a sealed type with a static invariant",
                    );
                    return;
                }
            }
            if adt.kind != AdtKind::Nominal {
                break;
            }
            if active
                .iter()
                .rev()
                .find(|outer| outer.definition == adt.definition)
                .is_some_and(|outer| !crate::nested_type_argument(outer, adt))
            {
                break;
            }
            active.push(Arc::clone(adt));
            let Some(representation) = self.representation(env, adt) else {
                break;
            };
            ty = self.normalize(&representation);
        }
        if ty.is_primitive_value() || matches!(ty, Ty::Callable(_)) {
            self.error(
                Code::E0536,
                span,
                "derive requires a shared-object snapshot",
            );
        }
    }

    pub(crate) fn check_clone(&mut self, env: &Env, ty: &Ty, span: Span, can_defer: bool) {
        let mut proof = CloneProof::default();
        if self.nonclonable(env, ty, true, &mut proof) || proof.unresolved && !can_defer {
            self.error(Code::E0530, span, "clone requires a clonable shared object");
        } else if proof.unresolved {
            self.pending_clone_checks
                .push((env.clone(), ty.clone(), span));
        }
    }

    fn nonclonable(&mut self, env: &Env, ty: &Ty, root: bool, proof: &mut CloneProof) -> bool {
        let ty = self.normalize(ty);
        if root && (matches!(ty, Ty::Callable(_)) || self.is_non_writable_ty(env, &ty)) {
            return true;
        }
        match ty {
            Ty::TypeValue(_) | Ty::Entity(_) => true,
            Ty::Param(id) => {
                // A type match can select one type from the declared domain.
                if let Some(GenericValue::Type(ty)) = env.generics.values.get(&id)
                    && *ty != Ty::Param(id)
                {
                    return self.nonclonable(env, ty, root, proof);
                }
                env.generics.domains.get(&id).is_none_or(|domain| {
                    domain
                        .iter()
                        .any(|ty| self.nonclonable(env, ty, root, proof))
                })
            }
            Ty::Projection(..) | Ty::Computed(_) => true,
            Ty::Infer(_) => {
                proof.unresolved = true;
                false
            }
            Ty::Adt(adt) => {
                if adt.is_linear || self.is_opaque_def(adt.definition) {
                    return true;
                }
                if !root && adt.arguments.is_empty() && !proof.visited.insert(adt.definition) {
                    return false;
                }
                if proof
                    .active
                    .iter()
                    .rev()
                    .find(|outer| outer.definition == adt.definition)
                    .is_some_and(|outer| !crate::nested_type_argument(outer, &adt))
                {
                    return false;
                }
                proof.active.push(Arc::clone(&adt));
                let invalid = match adt.kind {
                    AdtKind::Sum => {
                        let variants = self.sum_variants(&adt);
                        if variants.is_empty()
                            && let Some(meta) = self.imported.type_meta.get(&adt.definition)
                        {
                            !meta.clonable
                        } else {
                            variants
                                .values()
                                .flatten()
                                .any(|ty| self.nonclonable(env, ty, false, proof))
                        }
                    }
                    AdtKind::Nominal => {
                        if let Some(ty) = self.representation(env, &adt) {
                            self.nonclonable(env, &ty, root, proof)
                        } else if let Some(meta) = self.imported.type_meta.get(&adt.definition) {
                            let root_bad =
                                root && matches!(meta.writable, Some(crate::WritableKind::No));
                            root_bad || !meta.clonable
                        } else {
                            false
                        }
                    }
                };
                proof.active.pop();
                invalid
            }
            Ty::Tuple(items) => items
                .iter()
                .any(|item| self.nonclonable(env, &item.ty, false, proof)),
            Ty::Record(_, true) => true,
            Ty::Record(fields, false) => fields
                .values()
                .any(|field| self.nonclonable(env, &field.ty, false, proof)),
            Ty::Array(item) => self.nonclonable(env, &item.ty, false, proof),
            Ty::Map(key, item) => {
                self.nonclonable(env, &key, false, proof)
                    || self.nonclonable(env, &item.ty, false, proof)
            }
            Ty::Set(elem) => self.nonclonable(env, &elem, false, proof),
            _ => false,
        }
    }

    pub(super) fn primitive_call(
        &mut self,
        env: &mut Env,
        intrinsic: Option<Intrinsic>,
        name: &str,
        args: &[Argument],
        expected: Option<&Ty>,
        span: Span,
    ) -> Ty {
        let context_arg = if intrinsic == Some(Intrinsic::Clone) {
            expected
        } else {
            None
        };
        let mut types = Vec::new();
        for arg in args {
            types.push(self.expr(env, arg.value, context_arg));
        }
        let first = types.first().cloned().unwrap_or(Ty::Unknown);
        let arity = match intrinsic {
            Some(Intrinsic::Len | Intrinsic::Clone | Intrinsic::Fields | Intrinsic::UnwindCtl) => {
                Some(1..=1)
            }
            _ => None,
        };
        if arity.is_some_and(|range| !range.contains(&args.len())) {
            self.error(
                Code::E0314,
                span,
                format!("invalid argument count for {name}"),
            );
        }
        match intrinsic {
            Some(Intrinsic::Len) => {
                if let Some(arg) = args.first() {
                    let arg_span = self.ast(env.ctx.file).expr(arg.value).span;
                    let ref_param = crate::Parameter {
                        label: None,
                        mode: Mode::Ref,
                        ty: first.clone(),
                        optional: false,
                        is_meta: false,
                    };
                    self.check_call_arg_mode(env, arg, &ref_param, arg_span);
                }
                let len_target = first.erased_base();
                let is_sys_buf = matches!(
                    &len_target,
                    Ty::Adt(adt) if self.hir.is_sys_buffer(adt.definition)
                );
                if !matches!(
                    &len_target,
                    Ty::Str
                        | Ty::Bytes
                        | Ty::Array(_)
                        | Ty::Map(..)
                        | Ty::Set(_)
                        | Ty::Unknown
                        | Ty::Param(_)
                ) && !is_sys_buf
                {
                    self.error(
                        Code::E0301,
                        span,
                        "len requires text, bytes, a collection, or a Sys::Buffer",
                    );
                }
                Ty::Int
            }
            Some(Intrinsic::Clone) => {
                if let Some(arg) = args.first() {
                    let arg_span = self.ast(env.ctx.file).expr(arg.value).span;
                    let ref_param = crate::Parameter {
                        label: None,
                        mode: Mode::Ref,
                        ty: first.clone(),
                        optional: false,
                        is_meta: false,
                    };
                    self.check_call_arg_mode(env, arg, &ref_param, arg_span);
                }
                self.check_clone(env, &first, span, true);
                first
            }
            Some(Intrinsic::UnwindCtl) => {
                if let Some(arg) = args.first() {
                    let arg_span = self.ast(env.ctx.file).expr(arg.value).span;
                    if arg.mode != Mode::Plain {
                        self.error(
                            Code::E0406,
                            arg_span,
                            "Ctl::unwind takes a plain Ctl<...> continuation without an access mode",
                        );
                    }
                    let norm = self.normalize(&first);
                    if !matches!(&norm, Ty::Adt(adt) if self.hir.is_ctl_type(adt.definition))
                        && !matches!(norm, Ty::Unknown | Ty::Infer(_))
                    {
                        self.error(
                            Code::E0301,
                            arg_span,
                            "Ctl::unwind requires a Ctl<fn(...) -> ...> continuation",
                        );
                    }
                }
                if !env.flags.shadow
                    && let Some(call) = self.extract_ctl_callable(&first)
                {
                    for label in &call.effects {
                        if label == "io"
                            || self
                                .effect_definition(label)
                                .is_some_and(|id| self.hir.effect_has_fn(id))
                        {
                            env.flow.effects.effects_seen.insert(label.clone());
                        }
                    }
                    env.flow
                        .effects
                        .effect_vars_seen
                        .extend(call.effect_vars.iter().copied());
                    env.flow.effects.direct_open_effects_seen |= call.open_effects;
                }
                self.invalidate_live(
                    env,
                    Code::E0310,
                    span,
                    crate::NarrowDropCause::OpenStateCall,
                );
                Ty::Unit
            }
            _ => Ty::Unknown,
        }
    }
}
