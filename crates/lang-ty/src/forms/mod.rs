mod instantiate;
mod predicates;
mod projection;
pub(super) mod proof_forms;
mod resolve;

use std::collections::HashSet;

use lang_hir::DefinitionId;
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{
    self, GenericArg, GenericParam, Mode, StateKind, Type, TypeDecl, TypeDefinition, TypeKind,
};

use super::{
    Callable, GenericValue, Parameter, Ty,
    check::{Checker, Env, Phase, path_name},
};

pub(crate) fn is_value_generic_param(param: &GenericParam) -> bool {
    param
        .name
        .value
        .starts_with(|c: char| c.is_ascii_lowercase() || c == '_')
}

pub(crate) fn partition_type_fn_params(
    params: &[GenericParam],
) -> (&[GenericParam], Option<&GenericParam>, &[GenericParam]) {
    let v = params
        .iter()
        .take_while(|p| is_value_generic_param(p))
        .count();
    if v == 0 {
        return (params, None, &[]);
    }
    let (value_params, type_params) = params.split_at(v);
    let Some((subject, trailing)) = value_params.split_first() else {
        return (type_params, None, &[]);
    };
    (type_params, Some(subject), trailing)
}

fn ty_mentions_any_param(ty: &Ty, params: &HashSet<DefinitionId>) -> bool {
    if params.is_empty() {
        return false;
    }
    crate::check::any_ty(
        ty,
        &mut |node| matches!(node, Ty::Param(id) if params.contains(id)),
    )
}

impl Checker<'_> {
    pub(super) fn nominal_fields(&self, env: &mut Env, declaration: &TypeDecl) {
        if declaration.kind != TypeKind::Alias
            && let TypeDefinition::Data(id) = declaration.definition
        {
            let ast = self.ast(env.ctx.file);
            let peeled = lang_hir::Program::peel_refined_ty(ast, id);
            let node = ast.ty(peeled);
            if matches!(node.value, Type::Record { .. }) {
                env.flags.nominal_fields = Some(node.span);
            }
        }
    }

    pub(super) fn validate_defaults(&mut self, env: &Env, parameters: &[GenericParam]) {
        let mut started = false;
        for (index, parameter) in parameters.iter().enumerate() {
            if let Some(default) = &parameter.default {
                started = true;
                let span = match default {
                    GenericArg::Type(ty) => self.ast(env.ctx.file).ty(*ty).span,
                    GenericArg::Value(expr) => self.ast(env.ctx.file).expr(*expr).span,
                    GenericArg::Mode(_) => continue,
                    GenericArg::Effect(_, span) | GenericArg::Angled { span, .. } => *span,
                };
                let refs: HashSet<_> = self.hir.references_within(span).map(|(_, id)| id).collect();
                if parameters
                    .iter()
                    .skip(index)
                    .filter_map(|param| self.resolve(param.name.span))
                    .any(|id| refs.contains(&id))
                {
                    self.error(
                        Code::E0320,
                        span,
                        "default refers to itself or a subsequent generic parameter",
                    );
                }
            } else if started {
                self.error(
                    Code::E0316,
                    parameter.name.span,
                    "required generic parameter follows a default",
                );
            }
        }
    }

    pub(super) fn check_pure_default(&mut self, env: &Env, expr: syntax::ExprId, expected: &Ty) {
        let mut local = env.clone();
        local.clear_effects_seen();
        self.expect(&mut local, expr, expected);
        if local.has_effects_seen() {
            self.error(
                Code::E0409,
                self.ast(env.ctx.file).expr(expr).span,
                "default must be pure",
            );
        }
    }

    pub(crate) fn resolve_domain_bound(
        &mut self,
        env: &mut Env,
        bound: &[syntax::TypeId],
    ) -> Option<Vec<Ty>> {
        if bound.is_empty() {
            return None;
        }
        let prev_open = env.flags.allow_open_record;
        let prev_domain = env.flags.allow_domain;
        env.flags.allow_open_record = true;
        env.flags.allow_domain = true;
        let mut flat = Vec::new();
        for &ty_id in bound {
            let ty = self.type_expr(env, ty_id);
            let norm = self.normalize(&ty);
            match norm {
                Ty::Domain(members) => {
                    for m in members {
                        if !matches!(m, Ty::Never) && !flat.contains(&m) {
                            flat.push(m);
                        }
                    }
                }
                Ty::Never => {}
                other => {
                    if !flat.contains(&other) {
                        flat.push(other);
                    }
                }
            }
        }
        env.flags.allow_open_record = prev_open;
        env.flags.allow_domain = prev_domain;
        Some(flat)
    }

    pub(crate) fn check_domain_bound(
        &mut self,
        caller: &Env,
        local: &mut Env,
        param: &GenericParam,
        actual: &Ty,
        span: Span,
    ) {
        let Some(domain) = self.resolve_domain_bound(local, &param.bound) else {
            return;
        };
        if domain.iter().any(|ty| matches!(ty, Ty::Unknown)) {
            // Dependent bound (e.g. `To: NextState<From>`) where an earlier parameter is still
            // abstract `Ty::Param`. If `actual` is itself a dependent parameter, defer to concrete
            // specialization; otherwise universally check against every member of the abstract
            // parameter's finite domain.
            if let Ty::Param(actual_id) = actual
                && caller
                    .generics
                    .dependent_bounds
                    .iter()
                    .any(|(dep_id, _)| dep_id == actual_id)
            {
                return;
            }
            let abstract_deps: Vec<(DefinitionId, Vec<Ty>)> = local
                .generics
                .values
                .iter()
                .filter_map(|(&k, v)| match v {
                    GenericValue::Type(Ty::Param(cid)) => {
                        let dom = caller.generics.domains.get(cid)?;
                        (!dom.is_empty() && dom.len() <= 16).then(|| (k, dom.clone()))
                    }
                    _ => None,
                })
                .collect();
            if let [(dep_key, dep_members)] = abstract_deps.as_slice() {
                for member in dep_members {
                    let mut inst_local = local.clone();
                    inst_local
                        .generics_mut()
                        .values
                        .insert(*dep_key, GenericValue::Type(member.clone()));
                    if let Some(inst_dom) = self.resolve_domain_bound(&mut inst_local, &param.bound)
                        && !inst_dom.iter().any(|t| matches!(t, Ty::Unknown))
                        && !self.domain_allows(caller, &inst_dom, actual)
                    {
                        self.error(
                            Code::E0306,
                            span,
                            format!(
                                "{} does not satisfy the domain of {}",
                                actual.display(self.hir),
                                param.name.value
                            ),
                        );
                        return;
                    }
                }
            }
            return;
        }
        if !self.domain_allows(caller, &domain, actual) {
            self.error(
                Code::E0306,
                span,
                format!(
                    "{} does not satisfy the domain of {}",
                    actual.display(self.hir),
                    param.name.value
                ),
            );
        }
    }

    fn domain_allows(&mut self, caller: &Env, domain: &[Ty], actual: &Ty) -> bool {
        if domain.iter().any(|ty| {
            matches!(ty, Ty::TypeValue(None))
                || matches!(
                    ty,
                    Ty::Adt(adt)
                        if matches!(
                            self.hir.std_type(adt.definition),
                            Some(lang_hir::StdType::Slot | lang_hir::StdType::Access)
                        )
                )
        }) {
            return true;
        }
        match actual.erased_base() {
            Ty::Infer(_) | Ty::Unknown => true,
            Ty::Param(id) => caller
                .generics
                .domains
                .get(&id)
                .is_some_and(|actual_domain| {
                    actual_domain
                        .iter()
                        .all(|a| domain.iter().any(|ok| self.fits(caller, a, ok)))
                }),
            _ => domain.iter().any(|ok| self.fits(caller, actual, ok)),
        }
    }

    pub(super) fn generic_env(&mut self, env: &mut Env, params: &[GenericParam]) {
        // Pass 1: register non-value (type/mode) parameter domains first so leading
        // value parameters (Style A) may reference trailing type parameters.
        for param in params {
            if is_value_generic_param(param) {
                continue;
            }
            if let Some(id) = self.resolve(param.name.span)
                && !env.generics.values.contains_key(&id)
                && let Some(domain) = self.resolve_domain_bound(env, &param.bound)
            {
                if domain.iter().any(|ty| matches!(ty, Ty::Unknown)) {
                    env.generics_mut()
                        .dependent_bounds
                        .push((id, param.bound.clone()));
                    // Compute conservative union over earlier finite-domain parameters so
                    // downstream ADT bounds (e.g. `Conn<To>` where `To: NextState<From>`)
                    // know the upper bound of `To`.
                    let finite_prev: Vec<(DefinitionId, Vec<Ty>)> = env
                        .generics
                        .domains
                        .iter()
                        .filter(|(_, d)| !d.is_empty() && d.len() <= 16)
                        .map(|(&k, d)| (k, d.clone()))
                        .collect();
                    if let [(prev_id, prev_members)] = finite_prev.as_slice() {
                        let mut union = Vec::new();
                        let mut all_resolved = true;
                        for member in prev_members {
                            let mut probe = env.clone();
                            probe
                                .generics_mut()
                                .values
                                .insert(*prev_id, GenericValue::Type(member.clone()));
                            if let Some(sub) = self.resolve_domain_bound(&mut probe, &param.bound) {
                                if sub.iter().any(|t| matches!(t, Ty::Unknown)) {
                                    all_resolved = false;
                                    break;
                                }
                                for item in sub {
                                    if !union.contains(&item) {
                                        union.push(item);
                                    }
                                }
                            }
                        }
                        if all_resolved {
                            env.generics_mut().domains.insert(id, union);
                        }
                    }
                } else {
                    env.generics_mut().domains.insert(id, domain);
                }
            }
        }
        // Pass 2: resolve value parameter types (explicit `: Type` or omitted base type from leading `|> Proof`).
        let mut unresolved = Vec::new();
        for param in params {
            if !is_value_generic_param(param) {
                continue;
            }
            if !param.bound.is_empty() {
                let allow_dom =
                    env.flags.checking_type_template || env.ctx.phase == Phase::TypeEval;
                let base = self
                    .resolve_value_param_bound_ty(env, &param.bound, allow_dom)
                    .unwrap_or(Ty::Unknown);
                let (ty, _) = self.apply_type_pipe_guards(env, base, &param.guards);
                if let Some(id) = self.resolve(param.name.span) {
                    if allow_dom && let Ty::Domain(members) = self.normalize(&ty) {
                        env.generics_mut().domains.insert(id, members);
                        self.bindings.insert(id, Ty::Param(id));
                    } else {
                        self.bindings.insert(id, ty);
                    }
                }
            } else {
                unresolved.push(param);
            }
        }
        for param in unresolved {
            let ty = if let Some(guard) = param.guards.first() {
                if let Some(inferred) = self.value_generic_param_type(env, param) {
                    inferred
                } else {
                    self.error(
                        Code::E0344,
                        guard.span,
                        "first static proof does not uniquely determine the value parameter type; write the explicit type before '|>'",
                    );
                    Ty::Unknown
                }
            } else {
                self.error(
                    Code::E0544,
                    param.name.span,
                    "static value parameter needs a type or leading static proof",
                );
                Ty::Unknown
            };
            if let Some(id) = self.resolve(param.name.span) {
                self.bindings.insert(id, ty);
            }
        }
    }

    pub(super) fn state_clauses_from_obligations(
        &mut self,
        env: &mut Env,
        obligations: &syntax::Obligations,
    ) -> Vec<crate::StateClause> {
        let mut state = Vec::new();
        for clause in &obligations.state {
            let parsed = match clause.kind {
                StateKind::Share => crate::StateClause::Share,
                StateKind::Capture => crate::StateClause::Capture,
                StateKind::Environment => {
                    if clause.bindings.is_empty() {
                        crate::StateClause::Up
                    } else if let [(storage, path)] = clause.bindings.as_slice()
                        && path.segments.is_empty()
                    {
                        let m = self.member_mode(env, storage);
                        if !m.variable && m.mode == Mode::Ref {
                            crate::StateClause::UpRef
                        } else {
                            crate::StateClause::Up
                        }
                    } else {
                        let bindings = clause
                            .bindings
                            .iter()
                            .map(|(storage, path)| crate::StateBinding {
                                mode: self.member_mode(env, storage),
                                name: path_name(path),
                            })
                            .collect();
                        crate::StateClause::UpBindings(bindings)
                    }
                }
                StateKind::Return => {
                    let bindings = clause
                        .bindings
                        .iter()
                        .map(|(storage, path)| crate::StateBinding {
                            mode: self.member_mode(env, storage),
                            name: path_name(path),
                        })
                        .collect();
                    crate::StateClause::Return(bindings)
                }
                StateKind::NoUp => crate::StateClause::NoUp,
                StateKind::Detach => {
                    if clause.bindings.is_empty() {
                        crate::StateClause::Detach
                    } else if let [(storage, path)] = clause.bindings.as_slice()
                        && path.segments.is_empty()
                        && storage.mode == Mode::Mut
                    {
                        crate::StateClause::DetachMut
                    } else {
                        let bindings = clause
                            .bindings
                            .iter()
                            .map(|(storage, path)| crate::StateBinding {
                                mode: self.member_mode(env, storage),
                                name: path_name(path),
                            })
                            .collect();
                        crate::StateClause::DetachBindings(bindings)
                    }
                }
            };
            state.push(parsed);
        }
        state
    }

    pub(super) fn callable(
        &mut self,
        env: &mut Env,
        signature: &syntax::Signature,
        named: bool,
    ) -> Callable {
        let allow_detach_mut = std::mem::replace(&mut env.flags.allow_detach_mut, false);
        // Read the complete signature before deciding which mode parameters
        // are in scope for a nested callable type.
        // 2-pass parameter resolution so proof-guarded parameters (e.g., `k |> In<m>` or
        // `i |> InBounds<xs>`) can reference sibling parameters even when declared earlier.
        let enclosing = env.flags.mode_scope.take();
        let mut resolved_tys: Vec<Option<Ty>> = vec![None; signature.params.len()];
        let mut saved_bindings: Vec<(DefinitionId, Option<Ty>)> = Vec::new();
        for param in &signature.params {
            if param.is_meta {
                self.declare_meta_key(env, param);
            }
        }
        for (idx, param) in signature.params.iter().enumerate() {
            if let Some(ty_id) = param.ty {
                if param.name.is_some() {
                    self.reject_colon_refinement(env, ty_id);
                }
                let prev_open = env.flags.allow_open_record;
                let prev_detach_mut = env.flags.allow_detach_mut;
                env.flags.allow_open_record = named;
                env.flags.allow_detach_mut = named;
                let base_resolved = self.type_expr(env, ty_id);
                let (mut resolved, consumed) =
                    self.apply_type_pipe_guards(env, base_resolved, &param.guards);
                if !named && matches!(param.mode, Mode::Mut | Mode::Shared) {
                    for guard in param.guards.get(consumed..).unwrap_or(&[]) {
                        if let Some(tf_id) = self.hir.resolve_static_proof_guard(guard) {
                            let angle_args = guard
                                .segments
                                .last()
                                .map(|s| s.arguments.as_slice())
                                .unwrap_or(&[]);
                            let value_args = self
                                .extract_static_proof_angle_args(env.ctx.file, tf_id, angle_args)
                                .unwrap_or_default();
                            resolved = Ty::with_refinement(
                                resolved,
                                crate::TypeRefinement::NamedGuard {
                                    tf_id,
                                    file: env.ctx.file,
                                    value_args,
                                    span: guard.span,
                                },
                            );
                        }
                    }
                }
                env.flags.allow_open_record = prev_open;
                env.flags.allow_detach_mut = prev_detach_mut;
                if let Some(name) = &param.name
                    && let Some(pid) = self.resolve(name.span)
                {
                    let prev = self.bindings.insert(pid, resolved.clone());
                    saved_bindings.push((pid, prev));
                }
                if let Some(slot) = resolved_tys.get_mut(idx) {
                    *slot = Some(resolved);
                }
            }
        }
        for (idx, param) in signature.params.iter().enumerate() {
            if resolved_tys.get(idx).and_then(Option::as_ref).is_some() {
                continue;
            }
            let resolved = if let Some(guard) = param.guards.first() {
                self.guard_parameter(env, guard)
            } else {
                if named && let Some(name) = &param.name {
                    self.error(
                        Code::E0544,
                        name.span,
                        "named parameter needs a type or a first guard",
                    );
                }
                self.fresh()
            };
            if let Some(name) = &param.name
                && let Some(pid) = self.resolve(name.span)
            {
                let prev = self.bindings.insert(pid, resolved.clone());
                saved_bindings.push((pid, prev));
            }
            if let Some(slot) = resolved_tys.get_mut(idx) {
                *slot = Some(resolved);
            }
        }
        let result_span = signature.result.map_or_else(
            || {
                signature
                    .guards
                    .first()
                    .map_or(signature.arrow_span, |g| g.span)
            },
            |ty| self.ast(env.ctx.file).ty(ty).span,
        );
        let params: Vec<_> = signature
            .params
            .iter()
            .zip(resolved_tys)
            .map(|(param, ty_opt)| {
                let ty = ty_opt.unwrap_or(Ty::Unknown);
                if param.is_meta {
                    self.declare_meta_key(env, param);
                }
                let is_no_borrow = self.is_no_borrow_ty(env, &ty);
                let is_linear_root = self.is_linear_root_ty(env, &ty);
                let is_user_linear = is_linear_root && !is_no_borrow;
                let is_let_type = matches!(
                    param.mode,
                    Mode::Mut | Mode::Shared | Mode::New | Mode::Via
                ) && self.is_let_type_ty(env, &ty);
                if matches!(param.mode, Mode::Ref | Mode::Mut | Mode::Shared)
                    && (is_no_borrow
                        || (is_user_linear && param.mode == Mode::Shared)
                        || (!is_user_linear && self.is_value_ty(env, &ty))
                        || (is_let_type && matches!(param.mode, Mode::Mut | Mode::Shared)))
                {
                    let span = param.name.as_ref().map_or(result_span, |name| name.span);
                    self.error(
                        Code::E0401,
                        span,
                        if is_no_borrow {
                            "non-borrowable linear type cannot carry an access mode"
                        } else if is_user_linear {
                            "linear type cannot carry shared ^mut access"
                        } else if is_let_type {
                            "let type parameter cannot carry mutable or shared ^mut access"
                        } else {
                            "value-type parameter cannot carry live access"
                        },
                    );
                }
                if param.mode == Mode::New && (is_linear_root || is_let_type) {
                    let span = param.name.as_ref().map_or(result_span, |name| name.span);
                    self.error(
                        Code::E0411,
                        span,
                        if is_no_borrow {
                            "non-borrowable linear type does not use new mode"
                        } else if is_let_type {
                            "let type does not use new mode"
                        } else {
                            "linear type does not use new mode"
                        },
                    );
                }
                if param.mode == Mode::Via
                    && (self.is_value_only_ty(env, &ty) || is_linear_root || is_let_type)
                {
                    let span = param.name.as_ref().map_or_else(
                        || {
                            param
                                .ty
                                .map_or(result_span, |ty| self.ast(env.ctx.file).ty(ty).span)
                        },
                        |name| name.span,
                    );
                    self.error(
                        Code::E0550,
                        span,
                        if is_no_borrow {
                            "via is invalid on a non-borrowable linear parameter"
                        } else if is_user_linear {
                            "via is invalid on a linear parameter"
                        } else if is_let_type {
                            "via is invalid on a let type parameter"
                        } else {
                            "via is redundant on a value-type parameter"
                        },
                    );
                }
                if named && ty.contains_type_fn() && env.ctx.phase != Phase::TypeEval {
                    let span = param.name.as_ref().map_or(result_span, |name| name.span);
                    self.error(
                        Code::E0810,
                        span,
                        "type function type 'type(...) -> ...' is only valid in the static type layer",
                    );
                }
                if named
                    && !param.is_meta
                    && env.ctx.phase == Phase::Runtime
                    && ty.contains_type_value()
                {
                    let span = param.name.as_ref().map_or(result_span, |name| name.span);
                    self.error(
                        Code::E0816,
                        span,
                        "runtime parameter cannot contain a type value",
                    );
                }
                if param.default.is_some()
                    && matches!(param.mode, Mode::Mut | Mode::Shared | Mode::New | Mode::Via)
                {
                    let span = param.name.as_ref().map_or(result_span, |name| name.span);
                    self.error(
                        Code::E0404,
                        span,
                        "a writable, new, or mode-inferred parameter cannot have a default",
                    );
                }
                Parameter {
                    label: param
                        .name
                        .as_ref()
                        .map(|name| name.value.clone())
                        .filter(|name| name != "_"),
                    mode: param.mode,
                    ty,
                    optional: param.default.is_some(),
                    is_meta: param.is_meta,
                }
            })
            .collect();
        let (result, ret_consumed) = match signature.result {
            Some(ty) => {
                let base = self.type_expr(env, ty);
                self.apply_type_pipe_guards(env, base, &signature.guards)
            }
            None => (
                if let Some(guard) = signature.guards.first() {
                    self.guard_return(env, guard)
                } else {
                    self.error(
                        Code::E0544,
                        signature.arrow_span,
                        "return type requires a type or leading static proof",
                    );
                    Ty::Unknown
                },
                0,
            ),
        };
        if !named {
            let result_norm = self.normalize(&result);
            let check_subject = if let Ty::Adt(adt) = &result_norm
                && (result_norm.is_option(self.hir) || result_norm.is_result(self.hir))
                && let Some(crate::GenericValue::Type(inner)) = adt.arguments.first()
            {
                inner.clone()
            } else {
                result_norm
            };
            for guard in signature.guards.get(ret_consumed..).unwrap_or(&[]) {
                self.check_guard(env, guard, &check_subject);
            }
            for wp in &signature.where_proofs {
                self.check_where_proof_item(env, wp);
            }
            self.validate_implicit_indices(env, env.ctx.file, signature);
        }
        let (preconditions, postconditions) =
            self.export_signature_proofs(env.ctx.file, signature, &result);
        for (pid, prev) in saved_bindings.into_iter().rev() {
            if let Some(old) = prev {
                self.bindings.insert(pid, old);
            } else {
                self.bindings.remove(&pid);
            }
        }
        env.flags.mode_scope = enclosing;
        let allow_explicit_behaviors = named && env.ctx.phase == Phase::Runtime;
        let (effect_row, explicit_behavior_spans, _) = self.expand_effect_paths_recording(
            env,
            &signature.obligations.effects,
            false,
            allow_explicit_behaviors,
        );
        let (forbid_row, forbid_behavior_spans, forbid_all_span) =
            self.expand_effect_paths(env, &signature.obligations.forbids, true, true);
        let effects = effect_row.concrete;
        let effect_vars = effect_row.vars;
        let effect_infers = effect_row.infers;
        let explicit_behaviors: Vec<_> = explicit_behavior_spans
            .into_iter()
            .map(|(b, _)| b)
            .collect();
        let forbid_behaviors: Vec<_> = forbid_behavior_spans.into_iter().map(|(b, _)| b).collect();
        let forbid_effects = forbid_row.concrete;
        let forbid_all_effects = forbid_all_span.is_some();
        let state = self.state_clauses_from_obligations(env, &signature.obligations);
        let has_detach = state.contains(&crate::StateClause::Detach);
        let has_detach_mut = state.contains(&crate::StateClause::DetachMut);
        let has_live = signature.obligations.open_state
            || state.iter().any(|s| {
                matches!(
                    s,
                    crate::StateClause::Share
                        | crate::StateClause::Capture
                        | crate::StateClause::Up
                        | crate::StateClause::UpRef
                        | crate::StateClause::UpBindings(_)
                )
            });
        for clause in &signature.obligations.state {
            match clause.kind {
                StateKind::NoUp => {
                    if has_live || has_detach || has_detach_mut {
                        self.error(
                            Code::E0538,
                            clause.span,
                            "'&no(up)' cannot be combined with '&up', '&capture', '&^mut', '&detach', or open '&'",
                        );
                    }
                }
                StateKind::Detach => {
                    let is_mut = matches!(
                        clause.bindings.as_slice(),
                        [(storage, path)] if path.segments.is_empty() && storage.mode == Mode::Mut
                    );
                    if is_mut {
                        if named || !allow_detach_mut {
                            self.error(
                                Code::E0538,
                                clause.span,
                                "'&detach(mut)' is only allowed on direct callable parameters of a function",
                            );
                        }
                        if has_live || has_detach {
                            self.error(
                                Code::E0538,
                                clause.span,
                                "'&detach(mut)' cannot be combined with '&up', '&capture', '&^mut', '&detach', or open '&'",
                            );
                        }
                    } else if clause.bindings.is_empty() {
                        if has_live {
                            self.error(
                                Code::E0538,
                                clause.span,
                                "'&detach' cannot be combined with '&up', '&capture', '&^mut', or open '&'",
                            );
                        }
                    } else if !named {
                        self.error(
                            Code::E0538,
                            clause.span,
                            "'&detach(param)' is only allowed on named function signatures",
                        );
                    } else {
                        for (_, path) in &clause.bindings {
                            let pname = path_name(path);
                            if !signature
                                .params
                                .iter()
                                .any(|p| p.name.as_ref().is_some_and(|n| n.value == pname))
                            {
                                self.error(
                                    Code::E0538,
                                    path.span,
                                    format!("'&detach({pname})' does not name a parameter of this function"),
                                );
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        if matches!(signature.result_mode, Mode::New | Mode::Ref | Mode::Shared)
            && self.is_linear_root_ty(env, &result)
        {
            self.error(
                Code::E0546,
                result_span,
                "linear type cannot carry a return access mode",
            );
        } else if matches!(signature.result_mode, Mode::New | Mode::Shared)
            && self.is_let_type_ty(env, &result)
        {
            self.error(
                Code::E0546,
                result_span,
                "let type cannot carry a new or ^mut return mode",
            );
        }
        let open_effects = signature.obligations.open_effects || effect_row.open;
        if forbid_all_effects && open_effects {
            self.error(
                Code::E0628,
                forbid_all_span.unwrap_or(signature.arrow_span),
                "conflicting '@no(all)' with open effect clause",
            );
        }
        let callable = Callable {
            parameters: params,
            result,
            result_mode: signature.result_mode,
            effects,
            effect_vars,
            effect_infers,
            open_effects,
            forbid_behaviors,
            forbid_effects,
            forbid_all_effects,
            explicit_behaviors,
            state,
            open_state: signature.obligations.open_state,
            preconditions,
            postconditions,
        };
        if let Some(enclosing) = enclosing {
            let template = callable.has_via_inputs() || enclosing && !named;
            if signature.result_mode == Mode::Infer && !template {
                self.error(
                    Code::E0412,
                    result_span,
                    "infer requires a via input in scope",
                );
            }
            for (syntax, param) in signature.params.iter().zip(&callable.parameters) {
                let span = syntax
                    .ty
                    .map_or(result_span, |ty| self.ast(env.ctx.file).ty(ty).span);
                self.check_nested_callable_modes(&param.ty, template, span);
            }
            self.check_nested_callable_modes(&callable.result, template, result_span);
        }
        callable
    }

    fn check_nested_callable_modes(&mut self, ty: &Ty, enclosing: bool, span: Span) {
        crate::check::visit_ty(ty, &mut |ty| {
            let Ty::Callable(callable) = ty else {
                return true;
            };
            let template = enclosing || callable.has_via_inputs();
            if callable.result_mode == Mode::Infer && !template {
                self.error(Code::E0412, span, "infer requires a via input in scope");
            }
            for param in &callable.parameters {
                self.check_nested_callable_modes(&param.ty, template, span);
            }
            self.check_nested_callable_modes(&callable.result, template, span);
            false
        });
    }
}
