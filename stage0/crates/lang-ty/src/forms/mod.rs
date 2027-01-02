mod computed;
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
                    GenericArg::Mode(_) if !parameter.is_effect => continue,
                    GenericArg::Mode(_) => parameter.name.span,
                    GenericArg::Effect(_, span) => *span,
                };
                if parameter.is_effect != matches!(default, GenericArg::Effect(..)) {
                    let message = if parameter.is_effect {
                        "effect row default requires '@Eff' or '@'"
                    } else {
                        "only an effect parameter can default to an effect row"
                    };
                    self.error(Code::E0306, span, message);
                    continue;
                }
                if let GenericArg::Effect(paths, _) = default {
                    self.effect_row_from_paths(&mut env.clone(), paths);
                }
                let refs: HashSet<_> = self.hir.references_within(span).map(|(_, id)| id).collect();
                if parameters
                    .iter()
                    .skip(index)
                    .filter_map(|param| self.resolve(param.name.span))
                    .any(|id| refs.contains(&id))
                {
                    self.error(
                        Code::E0316,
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
        let mut had_domain = false;
        for &ty_id in bound {
            let effective_id = match &self.ast(env.ctx.file).ty(ty_id).value {
                Type::Refined(Some(base), _) => *base,
                Type::Refined(None, _) => continue,
                _ => ty_id,
            };
            had_domain = true;
            let ty = self.type_expr(env, effective_id);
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
        had_domain.then_some(flat)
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
            Ty::Infer(id) if self.is_float_infer(id) => {
                let float_members: Vec<Ty> = domain
                    .iter()
                    .filter(|ok| matches!(self.normalize(ok).erased_base(), Ty::F32 | Ty::F64))
                    .cloned()
                    .collect();
                if float_members.len() == 1
                    && let Some(only) = float_members.first()
                {
                    let base = self.normalize(only).erased_base();
                    self.bind_variable(id, &base);
                }
                !float_members.is_empty()
            }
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
            {
                let param_guards: Vec<syntax::Path> = self
                    .ast(param.name.span.file)
                    .generic_param_named_guards(param)
                    .into_iter()
                    .cloned()
                    .collect();
                for guard_path in &param_guards {
                    let is_unary = guard_path
                        .segments
                        .last()
                        .is_some_and(|seg| seg.arguments.is_empty());
                    if is_unary && let Some(gdef) = self.resolve(guard_path.span) {
                        let list = env.generics_mut().assumed_guards.entry(id).or_default();
                        if !list.contains(&gdef) {
                            list.push(gdef);
                        }
                    }
                }
                if let Some(domain) = self.resolve_domain_bound(env, &param.bound) {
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
                                if let Some(sub) =
                                    self.resolve_domain_bound(&mut probe, &param.bound)
                                {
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
        }
        // Pass 2: resolve value parameter types (explicit `: Type` or omitted base type from leading `|> Proof`).
        for param in params {
            if !is_value_generic_param(param) {
                continue;
            }
            let ty = if !param.bound.is_empty() {
                let allow_dom =
                    env.flags.checking_type_template || env.ctx.phase == Phase::TypeEval;
                self.resolve_value_param_bound_ty(env, &param.bound, allow_dom)
                    .unwrap_or(Ty::Unknown)
            } else {
                self.error(
                    Code::E0544,
                    param.name.span,
                    "static value parameter needs a type or leading static proof",
                );
                Ty::Unknown
            };
            if let Some(id) = self.resolve(param.name.span) {
                let allow_dom =
                    env.flags.checking_type_template || env.ctx.phase == Phase::TypeEval;
                if allow_dom && let Ty::Domain(members) = self.normalize(&ty) {
                    env.generics_mut().domains.insert(id, members);
                    self.bindings.insert(id, Ty::Param(id));
                } else {
                    self.bindings.insert(id, ty);
                }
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
                StateKind::Environment => {
                    if clause.bindings.is_empty() {
                        crate::StateClause::Up
                    } else if let [(storage, path)] = clause.bindings.as_slice()
                        && path.segments.is_empty()
                    {
                        let m = self.member_mode(env, storage);
                        match m.mode {
                            Mode::Ref if !m.variable => crate::StateClause::UpRef,
                            Mode::Mut if !m.variable => crate::StateClause::UpMut,
                            _ => crate::StateClause::Up,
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
                StateKind::NoUp => crate::StateClause::NoUp,
                StateKind::Env => crate::StateClause::Env,
                StateKind::Detach => {
                    if clause.bindings.is_empty() {
                        crate::StateClause::Detach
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
        // Read the complete signature before deciding which mode parameters
        // are in scope for a nested callable type.
        // 3-pass parameter resolution so proof-guarded parameters (e.g., `k |> In<m>` or
        // `i: int |> InBounds<xs>`) can reference sibling parameters even when declared earlier.
        let enclosing = env.flags.mode_scope.take();
        let mut resolved_tys: Vec<Option<Ty>> = vec![None; signature.params.len()];
        let mut deferred_refined: Vec<(usize, syntax::TypeId, Ty)> = Vec::new();
        let mut saved_bindings: Vec<(DefinitionId, Option<Ty>)> = Vec::new();
        let mut bind_param = |this: &mut Self, param: &syntax::Parameter, ty: &Ty| {
            if let Some(name) = &param.name
                && let Some(pid) = this.resolve(name.span)
            {
                let prev = this.bindings.insert(pid, ty.clone());
                if !saved_bindings.iter().any(|(id, _)| *id == pid) {
                    saved_bindings.push((pid, prev));
                }
            }
        };
        for param in &signature.params {
            if param.is_meta
                || (named && env.ctx.phase != Phase::Runtime && param.mode == Mode::Plain)
            {
                self.declare_meta_key(env, param);
            }
        }
        // Pass 1: resolve unrefined types and base types of `Type::Refined(Some(base), _)`.
        for (idx, param) in signature.params.iter().enumerate() {
            if let Some(ty_id) = param.ty {
                if param.name.is_some() {
                    self.reject_colon_refinement(env, ty_id);
                }
                let prev_open = env.flags.allow_open_record;
                env.flags.allow_open_record = named;
                let kind = self.ast(env.ctx.file).ty(ty_id).value.clone();
                match kind {
                    Type::Refined(Some(base_id), _) => {
                        let base_resolved = self.type_expr(env, base_id);
                        bind_param(self, param, &base_resolved);
                        deferred_refined.push((idx, ty_id, base_resolved));
                    }
                    Type::Refined(None, _) => {}
                    _ => {
                        let resolved = self.type_expr(env, ty_id);
                        bind_param(self, param, &resolved);
                        if let Some(slot) = resolved_tys.get_mut(idx) {
                            *slot = Some(resolved);
                        }
                    }
                }
                env.flags.allow_open_record = prev_open;
            }
        }
        // Pass 2: finish `Type::Refined(Some(base), preds)` now that all sibling base types are bound.
        for (idx, ty_id, base_resolved) in deferred_refined {
            let Some(param) = signature.params.get(idx) else {
                continue;
            };
            let prev_open = env.flags.allow_open_record;
            env.flags.allow_open_record = named;
            let resolved = self.resolve_refined_type_with_base(env, ty_id, base_resolved);
            env.flags.allow_open_record = prev_open;
            bind_param(self, param, &resolved);
            if let Some(slot) = resolved_tys.get_mut(idx) {
                *slot = Some(resolved);
            }
        }
        // Pass 3: resolve guard-only `Type::Refined(None, preds)` and unannotated closure params.
        for (idx, param) in signature.params.iter().enumerate() {
            if resolved_tys.get(idx).and_then(Option::as_ref).is_some() {
                continue;
            }
            let resolved = if let Some(ty_id) = param.ty {
                let prev_open = env.flags.allow_open_record;
                env.flags.allow_open_record = named;
                let res = self.type_expr(env, ty_id);
                env.flags.allow_open_record = prev_open;
                res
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
            bind_param(self, param, &resolved);
            if let Some(slot) = resolved_tys.get_mut(idx) {
                *slot = Some(resolved);
            }
        }
        let result_span = signature.result.map_or(signature.arrow_span, |ty| {
            self.ast(env.ctx.file).ty(ty).span
        });
        let params: Vec<_> = signature
            .params
            .iter()
            .zip(resolved_tys)
            .map(|(param, ty_opt)| {
                let ty = ty_opt.unwrap_or(Ty::Unknown);
                if param.is_meta
                    || (named && env.ctx.phase != Phase::Runtime && param.mode == Mode::Plain)
                {
                    self.declare_meta_key(env, param);
                }
                let is_no_borrow = self.is_no_borrow_ty(env, &ty);
                let is_linear_root = self.is_linear_root_ty(env, &ty);
                let is_user_linear = is_linear_root && !is_no_borrow;
                let is_non_writable = self.is_non_writable_ty(env, &ty);
                let is_borrowable_must_consume =
                    param.mode == Mode::Ref && self.is_must_consume_ty(env, &ty) && !is_no_borrow;
                if matches!(param.mode, Mode::Ref | Mode::Mut | Mode::Shared)
                    && (is_no_borrow
                        || (is_user_linear && param.mode == Mode::Shared)
                        || (!is_user_linear && !is_borrowable_must_consume && is_non_writable))
                {
                    let span = param.name.as_ref().map_or(result_span, |name| name.span);
                    self.error(
                        if is_no_borrow || is_user_linear {
                            Code::E0553
                        } else {
                            Code::E0401
                        },
                        span,
                        if is_no_borrow {
                            "consume-only linear type cannot carry an access mode"
                        } else if is_user_linear {
                            "linear type cannot carry shared ^mut access"
                        } else {
                            "non-writable type parameter cannot carry live access"
                        },
                    );
                }
                if param.mode == Mode::New && (is_linear_root || is_non_writable) {
                    let span = param.name.as_ref().map_or(result_span, |name| name.span);
                    self.error(
                        if is_linear_root {
                            Code::E0553
                        } else {
                            Code::E0401
                        },
                        span,
                        if is_no_borrow {
                            "consume-only linear type does not use new mode"
                        } else if is_linear_root {
                            "linear type does not use new mode"
                        } else {
                            "non-writable type does not use new mode"
                        },
                    );
                }
                if param.mode == Mode::Via {
                    let is_auto_poly_cb = matches!(
                        ty.erased_base(),
                        Ty::Callable(cb) if cb.open_state || cb.is_up_mut() || cb.is_up_ref()
                    );
                    if is_auto_poly_cb || is_non_writable || is_linear_root {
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
                            if is_auto_poly_cb {
                                "open '&' or '&up(mut)' callback parameter is already mode-polymorphic; omit 'via'"
                            } else if is_no_borrow {
                                "via is invalid on a consume-only linear parameter"
                            } else if is_user_linear {
                                "via is invalid on a linear parameter"
                            } else {
                                "via is invalid on a non-writable parameter"
                            },
                        );
                    }
                }
                if named && ty.contains_type_fn() && env.ctx.phase != Phase::TypeEval {
                    let span = param.name.as_ref().map_or(result_span, |name| name.span);
                    self.error(
                        Code::E0810,
                        span,
                        "type function type 'type fn(...) -> ...' is only valid in the static type layer",
                    );
                }
                if named && env.ctx.phase == Phase::Runtime && ty.contains_fragment() {
                    let span = param.name.as_ref().map_or(result_span, |name| name.span);
                    self.error(Code::E0816, span, "runtime parameter cannot contain a code fragment");
                } else if named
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
        let result = match signature.result {
            Some(ty) => self.type_expr(env, ty),
            None => {
                self.error(
                    Code::E0544,
                    signature.arrow_span,
                    "return type requires a type or leading static proof",
                );
                Ty::Unknown
            }
        };
        // Fold static calls in expression contracts while the formal slots are
        // bound. A function can be used as a value before its body is checked.
        for wp in &signature.where_proofs {
            if !named
                || matches!(
                    wp.kind,
                    syntax::WhereProofKind::Entry(syntax::RefinementPred::Expr(_))
                        | syntax::WhereProofKind::Exit(syntax::RefinementPred::Expr(_))
                )
            {
                self.check_where_proof_item(env, wp);
            }
        }
        if !named {
            self.validate_implicit_indices(env, env.ctx.file, signature);
        }
        let param_tys: Vec<Ty> = params.iter().map(|p| p.ty.clone()).collect();
        let (preconditions, postconditions) =
            self.export_signature_proofs(env.ctx.file, signature, &param_tys, &result, !named);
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
        let (with_row, _, _) =
            self.expand_effect_paths(env, &signature.obligations.with_effects, false, false);
        if with_row.concrete.iter().any(|e| e == "io") {
            let err_span = signature
                .obligations
                .with_effects
                .first()
                .map_or(signature.arrow_span, |p| p.span);
            self.error(
                Code::E0620,
                err_span,
                "'@with(...)' cannot contain built-in '@io'",
            );
        }
        let with_effects: Vec<String> = with_row
            .concrete
            .into_iter()
            .filter(|e| e != "io")
            .collect();
        let with_effect_vars = with_row.vars;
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
        let return_contained: Vec<crate::StateBinding> = signature
            .result_contained
            .iter()
            .map(|(storage, path)| crate::StateBinding {
                mode: self.member_mode(env, storage),
                name: path_name(path),
            })
            .collect();
        let has_detach = state.contains(&crate::StateClause::Detach);
        let has_any_up =
            signature.obligations.open_state || state.iter().any(crate::StateClause::is_up);
        let has_shared_up =
            signature.obligations.open_state || state.iter().any(crate::StateClause::has_shared_up);
        for clause in &signature.obligations.state {
            match clause.kind {
                StateKind::Env => {}
                StateKind::NoUp => {
                    if has_any_up || has_detach {
                        self.error(
                            Code::E0538,
                            clause.span,
                            "'&no(up)' cannot be combined with '&up', '&detach', or open '&'",
                        );
                    }
                }
                StateKind::Detach => {
                    if clause.bindings.is_empty() {
                        if has_shared_up {
                            self.error(
                                Code::E0538,
                                clause.span,
                                "'&detach' cannot be combined with shared '&up' / '&up(^mut)' or open '&'; use '&up(ref) &detach' or '&up(mut) &detach'",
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
                Code::E0553,
                result_span,
                "linear type cannot carry a return access mode",
            );
        } else if matches!(signature.result_mode, Mode::New | Mode::Ref | Mode::Shared)
            && self.is_non_writable_ty(env, &result)
        {
            self.error(
                Code::E0546,
                result_span,
                "non-writable type cannot carry a live or new return mode",
            );
        } else if signature.result_mode == Mode::Mut {
            let is_no_borrow = self.is_no_borrow_ty(env, &result);
            let is_user_linear = self.is_linear_root_ty(env, &result) && !is_no_borrow;
            if is_no_borrow {
                self.error(
                    Code::E0553,
                    result_span,
                    "consume-only linear type cannot carry a return access mode",
                );
            } else if !is_user_linear && self.is_non_writable_ty(env, &result) {
                self.error(
                    Code::E0546,
                    result_span,
                    "non-writable type cannot carry a live or new return mode",
                );
            }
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
            is_linear: signature.is_linear,
            is_with: false,
            parameters: params,
            result,
            result_mode: signature.result_mode,
            return_contained,
            effects,
            effect_vars,
            effect_infers,
            open_effects,
            with_effects,
            with_effect_vars,
            forbid_behaviors,
            forbid_effects,
            forbid_all_effects,
            explicit_behaviors,
            state,
            open_state: signature.obligations.open_state,
            proof_formals: if !preconditions.is_empty() || !postconditions.is_empty() {
                signature
                    .params
                    .iter()
                    .map(|p| p.name.as_ref().and_then(|n| self.resolve(n.span)))
                    .collect()
            } else {
                vec![]
            },
            preconditions,
            postconditions,
        };
        if let Some(enclosing) = enclosing {
            let forwards_cb_via = signature.result_mode == Mode::Via
                && callable.parameters.iter().any(|param| {
                    matches!(param.ty.base_ty(), Ty::Callable(cb) if cb.result_mode == Mode::Via)
                });
            let template = callable.has_via_inputs() || forwards_cb_via || enclosing && !named;
            if signature.result_mode == Mode::Via && !template {
                self.error(
                    Code::E0412,
                    result_span,
                    "-> via requires a via input in scope",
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
            if callable.result_mode == Mode::Via && !template {
                self.error(Code::E0412, span, "-> via requires a via input in scope");
            }
            for param in &callable.parameters {
                self.check_nested_callable_modes(&param.ty, template, span);
            }
            self.check_nested_callable_modes(&callable.result, template, span);
            false
        });
    }
}
