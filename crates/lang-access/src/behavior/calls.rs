use lang_hir::{DefinitionId, DefinitionKind, Intrinsic};
use lang_source::span::Span;
use lang_syntax::syntax::{Expr, ExprId, LiteralKind, Member};

use super::{
    BFact, BKind, Collector, DirectBehaviorSite, EffectCallSiteFact, KnownFieldTarget, Owner,
    RuleOrigin, WalkCtx, WitnessCause, walk::display_def_name,
};
use crate::horn;

impl<'a> Collector<'a> {
    pub(super) fn walk_call_like(
        &mut self,
        ctx: &mut WalkCtx,
        call_span: Span,
        callee_expr: ExprId,
        args: &[ExprId],
        all_fns: &mut Vec<DefinitionId>,
    ) {
        if let Some(call_ret_ty) = self.program.types.get(&call_span)
            && (self
                .program
                .flat_sret_bytes(call_ret_ty)
                .is_some_and(|b| b > 0)
                || (self.program.is_composite(call_ret_ty) == Some(true)
                    && self.program.is_flat_nogc_layout(call_ret_ty).is_none()))
        {
            ctx.may_produce_stack_composite = true;
        }
        let callee_node = self.ast(ctx.file).expr(callee_expr);
        // Special-case `Sys::Arena::{fixed, frame, scoped, in_region}` BEFORE walking `args` so
        // the inline `action` closure body is walked with the target `arena_depth`.
        if let Expr::Path(path) = &callee_node.value
            && let Some(def_id) = self.resolve_def(path.span)
            && let Some(
                intr @ (Intrinsic::SysArenaFixed
                | Intrinsic::SysArenaFrame
                | Intrinsic::SysArenaScoped
                | Intrinsic::SysArenaInRegion),
            ) = self.program.hir.intrinsic(def_id)
        {
            if let Some(&arg0) = args.first() {
                self.walk_expr(ctx, arg0, all_fns);
            }
            let (call_name, target_depth) = match intr {
                Intrinsic::SysArenaFixed => ("Sys::Arena::fixed", ctx.arena_depth + 1),
                Intrinsic::SysArenaFrame => {
                    self.seed_in_ctx(
                        ctx,
                        BKind::Alloc,
                        RuleOrigin {
                            at: Some(call_span),
                            call: Some("Sys::Arena::frame".into()),
                            cause: Some(WitnessCause::OsAlloc),
                            detail: Some(
                                "Sys::Arena::frame may grow overflow chunks via OS allocator"
                                    .into(),
                            ),
                            follow_premise: None,
                        },
                    );
                    ("Sys::Arena::frame", ctx.arena_depth + 1)
                }
                Intrinsic::SysArenaScoped => {
                    self.seed_in_ctx(
                        ctx,
                        BKind::Alloc,
                        RuleOrigin {
                            at: Some(call_span),
                            call: Some("Sys::Arena::scoped".into()),
                            cause: Some(WitnessCause::OsAlloc),
                            detail: Some(
                                "Sys::Arena::scoped allocates a temporary OS-backed arena".into(),
                            ),
                            follow_premise: None,
                        },
                    );
                    ("Sys::Arena::scoped", ctx.arena_depth + 1)
                }
                Intrinsic::SysArenaInRegion => {
                    let tok_depth = args
                        .first()
                        .and_then(|&arg0| match &self.ast(ctx.file).expr(arg0).value {
                            Expr::Path(p) => self
                                .resolve_def(p.span)
                                .and_then(|id| ctx.region_tokens.get(&id).copied()),
                            _ => None,
                        })
                        .unwrap_or(0);
                    ("Sys::Arena::in_region", tok_depth)
                }
                _ => unreachable!(),
            };
            if let Some(&action_arg) = args.get(1) {
                let action_node = self.ast(ctx.file).expr(action_arg);
                if let Expr::Closure {
                    params,
                    obligations,
                    body,
                } = &action_node.value
                {
                    let injected_token = if intr != Intrinsic::SysArenaInRegion
                        && let Some(first_param) = params.first()
                        && let Some(name) = &first_param.name
                        && let Some(param_id) = self.resolve_def(name.span)
                    {
                        let prev = ctx.region_tokens.insert(param_id, ctx.arena_depth);
                        Some((param_id, prev))
                    } else {
                        None
                    };
                    self.walk_closure_expr(
                        ctx,
                        action_node.span,
                        params,
                        obligations,
                        *body,
                        target_depth,
                        all_fns,
                    );
                    if let Some((param_id, prev)) = injected_token {
                        if let Some(old_depth) = prev {
                            ctx.region_tokens.insert(param_id, old_depth);
                        } else {
                            ctx.region_tokens.remove(&param_id);
                        }
                    }
                } else {
                    self.walk_expr(ctx, action_arg, all_fns);
                }
                if let Some(cb_owner) = self.callable_owner(ctx, action_arg) {
                    let origin = RuleOrigin {
                        at: Some(call_span),
                        call: Some(call_name.into()),
                        cause: None,
                        detail: None,
                        follow_premise: Some(0),
                    };
                    self.link_in_ctx(cb_owner, ctx, BKind::Gc, origin.clone());
                    self.link_in_ctx(cb_owner, ctx, BKind::Alloc, origin.clone());
                    self.link_in_ctx(cb_owner, ctx, BKind::Ctl, origin.clone());
                    self.link_in_ctx(cb_owner, ctx, BKind::Block, origin.clone());
                    self.link_in_ctx(cb_owner, ctx, BKind::Panic, origin.clone());
                    self.link_in_ctx(cb_owner, ctx, BKind::Abort, origin.clone());
                    self.link_in_ctx(cb_owner, ctx, BKind::Diverge, origin.clone());
                    if intr == Intrinsic::SysArenaInRegion && target_depth == 0 {
                        let target_owner = ctx.enclosing_fn.map_or(ctx.owner, Owner::Fn);
                        self.link(cb_owner, target_owner, BKind::GcAlloc, origin);
                    }
                }
            }
            if intr != Intrinsic::SysArenaInRegion
                && ctx.arena_depth == 0
                && let Some(ret_ty) = self.program.types.get(&call_span)
                && let Some((ok_ty, _)) = ret_ty.as_result(&self.program.hir)
                && !self.program.is_immediate_nogc_scalar(ok_ty)
                && self.program.flat_sret_bytes(ok_ty).is_none()
            {
                self.seed_gc(
                    ctx,
                    call_span,
                    WitnessCause::GcAlloc,
                    format!(
                        "returning non-flat value from outermost {call_name} evacuates onto the GC heap"
                    ),
                );
            }
            return;
        }
        // Special-case `Par::join(left, right)` BEFORE walking `args` so both branches are
        // walked with `target_depth = 0` (isolated from any enclosing thread-local `Arena`),
        // and enforce `@no(Eff::Suspend)` (`block` + `ctl`) on both closures.
        if let Expr::Path(path) = &callee_node.value
            && let Some(def_id) = self.resolve_def(path.span)
            && self.program.hir.intrinsic(def_id) == Some(Intrinsic::ParJoin)
        {
            ctx.may_produce_stack_composite = true;
            for &branch_arg in args.iter().take(2) {
                let branch_node = self.ast(ctx.file).expr(branch_arg);
                if let Expr::Closure {
                    params,
                    obligations,
                    body,
                } = &branch_node.value
                {
                    self.walk_closure_expr(
                        ctx,
                        branch_node.span,
                        params,
                        obligations,
                        *body,
                        0,
                        all_fns,
                    );
                } else {
                    self.walk_expr(ctx, branch_arg, all_fns);
                }
                let cb_owner = self.callable_owner(ctx, branch_arg);
                let actual_ty = self.program.types.get(&branch_node.span);
                if let Some(owner) = cb_owner {
                    let origin = RuleOrigin {
                        at: Some(call_span),
                        call: Some("Parallel::join".into()),
                        cause: None,
                        detail: None,
                        follow_premise: Some(0),
                    };
                    self.link_in_ctx(owner, ctx, BKind::Gc, origin.clone());
                    if ctx.arena_depth > 0 {
                        // A `Par::join` branch runs outside any enclosing thread-local `Arena`;
                        // dynamic `GcAlloc` inside the branch cannot be routed into the outer
                        // arena and therefore requires real `Gc`.
                        self.push_rule(
                            horn::Rule {
                                premises: vec![BFact {
                                    owner,
                                    kind: BKind::GcAlloc,
                                }],
                                conclusion: BFact {
                                    owner: ctx.owner,
                                    kind: BKind::Gc,
                                },
                            },
                            origin.clone(),
                        );
                    } else {
                        self.link_in_ctx(owner, ctx, BKind::GcAlloc, origin.clone());
                    }
                    self.link_in_ctx(owner, ctx, BKind::Alloc, origin.clone());
                    self.link_in_ctx(owner, ctx, BKind::Ctl, origin.clone());
                    self.link_in_ctx(owner, ctx, BKind::Block, origin.clone());
                    self.link_in_ctx(owner, ctx, BKind::Panic, origin.clone());
                    self.link_in_ctx(owner, ctx, BKind::Abort, origin.clone());
                    self.link_in_ctx(owner, ctx, BKind::Diverge, origin);
                }
                let target = if let Some(owner) = cb_owner {
                    Some(super::ForbidTarget::Owner(owner))
                } else if matches!(actual_ty, Some(lang_ty::Ty::Callable(c)) if c.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Block))
                {
                    None
                } else {
                    Some(super::ForbidTarget::OpaqueMissing)
                };
                if let Some(target) = target {
                    self.forbid_checks.push(super::ForbidCheck {
                        span: branch_node.span,
                        behavior: lang_syntax::syntax::ForbiddenBehavior::Block,
                        target,
                        message: "callable argument does not satisfy `@no(block)` required by `Parallel::join`"
                            .into(),
                        is_coercion: true,
                    });
                }
            }
            if let Some(ret_ty) = self.program.types.get(&call_span)
                && self.program.flat_sret_bytes(ret_ty).is_none()
                && self.par_join_flat_sret_bytes(ctx.file, args).is_none()
            {
                match self.program.is_flat_nogc_layout(ret_ty) {
                    Some(true) => {
                        self.seed_gc_alloc(
                            ctx,
                            call_span,
                            WitnessCause::GcAlloc,
                            "Parallel::join result tuple exceeds 512-byte stack sret limit outside Sys::Arena",
                        );
                    }
                    Some(false) => {
                        self.seed_gc(
                            ctx,
                            call_span,
                            WitnessCause::GcAlloc,
                            "Parallel::join result tuple allocates on the GC heap",
                        );
                    }
                    None => {}
                }
            }
            return;
        }
        let callee_sig = match &callee_node.value {
            Expr::Path(path) => self
                .resolve_def(path.span)
                .and_then(|id| self.program.callables.get(&id).map(std::sync::Arc::as_ref)),
            _ => None,
        }
        .or_else(|| match self.program.types.get(&callee_node.span) {
            Some(lang_ty::Ty::Callable(cb)) => Some(cb.as_ref()),
            _ => None,
        });
        for (arg_idx, &arg) in args.iter().enumerate() {
            let is_detached_param = callee_sig
                .and_then(|sig| sig.parameters.get(arg_idx))
                .is_some_and(|p| {
                    matches!(
                        p.ty.base_ty(),
                        lang_ty::Ty::Callable(cb) if cb.is_detach()
                    )
                });
            let arg_node = self.ast(ctx.file).expr(arg);
            if is_detached_param
                && let Expr::Closure {
                    params,
                    obligations,
                    body,
                } = &arg_node.value
            {
                self.walk_closure_expr(ctx, arg_node.span, params, obligations, *body, 0, all_fns);
                if ctx.arena_depth > 0 {
                    let cb_owner = Owner::Closure(arg_node.span);
                    self.push_rule(
                        horn::Rule {
                            premises: vec![BFact {
                                owner: cb_owner,
                                kind: BKind::GcAlloc,
                            }],
                            conclusion: BFact {
                                owner: ctx.owner,
                                kind: BKind::Gc,
                            },
                        },
                        RuleOrigin {
                            at: Some(call_span),
                            call: None,
                            cause: None,
                            detail: None,
                            follow_premise: Some(0),
                        },
                    );
                }
            } else {
                self.walk_expr(ctx, arg, all_fns);
            }
        }
        // Only walk callee expression if it is complex (not a plain resolved path).
        if !matches!(callee_node.value, Expr::Path(_)) {
            self.walk_expr(ctx, callee_expr, all_fns);
        }

        // Case 1: Resolved definition (function, primitive, or effect op).
        if let Expr::Path(path) = &callee_node.value
            && let Some(def_id) = self.resolve_def(path.span)
        {
            // 1a. Effect operation call (`Eff::op(...)`).
            if let Some(eff_id) = self.program.hir.operation_effect(def_id) {
                let eff_name = &self.program.hir.definition(eff_id).name.value;
                let op_short = &self.program.hir.definition(def_id).name.value;
                let is_ctl = self.program.hir.is_ctl_operation(def_id);
                let op_label = if is_ctl {
                    format!("@ctl {eff_name}::{op_short}")
                } else {
                    format!("{eff_name}::{op_short}")
                };
                let lookup_key = format!("{eff_name}::{op_short}");
                let bound = ctx
                    .handlers
                    .iter()
                    .rev()
                    .find(|(k, _, _)| k.op == lookup_key)
                    .cloned();
                if ctx.user_file {
                    self.effect_calls.push(EffectCallSiteFact {
                        span: call_span,
                        enclosing: ctx.enclosing_fn,
                        op: op_label.clone(),
                        bound_by: bound.as_ref().map(|(_, s, _)| *s),
                    });
                }
                if let Some((_, _, Some(handler_owner))) = bound {
                    self.link_all_in_ctx(
                        handler_owner,
                        ctx,
                        RuleOrigin {
                            at: Some(call_span),
                            call: Some(op_label),
                            cause: None,
                            detail: None,
                            follow_premise: Some(0),
                        },
                    );
                } else {
                    if is_ctl && bound.is_none() {
                        self.seed_in_ctx(
                            ctx,
                            BKind::Ctl,
                            RuleOrigin {
                                at: Some(call_span),
                                call: Some(op_label.clone()),
                                cause: Some(WitnessCause::CtlEffect),
                                detail: Some(format!("unhandled {op_label}")),
                                follow_premise: None,
                            },
                        );
                    }
                    if ctx.in_defer
                        && let Some(fn_id) = ctx.enclosing_fn
                    {
                        self.defer_effects
                            .entry(fn_id)
                            .or_default()
                            .insert(lookup_key);
                    }
                }
                return;
            }

            // 1b. Special compiler intrinsics.
            if let Some(intrinsic) = self.program.hir.intrinsic(def_id) {
                match intrinsic {
                    Intrinsic::RecoverPanic => {
                        self.seed_gc(
                            ctx,
                            call_span,
                            WitnessCause::GcBuiltin,
                            "Panic::recover allocates recovery state on the GC heap",
                        );
                        if let Some(&arg0) = args.first() {
                            if let Some(cb_owner) = self.callable_owner(ctx, arg0) {
                                let origin = RuleOrigin {
                                    at: Some(call_span),
                                    call: Some("Panic::recover".into()),
                                    cause: None,
                                    detail: None,
                                    follow_premise: Some(0),
                                };
                                self.link_in_ctx(cb_owner, ctx, BKind::Gc, origin.clone());
                                self.link_in_ctx(cb_owner, ctx, BKind::Alloc, origin.clone());
                                self.link_in_ctx(cb_owner, ctx, BKind::Ctl, origin.clone());
                                self.link_in_ctx(cb_owner, ctx, BKind::Block, origin.clone());
                                self.link_in_ctx(cb_owner, ctx, BKind::Abort, origin.clone());
                                self.link_in_ctx(cb_owner, ctx, BKind::Diverge, origin.clone());
                                // Inside `defer`, `enter_cleanup` suspends the outer panic so
                                // `recover_panic` CANNOT stop DOUBLE_PANIC!
                                if ctx.in_defer {
                                    self.link_in_ctx(cb_owner, ctx, BKind::Panic, origin);
                                }
                            } else if ctx.in_defer {
                                let arg_span = self.ast(ctx.file).expr(arg0).span;
                                let forbids_panic = matches!(
                                    self.program.types.get(&arg_span),
                                    Some(lang_ty::Ty::Callable(c))
                                        if c.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Panic)
                                );
                                if !forbids_panic {
                                    self.seed_in_ctx(
                                        ctx,
                                        BKind::Panic,
                                        RuleOrigin {
                                            at: Some(call_span),
                                            call: Some("Panic::recover".into()),
                                            cause: Some(WitnessCause::IndirectCall),
                                            detail: Some(
                                                "dynamic callback inside defer Panic::recover may panic"
                                                    .into(),
                                            ),
                                            follow_premise: None,
                                        },
                                    );
                                }
                            }
                        }
                        return;
                    }
                    Intrinsic::ResumeCtl => {
                        let Some(&k_arg) = args.first() else {
                            return;
                        };
                        let k_node = self.ast(ctx.file).expr(k_arg);
                        // A `with ctl` handler closure's own continuation parameter resumes the
                        // enclosing `with` body, whose behaviors are already walked directly.
                        if let Expr::Path(p) = &k_node.value
                            && let Some(k_id) = self.resolve_def(p.span)
                            && self.ctl_handler_k_params.contains(&k_id)
                        {
                            return;
                        }
                        let callee_call = self
                            .program
                            .types
                            .get(&k_node.span)
                            .and_then(|ty| self.program.extract_ctl_callable(ty));
                        let detail = Some("Ctl::resume".to_owned());
                        if !callee_call.is_some_and(|c| {
                            c.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Gc)
                        }) {
                            self.seed_in_ctx(
                                ctx,
                                BKind::Gc,
                                RuleOrigin {
                                    at: Some(call_span),
                                    call: detail.clone(),
                                    cause: Some(WitnessCause::IndirectCall),
                                    detail: detail.clone(),
                                    follow_premise: None,
                                },
                            );
                        }
                        if !callee_call.is_some_and(|c| {
                            c.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Alloc)
                        }) {
                            self.seed_in_ctx(
                                ctx,
                                BKind::Alloc,
                                RuleOrigin {
                                    at: Some(call_span),
                                    call: detail.clone(),
                                    cause: Some(WitnessCause::IndirectCall),
                                    detail: detail.clone(),
                                    follow_premise: None,
                                },
                            );
                        }
                        let may_ctl = callee_call.is_none_or(|c| {
                            !c.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Ctl)
                                && (c.open_effects
                                    || !c.effect_vars.is_empty()
                                    || c.effects.iter().any(|e| self.program.effect_has_ctl(e)))
                        });
                        if may_ctl {
                            self.seed_in_ctx(
                                ctx,
                                BKind::Ctl,
                                RuleOrigin {
                                    at: Some(call_span),
                                    call: detail.clone(),
                                    cause: Some(WitnessCause::IndirectCall),
                                    detail: detail.clone(),
                                    follow_premise: None,
                                },
                            );
                        }
                        if !callee_call.is_some_and(|c| {
                            c.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Block)
                        }) {
                            self.seed_in_ctx(
                                ctx,
                                BKind::Block,
                                RuleOrigin {
                                    at: Some(call_span),
                                    call: detail.clone(),
                                    cause: Some(WitnessCause::IndirectCall),
                                    detail: detail.clone(),
                                    follow_premise: None,
                                },
                            );
                        }
                        if !callee_call.is_some_and(|c| {
                            c.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Panic)
                        }) {
                            self.latent.invoke(ctx, call_span, k_arg);
                        }
                        if !callee_call.is_some_and(|c| {
                            c.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Abort)
                        }) {
                            self.seed_in_ctx(
                                ctx,
                                BKind::Abort,
                                RuleOrigin {
                                    at: Some(call_span),
                                    call: detail.clone(),
                                    cause: Some(WitnessCause::IndirectCall),
                                    detail: detail.clone(),
                                    follow_premise: None,
                                },
                            );
                        }
                        if !callee_call.is_some_and(|c| {
                            c.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Diverge)
                        }) {
                            self.seed_in_ctx(
                                ctx,
                                BKind::Diverge,
                                RuleOrigin {
                                    at: Some(call_span),
                                    call: detail.clone(),
                                    cause: Some(WitnessCause::IndirectCall),
                                    detail,
                                    follow_premise: None,
                                },
                            );
                        }
                        return;
                    }
                    Intrinsic::UnwindCtl => {
                        return;
                    }
                    Intrinsic::AtomicCas => {
                        return;
                    }
                    Intrinsic::ArrayWithCapacity => {
                        let elem_flat = self.program.types.get(&call_span).and_then(|ty| match ty
                            .base_ty()
                        {
                            lang_ty::Ty::Array(m) => self.program.is_flat_nogc_layout(&m.ty),
                            _ => None,
                        });
                        match elem_flat {
                            Some(true) | None => {
                                self.seed_gc_alloc(
                                    ctx,
                                    call_span,
                                    WitnessCause::GcAlloc,
                                    "Array::with_capacity allocates on the GC heap outside an Arena boundary",
                                );
                                return;
                            }
                            Some(false) => {}
                        }
                    }
                    Intrinsic::ArrayPush => {
                        let elem_flat = args.first().and_then(|&arr_arg| {
                            let inner = match &self.ast(ctx.file).expr(arr_arg).value {
                                Expr::Unary { value, .. } => *value,
                                _ => arr_arg,
                            };
                            self.program
                                .types
                                .get(&self.ast(ctx.file).expr(inner).span)
                                .and_then(|ty| match ty.base_ty() {
                                    lang_ty::Ty::Array(m) => {
                                        self.program.is_flat_nogc_layout(&m.ty)
                                    }
                                    _ => None,
                                })
                        });
                        match elem_flat {
                            Some(true) | None => {
                                self.seed_gc_alloc(
                                    ctx,
                                    call_span,
                                    WitnessCause::GcAlloc,
                                    "Array::push grows array on the GC heap outside Sys::Arena",
                                );
                                return;
                            }
                            Some(false) => {}
                        }
                    }
                    _ => {}
                }
            }

            // 1c. Statically proved assertion exemption (`where -> cond` with proved `cond`).
            let def = self.program.hir.definition(def_id);
            if self
                .program
                .callables
                .get(&def_id)
                .is_some_and(|sig| sig.asserts_param_true(0))
                && let Some(&cond_expr) = args.first()
                && (matches!(
                    &self.ast(ctx.file).expr(cond_expr).value,
                    Expr::Literal(lit) if lit.kind == LiteralKind::Bool && lit.text == "true"
                ) || self
                    .program
                    .proofs
                    .proved_conditions
                    .get(&self.ast(ctx.file).expr(cond_expr).span)
                    == Some(&true))
            {
                return;
            }

            // 1d. Formal parameter callback call (`f(...)`, including captured outer formal params).
            if ctx.parametric_formals.contains(&def_id) {
                self.latent.closure_input(ctx.owner, def_id);
                if !matches!(self.program.bindings.get(&def_id).map(lang_ty::Ty::base_ty),
                    Some(lang_ty::Ty::Callable(c)) if c.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Panic))
                {
                    self.latent.invoke(ctx, call_span, callee_expr);
                }
                if let Some(&formal_idx) = ctx.formal_indices.get(&def_id)
                    && let Some(fn_id) = ctx.enclosing_fn
                {
                    if ctx.in_defer {
                        self.defer_invoked
                            .entry(fn_id)
                            .or_default()
                            .insert(formal_idx);
                    }
                    if !ctx.handlers.is_empty() {
                        let entry = self
                            .param_installed_handlers
                            .entry((fn_id, formal_idx))
                            .or_default();
                        for (k, _, handler_owner) in &ctx.handlers {
                            if let Some(owner) = *handler_owner {
                                entry.push((k.clone(), owner));
                            }
                        }
                    }
                }
                // Soundness check: if the enclosing function explicitly declares `@no(b)`,
                // calling a formal callback `f` whose type does NOT carry `@no(b)` violates `@no(b)`!
                if let Some(enclosing_id) = ctx.enclosing_fn
                    && let Some(enclosing_call) = self.program.callables.get(&enclosing_id)
                {
                    let forbids = enclosing_call.effective_forbid_behaviors();
                    if !forbids.is_empty() {
                        let formal_call =
                            self.program.bindings.get(&def_id).and_then(|ty| match ty {
                                lang_ty::Ty::Callable(c) => Some(c.as_ref()),
                                _ => None,
                            });
                        let fname = self.program.hir.definition(def_id).name.value.clone();
                        for b in forbids {
                            if b == lang_syntax::syntax::ForbiddenBehavior::Panic {
                                continue;
                            }
                            let may_violate = if b == lang_syntax::syntax::ForbiddenBehavior::Ctl {
                                formal_call.is_none_or(|c| {
                                    !c.forbids_behavior(b)
                                        && (c.open_effects
                                            || !c.effect_vars.is_empty()
                                            || c.effects
                                                .iter()
                                                .any(|e| self.program.effect_has_ctl(e)))
                                })
                            } else {
                                !formal_call.is_some_and(|c| c.forbids_behavior(b))
                            };
                            if may_violate {
                                self.seed_in_ctx(
                                    ctx,
                                    BKind::from_forbidden(b),
                                    RuleOrigin {
                                        at: Some(call_span),
                                        call: Some(fname.clone()),
                                        cause: Some(WitnessCause::IndirectCall),
                                        detail: Some(format!(
                                            "callback parameter `{fname}` does not declare `@no({})`",
                                            b.as_str()
                                        )),
                                        follow_premise: None,
                                    },
                                );
                            }
                        }
                    }
                }
                return;
            }

            // 1e. An immutable alias keeps the callable's behavior.
            if let Some(&owner) = ctx.local_callables.get(&def_id) {
                if let Owner::Fn(target) = owner {
                    self.link_named_function_call(ctx, call_span, target, args, false);
                    return;
                }
                self.latent
                    .call(call_span, owner, self.formal_arguments(call_span, args));
                let name = def.name.value.clone();
                self.link_all_in_ctx(
                    owner,
                    ctx,
                    RuleOrigin {
                        at: Some(call_span),
                        call: Some(name),
                        cause: None,
                        detail: None,
                        follow_premise: Some(0),
                    },
                );
                return;
            }

            // 1f. Named function call (local, stdlib, foreign, or imported).
            if matches!(
                def.kind,
                DefinitionKind::Function | DefinitionKind::Primitive(_)
            ) {
                self.link_named_function_call(ctx, call_span, def_id, args, false);
                return;
            }

            // 1g. Variant / nominal constructor call (never panics, aborts, or diverges).
            if matches!(
                def.kind,
                DefinitionKind::Variant(_) | DefinitionKind::Type | DefinitionKind::Sum(_)
            ) {
                if matches!(def.kind, DefinitionKind::Variant(_)) && !args.is_empty() {
                    ctx.may_produce_stack_composite = true;
                }
                if matches!(def.kind, DefinitionKind::Variant(_))
                    && !args.is_empty()
                    && let Some(ty) = self.program.types.get(&call_span)
                    && self.program.flat_sret_bytes(ty).is_none()
                    && self.variant_args_flat_sret_bytes(ctx.file, args).is_none()
                {
                    match self.program.is_flat_nogc_layout(ty) {
                        Some(true) => {
                            self.seed_gc_alloc(
                                ctx,
                                call_span,
                                WitnessCause::GcAlloc,
                                "sum variant exceeds 512-byte stack sret limit outside Sys::Arena",
                            );
                        }
                        Some(false) => {
                            self.seed_gc(
                                ctx,
                                call_span,
                                WitnessCause::GcAlloc,
                                "constructing non-flat sum variant allocates on the GC heap",
                            );
                        }
                        None => {}
                    }
                }
                return;
            }
        }

        // Case 2: Indirect call to a direct closure literal (`(\x -> ...)(1)`) or accessor (`(\.1)(pair)`).
        if matches!(&callee_node.value, Expr::Closure { .. } | Expr::Accessor(_)) {
            self.latent.call(
                call_span,
                Owner::Closure(callee_node.span),
                self.formal_arguments(call_span, args),
            );
            self.link_all_in_ctx(
                Owner::Closure(callee_node.span),
                ctx,
                RuleOrigin {
                    at: Some(call_span),
                    call: None,
                    cause: None,
                    detail: None,
                    follow_premise: Some(0),
                },
            );
            return;
        }

        // Case 2b: Known non-`var` record-field function on an immutable local binding (`h.finish()`).
        if let Expr::Member {
            base,
            member: Member::Name(field_name),
            safe: false,
        } = &callee_node.value
            && let Expr::Path(base_path) = &self.ast(ctx.file).expr(*base).value
            && let Some(base_id) = self.resolve_def(base_path.span)
            && self.is_non_var_record_field(base_id, &field_name.value)
            && let Some(target) = ctx
                .local_record_fields
                .get(&base_id)
                .and_then(|fields| fields.get(&field_name.value))
                .cloned()
        {
            match target {
                KnownFieldTarget::Fn(target_id) => {
                    self.link_named_function_call(ctx, call_span, target_id, args, false);
                    return;
                }
                KnownFieldTarget::Closure(closure_span) => {
                    self.latent.call(
                        call_span,
                        Owner::Closure(closure_span),
                        self.formal_arguments(call_span, args),
                    );
                    let call_name = format!(
                        "{}.{}",
                        self.program.hir.definition(base_id).name.value,
                        field_name.value
                    );
                    self.link_all_in_ctx(
                        Owner::Closure(closure_span),
                        ctx,
                        RuleOrigin {
                            at: Some(call_span),
                            call: Some(call_name),
                            cause: None,
                            detail: None,
                            follow_premise: Some(0),
                        },
                    );
                    return;
                }
                KnownFieldTarget::Imported(fb) if !ctx.in_defer => {
                    self.latent.invoke(ctx, call_span, callee_expr);
                    let detail = Some(format!(
                        "{}.{}",
                        self.program.hir.definition(base_id).name.value,
                        field_name.value
                    ));
                    if fb.may_gc {
                        self.seed_in_ctx(
                            ctx,
                            BKind::Gc,
                            RuleOrigin {
                                at: Some(call_span),
                                call: detail.clone(),
                                cause: Some(WitnessCause::External),
                                detail: detail.clone(),
                                follow_premise: None,
                            },
                        );
                    }
                    if fb.may_alloc {
                        self.seed_in_ctx(
                            ctx,
                            BKind::Alloc,
                            RuleOrigin {
                                at: Some(call_span),
                                call: detail.clone(),
                                cause: Some(WitnessCause::External),
                                detail: detail.clone(),
                                follow_premise: None,
                            },
                        );
                    }
                    if fb.may_ctl {
                        self.seed_in_ctx(
                            ctx,
                            BKind::Ctl,
                            RuleOrigin {
                                at: Some(call_span),
                                call: detail.clone(),
                                cause: Some(WitnessCause::External),
                                detail: detail.clone(),
                                follow_premise: None,
                            },
                        );
                    }
                    if fb.may_block {
                        self.seed_in_ctx(
                            ctx,
                            BKind::Block,
                            RuleOrigin {
                                at: Some(call_span),
                                call: detail.clone(),
                                cause: Some(WitnessCause::External),
                                detail: detail.clone(),
                                follow_premise: None,
                            },
                        );
                    }
                    if fb.may_panic {
                        self.seed_in_ctx(
                            ctx,
                            BKind::Panic,
                            RuleOrigin {
                                at: Some(call_span),
                                call: detail.clone(),
                                cause: Some(WitnessCause::External),
                                detail: detail.clone(),
                                follow_premise: None,
                            },
                        );
                    }
                    if fb.may_abort {
                        self.seed_in_ctx(
                            ctx,
                            BKind::Abort,
                            RuleOrigin {
                                at: Some(call_span),
                                call: detail.clone(),
                                cause: Some(WitnessCause::External),
                                detail: detail.clone(),
                                follow_premise: None,
                            },
                        );
                    }
                    if fb.may_diverge {
                        self.seed_in_ctx(
                            ctx,
                            BKind::Diverge,
                            RuleOrigin {
                                at: Some(call_span),
                                call: detail.clone(),
                                cause: Some(WitnessCause::External),
                                detail: detail.clone(),
                                follow_premise: None,
                            },
                        );
                        self.direct_diverges.push(DirectBehaviorSite {
                            span: call_span,
                            enclosing_fn: ctx.enclosing_fn,
                            cause: WitnessCause::External,
                            detail,
                            explicit: false,
                        });
                    }
                    return;
                }
                KnownFieldTarget::Imported(_) => {}
            }
        }

        // Case 3: Opaque dynamic callable (e.g. pulled from an array/record).
        let detail = self
            .program
            .hir
            .file(ctx.file)
            .source_text()
            .get(callee_node.span.start..callee_node.span.end)
            .map(str::trim)
            .filter(|s| s.len() <= 32)
            .map(ToOwned::to_owned);
        let callee_call = self
            .program
            .types
            .get(&callee_node.span)
            .and_then(|ty| match ty {
                lang_ty::Ty::Callable(c) => Some(c.as_ref()),
                _ => None,
            });
        if !callee_call
            .is_some_and(|c| c.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Gc))
        {
            self.seed_in_ctx(
                ctx,
                BKind::Gc,
                RuleOrigin {
                    at: Some(call_span),
                    call: None,
                    cause: Some(WitnessCause::IndirectCall),
                    detail: detail.clone(),
                    follow_premise: None,
                },
            );
        }
        if !callee_call
            .is_some_and(|c| c.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Alloc))
        {
            self.seed_in_ctx(
                ctx,
                BKind::Alloc,
                RuleOrigin {
                    at: Some(call_span),
                    call: None,
                    cause: Some(WitnessCause::IndirectCall),
                    detail: detail.clone(),
                    follow_premise: None,
                },
            );
        }
        let indirect_may_ctl = callee_call.is_none_or(|c| {
            !c.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Ctl)
                && (c.open_effects
                    || !c.effect_vars.is_empty()
                    || c.effects.iter().any(|e| self.program.effect_has_ctl(e)))
        });
        if indirect_may_ctl {
            self.seed_in_ctx(
                ctx,
                BKind::Ctl,
                RuleOrigin {
                    at: Some(call_span),
                    call: None,
                    cause: Some(WitnessCause::IndirectCall),
                    detail: detail.clone(),
                    follow_premise: None,
                },
            );
        }
        if !callee_call
            .is_some_and(|c| c.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Block))
        {
            self.seed_in_ctx(
                ctx,
                BKind::Block,
                RuleOrigin {
                    at: Some(call_span),
                    call: None,
                    cause: Some(WitnessCause::IndirectCall),
                    detail: detail.clone(),
                    follow_premise: None,
                },
            );
        }
        if !callee_call
            .is_some_and(|c| c.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Panic))
        {
            self.latent.invoke(ctx, call_span, callee_expr);
        }
        if !callee_call
            .is_some_and(|c| c.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Abort))
        {
            self.seed_in_ctx(
                ctx,
                BKind::Abort,
                RuleOrigin {
                    at: Some(call_span),
                    call: None,
                    cause: Some(WitnessCause::IndirectCall),
                    detail: detail.clone(),
                    follow_premise: None,
                },
            );
        }
        if !callee_call
            .is_some_and(|c| c.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Diverge))
        {
            self.seed_in_ctx(
                ctx,
                BKind::Diverge,
                RuleOrigin {
                    at: Some(call_span),
                    call: None,
                    cause: Some(WitnessCause::IndirectCall),
                    detail: detail.clone(),
                    follow_premise: None,
                },
            );
            self.direct_diverges.push(DirectBehaviorSite {
                span: call_span,
                enclosing_fn: ctx.enclosing_fn,
                cause: WitnessCause::IndirectCall,
                detail,
                explicit: false,
            });
        }
    }

    pub(super) fn walk_tail_jump(
        &mut self,
        ctx: &mut WalkCtx,
        call_span: Span,
        target: &lang_syntax::syntax::Path,
        args: &[lang_syntax::syntax::Argument],
        all_fns: &mut Vec<DefinitionId>,
    ) {
        let arg_exprs: Vec<ExprId> = args.iter().map(|a| a.value).collect();
        for &arg_id in &arg_exprs {
            self.walk_expr(ctx, arg_id, all_fns);
        }
        if let Some(def_id) = self.resolve_def(target.span) {
            self.link_named_function_call(ctx, call_span, def_id, &arg_exprs, true);
        }
    }

    fn link_named_function_call(
        &mut self,
        ctx: &mut WalkCtx,
        call_span: Span,
        def_id: DefinitionId,
        args: &[ExprId],
        is_tail_jump: bool,
    ) {
        let def = self.program.hir.definition(def_id);
        if let Some(caller_fn) = ctx.enclosing_fn
            && !self.imports.behaviors.contains_key(&def_id)
        {
            self.call_edges
                .entry(caller_fn)
                .or_default()
                .insert((def_id, call_span, is_tail_jump));
        }
        let callee_name = display_def_name(&self.program.hir, def_id);
        let is_assert = self
            .program
            .callables
            .get(&def_id)
            .is_some_and(|sig| sig.asserts_param_true(0));
        let origin = RuleOrigin {
            at: Some(call_span),
            call: Some(callee_name.clone()),
            cause: is_assert.then_some(WitnessCause::Assert),
            detail: None,
            follow_premise: Some(0),
        };
        let ctl_handled = self.callee_ctl_all_handled(ctx, def_id);
        self.link_in_ctx(Owner::Fn(def_id), ctx, BKind::Gc, origin.clone());
        if ctx.arena_depth == 0 {
            self.link_in_ctx(Owner::Fn(def_id), ctx, BKind::GcAlloc, origin.clone());
        }
        self.link_in_ctx(Owner::Fn(def_id), ctx, BKind::Alloc, origin.clone());
        if !ctl_handled {
            self.link_in_ctx(Owner::Fn(def_id), ctx, BKind::Ctl, origin.clone());
        }
        self.link_in_ctx(Owner::Fn(def_id), ctx, BKind::Block, origin.clone());
        self.link_in_ctx(Owner::Fn(def_id), ctx, BKind::Panic, origin.clone());
        self.link_in_ctx(Owner::Fn(def_id), ctx, BKind::Abort, origin.clone());
        self.link_in_ctx(Owner::Fn(def_id), ctx, BKind::Diverge, origin.clone());
        // When calling a generic/allocating helper inside `Sys::Arena::{fixed, frame, scoped}` with a
        // non-flat concrete return type (e.g. `Array::repeat("hi", 4)`), do NOT absorb its
        // `GcAlloc` — propagate it as non-replaceable `BKind::Gc`.
        if ctx.arena_depth > 0
            && let Some(ret_ty) = self.program.types.get(&call_span)
        {
            let arena_ok = match ret_ty.base_ty() {
                lang_ty::Ty::Int => self.expr_fits_machine_int(call_span),
                lang_ty::Ty::Array(m) => self.program.is_flat_nogc_layout(&m.ty) == Some(true),
                _ => self.program.is_flat_nogc_layout(ret_ty) == Some(true),
            };
            if !arena_ok {
                self.push_rule(
                    horn::Rule {
                        premises: vec![BFact {
                            owner: Owner::Fn(def_id),
                            kind: BKind::GcAlloc,
                        }],
                        conclusion: BFact {
                            owner: ctx.owner,
                            kind: BKind::Gc,
                        },
                    },
                    origin,
                );
            }
        }
        // Check generic composite-returning callees instantiated at a concrete non-flat (`GcOnly`)
        // composite return type outside `Sys::Arena` (e.g. `wrap<int>(x) -> ?int`): the generic
        // body had `TypeLayout::Unknown`, so its instantiated `sret_bytes == 0` return requires GC.
        if ctx.arena_depth == 0
            && let Some(callee_sig) = self.program.callables.get(&def_id)
            && matches!(
                callee_sig.result_mode,
                lang_syntax::syntax::Mode::Plain | lang_syntax::syntax::Mode::New
            )
            && self.program.is_composite(&callee_sig.result) == Some(true)
            && self
                .program
                .is_flat_nogc_layout(&callee_sig.result)
                .is_none()
            && let Some(inst_ret_ty) = self.program.types.get(&call_span)
            && self.is_non_flat_gc_composite_return(inst_ret_ty)
        {
            self.seed_gc(
                ctx,
                call_span,
                WitnessCause::GcAlloc,
                format!(
                    "calling `{callee_name}` at non-flat composite return type requires GC heap"
                ),
            );
        }
        // Argument expressions were visited in source order. All behavioral
        // dependencies and parameter contracts use the declaration order.
        let args = self.formal_arguments(call_span, args);
        if let Some(callee_sig) = self.program.callables.get(&def_id) {
            for (param, &arg) in callee_sig.parameters.iter().zip(&args) {
                let Some(arg) = arg else { continue };
                if matches!(param.ty.base_ty(), lang_ty::Ty::Callable(c) if c.has_any_forbid()) {
                    self.check_callable_coercion(
                        ctx,
                        arg,
                        &param.ty,
                        &format!("parameter of `{callee_name}`"),
                    );
                }
            }
        }
        if ctx.owner == Owner::Fn(def_id) {
            self.latent.recursive_call(ctx.owner, call_span);
        }
        self.call_site_handlers.push((
            ctx.owner,
            ctx.enclosing_fn,
            def_id,
            call_span,
            ctx.handlers.clone(),
        ));
        if ctx.in_defer
            && let Some(callable) = self.program.callables.get(&def_id)
        {
            for eff_head in callable.effect_heads() {
                if eff_head == "io" {
                    continue;
                }
                let mut matched_any = false;
                for (k, _, handler_owner) in ctx.handlers.iter().rev() {
                    if k.effect_head() == eff_head {
                        matched_any = true;
                        if let Some(owner) = *handler_owner {
                            let label = k.label();
                            self.link_in_ctx(
                                owner,
                                ctx,
                                BKind::Panic,
                                RuleOrigin {
                                    at: Some(call_span),
                                    call: Some(label.clone()),
                                    cause: None,
                                    detail: Some(format!(
                                        "handler for '{label}' invoked via defer call"
                                    )),
                                    follow_premise: Some(0),
                                },
                            );
                        }
                    }
                }
                if !matched_any && let Some(fn_id) = ctx.enclosing_fn {
                    self.defer_effects
                        .entry(fn_id)
                        .or_default()
                        .insert(eff_head.to_owned());
                }
            }
        }

        // First-class behavioral discharge: outside `defer`, a callee declaring `@no(panic)`
        // guarantees it discharges any panic from its invoked callbacks (e.g. wrappers around
        // `Panic::recover`). Inside `defer`, panics cannot be safely caught without double-panic.
        let callee_discharges_panic = !ctx.in_defer
            && self.program.callables.get(&def_id).is_some_and(|sig| {
                sig.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Panic)
            });

        // Higher-order parametricity: link callback arguments invoked by callee.
        if let Some(summary) = self.analysis.summaries.get(&def_id) {
            for &cb_idx in &summary.invoked {
                if let Some(&Some(arg_expr)) = args.get(cb_idx) {
                    self.link_callback_arg(
                        ctx,
                        call_span,
                        arg_expr,
                        false,
                        callee_discharges_panic
                            || (!ctx.in_defer && def.kind == DefinitionKind::Function),
                    );
                }
            }
        } else if matches!(def.kind, DefinitionKind::Primitive(_))
            && let Some(callee_sig) = self.program.callables.get(&def_id)
        {
            for (cb_idx, param) in callee_sig.parameters.iter().enumerate() {
                if matches!(param.ty.base_ty(), lang_ty::Ty::Callable(_))
                    && let Some(&Some(arg_expr)) = args.get(cb_idx)
                    && let Some(cb_owner) = self.callable_owner(ctx, arg_expr)
                {
                    let origin = RuleOrigin {
                        at: Some(call_span),
                        call: Some(callee_name.clone()),
                        cause: None,
                        detail: None,
                        follow_premise: Some(0),
                    };
                    if callee_discharges_panic {
                        self.link_in_ctx(cb_owner, ctx, BKind::Gc, origin.clone());
                        if ctx.arena_depth == 0 {
                            self.link_in_ctx(cb_owner, ctx, BKind::GcAlloc, origin.clone());
                        }
                        self.link_in_ctx(cb_owner, ctx, BKind::Alloc, origin.clone());
                        self.link_in_ctx(cb_owner, ctx, BKind::Ctl, origin.clone());
                        self.link_in_ctx(cb_owner, ctx, BKind::Block, origin.clone());
                        self.link_in_ctx(cb_owner, ctx, BKind::Abort, origin.clone());
                        self.link_in_ctx(cb_owner, ctx, BKind::Diverge, origin);
                    } else {
                        self.link_all_in_ctx(cb_owner, ctx, origin);
                    }
                }
            }
        }
        // Record callable arguments for call-site specialized handler linking (covers both ordinary
        // and `via` wrapper functions such as `Io::host` / `Time::host`).
        for (cb_idx, &arg_expr) in args.iter().enumerate() {
            let Some(arg_expr) = arg_expr else { continue };
            let arg_span = self.ast(ctx.file).expr(arg_expr).span;
            if let Some(lang_ty::Ty::Callable(c)) = self.program.types.get(&arg_span) {
                let cb_heads =
                    if !c.open_effects && c.effect_vars.is_empty() && c.effect_infers.is_empty() {
                        let mut heads = Vec::new();
                        for eff in &c.effects {
                            let base = eff.split('<').next().unwrap_or(eff.as_str());
                            let head = base.rsplit("::").next().unwrap_or(base);
                            heads.push(head.to_owned());
                        }
                        Some(heads)
                    } else {
                        None
                    };
                self.wrapper_cb_sites.push((
                    ctx.owner,
                    ctx.active_post_defers.clone(),
                    def_id,
                    cb_idx,
                    call_span,
                    cb_heads,
                ));
            }
        }
        if let Some(imported) = self.imports.behaviors.get(&def_id) {
            for &cb_idx in &imported.defer_invoked {
                if let Some(&Some(arg_expr)) = args.get(cb_idx) {
                    self.link_callback_arg(ctx, call_span, arg_expr, true, false);
                }
            }
        }
        self.latent.call(call_span, Owner::Fn(def_id), args);
    }

    fn formal_arguments(&self, span: Span, args: &[ExprId]) -> Vec<Option<ExprId>> {
        self.program
            .named_call_arguments
            .get(&span)
            .cloned()
            .unwrap_or_else(|| args.iter().copied().map(Some).collect())
    }

    fn callee_ctl_all_handled(&self, ctx: &WalkCtx, def_id: DefinitionId) -> bool {
        if ctx.handlers.is_empty() {
            return false;
        }
        let Some(callable) = self.program.callables.get(&def_id) else {
            return false;
        };
        if callable.open_effects
            || !callable.effect_vars.is_empty()
            || !callable.effect_infers.is_empty()
        {
            return false;
        }
        callable.effects.iter().all(|eff| {
            if !self.program.effect_has_ctl(eff) {
                return true;
            }
            let Some(eff_def) = self.program.effect_definition(eff) else {
                return false;
            };
            let ctl_ops: Vec<_> = self
                .program
                .hir
                .effect_operations(eff_def)
                .filter(|&op_id| self.program.hir.is_ctl_operation(op_id))
                .collect();
            if ctl_ops.is_empty() {
                return false;
            }
            ctl_ops.into_iter().all(|op_id| {
                let op_eff = self.program.hir.operation_effect(op_id).unwrap_or(eff_def);
                let key = format!(
                    "{}::{}",
                    self.program.hir.definition(op_eff).name.value,
                    self.program.hir.definition(op_id).name.value
                );
                ctx.handlers.iter().any(|(k, _, _)| k.op == key)
            })
        })
    }

    fn link_callback_arg(
        &mut self,
        ctx: &WalkCtx,
        call_span: Span,
        arg_expr: ExprId,
        in_callee_defer: bool,
        skip_panic: bool,
    ) {
        if let Some(cb_owner) = self.callable_owner(ctx, arg_expr) {
            let origin = RuleOrigin {
                at: Some(call_span),
                call: None,
                cause: None,
                detail: Some("callback argument".into()),
                follow_premise: Some(0),
            };
            if skip_panic {
                self.link_in_ctx(cb_owner, ctx, BKind::Gc, origin.clone());
                if ctx.arena_depth == 0 {
                    self.link_in_ctx(cb_owner, ctx, BKind::GcAlloc, origin.clone());
                }
                self.link_in_ctx(cb_owner, ctx, BKind::Alloc, origin.clone());
                self.link_in_ctx(cb_owner, ctx, BKind::Ctl, origin.clone());
                self.link_in_ctx(cb_owner, ctx, BKind::Block, origin.clone());
                self.link_in_ctx(cb_owner, ctx, BKind::Abort, origin.clone());
                self.link_in_ctx(cb_owner, ctx, BKind::Diverge, origin);
            } else {
                self.link_all_in_ctx(cb_owner, ctx, origin);
            }
            if in_callee_defer {
                self.push_rule(
                    horn::Rule {
                        premises: vec![BFact {
                            owner: cb_owner,
                            kind: BKind::Panic,
                        }],
                        conclusion: BFact {
                            owner: ctx.owner,
                            kind: BKind::Abort,
                        },
                    },
                    RuleOrigin {
                        at: Some(call_span),
                        call: None,
                        cause: Some(WitnessCause::DeferDoublePanic),
                        detail: Some("callback invoked in callee defer".into()),
                        follow_premise: Some(0),
                    },
                );
                self.defer_callback_records
                    .push((call_span, ctx.enclosing_fn, cb_owner));
            }
            return;
        }
        // Check if passing a formal parameter of the caller (parametric, but must still
        // satisfy any `@no(...)` contracts declared by the enclosing function!).
        if let Expr::Path(path) = &self.ast(ctx.file).expr(arg_expr).value
            && let Some(def_id) = self.resolve_def(path.span)
            && ctx.parametric_formals.contains(&def_id)
        {
            self.latent.closure_input(ctx.owner, def_id);
            if let Some(enclosing_id) = ctx.enclosing_fn
                && let Some(enclosing_call) = self.program.callables.get(&enclosing_id)
            {
                let forbids = enclosing_call.effective_forbid_behaviors();
                if !forbids.is_empty() {
                    let formal_call = self.program.bindings.get(&def_id).and_then(|ty| match ty {
                        lang_ty::Ty::Callable(c) => Some(c.as_ref()),
                        _ => None,
                    });
                    let fname = self.program.hir.definition(def_id).name.value.clone();
                    for b in forbids {
                        if skip_panic && b == lang_syntax::syntax::ForbiddenBehavior::Panic {
                            continue;
                        }
                        if !formal_call.is_some_and(|c| c.forbids_behavior(b)) {
                            self.seed_in_ctx(
                                ctx,
                                BKind::from_forbidden(b),
                                RuleOrigin {
                                    at: Some(call_span),
                                    call: Some(fname.clone()),
                                    cause: Some(WitnessCause::IndirectCall),
                                    detail: Some(format!(
                                        "forwarded callback parameter `{fname}` does not declare `@no({})`",
                                        b.as_str()
                                    )),
                                    follow_premise: None,
                                },
                            );
                        }
                    }
                }
            }
            return;
        }
        // Projected callbacks retain their declared guarantees when passed
        // through another function, just as they do on direct invocation.
        let arg_span = self.ast(ctx.file).expr(arg_expr).span;
        let signature = self
            .program
            .types
            .get(&arg_span)
            .and_then(|ty| match ty.base_ty() {
                lang_ty::Ty::Callable(c) => Some(c.as_ref()),
                _ => None,
            });
        let forbids = |behavior| signature.is_some_and(|c| c.forbids_behavior(behavior));
        // A projected, dynamically dispatched function has the same upper
        // bound as a direct indirect call, even through a named forwarder.
        if let Some(c) = signature {
            use lang_syntax::syntax::ForbiddenBehavior as Behavior;
            for behavior in [
                Behavior::Gc,
                Behavior::Alloc,
                Behavior::Block,
                Behavior::Abort,
                Behavior::Ctl,
            ] {
                if !forbids(behavior)
                    && (behavior != Behavior::Ctl
                        || c.open_effects
                        || !c.effect_vars.is_empty()
                        || c.effects.iter().any(|e| self.program.effect_has_ctl(e)))
                {
                    self.seed_in_ctx(
                        ctx,
                        BKind::from_forbidden(behavior),
                        RuleOrigin {
                            at: Some(call_span),
                            call: None,
                            cause: Some(WitnessCause::IndirectCall),
                            detail: Some("forwarded callback".into()),
                            follow_premise: None,
                        },
                    );
                }
            }
        }
        let no_panic = forbids(lang_syntax::syntax::ForbiddenBehavior::Panic);
        let no_diverge = forbids(lang_syntax::syntax::ForbiddenBehavior::Diverge);
        // Otherwise opaque dynamic callable passed into HOF.
        if !skip_panic && !no_panic {
            self.seed_in_ctx(
                ctx,
                BKind::Panic,
                RuleOrigin {
                    at: Some(call_span),
                    call: None,
                    cause: Some(WitnessCause::IndirectCall),
                    detail: Some("dynamic callback".into()),
                    follow_premise: None,
                },
            );
        }
        if no_diverge {
            return;
        }
        self.seed_in_ctx(
            ctx,
            BKind::Diverge,
            RuleOrigin {
                at: Some(call_span),
                call: None,
                cause: Some(WitnessCause::IndirectCall),
                detail: Some("dynamic callback".into()),
                follow_premise: None,
            },
        );
        // A parameter can be in Summary::invoked because the callee
        // invokes a member of it. Keep that upper bound on the call, but
        // report the indirect call at the member invocation itself.
        if !matches!(
            self.program.types.get(&arg_span).map(lang_ty::Ty::base_ty),
            Some(lang_ty::Ty::Callable(_))
        ) {
            return;
        }
        self.direct_diverges.push(DirectBehaviorSite {
            span: call_span,
            enclosing_fn: ctx.enclosing_fn,
            cause: WitnessCause::IndirectCall,
            detail: Some("dynamic callback".into()),
            explicit: false,
        });
    }
}
