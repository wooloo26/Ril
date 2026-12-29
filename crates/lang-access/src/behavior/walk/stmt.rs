use std::collections::BTreeMap;

use lang_hir::{DefinitionId, DefinitionKind, Intrinsic};
use lang_source::span::{FileId, Span};
use lang_syntax::syntax::{
    Ast, Condition, Expr, ExprId, Handler, Pattern, StmtId, StmtKind, StringPart,
};
use lang_ty::Ty;

use crate::behavior::{
    BFact, BKind, Collector, ForbidCheck, ForbidTarget, HandlerKey, Owner, RuleOrigin, WalkCtx,
    WithSiteFact, WitnessCause,
};
use crate::horn;

impl<'a> Collector<'a> {
    pub(super) fn walk_block(
        &mut self,
        ctx: &mut WalkCtx,
        statements: &[StmtId],
        helpers: &[StmtId],
        block_span: Span,
        all_fns: &mut Vec<DefinitionId>,
    ) {
        self.walk_block_impl(ctx, statements, helpers, block_span, all_fns, None);
    }

    pub(super) fn walk_block_impl(
        &mut self,
        ctx: &mut WalkCtx,
        statements: &[StmtId],
        helpers: &[StmtId],
        block_span: Span,
        all_fns: &mut Vec<DefinitionId>,
        capture_handlers: Option<&mut Vec<crate::behavior::HandlerBinding>>,
    ) {
        self.walk_items(ctx.file, helpers, ctx.user_file, None, all_fns);
        let saved_post_defers = ctx.active_post_defers.len();
        let saved_handlers = ctx.handlers.len();
        let saved_closures = ctx.local_closures.clone();
        let saved_record_fields = ctx.local_record_fields.clone();
        let saved_non_zero = ctx.non_zero_locals.clone();

        for (stmt_idx, &stmt_id) in statements.iter().enumerate() {
            let stmt = self.ast(ctx.file).stmt(stmt_id);
            let stmt_span = stmt.span;
            match &stmt.value.kind {
                StmtKind::Function(function) => {
                    if let Some(def_id) = self.resolve_def(function.name.span) {
                        all_fns.push(def_id);
                        self.walk_function(ctx.file, def_id, function, ctx.user_file, all_fns);
                    }
                }
                StmtKind::Sub { items, .. } | StmtKind::ForeignUse { items, .. } => {
                    self.walk_items(ctx.file, items, ctx.user_file, None, all_fns);
                }
                StmtKind::Binding(binding) => {
                    let pattern = &binding.pattern;
                    let value = &binding.value;
                    let fallback = &binding.fallback;
                    if let Some(expr) = value {
                        let local_with_record = if let Pattern::Binding(pat_storage, name) =
                            &self.ast(ctx.file).pattern(*pattern).value
                            && !binding.storage.variable
                            && binding.storage.mode == lang_syntax::syntax::Mode::Plain
                            && binding.storage.slot_path.is_none()
                            && binding.storage.slot_expr.is_none()
                            && binding.storage.mode_path.is_none()
                            && !pat_storage.variable
                            && pat_storage.mode == lang_syntax::syntax::Mode::Plain
                            && pat_storage.slot_path.is_none()
                            && pat_storage.slot_expr.is_none()
                            && pat_storage.mode_path.is_none()
                            && let Some(binding_id) = self.resolve_def(name.span)
                            && let Some(field_exprs) =
                                self.inline_record_field_exprs(ctx.file, *expr)
                            && self.binding_used_only_by_block_with_handlers(
                                ctx.file,
                                binding_id,
                                statements.get(stmt_idx + 1..).unwrap_or(&[]),
                                helpers,
                            ) {
                            Some(field_exprs)
                        } else {
                            None
                        };
                        if let Some(field_exprs) = local_with_record {
                            for fexpr in field_exprs {
                                self.walk_expr(ctx, fexpr, all_fns);
                            }
                        } else {
                            self.walk_expr(ctx, *expr, all_fns);
                        }
                        if let Some(ty_id) = binding.ty {
                            let ty_span = self.ast(ctx.file).ty(ty_id).span;
                            if let Some(expected_ty) = self.program.types.get(&ty_span).cloned() {
                                self.check_callable_coercion(
                                    ctx,
                                    *expr,
                                    &expected_ty,
                                    "binding type annotation",
                                );
                            }
                        }
                        if let Pattern::Binding(pat_storage, name) =
                            &self.ast(ctx.file).pattern(*pattern).value
                            && let Some(binding_id) = self.resolve_def(name.span)
                        {
                            if matches!(
                                &self.ast(ctx.file).expr(*expr).value,
                                Expr::Closure { .. } | Expr::Accessor(_)
                            ) {
                                ctx.local_closures
                                    .insert(binding_id, self.ast(ctx.file).expr(*expr).span);
                            }
                            let immutable_slot = !binding.storage.variable
                                && binding.storage.slot_path.is_none()
                                && binding.storage.slot_expr.is_none()
                                && binding.storage.mode_path.is_none()
                                && !pat_storage.variable
                                && pat_storage.slot_path.is_none()
                                && pat_storage.slot_expr.is_none()
                                && pat_storage.mode_path.is_none();
                            if immutable_slot
                                && let Some(fields) = self.resolve_record_expr_fields(ctx, *expr)
                            {
                                ctx.local_record_fields.insert(binding_id, fields);
                            }
                        }
                    }
                    if let Some(fb) = fallback {
                        self.walk_expr(ctx, *fb, all_fns);
                    }
                }
                StmtKind::Defer { body, .. } => {
                    let defer_owner = Owner::Defer(stmt_span);
                    let post_owner = Owner::PostDefer(stmt_span);

                    // Walk defer body under its own child owner with `in_defer = true`.
                    let mut defer_ctx = WalkCtx {
                        owner: defer_owner,
                        enclosing_fn: ctx.enclosing_fn,
                        file: ctx.file,
                        in_defer: true,
                        arena_depth: ctx.arena_depth,
                        region_tokens: ctx.region_tokens.clone(),
                        formal_indices: ctx.formal_indices.clone(),
                        parametric_formals: ctx.parametric_formals.clone(),
                        local_closures: ctx.local_closures.clone(),
                        local_record_fields: ctx.local_record_fields.clone(),
                        non_zero_locals: ctx.non_zero_locals.clone(),
                        active_post_defers: Vec::new(),
                        handlers: ctx.handlers.clone(),
                        may_produce_stack_composite: false,
                        user_file: ctx.user_file,
                    };
                    self.walk_expr(&mut defer_ctx, *body, all_fns);

                    // Normal exit or unwind panic in defer propagates to enclosing owner.
                    let defer_origin = RuleOrigin {
                        at: Some(stmt_span),
                        call: None,
                        cause: None,
                        detail: Some("defer cleanup".into()),
                        follow_premise: Some(0),
                    };
                    self.link_in_ctx(defer_owner, ctx, BKind::Gc, defer_origin.clone());
                    self.link_in_ctx(defer_owner, ctx, BKind::Alloc, defer_origin.clone());
                    self.link_in_ctx(defer_owner, ctx, BKind::Ctl, defer_origin.clone());
                    self.link_in_ctx(defer_owner, ctx, BKind::Block, defer_origin.clone());
                    self.link_in_ctx(defer_owner, ctx, BKind::Panic, defer_origin.clone());
                    self.link_in_ctx(defer_owner, ctx, BKind::Abort, defer_origin.clone());
                    self.link_in_ctx(defer_owner, ctx, BKind::Diverge, defer_origin);

                    // DOUBLE_PANIC abort rule:
                    // If already inside an outer defer, any panic in nested defer can abort;
                    // otherwise if BOTH defer body and post-defer scope can panic -> MayAbort!
                    let abort_origin = RuleOrigin {
                        at: Some(stmt_span),
                        call: None,
                        cause: Some(WitnessCause::DeferDoublePanic),
                        detail: Some("panic in defer during unwind".into()),
                        follow_premise: Some(0),
                    };
                    if ctx.in_defer {
                        self.link_in_ctx(defer_owner, ctx, BKind::Abort, abort_origin);
                    } else {
                        self.push_rule(
                            horn::Rule {
                                premises: vec![
                                    BFact {
                                        owner: defer_owner,
                                        kind: BKind::Panic,
                                    },
                                    BFact {
                                        owner: post_owner,
                                        kind: BKind::Panic,
                                    },
                                ],
                                conclusion: BFact {
                                    owner: ctx.owner,
                                    kind: BKind::Abort,
                                },
                            },
                            abort_origin,
                        );
                    }

                    self.defer_records.push((
                        stmt_span,
                        ctx.enclosing_fn,
                        defer_owner,
                        post_owner,
                        ctx.in_defer,
                    ));
                    ctx.active_post_defers.push(post_owner);
                }
                StmtKind::With(handlers) => {
                    let scope = Span::new(ctx.file, stmt_span.start, block_span.end);
                    let in_with_fn_root = capture_handlers.is_some();
                    for handler in handlers {
                        self.register_handler(
                            ctx,
                            handler,
                            stmt_span,
                            scope,
                            in_with_fn_root,
                            all_fns,
                        );
                    }
                }
                StmtKind::WithCall { call, .. } => {
                    self.walk_expr(ctx, *call, all_fns);
                    let ast = self.ast(ctx.file);
                    let target_call = match &ast.expr(*call).value {
                        Expr::Unary { op, value } if op.value == "?" => *value,
                        _ => *call,
                    };
                    let target_span = ast.expr(target_call).span;
                    let callee_def = match &ast.expr(target_call).value {
                        Expr::Call { callee, .. } => match &ast.expr(*callee).value {
                            Expr::Path(p) => self.resolve_def(p.span),
                            _ => None,
                        },
                        _ => None,
                    };
                    if let Some(effects) = self
                        .program
                        .effects
                        .with_call_effects
                        .get(&target_span)
                        .cloned()
                    {
                        for eff in effects {
                            if let Some(eff_def) = self.program.effect_definition(&eff) {
                                let eff_short =
                                    self.program.hir.definition(eff_def).name.value.clone();
                                for op_id in self.program.hir.effect_operations(eff_def) {
                                    let op_short = &self.program.hir.definition(op_id).name.value;
                                    let is_ctl = self.program.hir.is_ctl_operation(op_id);
                                    let handler_key = HandlerKey {
                                        is_ctl,
                                        op: format!("{eff_short}::{op_short}"),
                                    };
                                    let op_owner = callee_def.map(|d| Owner::WithOp(d, op_id));
                                    ctx.handlers.push((handler_key, stmt_span, op_owner));
                                }
                            }
                        }
                    }
                }
                StmtKind::Expr(expr) => {
                    self.walk_expr(ctx, *expr, all_fns);
                }
                StmtKind::Type(_)
                | StmtKind::Effect { .. }
                | StmtKind::EffectAlias { .. }
                | StmtKind::ModuleForbids(_)
                | StmtKind::Import(_)
                | StmtKind::Error => {}
            }
        }

        if let Some(out) = capture_handlers
            && let Some(added) = ctx.handlers.get(saved_handlers..)
        {
            out.extend(added.iter().cloned());
        }
        ctx.active_post_defers.truncate(saved_post_defers);
        ctx.handlers.truncate(saved_handlers);
        ctx.local_closures = saved_closures;
        ctx.local_record_fields = saved_record_fields;
        ctx.non_zero_locals = saved_non_zero;
    }

    fn is_exported_with_effect(
        &self,
        enclosing: Option<DefinitionId>,
        eff_def: DefinitionId,
    ) -> bool {
        let Some(fn_id) = enclosing else {
            return false;
        };
        let Some(call) = self.program.callables.get(&fn_id) else {
            return false;
        };
        call.with_effects
            .iter()
            .any(|eff| self.program.effect_definition(eff) == Some(eff_def))
    }

    pub(super) fn register_handler(
        &mut self,
        ctx: &mut WalkCtx,
        handler: &Handler,
        with_span: Span,
        scope: Span,
        in_with_fn_root: bool,
        all_fns: &mut Vec<DefinitionId>,
    ) {
        if handler.is_ctl {
            let ast = self.ast(ctx.file);
            let mut cur = handler.value;
            while let Expr::Unary { op, value } = &ast.expr(cur).value
                && matches!(op.value.as_str(), "ref" | "^mut" | "mut")
            {
                cur = *value;
            }
            if let Expr::Closure { params, .. } = &ast.expr(cur).value
                && let Some(last_param) = params.last()
                && let Some(name) = &last_param.name
                && name.value != "_"
                && let Some(k_id) = self.resolve_def(name.span)
            {
                self.ctl_handler_k_params.insert(k_id);
            }
        }
        let is_whole_effect = self
            .resolve_def(handler.operation.span)
            .is_some_and(|eff_def| {
                matches!(
                    self.program.hir.definition(eff_def).kind,
                    DefinitionKind::Effect(_) | DefinitionKind::EffectAlias
                )
            });
        if is_whole_effect
            && let Some(field_exprs) = self.inline_record_field_exprs(ctx.file, handler.value)
        {
            for fexpr in field_exprs {
                self.walk_expr(ctx, fexpr, all_fns);
            }
        } else {
            self.walk_expr(ctx, handler.value, all_fns);
        }
        if let Some(eff_def) = self.resolve_def(handler.operation.span)
            && matches!(
                self.program.hir.definition(eff_def).kind,
                DefinitionKind::Effect(_) | DefinitionKind::EffectAlias
            )
        {
            let fields = self.inline_record_field_owners(ctx, handler.value);
            let op_ids: Vec<DefinitionId> = if let Some(recorded) = self
                .program
                .effects
                .effect_handler_ops
                .get(&handler.operation.span)
            {
                recorded.iter().map(|op| op.operation).collect()
            } else if matches!(
                self.program.hir.definition(eff_def).kind,
                DefinitionKind::Effect(_)
            ) {
                self.program.hir.effect_operations(eff_def).collect()
            } else {
                Vec::new()
            };
            let exported = in_with_fn_root
                && (self.is_exported_with_effect(ctx.enclosing_fn, eff_def)
                    || op_ids.iter().any(|&op_id| {
                        let orig = self.program.hir.operation_effect(op_id).unwrap_or(eff_def);
                        self.is_exported_with_effect(ctx.enclosing_fn, orig)
                    }));
            if ctx.user_file && !exported {
                let handler_span = self.ast(ctx.file).expr(handler.value).span;
                let eff_name = self.program.hir.definition(eff_def).name.value.clone();
                self.with_sites.push(WithSiteFact {
                    span: with_span,
                    enclosing: ctx.enclosing_fn,
                    op: eff_name,
                    scope,
                    handler_span,
                });
            }
            for op_id in op_ids {
                let op_short = &self.program.hir.definition(op_id).name.value;
                let orig_eff_id = self.program.hir.operation_effect(op_id).unwrap_or(eff_def);
                let orig_eff_name = &self.program.hir.definition(orig_eff_id).name.value;
                let handler_key = HandlerKey {
                    is_ctl: false,
                    op: format!("{orig_eff_name}::{op_short}"),
                };
                let field_owner = fields
                    .as_ref()
                    .and_then(|map| map.get(op_short))
                    .copied()
                    .flatten();
                ctx.handlers.push((handler_key, with_span, field_owner));
            }
            return;
        }
        let handler_owner = self.callable_owner(ctx, handler.value);
        let handler_key = HandlerKey::from_handler(handler);
        let handler_span = self.ast(ctx.file).expr(handler.value).span;
        let resolved_op = self.resolve_def(handler.operation.span);
        if handler.is_ctl {
            let is_abort_only = resolved_op
                .is_some_and(|op_id| self.program.hir.is_abort_only_ctl_operation(op_id));
            let is_tail_resumptive =
                self.is_strictly_tail_resumptive_ctl_handler(ctx.file, handler.value);
            if !is_abort_only && !is_tail_resumptive {
                self.seed_gc(
                    ctx,
                    with_span,
                    WitnessCause::CtlStack,
                    format!(
                        "`with @ctl {}` handler requires coroutine stack (use abort-only `fn ... @ctl -> never` or strictly tail-resumptive `Ctl::resume(k, ...)` in `@no(gc)`)",
                        handler_key.op
                    ),
                );
            }
        }
        if let Some(op_id) = resolved_op
            && let Some(op_call) = self.program.callables.get(&op_id)
        {
            let forbids = op_call.effective_forbid_behaviors();
            if !forbids.is_empty() {
                let op_name = handler_key.label();
                let actual_opaque = self.program.types.get(&handler_span);
                for behavior in forbids {
                    let target = if let Some(owner) = handler_owner {
                        ForbidTarget::Owner(owner)
                    } else if matches!(actual_opaque, Some(Ty::Callable(c)) if c.forbids_behavior(behavior))
                    {
                        continue;
                    } else {
                        ForbidTarget::OpaqueMissing
                    };
                    self.forbid_checks.push(ForbidCheck {
                        span: handler_span,
                        behavior,
                        target,
                        message: format!(
                            "handler for `{op_name}` must satisfy `@no({})` required by effect declaration",
                            behavior.as_str()
                        ),
                        is_coercion: true,
                    });
                }
            }
        }
        let exported = in_with_fn_root
            && resolved_op.is_some_and(|op_id| {
                self.program
                    .hir
                    .operation_effect(op_id)
                    .is_some_and(|eff_def| self.is_exported_with_effect(ctx.enclosing_fn, eff_def))
            });
        if ctx.user_file && !exported {
            self.with_sites.push(WithSiteFact {
                span: with_span,
                enclosing: ctx.enclosing_fn,
                op: handler_key.label(),
                scope,
                handler_span,
            });
        }
        ctx.handlers.push((handler_key, with_span, handler_owner));
    }

    fn span_free_of_def(&self, span: Span, target: DefinitionId) -> bool {
        self.program
            .hir
            .references_within(span)
            .all(|(_, def)| def != target)
    }

    fn inline_record_field_exprs(&self, file: FileId, expr_id: ExprId) -> Option<Vec<ExprId>> {
        let ast = self.ast(file);
        let mut cur = expr_id;
        while let Expr::Unary { op, value } = &ast.expr(cur).value
            && matches!(op.value.as_str(), "ref" | "^mut" | "mut")
        {
            cur = *value;
        }
        let Expr::Record {
            fields,
            spread: None,
            ..
        } = &ast.expr(cur).value
        else {
            return None;
        };
        Some(fields.iter().filter_map(|f| f.value).collect())
    }

    fn binding_used_only_by_block_with_handlers(
        &self,
        file: FileId,
        binding_id: DefinitionId,
        remaining: &[StmtId],
        helpers: &[StmtId],
    ) -> bool {
        let ast = self.ast(file);
        for &h in helpers {
            if !self.span_free_of_def(ast.stmt(h).span, binding_id) {
                return false;
            }
        }
        for &sid in remaining {
            let stmt = ast.stmt(sid);
            if self.span_free_of_def(stmt.span, binding_id) {
                continue;
            }
            let StmtKind::With(handlers) = &stmt.value.kind else {
                return false;
            };
            let mut allowed_spans = Vec::new();
            for h in handlers {
                let is_whole_eff = self.resolve_def(h.operation.span).is_some_and(|eff_def| {
                    matches!(
                        self.program.hir.definition(eff_def).kind,
                        DefinitionKind::Effect(_) | DefinitionKind::EffectAlias
                    )
                });
                let mut cur = h.value;
                while let Expr::Unary { op, value } = &ast.expr(cur).value
                    && matches!(op.value.as_str(), "ref" | "^mut" | "mut")
                {
                    cur = *value;
                }
                if is_whole_eff
                    && let Expr::Path(p) = &ast.expr(cur).value
                    && self.resolve_def(p.span) == Some(binding_id)
                {
                    allowed_spans.push(p.span);
                } else if !self.span_free_of_def(ast.expr(h.value).span, binding_id) {
                    return false;
                }
            }
            if allowed_spans.is_empty() {
                return false;
            }
            for (ref_span, def) in self.program.hir.references_within(stmt.span) {
                if def == binding_id && !allowed_spans.contains(&ref_span) {
                    return false;
                }
            }
        }
        true
    }

    fn is_strictly_tail_resumptive_ctl_handler(&self, file: FileId, expr_id: ExprId) -> bool {
        let ast = self.ast(file);
        let mut cur = expr_id;
        while let Expr::Unary { op, value } = &ast.expr(cur).value
            && matches!(op.value.as_str(), "ref" | "^mut" | "mut")
        {
            cur = *value;
        }
        let Expr::Closure { params, body, .. } = &ast.expr(cur).value else {
            return false;
        };
        let Some(last_param) = params.last() else {
            return false;
        };
        let k_id = if let Some(name) = &last_param.name {
            if name.value == "_" {
                return false;
            }
            let Some(def) = self.resolve_def(name.span) else {
                return false;
            };
            def
        } else {
            return false;
        };
        self.expr_is_strictly_tail_resumptive_ast(file, *body, k_id)
    }

    fn expr_is_strictly_tail_resumptive_ast(
        &self,
        file: FileId,
        expr_id: ExprId,
        k_id: DefinitionId,
    ) -> bool {
        let ast = self.ast(file);
        match &ast.expr(expr_id).value {
            Expr::Call { callee, args } => {
                if let Expr::Path(path) = &ast.expr(*callee).value
                    && self
                        .resolve_def(path.span)
                        .and_then(|id| self.program.hir.intrinsic(id))
                        == Some(Intrinsic::ResumeCtl)
                    && let Some(first) = args.first()
                    && let Expr::Path(k_path) = &ast.expr(first.value).value
                    && self.resolve_def(k_path.span) == Some(k_id)
                {
                    return args
                        .iter()
                        .skip(1)
                        .all(|a| self.span_free_of_def(ast.expr(a.value).span, k_id));
                }
                false
            }
            Expr::Block {
                statements,
                helpers,
            } => {
                if helpers
                    .iter()
                    .any(|&h| !self.span_free_of_def(ast.stmt(h).span, k_id))
                {
                    return false;
                }
                let Some((&last, init)) = statements.split_last() else {
                    return false;
                };
                for &stmt_id in init {
                    let stmt = ast.stmt(stmt_id);
                    if matches!(
                        &stmt.value.kind,
                        StmtKind::Defer { .. } | StmtKind::With(_) | StmtKind::WithCall { .. }
                    ) || matches!(&stmt.value.kind, StmtKind::Binding(b) if b.fallback.is_some())
                    {
                        return false;
                    }
                    if !self.span_free_of_def(stmt.span, k_id) {
                        return false;
                    }
                }
                let StmtKind::Expr(tail) = ast.stmt(last).value.kind else {
                    return false;
                };
                self.expr_is_strictly_tail_resumptive_ast(file, tail, k_id)
            }
            Expr::If {
                condition,
                yes,
                no: Some(no),
                ..
            } => {
                let cond_free = condition.items.iter().all(|item| match item {
                    lang_syntax::syntax::ConditionItem::Expr(e)
                    | lang_syntax::syntax::ConditionItem::Let { value: e, .. } => {
                        self.span_free_of_def(ast.expr(*e).span, k_id)
                    }
                });
                cond_free
                    && self.expr_is_strictly_tail_resumptive_ast(file, *yes, k_id)
                    && self.expr_is_strictly_tail_resumptive_ast(file, *no, k_id)
            }
            Expr::Match { value, arms, .. } => {
                if !self.span_free_of_def(ast.expr(*value).span, k_id) || arms.is_empty() {
                    return false;
                }
                arms.iter().all(|arm| {
                    !arm.any_case(&mut |_, guard, body| {
                        let guard_free = guard.is_none_or(|g| {
                            g.items.iter().all(|item| match item {
                                lang_syntax::syntax::ConditionItem::Expr(e)
                                | lang_syntax::syntax::ConditionItem::Let { value: e, .. } => {
                                    self.span_free_of_def(ast.expr(*e).span, k_id)
                                }
                            })
                        });
                        !(guard_free && self.expr_is_strictly_tail_resumptive_ast(file, body, k_id))
                    })
                })
            }
            Expr::GuardMatch { arms, .. } => {
                if arms.is_empty() {
                    return false;
                }
                arms.iter().all(|arm| match arm {
                    lang_syntax::syntax::GuardArm::Wildcard(body) => {
                        self.expr_is_strictly_tail_resumptive_ast(file, *body, k_id)
                    }
                    lang_syntax::syntax::GuardArm::Cond { condition, body } => {
                        let cond_free = condition.items.iter().all(|item| match item {
                            lang_syntax::syntax::ConditionItem::Expr(e)
                            | lang_syntax::syntax::ConditionItem::Let { value: e, .. } => {
                                self.span_free_of_def(ast.expr(*e).span, k_id)
                            }
                        });
                        cond_free && self.expr_is_strictly_tail_resumptive_ast(file, *body, k_id)
                    }
                })
            }
            _ => false,
        }
    }

    pub(super) fn inline_record_field_owners(
        &self,
        ctx: &WalkCtx,
        expr_id: ExprId,
    ) -> Option<BTreeMap<String, Option<Owner>>> {
        let mut cur = expr_id;
        while let Expr::Unary { op, value } = &self.ast(ctx.file).expr(cur).value
            && matches!(op.value.as_str(), "ref" | "^mut")
        {
            cur = *value;
        }
        let Expr::Record { fields, .. } = &self.ast(ctx.file).expr(cur).value else {
            return None;
        };
        let mut map = BTreeMap::new();
        for field in fields {
            let owner = if let Some(val) = field.value {
                self.callable_owner(ctx, val)
            } else if let Some(def_id) = self.resolve_def(field.name.span) {
                ctx.local_closures
                    .get(&def_id)
                    .copied()
                    .map(Owner::Closure)
                    .or_else(|| {
                        (self.program.hir.definition(def_id).kind == DefinitionKind::Function)
                            .then_some(Owner::Fn(def_id))
                    })
            } else {
                None
            };
            map.insert(field.name.value.clone(), owner);
        }
        Some(map)
    }

    pub(in crate::behavior) fn callable_owner(
        &self,
        ctx: &WalkCtx,
        expr_id: ExprId,
    ) -> Option<Owner> {
        let node = self.ast(ctx.file).expr(expr_id);
        match &node.value {
            Expr::Unary { op, value } if matches!(op.value.as_str(), "ref" | "^mut") => {
                self.callable_owner(ctx, *value)
            }
            Expr::Closure { .. } | Expr::Accessor(_) => Some(Owner::Closure(node.span)),
            Expr::Path(path) => {
                let def_id = self.resolve_def(path.span)?;
                if let Some(&closure_span) = ctx.local_closures.get(&def_id) {
                    Some(Owner::Closure(closure_span))
                } else if let Some(eff_id) = self.program.hir.operation_effect(def_id) {
                    let eff_name = &self.program.hir.definition(eff_id).name.value;
                    let op_short = &self.program.hir.definition(def_id).name.value;
                    let lookup_key = format!("{eff_name}::{op_short}");
                    ctx.handlers
                        .iter()
                        .rev()
                        .find(|(k, _, _)| k.op == lookup_key)
                        .and_then(|(_, _, owner)| *owner)
                        .or(Some(Owner::Fn(def_id)))
                } else if matches!(
                    self.program.hir.definition(def_id).kind,
                    DefinitionKind::Function | DefinitionKind::Primitive(_)
                ) {
                    Some(Owner::Fn(def_id))
                } else {
                    None
                }
            }
            _ => None,
        }
    }
}

pub(super) fn peel_trailing_record_expr(ast: &Ast, mut cur: ExprId) -> Option<ExprId> {
    loop {
        match &ast.expr(cur).value {
            Expr::Block { statements, .. } => {
                let last_stmt = *statements.last()?;
                let StmtKind::Expr(expr) = &ast.stmt(last_stmt).value.kind else {
                    return None;
                };
                cur = *expr;
            }
            Expr::Wrap { args, .. } => {
                let [arg] = args.as_slice() else {
                    return None;
                };
                cur = arg.value;
            }
            Expr::Record { spread: None, .. } => return Some(cur),
            _ => return None,
        }
    }
}

fn stmt_contains_transfer(ast: &Ast, stmt_id: StmtId) -> bool {
    match &ast.stmt(stmt_id).value.kind {
        StmtKind::Function(_)
        | StmtKind::Sub { .. }
        | StmtKind::ForeignUse { .. }
        | StmtKind::Type(_)
        | StmtKind::Effect { .. }
        | StmtKind::EffectAlias { .. }
        | StmtKind::ModuleForbids(_)
        | StmtKind::Import(_)
        | StmtKind::Error => false,
        StmtKind::Binding(binding) => {
            binding
                .value
                .is_some_and(|e| expr_contains_transfer(ast, e))
                || binding
                    .fallback
                    .is_some_and(|e| expr_contains_transfer(ast, e))
        }
        StmtKind::Defer { body, .. } | StmtKind::Expr(body) => expr_contains_transfer(ast, *body),
        StmtKind::With(handlers) => handlers
            .iter()
            .any(|h| expr_contains_transfer(ast, h.value)),
        StmtKind::WithCall { call, .. } => expr_contains_transfer(ast, *call),
    }
}

fn condition_contains_transfer(ast: &Ast, condition: &Condition) -> bool {
    condition.items.iter().any(|item| match item {
        lang_syntax::syntax::ConditionItem::Expr(e)
        | lang_syntax::syntax::ConditionItem::Let { value: e, .. } => {
            expr_contains_transfer(ast, *e)
        }
    })
}

pub(super) fn expr_contains_transfer(ast: &Ast, expr_id: ExprId) -> bool {
    match &ast.expr(expr_id).value {
        Expr::Transfer { .. } | Expr::TailJump { .. } => true,
        Expr::Path(_)
        | Expr::Unit
        | Expr::Literal(_)
        | Expr::Quote(_)
        | Expr::Meta(_)
        | Expr::Accessor(_)
        | Expr::Closure { .. }
        | Expr::Hole => false,
        Expr::Interpolated(parts) => parts.iter().any(|p| match p {
            StringPart::Text(_) => false,
            StringPart::Interpolation(e) => expr_contains_transfer(ast, *e),
        }),
        Expr::Block { statements, .. } => {
            statements.iter().any(|&s| stmt_contains_transfer(ast, s))
        }
        Expr::Derive { base, body, .. } => {
            expr_contains_transfer(ast, *base) || expr_contains_transfer(ast, *body)
        }
        Expr::Unary { value, .. } | Expr::Cast { value, .. } | Expr::Raw { base: value, .. } => {
            expr_contains_transfer(ast, *value)
        }
        Expr::Binary { left, right, .. } => {
            expr_contains_transfer(ast, *left) || expr_contains_transfer(ast, *right)
        }
        Expr::Pipeline { value, target, .. } => {
            expr_contains_transfer(ast, *value) || expr_contains_transfer(ast, *target)
        }
        Expr::Member { base, member, .. } => {
            expr_contains_transfer(ast, *base)
                || matches!(member, lang_syntax::syntax::Member::Computed(e) if expr_contains_transfer(ast, *e))
        }
        Expr::Index { base, index, .. } => {
            expr_contains_transfer(ast, *base) || expr_contains_transfer(ast, *index)
        }
        Expr::Range { start, end, .. } => {
            start.is_some_and(|e| expr_contains_transfer(ast, e))
                || end.is_some_and(|e| expr_contains_transfer(ast, e))
        }
        Expr::Call { callee, args } => {
            expr_contains_transfer(ast, *callee)
                || args.iter().any(|a| expr_contains_transfer(ast, a.value))
        }
        Expr::Wrap { args, .. } => args.iter().any(|a| expr_contains_transfer(ast, a.value)),
        Expr::DynamicMember { member, args, .. } => {
            expr_contains_transfer(ast, *member)
                || args
                    .iter()
                    .flatten()
                    .any(|a| expr_contains_transfer(ast, a.value))
        }
        Expr::Record { fields, spread, .. } => {
            fields
                .iter()
                .any(|f| f.value.is_some_and(|e| expr_contains_transfer(ast, e)))
                || spread.is_some_and(|e| expr_contains_transfer(ast, e))
        }
        Expr::MappedRecord {
            iterable, value, ..
        }
        | Expr::MappedTuple {
            iterable, value, ..
        } => expr_contains_transfer(ast, *iterable) || expr_contains_transfer(ast, *value),
        Expr::Array(items) | Expr::Tuple(items) => {
            items.iter().any(|&e| expr_contains_transfer(ast, e))
        }
        Expr::ArrayComp { source, body, .. } => {
            expr_contains_transfer(ast, *source) || expr_contains_transfer(ast, *body)
        }
        Expr::MapComp {
            source, key, value, ..
        } => {
            expr_contains_transfer(ast, *source)
                || expr_contains_transfer(ast, *key)
                || expr_contains_transfer(ast, *value)
        }
        Expr::Map(entries) => entries
            .iter()
            .any(|&(k, v)| expr_contains_transfer(ast, k) || expr_contains_transfer(ast, v)),
        Expr::If {
            condition, yes, no, ..
        } => {
            condition_contains_transfer(ast, condition)
                || expr_contains_transfer(ast, *yes)
                || no.is_some_and(|e| expr_contains_transfer(ast, e))
        }
        Expr::RecurLoop {
            inits, body, exit, ..
        } => {
            inits.iter().any(|i| expr_contains_transfer(ast, i.value))
                || expr_contains_transfer(ast, *body)
                || exit.is_some_and(|e| expr_contains_transfer(ast, e))
        }
        Expr::RecurJump { args } => args.iter().any(|a| expr_contains_transfer(ast, a.value)),
        Expr::Match { value, arms, .. } => {
            expr_contains_transfer(ast, *value)
                || arms
                    .iter()
                    .any(|arm| arm.any_expr(&mut |e| expr_contains_transfer(ast, e)))
        }
        Expr::GuardMatch { arms, .. } => arms.iter().any(|arm| match arm {
            lang_syntax::syntax::GuardArm::Wildcard(b) => expr_contains_transfer(ast, *b),
            lang_syntax::syntax::GuardArm::Cond { condition, body } => {
                condition_contains_transfer(ast, condition) || expr_contains_transfer(ast, *body)
            }
        }),
        Expr::In { value, target, .. } => {
            expr_contains_transfer(ast, *value)
                || match target {
                    lang_syntax::syntax::InTarget::Range { start, end, .. } => {
                        start.is_some_and(|e| expr_contains_transfer(ast, e))
                            || end.is_some_and(|e| expr_contains_transfer(ast, e))
                    }
                    lang_syntax::syntax::InTarget::Expr(e) => expr_contains_transfer(ast, *e),
                }
        }
    }
}
