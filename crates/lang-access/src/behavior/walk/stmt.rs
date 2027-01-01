use std::collections::BTreeMap;

use lang_hir::{DefinitionId, DefinitionKind};
use lang_source::span::{FileId, Span};
use lang_syntax::syntax::{
    Ast, Condition, Expr, ExprId, Handler, Pattern, StmtId, StmtKind, StringPart,
};
use lang_ty::Ty;

use crate::behavior::{
    BFact, BKind, Collector, ForbidCheck, ForbidTarget, Operation, Owner, RuleOrigin, WalkCtx,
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
        let saved_callables = ctx.local_callables.clone();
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
                        if !binding.storage.variable
                            && !matches!(
                                binding.storage.mode,
                                lang_syntax::syntax::Mode::Mut | lang_syntax::syntax::Mode::Shared
                            )
                        {
                            self.latent.bind(self.program, ctx.file, *pattern, *expr);
                        }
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
                            let immutable_slot = !binding.storage.variable
                                && binding.storage.slot_path.is_none()
                                && binding.storage.slot_expr.is_none()
                                && binding.storage.mode_path.is_none()
                                && !pat_storage.variable
                                && pat_storage.slot_path.is_none()
                                && pat_storage.slot_expr.is_none()
                                && pat_storage.mode_path.is_none();
                            if immutable_slot {
                                let source = self.ast(ctx.file).expr(*expr);
                                let owner = match &source.value {
                                    Expr::Closure { .. } | Expr::Accessor(_) => {
                                        Some(Owner::Closure(source.span))
                                    }
                                    Expr::Path(path)
                                        if let Some(id) = self.resolve_def(path.span) =>
                                    {
                                        ctx.local_callables.get(&id).copied().or_else(|| {
                                            (self.program.hir.definition(id).kind
                                                == DefinitionKind::Function
                                                && self.program.hir.operation_effect(id).is_none())
                                            .then_some(Owner::Fn(id))
                                        })
                                    }
                                    _ => None,
                                };
                                if let Some(owner) = owner {
                                    ctx.local_callables.insert(binding_id, owner);
                                }
                            }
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
                        local_callables: ctx.local_callables.clone(),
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
                    self.link_all_in_ctx(defer_owner, ctx, defer_origin);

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
                        if handler.is_ctl
                            && let Some(owner) = self.callable_owner(ctx, handler.value)
                        {
                            self.latent.handler(block_span, owner);
                        }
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
                        Expr::Unary { op, value } if op.value == "^" => *value,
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
                        for (index, eff) in effects.into_iter().enumerate() {
                            if let Some(eff_def) = self.program.effect_definition(&eff) {
                                for op_id in self.program.hir.effect_operations(eff_def) {
                                    let handler_key = Operation {
                                        id: op_id,
                                        effect: eff.clone(),
                                    };
                                    let op_owner =
                                        callee_def.map(|d| Owner::WithOp(d, index, op_id));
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
                | StmtKind::Macro(_)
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
        ctx.local_callables = saved_callables;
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
                self.latent
                    .continuation(k_id, ctx.owner, Owner::Closure(ast.expr(cur).span));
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
                let effect = self
                    .program
                    .effects
                    .effect_handler_ops
                    .get(&handler.operation.span)
                    .and_then(|ops| ops.iter().find(|op| op.operation == op_id))
                    .map_or_else(
                        || self.program.hir.effect_label(eff_def),
                        |op| op.effect_label.clone(),
                    );
                let handler_key = Operation { id: op_id, effect };
                let field_owner = fields
                    .as_ref()
                    .and_then(|map| map.get(op_short))
                    .copied()
                    .flatten();
                let owner = field_owner.unwrap_or_else(|| {
                    self.latent.handler_value(
                        ctx,
                        with_span,
                        op_id,
                        handler.value,
                        Some(op_short.clone()),
                    )
                });
                ctx.handlers.push((handler_key, with_span, Some(owner)));
            }
            return;
        }
        let handler_owner = self.callable_owner(ctx, handler.value);
        let Some(handler_key) = self
            .resolve_def(handler.operation.span)
            .and_then(|id| Operation::at(self.program, id, handler.operation.span))
        else {
            return;
        };
        let handler_span = self.ast(ctx.file).expr(handler.value).span;
        let resolved_op = self.resolve_def(handler.operation.span);
        if handler.is_ctl {
            let is_abort_only = resolved_op
                .is_some_and(|op_id| self.program.hir.is_abort_only_ctl_operation(op_id));
            let is_tail_resumptive = self
                .program
                .hir
                .tail_resumptive_ctl_k(ctx.file, handler.value)
                .is_some();
            if !is_abort_only && !is_tail_resumptive {
                self.seed_gc(
                    ctx,
                    with_span,
                    WitnessCause::CtlStack,
                    format!(
                        "`with {}` handler requires coroutine stack (use abort-only `fn ... @ctl -> never` or strictly tail-resumptive `Ctl::resume(k, ...)` in `@no(gc)`)",
                        handler_key.label(self.program)
                    ),
                );
            }
        }
        if let Some(op_id) = resolved_op
            && let Some(op_call) = self.program.callables.get(&op_id)
        {
            let forbids = op_call.effective_forbid_behaviors();
            if !forbids.is_empty() {
                let op_name = handler_key.label(self.program);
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
                op: handler_key.label(self.program),
                scope,
                handler_span,
            });
        }
        let owner = handler_owner.unwrap_or_else(|| {
            self.latent
                .handler_value(ctx, with_span, handler_key.id, handler.value, None)
        });
        ctx.handlers.push((handler_key, with_span, Some(owner)));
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
        Some(fields.iter().filter_map(|f| f.explicit_value()).collect())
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

    pub(super) fn inline_record_field_owners(
        &self,
        ctx: &WalkCtx,
        expr_id: ExprId,
    ) -> Option<BTreeMap<String, Option<Owner>>> {
        let mut cur = expr_id;
        while let Expr::Unary { op, value } = &self.ast(ctx.file).expr(cur).value
            && matches!(op.value.as_str(), "ref" | "^mut" | "mut")
        {
            cur = *value;
        }
        if let Expr::Path(path) = &self.ast(ctx.file).expr(cur).value
            && let Some(id) = self.resolve_def(path.span)
            && let Some(fields) = ctx.local_record_fields.get(&id)
        {
            // The handler may mutate captured state without replacing an
            // immutable method. Keep each field's independent identity.
            return Some(
                fields
                    .iter()
                    .filter(|(name, _)| self.is_non_var_record_field(id, name))
                    .map(|(name, target)| {
                        let owner = match target {
                            crate::behavior::KnownFieldTarget::Fn(id) => Owner::Fn(*id),
                            crate::behavior::KnownFieldTarget::Closure(span) => {
                                Owner::Closure(*span)
                            }
                        };
                        (name.clone(), Some(owner))
                    })
                    .collect(),
            );
        }
        let Expr::Record { fields, .. } = &self.ast(ctx.file).expr(cur).value else {
            return None;
        };
        let mut map = BTreeMap::new();
        for field in fields {
            let owner = if let Some(val) = field.explicit_value() {
                self.callable_owner(ctx, val)
            } else if let Some(def_id) = self.resolve_def(field.name.span) {
                ctx.local_callables.get(&def_id).copied().or_else(|| {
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
                if let Some(&owner) = ctx.local_callables.get(&def_id) {
                    Some(owner)
                } else if let Some(key) = Operation::at(self.program, def_id, path.span) {
                    ctx.handlers
                        .iter()
                        .rev()
                        .find(|(k, _, _)| *k == key)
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
        | StmtKind::Macro(_)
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
        | Expr::Macro(_)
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
            fields.iter().any(|f| {
                f.explicit_value()
                    .is_some_and(|e| expr_contains_transfer(ast, e))
            }) || spread.is_some_and(|e| expr_contains_transfer(ast, e))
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
        Expr::Per {
            source,
            state,
            body,
            exit,
            ..
        } => {
            expr_contains_transfer(ast, *source)
                || state
                    .as_deref()
                    .is_some_and(|st| expr_contains_transfer(ast, st.value))
                || expr_contains_transfer(ast, *body)
                || exit.is_some_and(|e| expr_contains_transfer(ast, e))
        }
        Expr::Loop {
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
