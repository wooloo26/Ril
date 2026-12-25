use super::*;

impl Analyzer<'_> {
    fn apply_primitive_signature(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        sig: Option<&lang_ty::Callable>,
        args: &[(usize, Mode, Datum)],
        span: Span,
    ) {
        let Some(sig) = sig else {
            return;
        };
        self.charge_call_effects(ctx, ledger, sig, None, false, span);
        for (index, _, value) in args {
            if sig
                .parameters
                .get(*index)
                .is_some_and(|p| matches!(p.mode, Mode::Mut | Mode::Shared))
            {
                self.mutate(ctx, ledger, value, span);
            }
        }
    }

    pub(super) fn primitive(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        (intrinsic, sig): (Option<lang_hir::Intrinsic>, Option<&lang_ty::Callable>),
        args: &[(usize, Mode, Datum)],
        syntax: &[Argument],
        span: Span,
    ) -> Datum {
        use lang_hir::Intrinsic;
        self.apply_primitive_signature(ctx, ledger, sig, args, span);
        let first = args
            .iter()
            .find(|(index, _, _)| *index == 0)
            .map(|(_, _, v)| v);
        match intrinsic {
            Some(Intrinsic::Panic) => {
                if !ctx.defers.is_empty() && ctx.reachable && !ctx.probing_defer {
                    let mut unwind_ledger = ledger.clone();
                    let mut unwind_ctx = ctx.clone();
                    self.run_defers(&mut unwind_ctx, &mut unwind_ledger, 0);
                }
                self.publish_at_exit(ctx, ledger, false);
            }
            Some(Intrinsic::UnwindCtl) => {
                if let Some(k) = first {
                    self.link_invocation(ctx, k);
                    ledger.consume_datum_linear(k);
                }
                if let Some(arg) = syntax.first()
                    && let Ty::Callable(c) = self.ty(self.ast(ctx.file).expr(arg.value).span)
                {
                    for effect in &c.effects {
                        if effect == "io" {
                            self.effect(ctx, ledger, "io", span);
                        } else {
                            for op in self.effect_operations(effect) {
                                if !self.program.hir.is_ctl_operation(op.id) {
                                    self.use_effect(
                                        ctx,
                                        ledger,
                                        crate::check::Obligation::Operation(op),
                                        span,
                                        None,
                                    );
                                }
                            }
                        }
                    }
                }
                return Datum::default();
            }
            Some(Intrinsic::Clone) => {
                if let Some(value) = first {
                    return self.clone_storage(
                        ctx,
                        ledger,
                        value,
                        (span, &[]),
                        crate::check::storage::ReadSite::Clone(span),
                    );
                }
                return Datum::source(span, Access::Mut, true);
            }
            Some(Intrinsic::SysArenaScope) => {
                if let Some((_, _, callback)) = args.iter().find(|(i, _, _)| *i == 1) {
                    self.invoke_callable_obligations(ctx, ledger, callback, span);
                    if callback.uses_ctl_handler
                        || callback
                            .latent_operations
                            .iter()
                            .any(|op| self.program.hir.is_ctl_operation(op.0))
                    {
                        self.error(
                            Code::E0616,
                            span,
                            "ctl cannot be performed across Sys::Arena::scope",
                        );
                    }
                    if let Some(action_arg) = syntax.get(1) {
                        self.check_arena_scope_escapes(ctx, action_arg.value);
                    }
                    if callback.result_fresh {
                        return Datum::source(span, Access::Mut, true);
                    }
                }
                return self.snapshot_value(span);
            }
            Some(Intrinsic::MetaDispatch) => {
                if let Some(val_arg) = syntax.first() {
                    let val_span = self.ast(ctx.file).expr(val_arg.value).span;
                    if let Some(val_datum) = first
                        && self.program.is_must_consume(self.ty(val_span))
                    {
                        ledger.consume_datum_linear(val_datum);
                    }
                }
                if let Some((_, _, callback)) = args.iter().find(|(i, _, _)| *i == 1) {
                    self.invoke_callable_obligations(ctx, ledger, callback, span);
                    if callback.result_fresh {
                        return Datum::source(span, Access::Mut, true);
                    }
                }
                return self.snapshot_value(span);
            }
            Some(Intrinsic::RecoverPanic) => {
                let has_forbidden_outer_handle = syntax.first().is_some_and(|arg| {
                    let arg_span = self.ast(ctx.file).expr(arg.value).span;
                    self.program
                        .hir
                        .references_within(arg_span)
                        .any(|(ref_span, def_id)| {
                            let def = self.program.hir.definition(def_id);
                            let is_outer = def.name.span.start < arg_span.start
                                || def.name.span.end > arg_span.end;
                            is_outer
                                && self.program.is_must_consume(
                                    self.program
                                        .types
                                        .get(&ref_span)
                                        .or_else(|| self.program.bindings.get(&def_id))
                                        .unwrap_or(&Ty::Unknown),
                                )
                        })
                });
                if has_forbidden_outer_handle
                    || first.is_some_and(|value| {
                        !value.latent_effects.is_empty()
                            || !value.latent_operations.is_empty()
                            || !value.latent_effect_vars.is_empty()
                            || !value.latent_direct_effect_vars.is_empty()
                            || value.latent_open_effect
                            || value.latent_direct_open_effect
                            || value.live_callable_state
                            || value.uses_ctl_handler
                            || value.roots.iter().any(|origin| {
                                origin.mode != Access::Immutable
                                    && (!origin.new || !origin.dependencies.is_empty())
                            })
                            || value
                                .members
                                .values()
                                .flat_map(Datum::origins)
                                .any(|origin| origin.mode != Access::Immutable)
                    })
                {
                    self.error(
                        Code::E0608,
                        span,
                        "panic containment cannot capture live state, outer ctl/must-consume handles, invoke ctl handlers, or emit an outward effect",
                    );
                }
                let mut result = Datum::source(span, Access::Mut, true);
                let known_fresh = first.is_some_and(|value| value.result_fresh);
                let sig_fresh = syntax.first().is_some_and(|arg| {
                    matches!(
                        self.ty(self.ast(ctx.file).expr(arg.value).span),
                        Ty::Callable(sig) if sig.result_mode == Mode::New
                    )
                });
                let payload = if known_fresh {
                    Datum::source(span, Access::Mut, true)
                } else if sig_fresh {
                    Datum::opaque_new(span)
                } else {
                    self.snapshot_value(span)
                };
                result
                    .members
                    .insert(Coordinate::Index("0".into()), payload);
                return result;
            }
            Some(Intrinsic::MapKeys) => {
                let mut out = Datum::source(span, Access::Mut, true);
                if let Some(map_datum) = first {
                    let mut key_datum =
                        ledger.project_schema(map_datum, Coordinate::MapKey, Mode::Plain);
                    key_datum.freeze();
                    key_datum.clear_linear();
                    out.members.insert(Coordinate::Dynamic, key_datum);
                }
                let out_ty = self.ty(span).clone();
                self.prune_immutable_members(&out_ty, &mut out);
                return out;
            }
            Some(Intrinsic::MapEntries) => {
                let mut out = Datum::source(span, Access::Mut, true);
                if let Some(map_datum) = first {
                    let mut key_datum =
                        ledger.project_schema(map_datum, Coordinate::MapKey, Mode::Plain);
                    key_datum.freeze();
                    key_datum.clear_linear();
                    if let Some(keys) = &map_datum.map_keys {
                        out.array_len = Some(keys.len());
                        for (idx, coord) in keys.iter().enumerate() {
                            let mut entry_val =
                                ledger.project_schema(map_datum, coord.clone(), Mode::Plain);
                            entry_val.freeze();
                            let mut pair = Datum::source(span, Access::Mut, true);
                            pair.members
                                .insert(Coordinate::Index("0".into()), key_datum.clone());
                            pair.members
                                .insert(Coordinate::Index("1".into()), entry_val);
                            out.members.insert(Coordinate::Index(idx.to_string()), pair);
                        }
                    } else {
                        let mut val_datum =
                            ledger.project_schema(map_datum, Coordinate::Dynamic, Mode::Plain);
                        val_datum.freeze();
                        let mut pair = Datum::source(span, Access::Mut, true);
                        pair.members
                            .insert(Coordinate::Index("0".into()), key_datum);
                        pair.members
                            .insert(Coordinate::Index("1".into()), val_datum);
                        out.members.insert(Coordinate::Dynamic, pair);
                    }
                    out.results.extend(map_datum.results.clone());
                }
                let out_ty = self.ty(span).clone();
                self.prune_immutable_members(&out_ty, &mut out);
                return out;
            }
            _ => {}
        }
        if sig.is_some_and(|sig| sig.result_mode == Mode::New)
            && (!self.program.is_value(self.ty(span))
                || self.program.is_must_consume(self.ty(span)))
        {
            let extracts_writable_member = matches!(
                intrinsic,
                Some(
                    Intrinsic::ArrayPop
                        | Intrinsic::MapRemove
                        | Intrinsic::MapReplace
                        | Intrinsic::MapPopEntry,
                )
            ) && syntax.first().is_some_and(|arg| {
                let container_ty = self.ty(self.ast(ctx.file).expr(arg.value).span);
                matches!(
                    self.schema_mode(container_ty, &Coordinate::Dynamic).0,
                    Mode::Mut | Mode::Shared
                )
            });
            return if extracts_writable_member {
                Datum::source(span, Access::Mut, true)
            } else {
                Datum::opaque_new(span)
            };
        }
        self.snapshot_value(span)
    }

    fn check_arena_scope_escapes(&mut self, ctx: &Context, action_expr: ExprId) {
        use lang_hir::{DefinitionId, Resolution};
        use lang_syntax::syntax::{Ast, ConditionItem, Expr, GuardArm, Pattern, StmtId, StmtKind};
        use std::collections::HashSet;

        let ast = self.ast(ctx.file);
        let action_node = ast.expr(action_expr);
        let scope_span = action_node.span;
        let body = match &action_node.value {
            Expr::Closure { body, .. } => *body,
            _ => return,
        };

        let is_outer_def = |def_id: DefinitionId| -> bool {
            let def_span = self.program.hir.definition(def_id).name.span;
            def_span.file != scope_span.file
                || def_span.start < scope_span.start
                || def_span.end > scope_span.end
        };

        let root_def_of_place = |ast: &Ast, mut cur: ExprId| -> Option<DefinitionId> {
            loop {
                match &ast.expr(cur).value {
                    Expr::Path(path) => {
                        return self
                            .program
                            .hir
                            .resolve(path.span)
                            .and_then(Resolution::definition);
                    }
                    Expr::Unary { value, .. }
                    | Expr::Index { base: value, .. }
                    | Expr::Member { base: value, .. }
                    | Expr::Raw { base: value, .. } => cur = *value,
                    _ => return None,
                }
            }
        };

        let expr_is_arena_alloc = |ast: &Ast, expr_id: ExprId| -> bool {
            let node = ast.expr(expr_id);
            let Some(ty) = self.program.types.get(&node.span) else {
                return false;
            };
            if self.program.is_immediate_nogc_scalar(ty) {
                return false;
            }
            match &node.value {
                Expr::Array(_) | Expr::ArrayComp { .. } => match ty.base_ty() {
                    Ty::Array(m) => self.program.is_flat_nogc_layout(&m.ty) == Some(true),
                    _ => false,
                },
                Expr::Record { .. } | Expr::Tuple(_) | Expr::Wrap { .. } | Expr::Index { .. } => {
                    self.program.is_flat_nogc_layout(ty) == Some(true)
                }
                Expr::Call { .. } => match ty.base_ty() {
                    Ty::Array(m) => self.program.is_flat_nogc_layout(&m.ty) == Some(true),
                    _ => self.program.is_flat_nogc_layout(ty) == Some(true),
                },
                _ => false,
            }
        };

        let mut arena_locals: HashSet<DefinitionId> = HashSet::new();
        let mut escapes: Vec<Span> = Vec::new();

        let expr_mentions_arena =
            |ast: &Ast, expr_id: ExprId, locals: &HashSet<DefinitionId>| -> bool {
                let node = ast.expr(expr_id);
                if let Some(ty) = self.program.types.get(&node.span)
                    && self.program.is_immediate_nogc_scalar(ty)
                {
                    return false;
                }
                if expr_is_arena_alloc(ast, expr_id) {
                    return true;
                }
                self.program
                    .hir
                    .references_within(node.span)
                    .any(|(_, def_id)| locals.contains(&def_id))
            };

        #[allow(clippy::too_many_arguments)]
        fn walk_stmts(
            this: &Analyzer<'_>,
            ast: &Ast,
            stmts: &[StmtId],
            is_outer_def: &impl Fn(DefinitionId) -> bool,
            root_def_of_place: &impl Fn(&Ast, ExprId) -> Option<DefinitionId>,
            expr_is_arena_alloc: &impl Fn(&Ast, ExprId) -> bool,
            expr_mentions_arena: &impl Fn(&Ast, ExprId, &HashSet<DefinitionId>) -> bool,
            arena_locals: &mut HashSet<DefinitionId>,
            escapes: &mut Vec<Span>,
        ) {
            for &stmt_id in stmts {
                match &ast.stmt(stmt_id).value.kind {
                    StmtKind::Binding(b) => {
                        if let Some(val) = b.value {
                            walk_expr(
                                this,
                                ast,
                                val,
                                is_outer_def,
                                root_def_of_place,
                                expr_is_arena_alloc,
                                expr_mentions_arena,
                                arena_locals,
                                escapes,
                            );
                            if let Pattern::Binding(_, name) = &ast.pattern(b.pattern).value
                                && let Some(def_id) = this.program.hir.def_by_name_span(name.span)
                                && expr_mentions_arena(ast, val, arena_locals)
                            {
                                arena_locals.insert(def_id);
                            }
                        }
                        if let Some(fb) = b.fallback {
                            walk_expr(
                                this,
                                ast,
                                fb,
                                is_outer_def,
                                root_def_of_place,
                                expr_is_arena_alloc,
                                expr_mentions_arena,
                                arena_locals,
                                escapes,
                            );
                        }
                    }
                    StmtKind::Expr(e) | StmtKind::Defer(e) => walk_expr(
                        this,
                        ast,
                        *e,
                        is_outer_def,
                        root_def_of_place,
                        expr_is_arena_alloc,
                        expr_mentions_arena,
                        arena_locals,
                        escapes,
                    ),
                    StmtKind::With(h) => walk_expr(
                        this,
                        ast,
                        h.value,
                        is_outer_def,
                        root_def_of_place,
                        expr_is_arena_alloc,
                        expr_mentions_arena,
                        arena_locals,
                        escapes,
                    ),
                    StmtKind::WithExpr { desugared, .. } => {
                        walk_expr(
                            this,
                            ast,
                            *desugared,
                            is_outer_def,
                            root_def_of_place,
                            expr_is_arena_alloc,
                            expr_mentions_arena,
                            arena_locals,
                            escapes,
                        );
                        break;
                    }
                    _ => {}
                }
            }
        }

        #[allow(clippy::too_many_arguments)]
        fn walk_expr(
            this: &Analyzer<'_>,
            ast: &Ast,
            expr_id: ExprId,
            is_outer_def: &impl Fn(DefinitionId) -> bool,
            root_def_of_place: &impl Fn(&Ast, ExprId) -> Option<DefinitionId>,
            expr_is_arena_alloc: &impl Fn(&Ast, ExprId) -> bool,
            expr_mentions_arena: &impl Fn(&Ast, ExprId, &HashSet<DefinitionId>) -> bool,
            arena_locals: &mut HashSet<DefinitionId>,
            escapes: &mut Vec<Span>,
        ) {
            let node = ast.expr(expr_id);
            match &node.value {
                Expr::Block { statements, .. } => walk_stmts(
                    this,
                    ast,
                    statements,
                    is_outer_def,
                    root_def_of_place,
                    expr_is_arena_alloc,
                    expr_mentions_arena,
                    arena_locals,
                    escapes,
                ),
                Expr::With {
                    handlers,
                    statements,
                    ..
                } => {
                    for h in handlers {
                        walk_expr(
                            this,
                            ast,
                            h.value,
                            is_outer_def,
                            root_def_of_place,
                            expr_is_arena_alloc,
                            expr_mentions_arena,
                            arena_locals,
                            escapes,
                        );
                    }
                    walk_stmts(
                        this,
                        ast,
                        statements,
                        is_outer_def,
                        root_def_of_place,
                        expr_is_arena_alloc,
                        expr_mentions_arena,
                        arena_locals,
                        escapes,
                    );
                }
                Expr::Binary { op, left, right } if op.value == "=" => {
                    walk_expr(
                        this,
                        ast,
                        *left,
                        is_outer_def,
                        root_def_of_place,
                        expr_is_arena_alloc,
                        expr_mentions_arena,
                        arena_locals,
                        escapes,
                    );
                    walk_expr(
                        this,
                        ast,
                        *right,
                        is_outer_def,
                        root_def_of_place,
                        expr_is_arena_alloc,
                        expr_mentions_arena,
                        arena_locals,
                        escapes,
                    );
                    let is_sys_buf_copy_assign = matches!(
                        &ast.expr(*left).value,
                        Expr::Index { base, safe: false, .. }
                            if this
                                .program
                                .types
                                .get(&ast.expr(*base).span)
                                .is_some_and(|bt| matches!(
                                    bt.erased_base(),
                                    Ty::Adt(adt) if this.program.hir.is_sys_buffer(adt.definition)
                                ))
                    );
                    if !is_sys_buf_copy_assign
                        && let Some(lhs_root) = root_def_of_place(ast, *left)
                        && is_outer_def(lhs_root)
                        && expr_mentions_arena(ast, *right, arena_locals)
                    {
                        escapes.push(ast.expr(*right).span);
                    }
                }
                Expr::Binary { left, right, .. } => {
                    walk_expr(
                        this,
                        ast,
                        *left,
                        is_outer_def,
                        root_def_of_place,
                        expr_is_arena_alloc,
                        expr_mentions_arena,
                        arena_locals,
                        escapes,
                    );
                    walk_expr(
                        this,
                        ast,
                        *right,
                        is_outer_def,
                        root_def_of_place,
                        expr_is_arena_alloc,
                        expr_mentions_arena,
                        arena_locals,
                        escapes,
                    );
                }
                Expr::Call { callee, args } => {
                    walk_expr(
                        this,
                        ast,
                        *callee,
                        is_outer_def,
                        root_def_of_place,
                        expr_is_arena_alloc,
                        expr_mentions_arena,
                        arena_locals,
                        escapes,
                    );
                    let is_nested_arena_scope = if let Expr::Path(path) = &ast.expr(*callee).value
                        && let Some(def_id) = this
                            .program
                            .hir
                            .resolve(path.span)
                            .and_then(Resolution::definition)
                    {
                        this.program.hir.intrinsic(def_id)
                            == Some(lang_hir::Intrinsic::SysArenaScope)
                    } else {
                        false
                    };
                    if is_nested_arena_scope {
                        return;
                    }
                    let mut has_outer_mut_target = false;
                    let mut arena_val_arg: Option<Span> = None;
                    for arg in args {
                        walk_expr(
                            this,
                            ast,
                            arg.value,
                            is_outer_def,
                            root_def_of_place,
                            expr_is_arena_alloc,
                            expr_mentions_arena,
                            arena_locals,
                            escapes,
                        );
                        let is_mut_arg = matches!(arg.mode, Mode::Mut | Mode::Shared)
                            || matches!(
                                &ast.expr(arg.value).value,
                                Expr::Unary { op, .. } if matches!(op.value.as_str(), "mut" | "^mut")
                            );
                        if is_mut_arg
                            && let Some(root) = root_def_of_place(ast, arg.value)
                            && is_outer_def(root)
                        {
                            has_outer_mut_target = true;
                        } else if !is_mut_arg && expr_mentions_arena(ast, arg.value, arena_locals) {
                            arena_val_arg = Some(ast.expr(arg.value).span);
                        }
                    }
                    if has_outer_mut_target && let Some(esc_span) = arena_val_arg {
                        escapes.push(esc_span);
                    }
                }
                Expr::If {
                    condition, yes, no, ..
                } => {
                    for item in &condition.items {
                        let e = match item {
                            ConditionItem::Expr(e) | ConditionItem::Let { value: e, .. } => *e,
                        };
                        walk_expr(
                            this,
                            ast,
                            e,
                            is_outer_def,
                            root_def_of_place,
                            expr_is_arena_alloc,
                            expr_mentions_arena,
                            arena_locals,
                            escapes,
                        );
                    }
                    walk_expr(
                        this,
                        ast,
                        *yes,
                        is_outer_def,
                        root_def_of_place,
                        expr_is_arena_alloc,
                        expr_mentions_arena,
                        arena_locals,
                        escapes,
                    );
                    if let Some(n) = no {
                        walk_expr(
                            this,
                            ast,
                            *n,
                            is_outer_def,
                            root_def_of_place,
                            expr_is_arena_alloc,
                            expr_mentions_arena,
                            arena_locals,
                            escapes,
                        );
                    }
                }
                Expr::Match { value, arms, .. } => {
                    walk_expr(
                        this,
                        ast,
                        *value,
                        is_outer_def,
                        root_def_of_place,
                        expr_is_arena_alloc,
                        expr_mentions_arena,
                        arena_locals,
                        escapes,
                    );
                    for arm in arms {
                        if let Some(g) = &arm.guard {
                            for item in &g.items {
                                let e = match item {
                                    ConditionItem::Expr(e)
                                    | ConditionItem::Let { value: e, .. } => *e,
                                };
                                walk_expr(
                                    this,
                                    ast,
                                    e,
                                    is_outer_def,
                                    root_def_of_place,
                                    expr_is_arena_alloc,
                                    expr_mentions_arena,
                                    arena_locals,
                                    escapes,
                                );
                            }
                        }
                        walk_expr(
                            this,
                            ast,
                            arm.body,
                            is_outer_def,
                            root_def_of_place,
                            expr_is_arena_alloc,
                            expr_mentions_arena,
                            arena_locals,
                            escapes,
                        );
                    }
                }
                Expr::GuardMatch { arms, .. } => {
                    for arm in arms {
                        match arm {
                            GuardArm::Wildcard(body) => {
                                walk_expr(
                                    this,
                                    ast,
                                    *body,
                                    is_outer_def,
                                    root_def_of_place,
                                    expr_is_arena_alloc,
                                    expr_mentions_arena,
                                    arena_locals,
                                    escapes,
                                );
                            }
                            GuardArm::Cond { condition, body } => {
                                for item in &condition.items {
                                    let e = match item {
                                        ConditionItem::Expr(e)
                                        | ConditionItem::Let { value: e, .. } => *e,
                                    };
                                    walk_expr(
                                        this,
                                        ast,
                                        e,
                                        is_outer_def,
                                        root_def_of_place,
                                        expr_is_arena_alloc,
                                        expr_mentions_arena,
                                        arena_locals,
                                        escapes,
                                    );
                                }
                                walk_expr(
                                    this,
                                    ast,
                                    *body,
                                    is_outer_def,
                                    root_def_of_place,
                                    expr_is_arena_alloc,
                                    expr_mentions_arena,
                                    arena_locals,
                                    escapes,
                                );
                            }
                        }
                    }
                }
                Expr::RecurLoop {
                    inits, body, exit, ..
                } => {
                    for init in inits {
                        walk_expr(
                            this,
                            ast,
                            init.value,
                            is_outer_def,
                            root_def_of_place,
                            expr_is_arena_alloc,
                            expr_mentions_arena,
                            arena_locals,
                            escapes,
                        );
                    }
                    walk_expr(
                        this,
                        ast,
                        *body,
                        is_outer_def,
                        root_def_of_place,
                        expr_is_arena_alloc,
                        expr_mentions_arena,
                        arena_locals,
                        escapes,
                    );
                    if let Some(e) = exit {
                        walk_expr(
                            this,
                            ast,
                            *e,
                            is_outer_def,
                            root_def_of_place,
                            expr_is_arena_alloc,
                            expr_mentions_arena,
                            arena_locals,
                            escapes,
                        );
                    }
                }
                Expr::RecurIn { source, body, .. } => {
                    walk_expr(
                        this,
                        ast,
                        *source,
                        is_outer_def,
                        root_def_of_place,
                        expr_is_arena_alloc,
                        expr_mentions_arena,
                        arena_locals,
                        escapes,
                    );
                    walk_expr(
                        this,
                        ast,
                        *body,
                        is_outer_def,
                        root_def_of_place,
                        expr_is_arena_alloc,
                        expr_mentions_arena,
                        arena_locals,
                        escapes,
                    );
                }
                Expr::Pipeline { value, target, .. } => {
                    walk_expr(
                        this,
                        ast,
                        *value,
                        is_outer_def,
                        root_def_of_place,
                        expr_is_arena_alloc,
                        expr_mentions_arena,
                        arena_locals,
                        escapes,
                    );
                    walk_expr(
                        this,
                        ast,
                        *target,
                        is_outer_def,
                        root_def_of_place,
                        expr_is_arena_alloc,
                        expr_mentions_arena,
                        arena_locals,
                        escapes,
                    );
                }
                Expr::Unary { value, .. }
                | Expr::Cast { value, .. }
                | Expr::Raw { base: value, .. } => walk_expr(
                    this,
                    ast,
                    *value,
                    is_outer_def,
                    root_def_of_place,
                    expr_is_arena_alloc,
                    expr_mentions_arena,
                    arena_locals,
                    escapes,
                ),
                Expr::Index { base, index, .. } => {
                    walk_expr(
                        this,
                        ast,
                        *base,
                        is_outer_def,
                        root_def_of_place,
                        expr_is_arena_alloc,
                        expr_mentions_arena,
                        arena_locals,
                        escapes,
                    );
                    walk_expr(
                        this,
                        ast,
                        *index,
                        is_outer_def,
                        root_def_of_place,
                        expr_is_arena_alloc,
                        expr_mentions_arena,
                        arena_locals,
                        escapes,
                    );
                }
                Expr::Closure { body, .. } => {
                    walk_expr(
                        this,
                        ast,
                        *body,
                        is_outer_def,
                        root_def_of_place,
                        expr_is_arena_alloc,
                        expr_mentions_arena,
                        arena_locals,
                        escapes,
                    );
                }
                _ => {}
            }
        }

        walk_expr(
            self,
            ast,
            body,
            &is_outer_def,
            &root_def_of_place,
            &expr_is_arena_alloc,
            &expr_mentions_arena,
            &mut arena_locals,
            &mut escapes,
        );
        for esc_span in escapes {
            self.error(
                Code::E0607,
                esc_span,
                "arena-allocated value cannot escape Sys::Arena::scope",
            );
        }
    }
}
