use std::collections::{BTreeMap, BTreeSet};

use lang_hir::{DefinitionId, DefinitionKind, Intrinsic, Program, Resolution};
use lang_source::span::{FileId, Span};
use lang_syntax::syntax::{
    Ast, Condition, Expr, ExprId, Handler, Mode, Pattern, StmtId, StmtKind, StringPart,
};
use lang_ty::Ty;

use super::{
    BFact, BKind, ClosureMeta, Collector, DirectBehaviorSite, FactoryFieldTarget, HandlerKey,
    KnownFieldTarget, Owner, RuleOrigin, WalkCtx, WithSiteFact, WitnessCause,
};
use crate::horn;

impl<'a> Collector<'a> {
    pub(super) fn ast(&self, file: FileId) -> &'a Ast {
        &self.program.hir.file(file).ast
    }

    pub(super) fn resolve_def(&self, span: Span) -> Option<DefinitionId> {
        self.program
            .hir
            .resolve(span)
            .and_then(Resolution::definition)
    }

    pub(super) fn push_rule(&mut self, rule: horn::Rule<BFact>, origin: RuleOrigin) {
        self.rules.push(rule);
        self.origins.push(origin);
    }

    pub(super) fn seed(&mut self, owner: Owner, kind: BKind, origin: RuleOrigin) {
        self.push_rule(
            horn::Rule {
                premises: Vec::new(),
                conclusion: BFact { owner, kind },
            },
            origin,
        );
    }

    pub(super) fn seed_in_ctx(&mut self, ctx: &WalkCtx, kind: BKind, origin: RuleOrigin) {
        self.seed(ctx.owner, kind, origin.clone());
        if kind == BKind::Panic {
            for &post in &ctx.active_post_defers {
                self.seed(post, BKind::Panic, origin.clone());
            }
        }
    }

    pub(super) fn link(&mut self, from: Owner, to: Owner, kind: BKind, origin: RuleOrigin) {
        if from == to {
            return;
        }
        self.push_rule(
            horn::Rule {
                premises: vec![BFact { owner: from, kind }],
                conclusion: BFact { owner: to, kind },
            },
            origin,
        );
    }

    pub(super) fn link_in_ctx(
        &mut self,
        from: Owner,
        ctx: &WalkCtx,
        kind: BKind,
        origin: RuleOrigin,
    ) {
        self.link(from, ctx.owner, kind, origin.clone());
        if kind == BKind::Panic {
            for &post in &ctx.active_post_defers {
                self.link(from, post, BKind::Panic, origin.clone());
            }
        }
    }

    pub(super) fn link_all_in_ctx(&mut self, from: Owner, ctx: &WalkCtx, origin: RuleOrigin) {
        self.link_in_ctx(from, ctx, BKind::Panic, origin.clone());
        self.link_in_ctx(from, ctx, BKind::Abort, origin.clone());
        self.link_in_ctx(from, ctx, BKind::Diverge, origin);
    }

    pub(super) fn walk_items(
        &mut self,
        file: FileId,
        items: &[StmtId],
        user_file: bool,
        reachable_stdlib: Option<&std::collections::HashSet<DefinitionId>>,
        all_fns: &mut Vec<DefinitionId>,
    ) {
        for &stmt_id in items {
            let stmt = self.ast(file).stmt(stmt_id);
            match &stmt.value.kind {
                StmtKind::Function(function) => {
                    if let Some(def_id) = self.resolve_def(function.name.span) {
                        if function.body.is_some()
                            && reachable_stdlib.is_some_and(|set| !set.contains(&def_id))
                        {
                            continue;
                        }
                        all_fns.push(def_id);
                        self.walk_function(file, def_id, function, user_file, all_fns);
                    }
                }
                StmtKind::Sub { items, .. } | StmtKind::Decl { items, .. } => {
                    self.walk_items(file, items, user_file, reachable_stdlib, all_fns);
                }
                _ => {}
            }
        }
    }

    fn walk_function(
        &mut self,
        file: FileId,
        def_id: DefinitionId,
        function: &lang_syntax::syntax::Function,
        user_file: bool,
        all_fns: &mut Vec<DefinitionId>,
    ) {
        // Compile-time `meta fn` runs under `E0811` static step budget and never executes at runtime.
        if function.is_meta {
            return;
        }

        let owner = Owner::Fn(def_id);

        // Walk `where` helpers attached to the function first so helper functions are registered.
        self.walk_items(file, &function.helpers, user_file, None, all_fns);

        // Bodyless stdlib primitives & `decl` FFI functions: seed exact runtime failure/termination traits.
        if function.body.is_none() {
            if self.program.hir.is_decl_fn(def_id) {
                let name = display_def_name(&self.program.hir, def_id);
                let returns_ffi_error = self.program.callables.get(&def_id).is_some_and(|call| {
                    let mut res = &call.result;
                    while let lang_ty::Ty::Refined(base, _) = res {
                        res = base;
                    }
                    if let lang_ty::Ty::Adt(adt) = res
                        && self.program.hir.std_type(adt.definition)
                            == Some(lang_hir::StdType::Result)
                        && let Some(lang_ty::GenericValue::Type(err_ty)) = adt.arguments.get(1)
                    {
                        let mut err = err_ty;
                        while let lang_ty::Ty::Refined(base, _) = err {
                            err = base;
                        }
                        matches!(err, lang_ty::Ty::Adt(err_adt) if self.program.hir.is_ffi_error(err_adt.definition))
                    } else {
                        false
                    }
                });
                let mk_origin = || RuleOrigin {
                    at: None,
                    call: Some(name.clone()),
                    cause: Some(WitnessCause::Ffi),
                    detail: None,
                    follow_premise: None,
                };
                self.seed(owner, BKind::Abort, mk_origin());
                self.seed(owner, BKind::Diverge, mk_origin());
                if !returns_ffi_error {
                    self.seed(owner, BKind::Panic, mk_origin());
                }
                return;
            }
            if let Some(intrinsic) = self.program.hir.intrinsic(def_id) {
                let name = display_def_name(&self.program.hir, def_id);
                match intrinsic {
                    Intrinsic::Panic => {
                        self.seed(
                            owner,
                            BKind::Panic,
                            RuleOrigin {
                                at: None,
                                call: Some(name),
                                cause: Some(WitnessCause::Panic),
                                detail: None,
                                follow_premise: None,
                            },
                        );
                    }
                    Intrinsic::ReadStdinBytes
                    | Intrinsic::ReadStdinLine
                    | Intrinsic::ReadStdinExact
                    | Intrinsic::ProcRun
                    | Intrinsic::ProcExit
                    | Intrinsic::ProcWait
                    | Intrinsic::TimeSleepMs => {
                        self.seed(
                            owner,
                            BKind::Diverge,
                            RuleOrigin {
                                at: None,
                                call: Some(name),
                                cause: Some(WitnessCause::Ffi),
                                detail: None,
                                follow_premise: None,
                            },
                        );
                    }
                    _ => {}
                }
            }
            return;
        }

        let mut formal_indices = BTreeMap::new();
        for (idx, param) in function.signature.params.iter().enumerate() {
            if let Some(name) = &param.name
                && let Some(param_id) = self.resolve_def(name.span)
            {
                formal_indices.insert(param_id, idx);
            }
        }

        let parametric_formals: BTreeSet<DefinitionId> = formal_indices.keys().copied().collect();

        let mut ctx = WalkCtx {
            owner,
            enclosing_fn: Some(def_id),
            file,
            in_defer: false,
            formal_indices,
            parametric_formals,
            local_closures: BTreeMap::new(),
            local_record_fields: BTreeMap::new(),
            non_zero_locals: BTreeSet::new(),
            active_post_defers: Vec::new(),
            handlers: Vec::new(),
            user_file,
        };

        if let Some(body) = function.body {
            self.walk_expr(&mut ctx, body, all_fns);
        }
    }

    fn walk_block(
        &mut self,
        ctx: &mut WalkCtx,
        statements: &[StmtId],
        helpers: &[StmtId],
        block_span: Span,
        all_fns: &mut Vec<DefinitionId>,
    ) {
        self.walk_items(ctx.file, helpers, ctx.user_file, None, all_fns);
        let saved_post_defers = ctx.active_post_defers.len();
        let saved_handlers = ctx.handlers.len();
        let saved_closures = ctx.local_closures.clone();
        let saved_record_fields = ctx.local_record_fields.clone();
        let saved_non_zero = ctx.non_zero_locals.clone();

        for &stmt_id in statements {
            let stmt = self.ast(ctx.file).stmt(stmt_id);
            let stmt_span = stmt.span;
            match &stmt.value.kind {
                StmtKind::Function(function) => {
                    if let Some(def_id) = self.resolve_def(function.name.span) {
                        all_fns.push(def_id);
                        self.walk_function(ctx.file, def_id, function, ctx.user_file, all_fns);
                    }
                }
                StmtKind::Sub { items, .. } | StmtKind::Decl { items, .. } => {
                    self.walk_items(ctx.file, items, ctx.user_file, None, all_fns);
                }
                StmtKind::Binding(binding) => {
                    let pattern = &binding.pattern;
                    let value = &binding.value;
                    let fallback = &binding.fallback;
                    if let Some(expr) = value {
                        self.walk_expr(ctx, *expr, all_fns);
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
                StmtKind::Defer(body) => {
                    let defer_owner = Owner::Defer(stmt_span);
                    let post_owner = Owner::PostDefer(stmt_span);

                    // Walk defer body under its own child owner with `in_defer = true`.
                    let mut defer_ctx = WalkCtx {
                        owner: defer_owner,
                        enclosing_fn: ctx.enclosing_fn,
                        file: ctx.file,
                        in_defer: true,
                        formal_indices: ctx.formal_indices.clone(),
                        parametric_formals: ctx.parametric_formals.clone(),
                        local_closures: ctx.local_closures.clone(),
                        local_record_fields: ctx.local_record_fields.clone(),
                        non_zero_locals: ctx.non_zero_locals.clone(),
                        active_post_defers: Vec::new(),
                        handlers: ctx.handlers.clone(),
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
                StmtKind::With(handler) => {
                    let scope = Span::new(ctx.file, stmt_span.start, block_span.end);
                    self.register_handler(ctx, handler, stmt_span, scope, all_fns);
                }
                StmtKind::WithExpr { desugared, .. } => {
                    self.walk_expr(ctx, *desugared, all_fns);
                    break;
                }
                StmtKind::Expr(expr) => {
                    self.walk_expr(ctx, *expr, all_fns);
                }
                StmtKind::Type(_)
                | StmtKind::Effect { .. }
                | StmtKind::Import(_)
                | StmtKind::Resource(_)
                | StmtKind::Error => {}
            }
        }

        ctx.active_post_defers.truncate(saved_post_defers);
        ctx.handlers.truncate(saved_handlers);
        ctx.local_closures = saved_closures;
        ctx.local_record_fields = saved_record_fields;
        ctx.non_zero_locals = saved_non_zero;
    }

    fn register_handler(
        &mut self,
        ctx: &mut WalkCtx,
        handler: &Handler,
        with_span: Span,
        scope: Span,
        all_fns: &mut Vec<DefinitionId>,
    ) {
        self.walk_expr(ctx, handler.value, all_fns);
        if let Some(eff_def) = self.resolve_def(handler.operation.span)
            && matches!(
                self.program.hir.definition(eff_def).kind,
                DefinitionKind::Effect(_)
            )
        {
            let fields = self.inline_record_field_owners(ctx, handler.value);
            if ctx.user_file {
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
            for op_id in self.program.hir.effect_operations(eff_def) {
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
        if ctx.user_file {
            let handler_span = self.ast(ctx.file).expr(handler.value).span;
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

    fn inline_record_field_owners(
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

    pub(super) fn callable_owner(&self, ctx: &WalkCtx, expr_id: ExprId) -> Option<Owner> {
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
                } else if self.program.hir.definition(def_id).kind == DefinitionKind::Function {
                    Some(Owner::Fn(def_id))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    pub(super) fn walk_expr(
        &mut self,
        ctx: &mut WalkCtx,
        expr_id: ExprId,
        all_fns: &mut Vec<DefinitionId>,
    ) {
        let node = self.ast(ctx.file).expr(expr_id);
        let span = node.span;
        match &node.value {
            Expr::Path(_)
            | Expr::Unit
            | Expr::Literal(_)
            | Expr::Quote(_)
            | Expr::Meta(_)
            | Expr::MetaBlock { .. }
            | Expr::Accessor(_)
            | Expr::Hole => {}
            Expr::Interpolated(parts) => {
                for part in parts {
                    if let StringPart::Interpolation(inner) = part {
                        self.walk_expr(ctx, *inner, all_fns);
                    }
                }
            }
            Expr::Block {
                statements,
                helpers,
            } => {
                self.walk_block(ctx, statements, helpers, span, all_fns);
            }
            Expr::With {
                handlers,
                statements,
                helpers,
            } => {
                let saved = ctx.handlers.len();
                for handler in handlers {
                    self.register_handler(ctx, handler, span, span, all_fns);
                }
                self.walk_block(ctx, statements, helpers, span, all_fns);
                ctx.handlers.truncate(saved);
            }
            Expr::Derive { base, body, .. } => {
                self.walk_expr(ctx, *base, all_fns);
                self.walk_expr(ctx, *body, all_fns);
            }
            Expr::Unary { value, .. } => {
                self.walk_expr(ctx, *value, all_fns);
            }
            Expr::Binary { op, left, right } => {
                let op_str = op.value.as_str();
                // Assignment to `map[k] = v` inserts safely without panicking; array `xs[i] = v` panics OOB.
                if op_str == "=" {
                    if let Expr::Index {
                        base,
                        index,
                        safe: false,
                    } = &self.ast(ctx.file).expr(*left).value
                    {
                        self.walk_expr(ctx, *base, all_fns);
                        self.walk_expr(ctx, *index, all_fns);
                        let left_span = self.ast(ctx.file).expr(*left).span;
                        let base_ty = self.program.types.get(&self.ast(ctx.file).expr(*base).span);
                        if !matches!(base_ty, Some(Ty::Map(..)))
                            && !self.program.proofs.proved_ops.contains(&left_span)
                        {
                            self.seed_in_ctx(
                                ctx,
                                BKind::Panic,
                                RuleOrigin {
                                    at: Some(left_span),
                                    call: None,
                                    cause: Some(WitnessCause::IndexOob),
                                    detail: None,
                                    follow_premise: None,
                                },
                            );
                        }
                    } else {
                        self.walk_expr(ctx, *left, all_fns);
                    }
                    self.walk_expr(ctx, *right, all_fns);
                    return;
                }
                self.walk_expr(ctx, *left, all_fns);
                self.walk_expr(ctx, *right, all_fns);
                let left_ty = self.program.types.get(&self.ast(ctx.file).expr(*left).span);
                match op_str {
                    "/" | "%" | "/=" | "%=" if matches!(left_ty, Some(Ty::Int) | None) => {
                        if !self.program.proofs.proved_ops.contains(&span) {
                            self.seed_in_ctx(
                                ctx,
                                BKind::Panic,
                                RuleOrigin {
                                    at: Some(span),
                                    call: None,
                                    cause: Some(WitnessCause::DivZero),
                                    detail: None,
                                    follow_premise: None,
                                },
                            );
                        }
                    }
                    "<<" | ">>" | "<<=" | ">>="
                        if !self.program.proofs.proved_ops.contains(&span) =>
                    {
                        self.seed_in_ctx(
                            ctx,
                            BKind::Panic,
                            RuleOrigin {
                                at: Some(span),
                                call: None,
                                cause: Some(WitnessCause::ShiftBounds),
                                detail: None,
                                follow_premise: None,
                            },
                        );
                    }
                    _ => {}
                }
            }
            Expr::Cast { value, .. } => {
                self.walk_expr(ctx, *value, all_fns);
            }
            Expr::Pipeline { value, target, .. } => {
                self.walk_expr(ctx, *value, all_fns);
                let target_node = self.ast(ctx.file).expr(*target);
                match &target_node.value {
                    Expr::Call { callee, args } => {
                        let mut full_args = Vec::with_capacity(args.len() + 1);
                        full_args.push(*value);
                        for arg in args {
                            full_args.push(arg.value);
                        }
                        self.walk_call_like(ctx, span, *callee, &full_args, all_fns);
                    }
                    _ => {
                        self.walk_call_like(ctx, span, *target, &[*value], all_fns);
                    }
                }
            }
            Expr::Raw { base, .. } => self.walk_expr(ctx, *base, all_fns),
            Expr::Member { base, member, .. } => {
                self.walk_expr(ctx, *base, all_fns);
                if let lang_syntax::syntax::Member::Computed(idx) = member {
                    self.walk_expr(ctx, *idx, all_fns);
                }
            }
            Expr::Index { base, index, safe } => {
                self.walk_expr(ctx, *base, all_fns);
                self.walk_expr(ctx, *index, all_fns);
                if !*safe && !self.program.proofs.proved_ops.contains(&span) {
                    self.seed_in_ctx(
                        ctx,
                        BKind::Panic,
                        RuleOrigin {
                            at: Some(span),
                            call: None,
                            cause: Some(WitnessCause::IndexOob),
                            detail: None,
                            follow_premise: None,
                        },
                    );
                }
            }
            Expr::Range { start, end, .. } => {
                if let Some(s) = start {
                    self.walk_expr(ctx, *s, all_fns);
                }
                if let Some(e) = end {
                    self.walk_expr(ctx, *e, all_fns);
                }
            }
            Expr::Call { callee, args } => {
                let arg_ids: Vec<ExprId> = args.iter().map(|a| a.value).collect();
                self.walk_call_like(ctx, span, *callee, &arg_ids, all_fns);
            }
            Expr::Wrap { args, .. } => {
                for arg in args {
                    self.walk_expr(ctx, arg.value, all_fns);
                }
            }
            Expr::Record { fields, spread, .. } => {
                for field in fields {
                    if let Some(v) = field.value {
                        self.walk_expr(ctx, v, all_fns);
                    }
                }
                if let Some(spread_id) = spread {
                    self.walk_expr(ctx, *spread_id, all_fns);
                }
            }
            Expr::Array(items) | Expr::Tuple(items) => {
                for &item in items {
                    self.walk_expr(ctx, item, all_fns);
                }
            }
            Expr::Map(entries) => {
                for &(k, v) in entries {
                    self.walk_expr(ctx, k, all_fns);
                    self.walk_expr(ctx, v, all_fns);
                }
            }
            Expr::If {
                is_meta,
                condition,
                yes,
                no,
            } => {
                if *is_meta && let Some(&branch) = self.program.staging.meta_if_decisions.get(&span)
                {
                    if branch {
                        self.walk_expr(ctx, *yes, all_fns);
                    } else if let Some(no_expr) = no {
                        self.walk_expr(ctx, *no_expr, all_fns);
                    }
                    return;
                }
                self.walk_condition(ctx, condition, all_fns);
                self.walk_expr(ctx, *yes, all_fns);
                if let Some(no_expr) = no {
                    self.walk_expr(ctx, *no_expr, all_fns);
                }
            }
            Expr::RecurLoop {
                allow_diverge,
                inits,
                spec,
                body,
                exit,
            } => {
                for init in inits {
                    self.walk_expr(ctx, init.value, all_fns);
                }
                if !self.program.proofs.proved_terminating_loops.contains(&span) {
                    self.seed_in_ctx(
                        ctx,
                        BKind::Diverge,
                        RuleOrigin {
                            at: Some(span),
                            call: None,
                            cause: Some(WitnessCause::Loop),
                            detail: None,
                            follow_premise: None,
                        },
                    );
                    self.direct_diverges.push(DirectBehaviorSite {
                        span,
                        enclosing_fn: ctx.enclosing_fn,
                        cause: WitnessCause::Loop,
                        detail: Some(if *allow_diverge {
                            "explicit `recur @diverge` loop".into()
                        } else {
                            "unproved `recur` loop".into()
                        }),
                        explicit: *allow_diverge,
                    });
                }
                self.walk_block(ctx, &[], &spec.helpers, span, all_fns);
                self.walk_expr(ctx, *body, all_fns);
                if let Some(exit) = exit {
                    self.walk_expr(ctx, *exit, all_fns);
                }
            }
            Expr::RecurIn {
                source, spec, body, ..
            } => {
                self.walk_expr(ctx, *source, all_fns);
                self.walk_block(ctx, &[], &spec.helpers, span, all_fns);
                self.walk_expr(ctx, *body, all_fns);
            }
            Expr::ArrayComp { source, body, .. } => {
                self.walk_expr(ctx, *source, all_fns);
                self.walk_expr(ctx, *body, all_fns);
            }
            Expr::MapComp {
                source, key, value, ..
            } => {
                self.walk_expr(ctx, *source, all_fns);
                self.walk_expr(ctx, *key, all_fns);
                self.walk_expr(ctx, *value, all_fns);
            }
            Expr::RecurJump { args } => {
                for arg in args {
                    self.walk_expr(ctx, arg.value, all_fns);
                }
            }
            Expr::Match {
                is_meta,
                value,
                arms,
                ..
            } => {
                if *is_meta
                    && let Some(&chosen) = self.program.staging.meta_match_decisions.get(&span)
                    && let Some(arm) = arms.get(chosen)
                {
                    self.walk_expr(ctx, arm.body, all_fns);
                    return;
                }
                self.walk_expr(ctx, *value, all_fns);
                for arm in arms {
                    self.walk_pattern_exprs(ctx, arm.pattern, all_fns);
                    if let Some(guard) = &arm.guard {
                        self.walk_condition(ctx, guard, all_fns);
                    }
                    self.walk_expr(ctx, arm.body, all_fns);
                }
            }
            Expr::GuardMatch { is_meta, arms } => {
                if *is_meta
                    && let Some(&chosen) = self.program.staging.meta_match_decisions.get(&span)
                    && let Some(arm) = arms.get(chosen)
                {
                    match arm {
                        lang_syntax::syntax::GuardArm::Wildcard(body) => {
                            self.walk_expr(ctx, *body, all_fns);
                        }
                        lang_syntax::syntax::GuardArm::Cond { condition, body } => {
                            if condition.has_let() {
                                self.walk_condition(ctx, condition, all_fns);
                            }
                            self.walk_expr(ctx, *body, all_fns);
                        }
                    }
                    return;
                }
                for arm in arms {
                    match arm {
                        lang_syntax::syntax::GuardArm::Wildcard(body) => {
                            self.walk_expr(ctx, *body, all_fns);
                        }
                        lang_syntax::syntax::GuardArm::Cond { condition, body } => {
                            self.walk_condition(ctx, condition, all_fns);
                            self.walk_expr(ctx, *body, all_fns);
                        }
                    }
                }
            }
            Expr::Closure { params, body, .. } => {
                let closure_owner = Owner::Closure(span);
                let mut formal_indices = BTreeMap::new();
                let mut parametric_formals = ctx.parametric_formals.clone();
                for (idx, param) in params.iter().enumerate() {
                    if let Some(name) = &param.name
                        && let Some(id) = self.resolve_def(name.span)
                    {
                        formal_indices.insert(id, idx);
                        parametric_formals.insert(id);
                    }
                }
                let mut closure_ctx = WalkCtx {
                    owner: closure_owner,
                    enclosing_fn: ctx.enclosing_fn,
                    file: ctx.file,
                    in_defer: false,
                    formal_indices,
                    parametric_formals,
                    local_closures: BTreeMap::new(),
                    local_record_fields: ctx.local_record_fields.clone(),
                    non_zero_locals: BTreeSet::new(),
                    active_post_defers: Vec::new(),
                    handlers: Vec::new(), // Route 1: closures never capture outer `with` handlers!
                    user_file: ctx.user_file,
                };
                self.walk_expr(&mut closure_ctx, *body, all_fns);

                if ctx.user_file {
                    let captures = self.collect_closure_captures(span);
                    let effect_ops = self.collect_closure_effect_ops(span);
                    self.closures_meta.push(ClosureMeta {
                        span,
                        enclosing: ctx.enclosing_fn,
                        captures,
                        effect_ops,
                    });
                }
            }
            Expr::In { value, target, .. } => {
                self.walk_expr(ctx, *value, all_fns);
                match target {
                    lang_syntax::syntax::InTarget::Range { start, end, .. } => {
                        for &bound in start.iter().chain(end) {
                            self.walk_expr(ctx, bound, all_fns);
                        }
                    }
                    lang_syntax::syntax::InTarget::Expr(t) => {
                        self.walk_expr(ctx, *t, all_fns);
                    }
                }
            }
            Expr::Transfer { value, .. } => {
                if let Some(v) = value {
                    self.walk_expr(ctx, *v, all_fns);
                }
            }
            Expr::DynamicMember { member, args, .. } => {
                self.walk_expr(ctx, *member, all_fns);
                for arg in args.iter().flatten() {
                    self.walk_expr(ctx, arg.value, all_fns);
                }
            }
            Expr::MappedRecord {
                iterable, value, ..
            }
            | Expr::MappedTuple {
                iterable, value, ..
            } => {
                self.walk_expr(ctx, *iterable, all_fns);
                self.walk_expr(ctx, *value, all_fns);
            }
        }
    }

    fn walk_pattern_exprs(
        &mut self,
        ctx: &mut WalkCtx,
        pat: lang_syntax::syntax::PatternId,
        all_fns: &mut Vec<DefinitionId>,
    ) {
        let ast = self.ast(ctx.file);
        match &ast.pattern(pat).value {
            Pattern::Range { start, end, .. } => {
                let bounds: Vec<_> = start.iter().chain(end).copied().collect();
                for bound in bounds {
                    self.walk_expr(ctx, bound, all_fns);
                }
            }
            Pattern::Tuple(items)
            | Pattern::Or(items)
            | Pattern::Wrap(_, items)
            | Pattern::Slice {
                elements: items, ..
            } => {
                let items = items.clone();
                for item in items {
                    self.walk_pattern_exprs(ctx, item, all_fns);
                }
            }
            Pattern::Constructor(_, Some(items)) => {
                let items = items.clone();
                for item in items {
                    self.walk_pattern_exprs(ctx, item, all_fns);
                }
            }
            Pattern::Record { fields, .. } => {
                let pats: Vec<_> = fields.iter().filter_map(|f| f.pattern).collect();
                for p in pats {
                    self.walk_pattern_exprs(ctx, p, all_fns);
                }
            }
            Pattern::Subset { binding, .. }
            | Pattern::Typed {
                pattern: binding, ..
            } => {
                let b = *binding;
                self.walk_pattern_exprs(ctx, b, all_fns);
            }
            Pattern::Wildcard
            | Pattern::Unit
            | Pattern::Literal(_)
            | Pattern::Binding(..)
            | Pattern::Rest(_)
            | Pattern::RangeBind { .. }
            | Pattern::Constructor(_, None)
            | Pattern::Type(_)
            | Pattern::TypeBinding(_) => {}
        }
    }

    fn walk_condition(
        &mut self,
        ctx: &mut WalkCtx,
        condition: &Condition,
        all_fns: &mut Vec<DefinitionId>,
    ) {
        for item in &condition.items {
            match item {
                lang_syntax::syntax::ConditionItem::Expr(e) => {
                    self.walk_expr(ctx, *e, all_fns);
                }
                lang_syntax::syntax::ConditionItem::Let {
                    pattern, value: e, ..
                } => {
                    self.walk_expr(ctx, *e, all_fns);
                    self.walk_pattern_exprs(ctx, *pattern, all_fns);
                }
            }
        }
    }

    fn collect_closure_captures(&self, closure_span: Span) -> Vec<String> {
        let mut out = Vec::new();
        let mut seen = BTreeSet::new();
        if let Some(entries) = self.analysis.closure_captures.get(&closure_span) {
            for &(decl_span, mode) in entries {
                if !seen.insert(decl_span) {
                    continue;
                }
                let name = self
                    .program
                    .hir
                    .definitions()
                    .find(|(_, d)| d.name.span == decl_span)
                    .map(|(_, d)| d.name.value.clone());
                if let Some(name) = name {
                    let prefix = match mode {
                        Mode::Mut => "mut ",
                        Mode::Shared => "^mut ",
                        Mode::Ref => "ref ",
                        Mode::New => "new ",
                        _ => "",
                    };
                    out.push(format!("{prefix}{name}"));
                }
            }
        }
        out
    }

    pub(super) fn factory_record_fields(
        &mut self,
        fn_id: DefinitionId,
    ) -> BTreeMap<String, FactoryFieldTarget> {
        if let Some(cached) = self.factory_record_fields.get(&fn_id) {
            return cached.clone();
        }
        let mut fields_out = BTreeMap::new();
        let def = self.program.hir.definition(fn_id);
        if def.kind == DefinitionKind::Function
            && let Some(stmt_id) = def.stmt
        {
            let file = def.name.span.file;
            let ast = self.ast(file);
            if let StmtKind::Function(function) = &ast.stmt(stmt_id).value.kind
                && let Some(body) = function.body
                && !expr_contains_transfer(ast, body)
                && let Some(rec_expr) = peel_trailing_record_expr(ast, body)
            {
                let allow_closures = !function.is_meta
                    && self.program.callables.get(&fn_id).is_some_and(|sig| {
                        sig.parameters
                            .iter()
                            .all(|p| !crate::check::carries_callable(self.program, &p.ty))
                    });
                fields_out = self.extract_record_literal_fields(file, rec_expr, allow_closures);
            }
        }
        self.factory_record_fields.insert(fn_id, fields_out.clone());
        fields_out
    }

    fn is_self_contained_inline_closure(&self, span: Span) -> bool {
        let Some(Ty::Callable(c)) = self.program.types.get(&span) else {
            return false;
        };
        let has_callable_param = c
            .parameters
            .iter()
            .any(|p| crate::check::carries_callable(self.program, &p.ty));
        let has_non_io_effects = c.effect_heads().any(|e| e != "io")
            || c.open_effects
            || c.direct_open_effects
            || !c.effect_vars.is_empty()
            || !c.effect_infers.is_empty();
        !has_callable_param && !has_non_io_effects
    }

    fn extract_record_literal_fields(
        &self,
        file: FileId,
        expr_id: ExprId,
        allow_closures: bool,
    ) -> BTreeMap<String, FactoryFieldTarget> {
        let ast = self.ast(file);
        let Expr::Record {
            fields,
            spread: None,
            ..
        } = &ast.expr(expr_id).value
        else {
            return BTreeMap::new();
        };
        let mut map = BTreeMap::new();
        for field in fields {
            if let Some(mut val) = field.value {
                while let Expr::Unary { op, value } = &ast.expr(val).value
                    && matches!(op.value.as_str(), "ref" | "^mut" | "mut")
                {
                    val = *value;
                }
                let val_node = ast.expr(val);
                match &val_node.value {
                    Expr::Path(path) => {
                        if let Some(target_id) = self.resolve_def(path.span)
                            && self.program.hir.definition(target_id).kind
                                == DefinitionKind::Function
                        {
                            map.insert(field.name.value.clone(), FactoryFieldTarget::Fn(target_id));
                        }
                    }
                    Expr::Closure { .. } | Expr::Accessor(_)
                        if allow_closures
                            && self.is_self_contained_inline_closure(val_node.span) =>
                    {
                        map.insert(
                            field.name.value.clone(),
                            FactoryFieldTarget::Closure(val_node.span),
                        );
                    }
                    _ => {}
                }
            } else if let Some(target_id) = self.resolve_def(field.name.span)
                && self.program.hir.definition(target_id).kind == DefinitionKind::Function
            {
                map.insert(field.name.value.clone(), FactoryFieldTarget::Fn(target_id));
            }
        }
        map
    }

    fn resolve_record_expr_fields(
        &mut self,
        ctx: &WalkCtx,
        expr_id: ExprId,
    ) -> Option<BTreeMap<String, KnownFieldTarget>> {
        let file = ctx.file;
        let ast = self.ast(file);
        let mut cur = expr_id;
        while let Expr::Unary { op, value } = &ast.expr(cur).value
            && matches!(op.value.as_str(), "ref" | "^mut" | "mut")
        {
            cur = *value;
        }
        if let Expr::Wrap { args, .. } = &ast.expr(cur).value
            && let [arg] = args.as_slice()
        {
            cur = arg.value;
        }
        match &ast.expr(cur).value {
            Expr::Record { spread: None, .. } => {
                let allow_closures = ctx.parametric_formals.iter().all(|id| {
                    self.program
                        .bindings
                        .get(id)
                        .is_some_and(|ty| !crate::check::carries_callable(self.program, ty))
                });
                let fns = self.extract_record_literal_fields(file, cur, allow_closures);
                (!fns.is_empty()).then(|| {
                    fns.into_iter()
                        .map(|(k, v)| {
                            let target = match v {
                                FactoryFieldTarget::Fn(id) => KnownFieldTarget::Fn(id),
                                FactoryFieldTarget::Closure(sp) => KnownFieldTarget::Closure(sp),
                            };
                            (k, target)
                        })
                        .collect()
                })
            }
            Expr::Call { callee, .. } => {
                let Expr::Path(path) = &ast.expr(*callee).value else {
                    return None;
                };
                let fn_id = self.resolve_def(path.span)?;
                if self.program.hir.definition(fn_id).kind != DefinitionKind::Function {
                    return None;
                }
                if let Some(imported) = self.imports.behaviors.get(&fn_id) {
                    if imported.returned_fields.is_empty() {
                        return None;
                    }
                    return Some(
                        imported
                            .returned_fields
                            .iter()
                            .map(|(k, v)| (k.clone(), KnownFieldTarget::Imported(v.clone())))
                            .collect(),
                    );
                }
                let fns = self.factory_record_fields(fn_id);
                (!fns.is_empty()).then(|| {
                    fns.into_iter()
                        .map(|(k, v)| {
                            let target = match v {
                                FactoryFieldTarget::Fn(id) => KnownFieldTarget::Fn(id),
                                FactoryFieldTarget::Closure(sp) => KnownFieldTarget::Closure(sp),
                            };
                            (k, target)
                        })
                        .collect()
                })
            }
            _ => None,
        }
    }

    pub(super) fn is_non_var_record_field(&self, binding_id: DefinitionId, field: &str) -> bool {
        let Some(ty) = self.program.bindings.get(&binding_id) else {
            return false;
        };
        let unwrapped = self.program.unwrap_wrapper(&ty.erased_base());
        let Ty::Record(fields, _) = unwrapped.erased_base() else {
            return false;
        };
        fields
            .get(field)
            .is_some_and(|member| !member.mode.variable)
    }

    fn collect_closure_effect_ops(&self, closure_span: Span) -> Vec<String> {
        let mut ops = BTreeSet::new();
        if let Some(Ty::Callable(c)) = self.program.types.get(&closure_span) {
            for eff in &c.effects {
                if eff == "io" {
                    ops.insert("@io".into());
                } else {
                    ops.insert(format!("@{eff}"));
                }
            }
            for var in &c.effect_vars {
                let name = &self.program.hir.definition(*var).name.value;
                ops.insert(format!("@{name}"));
            }
            if c.open_effects {
                ops.insert("@".into());
            } else if c.direct_open_effects {
                ops.insert("@fn".into());
            }
        }
        ops.into_iter().collect()
    }
}

fn peel_trailing_record_expr(ast: &Ast, mut cur: ExprId) -> Option<ExprId> {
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
        | StmtKind::Decl { .. }
        | StmtKind::Type(_)
        | StmtKind::Effect { .. }
        | StmtKind::Import(_)
        | StmtKind::Resource(_)
        | StmtKind::Error => false,
        StmtKind::Binding(binding) => {
            binding
                .value
                .is_some_and(|e| expr_contains_transfer(ast, e))
                || binding
                    .fallback
                    .is_some_and(|e| expr_contains_transfer(ast, e))
        }
        StmtKind::Defer(body) | StmtKind::Expr(body) => expr_contains_transfer(ast, *body),
        StmtKind::With(handler) => expr_contains_transfer(ast, handler.value),
        StmtKind::WithExpr { desugared, .. } => expr_contains_transfer(ast, *desugared),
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

fn expr_contains_transfer(ast: &Ast, expr_id: ExprId) -> bool {
    match &ast.expr(expr_id).value {
        Expr::Transfer { .. } => true,
        Expr::Path(_)
        | Expr::Unit
        | Expr::Literal(_)
        | Expr::Quote(_)
        | Expr::Meta(_)
        | Expr::MetaBlock { .. }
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
        Expr::With {
            handlers,
            statements,
            ..
        } => {
            handlers
                .iter()
                .any(|h| expr_contains_transfer(ast, h.value))
                || statements.iter().any(|&s| stmt_contains_transfer(ast, s))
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
        Expr::ArrayComp { source, body, .. } | Expr::RecurIn { source, body, .. } => {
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
                || arms.iter().any(|arm| {
                    arm.guard
                        .as_ref()
                        .is_some_and(|g| condition_contains_transfer(ast, g))
                        || expr_contains_transfer(ast, arm.body)
                })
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

pub(super) fn display_def_name(hir: &Program, id: DefinitionId) -> String {
    let def = hir.definition(id);
    if hir.is_stdlib_file(def.name.span.file) {
        let export = hir.export_name(id);
        if let Some(rest) = export.strip_prefix("std/") {
            return format!("std/{rest}");
        }
        export
    } else {
        def.name.value.clone()
    }
}
