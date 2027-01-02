use super::*;
use lang_ty::reception;

impl Analyzer<'_> {
    pub(super) fn retarget(value: &mut Datum, path: &[reception::Step], mode: Access) -> bool {
        let Some((step, rest)) = path.split_first() else {
            if value.roots.iter().any(|root| !root.new || root.opaque_new) {
                return false;
            }
            for root in &mut value.roots {
                root.fix_mode(mode);
                root.clone_member = false;
            }
            return true;
        };
        let coordinate = match step {
            reception::Step::Field(name) => Coordinate::Field(name.clone()),
            reception::Step::Position(index) => Coordinate::Index(index.to_string()),
            reception::Step::Elements => {
                return if value.members.is_empty() {
                    value.roots.iter().all(|root| root.new && !root.opaque_new)
                } else {
                    value
                        .members
                        .values_mut()
                        .all(|member| Self::retarget(member, rest, mode))
                };
            }
        };
        if let Some(member) = value.members.get_mut(&coordinate) {
            Self::retarget(member, rest, mode)
        } else {
            value
                .origins()
                .all(|origin| origin.new && !origin.opaque_new)
        }
    }

    pub(super) fn has_unpromoted_writable_capture(value: &Datum) -> bool {
        !value.environments.is_empty()
            && value
                .members
                .values()
                .flat_map(Datum::origins)
                .any(|capture| capture.mode.writes() && !capture.new)
    }

    pub(super) fn receive_member(
        &mut self,
        ctx: &Context,
        ledger: &Ledger,
        mut value: Datum,
        mode: Access,
        span: Span,
    ) -> Datum {
        if mode != Access::Immutable {
            value.forget_collection_layout();
        }
        if value.roots.is_empty() {
            return value;
        }
        if mode == Access::Shared {
            self.check_shared_reception(&value, span);
        }
        if mode == Access::Immutable
            && self.require_snapshot(
                (ctx, ledger),
                &ledger.snapshot(&value),
                Code::E0535,
                span,
                "live authority cannot enter an immutable member",
            )
        {
            value.specialize_snapshot_sources();
        }
        let inline_closure = value.environments.contains(&span);
        if value.requires_new || value.trivially_fresh || inline_closure {
            if value.trivially_fresh && mode != Access::Immutable {
                value.promote_trivially_fresh();
            }
            if mode == Access::Mut && Self::has_unpromoted_writable_capture(&value) {
                self.error(
                    Code::E0510,
                    span,
                    "a closure retaining a writer needs shared writable storage",
                );
            }
            for root in &mut value.roots {
                root.fix_mode(mode);
            }
            return value;
        }
        let valid = value.roots.iter().all(|root| root.mode == mode);
        if !valid {
            let (code, help) = match mode {
                Access::Immutable => (
                    Code::E0535,
                    "use `clone(...)` to take an immutable snapshot before storing in an immutable member",
                ),
                Access::Ref => (
                    Code::E0357,
                    "pass a `ref` view or adjust the member mode to match the source",
                ),
                Access::Mut if value.writers() => (
                    Code::E0510,
                    "exclusive `mut` storage requires a newly created (`new`) value or explicit `^mut` shared storage",
                ),
                Access::Mut => (
                    Code::E0522,
                    "provide a newly created (`new`) value or construct/clone a mutable copy",
                ),
                Access::Shared => (
                    Code::E0522,
                    "bind the source with `let ^mut` or mark the slot `^mut` to store shared writable authority",
                ),
            };
            let mut diag = Diagnostic::error(
                code,
                span,
                "existing source does not match the member's access mode",
            )
            .with_help(help);
            if let Some(origin) = value.roots.first()
                && origin.region.source != span
            {
                diag = diag.with_label(origin.region.source, "source binding originates here");
            }
            self.error_diag(diag);
        }
        if mode == Access::Mut && value.writers() {
            let mut diag = Diagnostic::error(
                Code::E0510,
                span,
                "mutable member requires an exclusive handoff",
            )
            .with_help(
                "pass a `new` value directly, or change the member to `^mut` for shared writable authority",
            );
            if let Some(origin) = value.roots.first()
                && origin.region.source != span
            {
                diag = diag.with_label(origin.region.source, "existing writer originates here");
            }
            self.error_diag(diag);
        }
        for root in &mut value.roots {
            root.explicit_share = false;
        }
        value
    }

    pub(super) fn receive_record_field(
        &mut self,
        ctx: &Context,
        ledger: &Ledger,
        mut value: Datum,
        mode: Access,
        span: Span,
    ) -> Datum {
        match mode {
            Access::Immutable | Access::Mut => self.receive_member(ctx, ledger, value, mode, span),
            Access::Ref => {
                value.forget_collection_layout();
                if value.roots.is_empty() {
                    return value;
                }
                if value.roots.iter().any(|root| root.explicit_share) {
                    self.error(
                        Code::E0531,
                        span,
                        "a ref field does not use a '^mut' marker",
                    );
                }
                if value.roots.iter().any(|root| root.from_variable) {
                    self.error(
                        Code::E0531,
                        span,
                        "a reassignable binding cannot anchor a ref view",
                    );
                }
                let inline_closure = value.environments.contains(&span);
                if value.trivially_fresh {
                    value.promote_trivially_fresh();
                }
                let keep_new = value.requires_new || inline_closure;
                for root in &mut value.roots {
                    root.fix_mode(Access::Ref);
                    root.new &= keep_new;
                    root.from_variable = false;
                }
                value.requires_new = false;
                value
            }
            Access::Shared => {
                value.forget_collection_layout();
                if value.roots.is_empty() {
                    return value;
                }
                if value.origins().any(|origin| origin.draft.is_some()) {
                    self.error(Code::E0607, span, "draft authority cannot be retained");
                }
                self.check_shared_reception(&value, span);
                let inline_closure = value.environments.contains(&span);
                let closure_with_writer = value.creates_environment()
                    && value.origins().any(|origin| origin.mode.writes());
                if value.trivially_fresh {
                    value.promote_trivially_fresh();
                }
                if !value.writers()
                    && !closure_with_writer
                    && !value.requires_new
                    && !inline_closure
                {
                    let mut diag = Diagnostic::error(
                        Code::E0522,
                        span,
                        "existing source does not match the member's access mode",
                    )
                    .with_help("pass a `^mut` or `new` writable value into a `^mut` record field");
                    if let Some(origin) = value.roots.first()
                        && origin.region.source != span
                    {
                        diag =
                            diag.with_label(origin.region.source, "source binding originates here");
                    }
                    self.error_diag(diag);
                }
                if !inline_closure {
                    self.require_schema(ctx, &value, SchemaRequirement::Writable);
                }
                for root in &value.roots {
                    if root.mode.writes() {
                        if ctx.caller_slots.contains(&root.region.source) {
                            self.seed(ctx, Obligation::NeedsSharing(root.region.source));
                        }
                        for dep in root.dependency_spans() {
                            if ctx.caller_slots.contains(&dep) {
                                self.seed(ctx, Obligation::NeedsSharing(dep));
                            }
                        }
                    }
                }
                let keep_new = value.requires_new || inline_closure;
                for root in &mut value.roots {
                    root.new &= keep_new || root.explicit_share;
                    root.fix_mode(Access::Shared);
                    root.explicit_share = false;
                }
                value.requires_new = false;
                value
            }
        }
    }

    pub(super) fn require_snapshot(
        &mut self,
        (ctx, ledger): (&Context, &Ledger),
        value: &Datum,
        code: Code,
        span: Span,
        message: &'static str,
    ) -> bool {
        let mut conditions = BTreeMap::<_, BTreeSet<_>>::new();
        if !value.accepts_snapshot_sources(&mut |origin| {
            let Some(expression) = origin.forwarded_mode() else {
                return false;
            };
            let owner = origin.entry_callable().unwrap_or(ctx.owner);
            conditions.entry(owner).or_default().insert(expression);
            true
        }) {
            let mut diag = Diagnostic::error(code, span, message);
            if code == Code::E0535 {
                diag = diag.with_help(
                    "use `clone(ref x)` to take an immutable snapshot, or exit the block to promote a `let mut` binding",
                );
            }
            self.error_diag(diag);
            return false;
        }
        // A symbolic path can be treated as immutable after this reception.
        // Keep only the mode assignments for which all such paths are plain.
        if ctx.reachable && !ctx.probing_defer {
            self.snapshots.freeze(ledger, value);
            self.mode_constraints
                .extend(conditions.into_iter().map(|(owner, expressions)| {
                    domains::ModeConstraint {
                        owner,
                        conditions: Vec::new(),
                        test: domains::ModeTest::Immutable(expressions, code),
                        span,
                        message,
                        secondary: None,
                        help: None,
                    }
                }));
        }
        true
    }

    pub(super) fn freeze_value(
        &mut self,
        ctx: &Context,
        ledger: &Ledger,
        value: &mut Datum,
        span: Span,
    ) {
        *value = ledger.snapshot(value);
        self.require_snapshot(
            (ctx, ledger),
            value,
            Code::E0535,
            span,
            "live authority cannot be frozen as a plain snapshot",
        );
        value.freeze();
    }

    pub(super) fn require_shared_replacement(
        &mut self,
        value: &Datum,
        span: Span,
        allow_new: bool,
    ) {
        if allow_new && value.trivially_fresh {
            return;
        }
        let inline_closure = value.environments.contains(&span);
        if value
            .roots
            .iter()
            .any(|root| !(root.explicit_share || allow_new && (root.new || inline_closure)))
        {
            self.error(
                Code::E0510,
                span,
                "shared replacement requires a '^mut' expression",
            );
        }
    }

    pub(super) fn check_exclusive_reception(&mut self, value: &Datum, span: Span) {
        // A Draft projection remains confined to the derive callback.
        if value.requires_new
            || value.trivially_fresh
            || value.writers() && value.roots.iter().all(|root| root.draft.is_some())
        {
            return;
        }
        if value.writers() {
            self.error(
                Code::E0510,
                span,
                "a persistent mutable binding requires an exclusive handoff",
            );
        } else {
            self.error(
                Code::E0520,
                span,
                "binding cannot manufacture write authority",
            );
        }
    }

    pub(super) fn check_shared_reception(&mut self, value: &Datum, span: Span) {
        if value
            .roots
            .iter()
            .any(|root| root.call_scoped_access && root.mode.writes())
        {
            self.error(Code::E0528, span, "a call-scoped writer cannot be shared");
        }
    }

    pub(super) fn shared_local_input(
        &mut self,
        ctx: &Context,
        declaration: Span,
        value: &Datum,
        span: Span,
    ) {
        let closure_with_writer =
            value.creates_environment() && value.origins().any(|origin| origin.mode.writes());
        if !value.writers() && !closure_with_writer {
            self.error(
                Code::E0520,
                span,
                "shared binding requires a writable source",
            );
            return;
        }
        self.check_shared_reception(value, span);
        for root in &value.roots {
            if root.mode.writes() {
                if ctx.caller_slots.contains(&root.region.source) {
                    self.seed(ctx, Obligation::NeedsSharing(root.region.source));
                }
                for dep in root.dependency_spans() {
                    if ctx.caller_slots.contains(&dep) {
                        self.seed(ctx, Obligation::NeedsSharing(dep));
                    }
                }
            }
        }
        let existing_writer = value.roots.iter().any(|root| {
            root.mode.writes() && !(root.new && (value.requires_new || root.explicit_share))
        });
        if existing_writer || closure_with_writer {
            self.seed(ctx, Obligation::SharedReception(declaration));
        }
    }

    pub(super) fn require_shared_local(&mut self, ctx: &Context, declaration: Span, value: &Datum) {
        self.requirement(
            ctx,
            declaration,
            Obligation::SharedReception(declaration),
            "shared binding requires reachable reception of a shared writer",
        );
        self.shared_local_input(ctx, declaration, value, declaration);
    }

    pub(super) fn check_ref_binding(&mut self, span: Span, value: &Datum, variable: bool) {
        if value.roots.iter().any(|root| root.explicit_share) {
            self.error(
                Code::E0531,
                span,
                "a ref binding does not use a '^mut' marker",
            );
        } else if value.roots.iter().any(|root| root.from_variable) {
            self.error(
                Code::E0531,
                span,
                "a reassignable binding cannot anchor a ref view",
            );
        } else if value.roots.is_empty() {
            self.error(Code::E0531, span, "ref binding has no live object source");
        } else if (value.requires_new
            || value
                .roots
                .iter()
                .any(|root| root.new && root.dependencies.is_empty()))
            && (variable
                || !value
                    .members
                    .values()
                    .flat_map(Datum::origins)
                    .any(|source| source.mode == Access::Ref && !source.new))
        {
            self.error(
                Code::E0531,
                span,
                "temporary has no live ref source to anchor the binding",
            );
        }
    }

    pub(super) fn check_ref_scope(&mut self, span: Span, value: &Datum, destination: Span) {
        let shorter_scope = value
            .roots
            .iter()
            .flat_map(|root| &root.anchor_scopes)
            .any(|source| {
                source.file != destination.file
                    || source.start > destination.start
                    || source.end < destination.end
            });
        if shorter_scope {
            self.error(
                Code::E0604,
                span,
                "ref source scope must enclose the reassignable binding's scope",
            );
        }
    }

    pub(super) fn collect_defer_refs(&self, ctx: &Context, prior_defers: usize) -> BTreeSet<Span> {
        let mut refs = BTreeSet::new();
        for action in ctx.defers.get(prior_defers..).unwrap_or_default() {
            let defer_span = self.ast(action.file).expr(action.expr).span;
            for (_, def_id) in self.program.hir.references_within(defer_span) {
                let decl = self.program.hir.definition(def_id).name.span;
                if action.guard_decl == Some(decl) {
                    continue;
                }
                refs.insert(decl);
            }
        }
        refs
    }

    pub(super) fn can_promote_exit_local(
        &self,
        ctx: &Context,
        ledger: &Ledger,
        value: &Datum,
        exit: ExitContext<'_>,
        defer_refs: Option<&BTreeSet<Span>>,
    ) -> bool {
        let ExitContext {
            prior_slots,
            prior_holds,
            exiting_function,
            ..
        } = exit;
        if value.requires_new || value.roots.is_empty() || !value.writers() {
            return false;
        }
        if value.roots.iter().any(|r| {
            r.mode != Access::Mut || r.draft.is_some() || r.from_variable || r.call_scoped_access
        }) {
            return false;
        }
        if ledger
            .loop_snapshot(value)
            .origins()
            .any(|o| o.draft.is_some())
        {
            return false;
        }
        for root in &value.roots {
            let src = root.region.source;
            let local_to_exit = if exiting_function {
                !ctx.caller_slots.contains(&src)
                    && (!ctx.formals.contains(&Some(src)) || ctx.new_formals.contains(&src))
            } else {
                !prior_slots.contains(&src)
                    && !ctx.caller_slots.contains(&src)
                    && !ctx.formals.contains(&Some(src))
            };
            if !local_to_exit || ledger.retained_sources.contains(&src) {
                return false;
            }
            for dep in &root.dependencies {
                if !dep.prior_iteration {
                    if ledger.slots.get(&dep.span).is_some_and(|s| s.variable) {
                        return false;
                    }
                    if defer_refs.is_some_and(|refs| refs.contains(&dep.span)) {
                        return false;
                    }
                    if ledger.retained_sources.contains(&dep.span) {
                        return false;
                    }
                }
            }
            if ledger
                .holds
                .iter()
                .take(prior_holds)
                .any(|(_, _, held, _)| {
                    ledger
                        .loop_snapshot(held)
                        .origins()
                        .any(|active| root.overlaps(active))
                })
            {
                return false;
            }
            for (decl, slot) in &ledger.slots {
                let outer_slot = if exiting_function {
                    ctx.caller_slots.contains(decl)
                        || (ctx.formals.contains(&Some(*decl)) && !ctx.new_formals.contains(decl))
                } else {
                    prior_slots.contains(decl)
                };
                if outer_slot
                    && ledger
                        .loop_snapshot(&slot.value)
                        .origins()
                        .any(|retained| root.overlaps(retained))
                {
                    return false;
                }
            }
        }
        true
    }

    pub(super) fn can_promote_exit_closure(
        &self,
        ctx: &Context,
        ledger: &Ledger,
        value: &Datum,
        exit: ExitContext<'_>,
        defer_refs: Option<&BTreeSet<Span>>,
    ) -> Option<Vec<Origin>> {
        let ExitContext {
            prior_slots,
            prior_holds,
            exiting_function,
            ..
        } = exit;
        if !Self::has_unpromoted_writable_capture(value) {
            return None;
        }
        if value
            .roots
            .iter()
            .any(|r| r.draft.is_some() || r.call_scoped_access)
        {
            return None;
        }
        if ledger
            .loop_snapshot(value)
            .origins()
            .any(|o| o.draft.is_some())
        {
            return None;
        }
        let is_local_to_exit = |src: Span| {
            if exiting_function {
                !ctx.caller_slots.contains(&src)
                    && (!ctx.formals.contains(&Some(src)) || ctx.new_formals.contains(&src))
            } else {
                !prior_slots.contains(&src)
                    && !ctx.caller_slots.contains(&src)
                    && !ctx.formals.contains(&Some(src))
            }
        };
        let mut writable_captures = Vec::new();
        for member in value.members.values() {
            for origin in member.origins() {
                if !origin.mode.writes() || origin.new {
                    continue;
                }
                if origin.mode != Access::Mut
                    || origin.draft.is_some()
                    || origin.call_scoped_access
                    || origin.region.summarized()
                {
                    return None;
                }
                let src = origin.region.source;
                if !is_local_to_exit(src)
                    || defer_refs.is_some_and(|refs| refs.contains(&src))
                    || ledger.retained_sources.contains(&src)
                {
                    return None;
                }
                for dep in &origin.dependencies {
                    if !dep.prior_iteration {
                        if !is_local_to_exit(dep.span) {
                            return None;
                        }
                        if defer_refs.is_some_and(|refs| refs.contains(&dep.span)) {
                            return None;
                        }
                        if ledger.retained_sources.contains(&dep.span) {
                            return None;
                        }
                    }
                }
                if ledger
                    .holds
                    .iter()
                    .take(prior_holds)
                    .any(|(_, _, held, _)| {
                        ledger
                            .loop_snapshot(held)
                            .origins()
                            .any(|active| origin.overlaps(active))
                    })
                {
                    return None;
                }
                for (decl, slot) in &ledger.slots {
                    let outer_slot = if exiting_function {
                        ctx.caller_slots.contains(decl)
                            || (ctx.formals.contains(&Some(*decl))
                                && !ctx.new_formals.contains(decl))
                    } else {
                        prior_slots.contains(decl)
                    };
                    if outer_slot
                        && ledger
                            .loop_snapshot(&slot.value)
                            .origins()
                            .any(|retained| origin.overlaps(retained))
                    {
                        return None;
                    }
                }
                writable_captures.push(origin.clone());
            }
        }
        (!writable_captures.is_empty()).then_some(writable_captures)
    }

    pub(super) fn promote_exit_closure_to_new(value: &mut Datum) {
        value.requires_new = true;
        for root in &mut value.roots {
            root.new = true;
            root.mode = Access::Mut;
            root.explicit_share = false;
        }
        for member in value.members.values_mut() {
            member.transform(&mut |origin| {
                if origin.mode.writes() && !origin.new {
                    origin.new = true;
                    origin.mode = Access::Mut;
                    origin.explicit_share = false;
                }
            });
        }
    }

    pub(super) fn promote_datum_to_new(value: &mut Datum) {
        value.requires_new = true;
        for root in &mut value.roots {
            root.new = true;
            root.mode = Access::Mut;
            root.explicit_share = false;
            root.dependencies.clear();
        }
    }

    pub(super) fn try_promote_exit_new(
        &self,
        ctx: &Context,
        ledger: &Ledger,
        value: &mut Datum,
        prior_slots: &BTreeSet<Span>,
        prior_holds: usize,
        exiting_function: bool,
    ) {
        if exiting_function
            && ctx.is_with_fn
            && matches!(ctx.expected, Mode::Mut | Mode::Ref | Mode::Shared)
        {
            return;
        }
        let exit = ExitContext {
            prior_slots,
            prior_holds,
            prior_defers: 0,
            exiting_function,
            tail_return: false,
            in_tail_branch: false,
        };
        if self.can_promote_exit_local(ctx, ledger, value, exit, None) {
            Self::promote_datum_to_new(value);
        } else if self
            .can_promote_exit_closure(ctx, ledger, value, exit, None)
            .is_some()
        {
            Self::promote_exit_closure_to_new(value);
        }
    }

    #[inline]
    pub(super) fn eval_expr_or_exit(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        id: ExprId,
        exit: Option<ExitContext<'_>>,
    ) -> Datum {
        if let Some(ex) = exit {
            self.eval_exit_expr(ctx, ledger, id, ex)
        } else {
            self.expr(ctx, ledger, id)
        }
    }

    pub(super) fn eval_exit_expr(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        id: ExprId,
        exit: ExitContext<'_>,
    ) -> Datum {
        let ExitContext {
            prior_slots,
            prior_holds,
            prior_defers,
            exiting_function,
            tail_return,
            in_tail_branch,
        } = exit;
        let leaf_exit = ExitContext {
            tail_return: false,
            in_tail_branch: false,
            ..exit
        };
        let ast = self.ast(ctx.file);
        let node = ast.expr(id);
        let span = node.span;
        let defer_refs = self.collect_defer_refs(ctx, prior_defers);
        let is_branch_passthrough = matches!(
            &node.value,
            Expr::If { no: Some(_), .. } | Expr::Match { .. } | Expr::GuardMatch { .. }
        ) || matches!(
            &node.value,
            Expr::Block {
                statements,
                helpers,
            } if helpers.is_empty()
                && !statements.iter().any(|&s| matches!(
                    &ast.stmt(s).value.kind,
                    StmtKind::With(handlers) if handlers.iter().any(|h| h.is_ctl)
                ))
                && statements.last().is_some_and(|&s| matches!(
                    ast.stmt(s).value.kind,
                    StmtKind::Expr(_)
                ))
        );
        let mut out = match &node.value {
            Expr::Block {
                statements,
                helpers,
            } => {
                let mut local_ctx = ctx.clone();
                local_ctx.scope = span;
                for &helper in helpers {
                    if let StmtKind::Effect { name, .. } = &ast.stmt(helper).value.kind
                        && let Some(effect) = self.definition(name.span)
                    {
                        local_ctx
                            .local_effects
                            .insert(self.program.hir.effect_label(effect));
                    }
                }
                let start_returns = local_ctx.return_values.len();
                let block_prior = ledger.slots.keys().copied().collect::<BTreeSet<_>>();
                let block_holds = ledger.holds.len();
                let block_defers = local_ctx.defers.len();
                let mut result = Datum::default();
                let mut first_ctl_span: Option<Span> = None;
                let block_tail_exit = if is_branch_passthrough {
                    exit
                } else {
                    leaf_exit
                };
                for (i, &item) in statements.iter().enumerate() {
                    self.check_quoted_inputs(&local_ctx, ledger, item);
                    let is_tail = i + 1 == statements.len();
                    if first_ctl_span.is_none()
                        && matches!(
                            &ast.stmt(item).value.kind,
                            StmtKind::With(handlers) if handlers.iter().any(|h| h.is_ctl)
                        )
                    {
                        first_ctl_span = Some(ast.stmt(item).span);
                    }
                    if is_tail && let StmtKind::Expr(tail_expr) = ast.stmt(item).value.kind {
                        result =
                            self.eval_exit_expr(&mut local_ctx, ledger, tail_expr, block_tail_exit);
                        if self.ty(ast.expr(tail_expr).span) == &Ty::Never {
                            local_ctx.reachable = false;
                        }
                    } else {
                        result = self.statement(&mut local_ctx, ledger, item, is_tail);
                        if let StmtKind::Expr(expr) = ast.stmt(item).value.kind
                            && self.ty(ast.expr(expr).span) == &Ty::Never
                        {
                            local_ctx.reachable = false;
                        }
                    }
                }
                for &helper in helpers {
                    self.statement(&mut local_ctx, ledger, helper, false);
                }
                if local_ctx.reachable && !ledger.no_continuation {
                    self.run_defers_with_escaping(&mut local_ctx, ledger, block_defers, &[&result]);
                    self.check_live(
                        &local_ctx,
                        ledger,
                        &result,
                        span,
                        "block result was consumed by defer",
                    );
                    ledger.holds.truncate(block_holds);
                    self.try_promote_exit_new(
                        &local_ctx,
                        ledger,
                        &mut result,
                        prior_slots,
                        prior_holds,
                        exiting_function,
                    );
                } else if local_ctx.defers.len() > block_defers {
                    let unchecked = local_ctx
                        .defers
                        .get(block_defers..)
                        .unwrap_or_default()
                        .iter()
                        .any(|d| !self.checked_defers.contains(&d.span));
                    if unchecked {
                        let mut unwind_ledger = ledger.clone();
                        self.run_defers(&mut local_ctx, &mut unwind_ledger, block_defers);
                    }
                }
                local_ctx.defers.truncate(block_defers);
                self.check_escaping_ctl_captures(ledger, span, first_ctl_span);
                if result.origins().any(|origin| {
                    origin
                        .draft
                        .is_some_and(|id| span.start <= id.start && id.end <= span.end)
                }) {
                    self.error(Code::E0607, span, "draft escapes its block");
                }
                ledger.slots.retain(|id, _| block_prior.contains(id));
                ledger.holds.truncate(block_holds);
                ctx.return_values
                    .extend(local_ctx.return_values.into_iter().skip(start_returns));
                ctx.reachable &= !ledger.no_continuation;
                self.record_via_callable_coercion(ctx, span, &result);
                result
            }
            Expr::Cast { value, .. } => {
                let result = self.eval_exit_expr(ctx, ledger, *value, leaf_exit);
                self.record_via_callable_coercion(ctx, span, &result);
                result
            }
            Expr::Record { fields, spread, .. } => {
                let writable = self.program.is_writable(self.ty(span)) == Some(true);
                let mut record = if writable {
                    Datum::source(span, Access::Mut, true)
                } else {
                    Datum::immutable_alloc(span, ctx.active_region)
                };
                let mut evaluated = Vec::with_capacity(fields.len());
                let mut pending = places::MemberHandoff::new(ctx);
                let mut promoted_origins: Vec<(usize, Vec<Origin>)> = Vec::new();
                let mut explicit_names = std::collections::HashSet::new();
                for (idx, field) in fields.iter().enumerate() {
                    explicit_names.insert(field.name.value.as_str());
                    let coordinate = Coordinate::Field(field.name.value.clone());
                    let field_span = field
                        .explicit_value()
                        .map_or(field.name.span, |e| ast.expr(e).span);
                    let mut value = if let Some(expr) = field.explicit_value() {
                        self.eval_exit_expr(ctx, ledger, expr, leaf_exit)
                    } else {
                        let val = self.read_span(ctx, ledger, field.name.span);
                        self.record_via_callable_coercion(ctx, field.name.span, &val);
                        val
                    };
                    let access = self.member_schema(span, &coordinate).0;
                    if matches!(access, Access::Immutable | Access::Mut)
                        && self.can_promote_exit_local(ctx, ledger, &value, exit, Some(&defer_refs))
                    {
                        promoted_origins.push((idx, value.roots.clone()));
                        Self::promote_datum_to_new(&mut value);
                    } else if access == Access::Mut
                        && let Some(cap_origins) = self.can_promote_exit_closure(
                            ctx,
                            ledger,
                            &value,
                            exit,
                            Some(&defer_refs),
                        )
                    {
                        promoted_origins.push((idx, cap_origins));
                        Self::promote_exit_closure_to_new(&mut value);
                    } else if value.requires_new {
                        let new_origins: Vec<_> =
                            value.origins().filter(|o| o.new).cloned().collect();
                        if !new_origins.is_empty() {
                            promoted_origins.push((idx, new_origins));
                        }
                    }
                    self.reserve_member(ctx, &mut value, field_span, &mut pending);
                    let value = self.receive_record_field(ctx, ledger, value, access, field_span);
                    evaluated.push((coordinate, value, field_span));
                }
                if let Some(spread_id) = spread {
                    let spread_span = ast.expr(*spread_id).span;
                    let mut base = self.eval_exit_expr(ctx, ledger, *spread_id, leaf_exit);
                    if self.can_promote_exit_local(ctx, ledger, &base, exit, Some(&defer_refs)) {
                        Self::promote_datum_to_new(&mut base);
                    }
                    let mut spread_ty = self.ty(spread_span).clone();
                    while let Ty::Refined(inner, _) = spread_ty {
                        spread_ty = *inner;
                    }
                    let spread_ty = self.program.unwrap_wrapper(&spread_ty).erased_base();
                    let base_is_linear = self.program.is_must_consume(&spread_ty);
                    if let Ty::Record(spread_fields, _) = &spread_ty {
                        let mut any_linear_overwritten = false;
                        for (fname, member) in spread_fields {
                            if explicit_names.contains(fname.as_str()) {
                                if self.program.is_must_consume(&member.ty) {
                                    any_linear_overwritten = true;
                                }
                                continue;
                            }
                            let coordinate = Coordinate::Field(fname.clone());
                            let mut child = self.project_observed_with_ty(
                                ctx,
                                ledger,
                                &base,
                                (coordinate.clone(), member.mode.mode, spread_span),
                                &member.ty,
                            );
                            if base.requires_new {
                                child.requires_new = true;
                            }
                            let access = self.member_schema(span, &coordinate).0;
                            let child =
                                self.receive_member(ctx, ledger, child, access, spread_span);
                            evaluated.push((coordinate, child, spread_span));
                        }
                        if base_is_linear && !any_linear_overwritten {
                            self.consume_linear(ctx, ledger, &mut base);
                        }
                    }
                }
                self.check_exit_sibling_overlap(ledger, &evaluated, &promoted_origins);
                for (coordinate, mut value, field_span) in evaluated {
                    if !writable
                        && (value.requires_new
                            || (self.program.is_must_consume(self.ty(field_span))
                                && value.roots.iter().all(|r| r.new)))
                    {
                        value.freeze();
                    }
                    record.members.insert(coordinate, value);
                }
                pending.finish(ctx, ledger);
                self.finish_exit_composite(ctx, ledger, span, &mut record);
                record
            }
            Expr::Tuple(items) | Expr::Array(items) => {
                let writable = self.program.is_writable(self.ty(span)) == Some(true);
                let mut sequence = if writable {
                    Datum::source(span, Access::Mut, true)
                } else {
                    Datum::immutable_alloc(span, ctx.active_region)
                };
                if let Ty::Array(member) = self.ty(span) {
                    if higher_order::carries_callable(self.program, &member.ty) {
                        ledger.record_array_length(span, items.len());
                    }
                    if results::carries_result(self.program, self.hir_scope(ctx), &member.ty) {
                        sequence.array_len = Some(items.len());
                    }
                }
                let mut evaluated = Vec::with_capacity(items.len());
                let mut pending = places::MemberHandoff::new(ctx);
                let mut promoted_origins: Vec<(usize, Vec<Origin>)> = Vec::new();
                for (i, &item) in items.iter().enumerate() {
                    let coordinate = Coordinate::Index(i.to_string());
                    let item_span = ast.expr(item).span;
                    let mut value = self.eval_exit_expr(ctx, ledger, item, leaf_exit);
                    let access = self.member_schema(span, &coordinate).0;
                    if self.can_promote_exit_local(ctx, ledger, &value, exit, Some(&defer_refs)) {
                        promoted_origins.push((i, value.roots.clone()));
                        Self::promote_datum_to_new(&mut value);
                    } else if access == Access::Mut
                        && let Some(cap_origins) = self.can_promote_exit_closure(
                            ctx,
                            ledger,
                            &value,
                            exit,
                            Some(&defer_refs),
                        )
                    {
                        promoted_origins.push((i, cap_origins));
                        Self::promote_exit_closure_to_new(&mut value);
                    } else if value.requires_new {
                        let new_origins: Vec<_> =
                            value.origins().filter(|o| o.new).cloned().collect();
                        if !new_origins.is_empty() {
                            promoted_origins.push((i, new_origins));
                        }
                    }
                    self.reserve_member(ctx, &mut value, item_span, &mut pending);
                    let value = self.receive_member(ctx, ledger, value, access, item_span);
                    evaluated.push((coordinate, value, item_span));
                }
                self.check_exit_sibling_overlap(ledger, &evaluated, &promoted_origins);
                for (coordinate, mut value, item_span) in evaluated {
                    if !writable
                        && (value.requires_new
                            || (self.program.is_must_consume(self.ty(item_span))
                                && value.roots.iter().all(|r| r.new)))
                    {
                        value.freeze();
                    }
                    sequence.members.insert(coordinate, value);
                }
                pending.finish(ctx, ledger);
                self.finish_exit_composite(ctx, ledger, span, &mut sequence);
                sequence
            }
            Expr::Map(entries) => {
                let mut map = Datum::source(span, Access::Mut, true);
                let keys: Option<Vec<_>> = entries
                    .iter()
                    .map(|&(id, _)| self.constant_map_key(ctx, id))
                    .collect();
                let keys = keys.or_else(|| (entries.len() == 1).then(|| vec![Coordinate::Dynamic]));
                let mut ordered_keys = Vec::new();
                let mut pending = places::MemberHandoff::new(ctx);
                let mut evaluated = Vec::with_capacity(entries.len());
                let mut promoted_origins: Vec<(usize, Vec<Origin>)> = Vec::new();
                for (index, &(key_expr, val_expr)) in entries.iter().enumerate() {
                    let key_span = ast.expr(key_expr).span;
                    let mut key_val = self.expr(ctx, ledger, key_expr);
                    self.reserve_member(ctx, &mut key_val, key_span, &mut pending);
                    if !key_val.roots.is_empty() {
                        if index > 0 {
                            key_val.forget_results();
                        }
                        let key_val =
                            self.receive_member(ctx, ledger, key_val, Access::Immutable, key_span);
                        let slot = map.members.entry(Coordinate::MapKey).or_default();
                        *slot = std::mem::take(slot).joined(key_val);
                    }
                    let coordinate = keys
                        .as_ref()
                        .and_then(|keys| keys.get(index))
                        .cloned()
                        .unwrap_or(Coordinate::Dynamic);
                    let val_span = ast.expr(val_expr).span;
                    let mut value = self.eval_exit_expr(ctx, ledger, val_expr, leaf_exit);
                    let access = self.member_schema(span, &coordinate).0;
                    if self.can_promote_exit_local(ctx, ledger, &value, exit, Some(&defer_refs)) {
                        promoted_origins.push((index, value.roots.clone()));
                        Self::promote_datum_to_new(&mut value);
                    } else if access == Access::Mut
                        && let Some(cap_origins) = self.can_promote_exit_closure(
                            ctx,
                            ledger,
                            &value,
                            exit,
                            Some(&defer_refs),
                        )
                    {
                        promoted_origins.push((index, cap_origins));
                        Self::promote_exit_closure_to_new(&mut value);
                    } else if value.requires_new {
                        let new_origins: Vec<_> =
                            value.origins().filter(|o| o.new).cloned().collect();
                        if !new_origins.is_empty() {
                            promoted_origins.push((index, new_origins));
                        }
                    }
                    self.reserve_member(ctx, &mut value, val_span, &mut pending);
                    if keys.is_none() && index + 1 < entries.len() {
                        value.forget_results();
                    }
                    let value = self.receive_member(ctx, ledger, value, access, val_span);
                    evaluated.push((coordinate, value, val_span));
                }
                self.check_exit_sibling_overlap(ledger, &evaluated, &promoted_origins);
                for (coordinate, value, _) in evaluated {
                    if keys.is_some() {
                        if map.members.insert(coordinate.clone(), value).is_none() {
                            ordered_keys.push(coordinate);
                        }
                    } else {
                        let slot = map.members.entry(coordinate).or_default();
                        *slot = std::mem::take(slot).joined(value);
                    }
                }
                if results::carries_result(self.program, self.hir_scope(ctx), self.ty(span)) {
                    map.map_keys = keys.map(|_| ordered_keys);
                }
                pending.finish(ctx, ledger);
                self.finish_exit_composite(ctx, ledger, span, &mut map);
                map
            }
            Expr::Wrap { path: _, args } => {
                let is_non_writable_target = self.program.is_writable(self.ty(span)) == Some(false);
                if let [arg] = args.as_slice() {
                    let arg_span = ast.expr(arg.value).span;
                    let mut value = self.eval_exit_expr(ctx, ledger, arg.value, leaf_exit);
                    if arg.mode == Mode::Plain {
                        if self.can_promote_exit_local(ctx, ledger, &value, exit, Some(&defer_refs))
                        {
                            Self::promote_datum_to_new(&mut value);
                        } else if !is_non_writable_target
                            && self
                                .can_promote_exit_closure(
                                    ctx,
                                    ledger,
                                    &value,
                                    exit,
                                    Some(&defer_refs),
                                )
                                .is_some()
                        {
                            Self::promote_exit_closure_to_new(&mut value);
                        }
                    }
                    let mut result = if is_non_writable_target {
                        let mut val =
                            self.prepare_argument(ctx, ledger, arg, value, arg_span, Mode::Plain);
                        for (conflict, held_span) in
                            ledger.hold_conflicts_with_span(&val, Mode::Plain)
                        {
                            self.check_conflict_with_guidance(
                                ctx,
                                conflict,
                                None,
                                arg_span,
                                "argument authority overlaps an active handler hold",
                                Some((held_span, "active handler hold starts here")),
                                Some("narrow the `with` handler to a smaller block so it does not overlap this access"),
                            );
                        }
                        val.requires_new = false;
                        val.trivially_fresh = false;
                        val.transform(&mut |origin| {
                            origin.new = false;
                            origin.mode = Access::Immutable;
                        });
                        val
                    } else {
                        match arg.mode {
                            Mode::Plain if value.requires_new => value,
                            Mode::Plain if Self::forwards_via(ctx, &value) => {
                                self.prepare_argument(ctx, ledger, arg, value, arg_span, Mode::Via)
                            }
                            mode => {
                                let val =
                                    self.prepare_argument(ctx, ledger, arg, value, arg_span, mode);
                                for (conflict, held_span) in
                                    ledger.hold_conflicts_with_span(&val, mode)
                                {
                                    self.check_conflict_with_guidance(
                                        ctx,
                                        conflict,
                                        None,
                                        arg_span,
                                        "argument authority overlaps an active handler hold",
                                        Some((held_span, "active handler hold starts here")),
                                        Some("narrow the `with` handler to a smaller block so it does not overlap this access"),
                                    );
                                }
                                val
                            }
                        }
                    };
                    if self.program.is_must_consume(self.ty(arg_span))
                        && !matches!(arg.mode, Mode::Ref | Mode::Mut | Mode::Shared)
                    {
                        self.consume_linear(ctx, ledger, &mut result);
                    }
                    if result.roots.is_empty() && self.program.is_must_consume(self.ty(span)) {
                        let mut source = if is_non_writable_target {
                            Datum::immutable_alloc(span, ctx.active_region)
                        } else {
                            Datum::source(span, Access::Mut, true)
                        };
                        source.linear = result.into_inner().linear;
                        result = source;
                    }
                    self.finish_exit_composite(ctx, ledger, span, &mut result);
                    result
                } else {
                    let mut pending = places::MemberHandoff::new(ctx);
                    let mut evaluated = Vec::with_capacity(args.len());
                    let mut promoted_origins: Vec<(usize, Vec<Origin>)> = Vec::new();
                    for (index, arg) in args.iter().enumerate() {
                        let arg_span = ast.expr(arg.value).span;
                        let mut value = self.eval_exit_expr(ctx, ledger, arg.value, leaf_exit);
                        if arg.mode == Mode::Plain
                            && self.can_promote_exit_local(
                                ctx,
                                ledger,
                                &value,
                                exit,
                                Some(&defer_refs),
                            )
                        {
                            promoted_origins.push((index, value.roots.clone()));
                            Self::promote_datum_to_new(&mut value);
                        } else if arg.mode == Mode::Plain && value.requires_new {
                            let new_origins: Vec<_> =
                                value.origins().filter(|o| o.new).cloned().collect();
                            if !new_origins.is_empty() {
                                promoted_origins.push((index, new_origins));
                            }
                        }
                        let mut value =
                            self.receive_member(ctx, ledger, value, Access::Immutable, arg_span);
                        if !matches!(arg.mode, Mode::Ref | Mode::Mut | Mode::Shared) {
                            self.reserve_member(ctx, &mut value, arg_span, &mut pending);
                        }
                        evaluated.push((Coordinate::Index(index.to_string()), value, arg_span));
                    }
                    pending.finish(ctx, ledger);
                    self.check_exit_sibling_overlap(ledger, &evaluated, &promoted_origins);
                    let mut result = if is_non_writable_target {
                        Datum::immutable_alloc(span, ctx.active_region)
                    } else {
                        Datum::source(span, Access::Mut, true)
                    };
                    for (coord, mut val, _) in evaluated {
                        if is_non_writable_target && val.requires_new {
                            val.freeze();
                        }
                        result.members.insert(coord, val);
                    }
                    self.finish_exit_composite(ctx, ledger, span, &mut result);
                    result
                }
            }
            Expr::Call { callee, args } => {
                let is_ctor = match &ast.expr(*callee).value {
                    Expr::Path(path) => self
                        .definition(path.span)
                        .map(|id| self.program.hir.definition(id))
                        .is_some_and(|def| {
                            matches!(def.kind, DefinitionKind::Variant(_))
                                || matches!(def.kind, DefinitionKind::Type)
                        }),
                    _ => false,
                };
                if !is_ctor {
                    self.expr(ctx, ledger, id)
                } else {
                    let def_id = match &ast.expr(*callee).value {
                        Expr::Path(path) => self.definition(path.span),
                        _ => None,
                    };
                    let def = def_id.map(|id| self.program.hir.definition(id));
                    let sig = def_id
                        .and_then(|id| self.program.callables.get(&id).map(|s| s.as_ref()))
                        .or_else(|| match self.ty(ast.expr(*callee).span) {
                            Ty::Callable(sig) => Some(sig.as_ref()),
                            _ => None,
                        });
                    let packed_tuple = self.program.packed_tuple_payloads.contains(&span);
                    let variant_has_live = def.is_some_and(|d| {
                        matches!(d.kind, DefinitionKind::Variant(_))
                            && self
                                .program
                                .sum_variant_has_live_slot(self.ty(span), &d.name.value)
                    });
                    let mut pending = places::MemberHandoff::new(ctx);
                    let mut evaluated = Vec::with_capacity(args.len());
                    let mut eval_modes = Vec::with_capacity(args.len());
                    let mut promoted_origins: Vec<(usize, Vec<Origin>)> = Vec::new();
                    for (index, arg) in args.iter().enumerate() {
                        let arg_span = ast.expr(arg.value).span;
                        let mut value = self.eval_exit_expr(ctx, ledger, arg.value, leaf_exit);
                        let already_new = value.requires_new;
                        let from_new_formal = value
                            .roots
                            .iter()
                            .any(|r| ctx.new_formals.contains(&r.region.source));
                        let inferred = (!packed_tuple || variant_has_live)
                            && sig
                                .and_then(|s| s.parameters.get(index))
                                .is_some_and(|p| p.mode == Mode::Via);
                        let promoted_local = arg.mode == Mode::Plain
                            && self.can_promote_exit_local(
                                ctx,
                                ledger,
                                &value,
                                exit,
                                Some(&defer_refs),
                            );
                        if promoted_local {
                            promoted_origins.push((index, value.roots.clone()));
                            Self::promote_datum_to_new(&mut value);
                        }
                        let effective_mode = if packed_tuple && !variant_has_live {
                            Mode::Plain
                        } else if inferred {
                            match arg.mode {
                                Mode::Plain
                                    if value.requires_new && (already_new || !from_new_formal) =>
                                {
                                    Mode::New
                                }
                                Mode::Plain if Self::forwards_via(ctx, &value) => Mode::Via,
                                mode => mode,
                            }
                        } else {
                            sig.and_then(|s| s.parameters.get(index))
                                .map_or(arg.mode, |p| p.mode)
                        };
                        if !promoted_local && arg.mode == Mode::Plain {
                            if effective_mode == Mode::New
                                && let Some(cap_origins) = self.can_promote_exit_closure(
                                    ctx,
                                    ledger,
                                    &value,
                                    exit,
                                    Some(&defer_refs),
                                )
                            {
                                promoted_origins.push((index, cap_origins));
                                Self::promote_exit_closure_to_new(&mut value);
                            } else if value.requires_new {
                                let new_origins: Vec<_> =
                                    value.origins().filter(|o| o.new).cloned().collect();
                                if !new_origins.is_empty() {
                                    promoted_origins.push((index, new_origins));
                                }
                            }
                        }
                        let was_fresh = value.requires_new;
                        let mut value = self.prepare_argument(
                            ctx,
                            ledger,
                            arg,
                            value,
                            arg_span,
                            effective_mode,
                        );
                        if let Some(d) = def
                            && matches!(d.kind, DefinitionKind::Variant(_))
                            && self
                                .program
                                .sum_variant_slot_mode(self.ty(span), &d.name.value, index)
                                .mode
                                == Mode::Mut
                            && Self::has_unpromoted_writable_capture(&value)
                        {
                            self.error(
                                Code::E0510,
                                arg_span,
                                "a closure retaining a writer needs shared writable storage",
                            );
                        }
                        if !matches!(arg.mode, Mode::Ref | Mode::Mut | Mode::Shared) {
                            self.reserve_member(ctx, &mut value, arg_span, &mut pending);
                        }
                        eval_modes.push((effective_mode, arg_span, was_fresh));
                        evaluated.push((Coordinate::Index(index.to_string()), value, arg_span));
                    }
                    pending.finish(ctx, ledger);
                    self.check_exit_sibling_overlap(ledger, &evaluated, &promoted_origins);
                    let arg_spans: Vec<Span> = eval_modes.iter().map(|&(_, s, _)| s).collect();
                    let arg_refs: Vec<(Mode, &Datum, bool)> = eval_modes
                        .iter()
                        .zip(&evaluated)
                        .map(|(&(m, _, f), (_, d, _))| (m, d, f))
                        .collect();
                    let (req_new, triv_fresh) = self.sum_variant_freshness(
                        self.ty(span),
                        &arg_spans,
                        &arg_refs,
                        packed_tuple,
                        variant_has_live,
                    );
                    let has_via_arg = (!packed_tuple || variant_has_live)
                        && self.program.is_writable(self.ty(span)) != Some(false)
                        && arg_refs.iter().any(|&(m, _, _)| m == Mode::Via);
                    let has_live_slot_arg = variant_has_live
                        && arg_refs.iter().any(|&(m, d, _)| {
                            matches!(
                                m,
                                Mode::Ref | Mode::Shared | Mode::Mut | Mode::New | Mode::Via
                            ) || d.requires_new
                                || d.origins().any(|o| o.mode != Access::Immutable)
                        });
                    let mut result = if req_new {
                        Datum::source(span, Access::Mut, true)
                    } else if has_via_arg || has_live_slot_arg {
                        let mut d = Datum::source_in(span, Access::Mut, true, ctx.active_region);
                        d.requires_new = false;
                        d.set_trivially_fresh(triv_fresh);
                        d
                    } else {
                        let mut d = Datum::immutable_alloc(span, ctx.active_region);
                        d.set_trivially_fresh(triv_fresh);
                        d
                    };
                    let is_non_writable_sum =
                        self.program.is_writable(self.ty(span)) == Some(false);
                    if packed_tuple {
                        let mut tuple = if req_new {
                            Datum::source_in(span, Access::Mut, true, ctx.active_region)
                        } else if has_live_slot_arg {
                            let mut d =
                                Datum::source_in(span, Access::Mut, true, ctx.active_region);
                            d.requires_new = false;
                            d
                        } else {
                            Datum::immutable_alloc(span, ctx.active_region)
                        };
                        for (coord, mut val, arg_span) in evaluated {
                            if is_non_writable_sum
                                && (val.requires_new
                                    || (self.program.is_must_consume(self.ty(arg_span))
                                        && val.roots.iter().all(|r| r.new)))
                            {
                                val.freeze();
                            }
                            tuple.members.insert(coord, val);
                        }
                        result
                            .members
                            .insert(Coordinate::Index("0".to_owned()), tuple);
                    } else {
                        for (coord, mut val, arg_span) in evaluated {
                            if is_non_writable_sum
                                && (val.requires_new
                                    || (self.program.is_must_consume(self.ty(arg_span))
                                        && val.roots.iter().all(|r| r.new)))
                            {
                                val.freeze();
                            }
                            result.members.insert(coord, val);
                        }
                    }
                    if let Some(def) = def
                        && matches!(def.kind, DefinitionKind::Variant(_))
                    {
                        result.set_variant(&def.name.value);
                    }
                    self.finish_exit_composite(ctx, ledger, span, &mut result);
                    result
                }
            }
            Expr::If { no, .. } => {
                let branch_exit = if tail_return && no.is_some() {
                    ExitContext {
                        in_tail_branch: true,
                        ..exit
                    }
                } else {
                    leaf_exit
                };
                self.check_if_access(ctx, ledger, id, Some(branch_exit))
            }
            Expr::Match { .. } => {
                let branch_exit = if tail_return {
                    ExitContext {
                        in_tail_branch: true,
                        ..exit
                    }
                } else {
                    leaf_exit
                };
                self.check_match_access(ctx, ledger, id, Some(branch_exit))
            }
            Expr::GuardMatch { .. } => {
                let branch_exit = if tail_return {
                    ExitContext {
                        in_tail_branch: true,
                        ..exit
                    }
                } else {
                    leaf_exit
                };
                self.check_guard_match_access(ctx, ledger, id, Some(branch_exit))
            }
            _ => self.expr(ctx, ledger, id),
        };
        if tail_return
            && in_tail_branch
            && !is_branch_passthrough
            && ctx.reachable
            && !ledger.no_continuation
            && self.ty(span) != &Ty::Never
        {
            self.record_via_callable_coercion(ctx, span, &out);
            self.run_defers_with_escaping(ctx, ledger, 0, &[&out]);
            self.check_live(
                ctx,
                ledger,
                &out,
                span,
                "returned value was consumed by defer",
            );
            ledger.holds.clear();
            self.try_promote_exit_new(ctx, ledger, &mut out, prior_slots, 0, true);
            self.returned(ctx, ledger, out, span);
            self.check_results(ledger, &BTreeSet::new());
            self.check_linear(ledger, &BTreeSet::new());
            ledger.no_continuation = true;
            return Datum::default();
        }
        out
    }

    fn check_exit_sibling_overlap(
        &mut self,
        ledger: &Ledger,
        evaluated: &[(Coordinate, Datum, Span)],
        promoted_origins: &[(usize, Vec<Origin>)],
    ) {
        let mut reported = BTreeSet::new();
        for (idx, roots) in promoted_origins {
            let promoted_sources: BTreeSet<Span> = roots.iter().map(|r| r.region.source).collect();
            for (other_idx, (_, other_val, other_span)) in evaluated.iter().enumerate() {
                if *idx == other_idx {
                    continue;
                }
                let snap = ledger.loop_snapshot(other_val);
                let value_overlaps = roots.iter().any(|r| snap.origins().any(|o| r.overlaps(o)));
                let later_ref_overlaps = other_idx > *idx
                    && self
                        .program
                        .hir
                        .references_within(*other_span)
                        .any(|(_, def_id)| {
                            let decl = self.program.hir.definition(def_id).name.span;
                            promoted_sources.contains(&decl)
                                || ledger.slots.get(&decl).is_some_and(|slot| {
                                    slot.value
                                        .origins()
                                        .any(|o| promoted_sources.contains(&o.region.source))
                                })
                        });
                if (value_overlaps || later_ref_overlaps) && reported.insert(*other_span) {
                    self.error(
                        Code::E0510,
                        *other_span,
                        "exiting local cannot be both promoted to new and aliased in a sibling expression",
                    );
                }
            }
        }
    }

    fn finish_exit_composite(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        span: Span,
        value: &mut Datum,
    ) {
        ctx.reachable &= !ledger.no_continuation;
        if ctx.reachable && self.program.is_must_inspect(self.ty(span)) && !value.has_root_result()
        {
            ledger.record_result(value, span);
        }
        if ctx.reachable
            && !ctx.probing_defer
            && self.program.is_must_consume(self.ty(span))
            && value
                .all_linear()
                .iter()
                .all(|occ| ledger.linear_consumed.contains(occ))
        {
            ledger.record_linear(
                value,
                span,
                matches!(self.ty(span), Ty::Array(_) | Ty::Map(..)),
            );
        }
        let expr_ty = self.ty(span);
        if self.program.is_value(expr_ty)
            && !self.program.is_must_consume(expr_ty)
            && value.token_region.is_none()
        {
            value.roots.clear();
            value.members.clear();
            value.requires_new = false;
            value.trivially_fresh = false;
        } else if self.program.is_writable(expr_ty) == Some(false)
            && !self.program.is_must_consume(expr_ty)
            && value.token_region.is_none()
            && !(matches!(expr_ty.erased_base(), Ty::Callable(_))
                && (value.creates_environment()
                    || value.live_callable_state
                    || value.origins().any(|o| o.mode != Access::Immutable)))
        {
            value.requires_new = false;
            value.trivially_fresh = false;
            if !matches!(expr_ty.erased_base(), Ty::Callable(_))
                && !value.origins().any(|origin| origin.draft.is_some())
            {
                for root in &mut value.roots {
                    root.new = false;
                    root.fix_mode(Access::Immutable);
                }
            }
        }
        ledger.stamp(value);
    }

    pub(super) fn returned(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        value: Datum,
        span: Span,
    ) {
        let mut value = ledger.snapshot_call_graph(&value);
        if self.program.is_must_consume(self.ty(span))
            && value
                .roots
                .iter()
                .any(|root| root.mode == Access::Ref || root.call_scoped_access)
        {
            self.error(
                Code::E0553,
                span,
                "cannot return a linear value through call-scoped ref or mut access",
            );
        }
        ledger.inspect(&value);
        ledger.consume_datum_linear(&value);
        if value.origins().any(|origin| origin.draft.is_some()) {
            self.error(Code::E0607, span, "draft cannot be returned");
        }
        if !ctx.runtime || ctx.probing_defer {
            return;
        }
        if let Some(return_ty) = ctx.return_ty {
            self.check_return_static_proof_liveness(ctx, ledger, return_ty);
        }
        self.storage_exit(ctx, ledger);
        if value.contains_live_callable_environment() {
            self.seed(ctx, Obligation::Capture);
        }
        if !(ctx.is_with_fn && matches!(ctx.expected, Mode::Mut | Mode::Ref | Mode::Shared))
            && value.returns_call_scoped_writer(ctx.expected)
        {
            self.error(
                Code::E0528,
                span,
                "a call-scoped writer cannot escape in a return",
            );
        }
        let linear_root_return = self.program.is_linear_root(self.ty(span));
        let poly_return_non_writable = self
            .definition(ctx.owner)
            .and_then(|id| self.program.callables.get(&id))
            .is_some_and(|c| self.program.is_writable(&c.result).is_none())
            && self.program.is_writable(self.ty(span)) == Some(false)
            && !self.program.is_must_consume(self.ty(span));
        match ctx.expected {
            Mode::Plain if linear_root_return => {}
            Mode::Plain => {
                if self.require_snapshot(
                    (ctx, ledger),
                    &value,
                    Code::E0528,
                    span,
                    "plain return cannot expose live authority",
                ) {
                    value.specialize_snapshot_sources();
                }
            }
            Mode::New => {
                if poly_return_non_writable {
                    // Deeply immutable narrowed GADT arm value in polymorphic `-> new T` return.
                } else if !value.requires_new && !value.trivially_fresh {
                    self.error(Code::E0546, span, "return does not have new qualification");
                } else if value.trivially_fresh {
                    value.promote_trivially_fresh();
                }
            }
            Mode::Mut if ctx.is_with_fn => {
                if !value.writers() && !value.requires_new && !value.trivially_fresh {
                    self.error(Code::E0520, span, "mut return requires a writable source");
                } else {
                    for dep in value.root_dependencies() {
                        self.seed(ctx, Obligation::Write(dep));
                    }
                }
            }
            Mode::Ref | Mode::Shared if ctx.is_with_fn && ctx.returns.is_empty() => {
                if value.roots.is_empty() {
                    self.error(
                        Code::E0545,
                        span,
                        "return has no live source for declared return mode",
                    );
                } else if ctx.expected == Mode::Shared
                    && value.roots.iter().any(|root| root.mode != Access::Shared)
                {
                    self.error(
                        Code::E0528,
                        span,
                        "shared return requires an existing shared writer",
                    );
                }
            }
            Mode::Ref => {
                let has_undeclared_live = value.roots.iter().any(|root| {
                    !root.new
                        && root.mode != Access::Immutable
                        && !ctx.returns.contains(&root.region.source)
                }) || value
                    .members
                    .values()
                    .flat_map(Datum::origins)
                    .any(|origin| {
                        !origin.new
                            && origin.mode != Access::Immutable
                            && !ctx.returns.contains(&origin.region.source)
                    });
                let direct_ok = !value.roots.is_empty()
                    && value
                        .roots
                        .iter()
                        .all(|root| ctx.returns.contains(&root.region.source));
                let wrapper_roots = !value.roots.is_empty()
                    && value
                        .roots
                        .iter()
                        .all(|root| root.new || root.mode == Access::Immutable);
                let has_declared_member = value
                    .members
                    .values()
                    .flat_map(Datum::origins)
                    .any(|origin| !origin.new && ctx.returns.contains(&origin.region.source));
                let is_empty_sum_variant = value.known_variant().is_some()
                    && value.members.is_empty()
                    && value
                        .roots
                        .iter()
                        .all(|root| root.mode == Access::Immutable);
                let wrapper_ok = wrapper_roots && (has_declared_member || is_empty_sum_variant);
                let poly_immutable_ok = poly_return_non_writable
                    && value
                        .roots
                        .iter()
                        .all(|root| root.mode == Access::Immutable)
                    && !has_undeclared_live;
                if has_undeclared_live || (!direct_ok && !wrapper_ok && !poly_immutable_ok) {
                    self.error(
                        Code::E0545,
                        span,
                        "return does not select its declared entry source",
                    );
                }
            }
            Mode::Shared
                if value.roots.is_empty()
                    || value
                        .roots
                        .iter()
                        .any(|root| !ctx.returns.contains(&root.region.source)) =>
            {
                self.error(
                    Code::E0545,
                    span,
                    "return does not select its declared entry source",
                );
            }
            Mode::Shared if value.roots.iter().any(|root| root.mode != Access::Shared) => {
                self.error(
                    Code::E0528,
                    span,
                    "shared return requires an existing shared writer",
                );
            }
            Mode::Via if !ctx.returns.is_empty() => {
                let actual_via = self.collect_via_return_sources(ctx, &value);
                if actual_via.iter().any(|src| !ctx.returns.contains(src)) {
                    self.error(
                        Code::E0545,
                        span,
                        "return does not select its declared via source",
                    );
                }
            }
            _ => {}
        }
        if ctx.expected == Mode::Shared {
            for origin in &value.roots {
                self.seed(ctx, Obligation::Retain(origin.region.source));
            }
        }
        let actual: BTreeSet<_> = value
            .members
            .values()
            .filter(|_| ctx.expected != Mode::Plain)
            .flat_map(Datum::origins)
            .filter(|origin| {
                !origin.new
                    && ctx.formals.contains(&Some(origin.region.source))
                    && !ctx.new_formals.contains(&origin.region.source)
            })
            .map(|origin| (origin.mode, origin.region.source))
            .collect();
        if ctx.expected != Mode::Via
            && actual.iter().any(|source| {
                let (mode, src) = *source;
                mode != Access::Immutable
                    && !ctx.declared_contained.contains(source)
                    && !(ctx.expected == Mode::Ref
                        && mode != Access::Shared
                        && ctx.returns.contains(&src))
            })
        {
            self.error(Code::E0510, ctx.owner, "missing contained return source");
        }
        for &(_, source) in actual.iter().filter(|(mode, _)| *mode == Access::Shared) {
            self.seed(ctx, Obligation::Retain(source));
            self.seed(ctx, Obligation::Share(source));
        }
        if ctx.expected != Mode::Plain {
            for origin in value
                .members
                .values()
                .flat_map(Datum::origins)
                .filter(|origin| origin.mode == Access::Shared)
            {
                for dep in origin.dependency_spans() {
                    if !ctx.formals.contains(&Some(dep)) {
                        self.seed(ctx, Obligation::Write(dep));
                        if ctx.caller_slots.contains(&dep) {
                            self.seed(ctx, Obligation::NeedsSharing(dep));
                        }
                    }
                }
            }
            self.propagate_escaping_closure_obligations(ctx, &value);
        }
        ctx.return_values.push(value);
    }

    fn propagate_escaping_closure_obligations(&mut self, ctx: &Context, value: &Datum) {
        let mut escaping_invocations = Vec::new();
        fn collect_invocations<'a>(
            datum: &'a Datum,
            out: &mut Vec<(Span, &'a BTreeMap<Span, BTreeSet<Span>>)>,
        ) {
            for (&owner, bindings) in &datum.invocations {
                out.push((owner, bindings));
            }
            for member in datum.members.values() {
                collect_invocations(member, out);
            }
        }
        collect_invocations(value, &mut escaping_invocations);
        for (closure_owner, bindings) in escaping_invocations {
            for (&binding, sources) in bindings {
                if !ctx.formals.contains(&Some(binding)) {
                    self.rules.push(Rule {
                        premises: vec![Fact {
                            owner: closure_owner,
                            obligation: Obligation::Replace(binding),
                        }],
                        conclusion: Fact {
                            owner: ctx.owner,
                            obligation: Obligation::Replace(binding),
                        },
                    });
                }
                for dep in std::iter::once(binding).chain(sources.iter().copied()) {
                    if !ctx.formals.contains(&Some(dep)) {
                        self.rules.push(Rule {
                            premises: vec![Fact {
                                owner: closure_owner,
                                obligation: Obligation::Write(binding),
                            }],
                            conclusion: Fact {
                                owner: ctx.owner,
                                obligation: Obligation::Write(dep),
                            },
                        });
                    }
                }
            }
        }
    }

    pub(super) fn storage_exit(&mut self, ctx: &Context, ledger: &Ledger) {
        if !ctx.in_function
            || !ctx.runtime
            || ctx.probing_defer
            || !ctx.reachable
            || ledger.no_continuation
        {
            return;
        }
        self.publish_at_exit(ctx, ledger, true);
        self.storage_exits
            .entry(ctx.owner)
            .or_default()
            .push(storage::StorageExit {
                updates: ledger.call_updates(ctx.owner, &ctx.formals, &ctx.caller_slots),
                flow: ledger.storage_flow.clone(),
            });
    }

    pub(super) fn publish_at_exit(&mut self, ctx: &Context, ledger: &Ledger, normal: bool) {
        if !ctx.runtime || ctx.probing_defer || !ctx.reachable {
            return;
        }
        for &slot in ctx.caller_slots.iter().chain(ctx.formals.iter().flatten()) {
            let Some(slot) = ledger.slots.get(&slot) else {
                continue;
            };
            let caller_root = !ctx.new_formals.contains(&slot.decl);
            let value = ledger.snapshot(&slot.value);
            value.surviving_publications(ctx.owner, caller_root, &mut |stored| {
                if stored.contains_live_callable_environment() {
                    self.seed(ctx, Obligation::Capture);
                }
                self.propagate_escaping_closure_obligations(ctx, stored);
                for origin in stored
                    .origins()
                    .filter(|origin| origin.mode == Access::Shared)
                {
                    for dep in origin.dependency_spans() {
                        if !ctx.formals.contains(&Some(dep)) {
                            self.seed(ctx, Obligation::Write(dep));
                            if dep != slot.decl && ctx.caller_slots.contains(&dep) {
                                self.seed(ctx, Obligation::NeedsSharing(dep));
                            }
                        }
                    }
                    self.seed(ctx, Obligation::Retain(origin.region.source));
                    let modeled = ctx.formals.contains(&Some(slot.decl))
                        || ledger.replaces_slot(ctx.owner, slot.decl);
                    let effect = if normal && modeled {
                        Obligation::StoreShare(origin.region.source)
                    } else {
                        Obligation::Share(origin.region.source)
                    };
                    self.seed(ctx, effect);
                }
            });
        }
    }

    pub(super) fn check_publication_source(
        &mut self,
        ctx: &Context,
        ledger: &Ledger,
        value: &Datum,
        span: Span,
    ) {
        let value = ledger.loop_snapshot(value);
        self.check_stored_views(&value, false, span);
        if value
            .origins()
            .any(|origin| origin.call_scoped_access && origin.mode.writes())
        {
            self.error(
                Code::E0528,
                span,
                "a call-scoped writer cannot be retained in caller storage",
            );
        }
        for origin in value.origins().filter(|origin| {
            origin.mode == Access::Shared
                && origin.region.selection.is_empty()
                && ctx.via.contains(&origin.region.source)
        }) {
            self.seed(ctx, Obligation::NeedsSharing(origin.region.source));
        }
    }

    pub(super) fn check_stored_views(&mut self, value: &Datum, root_as_ref: bool, span: Span) {
        if value
            .origins()
            .any(|origin| origin.mode == Access::Ref && origin.call_scoped_access)
            || root_as_ref && value.roots.iter().any(|origin| origin.call_scoped_access)
        {
            self.error(
                Code::E0604,
                span,
                "a ref view of a call-scoped writer cannot be stored in existing storage",
            );
        }
    }

    pub(super) fn check_results(&mut self, ledger: &Ledger, except: &BTreeSet<ResultOccurrence>) {
        let pending: BTreeSet<_> = ledger
            .pending_results()
            .filter(|item| !except.contains(item))
            .map(|item| item.span)
            .chain(ledger.lost_results.iter().copied())
            .collect();
        for span in pending {
            self.error(
                Code::E0720,
                span,
                "fallible result has not been inspected on normal exit",
            );
        }
    }

    pub(super) fn check_linear(&mut self, ledger: &Ledger, except: &BTreeSet<LinearOccurrence>) {
        let pending: BTreeSet<_> = ledger
            .pending_linear()
            .filter(|item| !except.contains(*item))
            .map(|item| item.span)
            .collect();
        for span in pending {
            self.error(
                Code::E0625,
                span,
                "must-consume linear value has not been consumed on exit",
            );
        }
        for (occ, &defer_span) in &ledger.linear_mixed_disarm {
            if !except.contains(occ) {
                let mut diag = Diagnostic::error(
                    Code::E0625,
                    defer_span,
                    "must-consume value guarded by defer must be consumed either on all branches or on none",
                );
                if occ.span != defer_span {
                    diag = diag.with_label(occ.span, "must-consume value created here");
                }
                self.error_diag(diag);
            }
        }
    }

    pub(super) fn discard(&mut self, ledger: &Ledger, value: &Datum) {
        for item in value
            .results()
            .iter()
            .filter(|item| !ledger.result_inspected(item))
        {
            self.error(Code::E0720, item.span, "discarded fallible result");
        }
        for item in value
            .all_linear()
            .iter()
            .filter(|item| !ledger.linear_consumed.contains(*item))
        {
            self.error(Code::E0625, item.span, "discarded must-consume value");
        }
    }

    pub(super) fn run_defers(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        target_depth: usize,
    ) {
        // An unwind has no normal successor in the interrupted body.
        // The cleanup itself has a fresh entry, including every argument
        // of a deferred call and the captures those arguments transfer.
        let interrupted = std::mem::take(&mut ledger.no_continuation);
        self.run_defers_with_escaping(ctx, ledger, target_depth, &[]);
        ledger.no_continuation |= interrupted;
    }

    pub(super) fn run_defers_with_escaping(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        target_depth: usize,
        escaping: &[&Datum],
    ) {
        if ctx.defers.len() <= target_depth {
            return;
        }
        let mut escaping_linear: BTreeSet<LinearOccurrence> = BTreeSet::new();
        for datum in escaping {
            escaping_linear.extend(datum.all_linear());
        }
        let actions: Vec<_> = ctx
            .defers
            .get(target_depth..)
            .unwrap_or_default()
            .iter()
            .rev()
            .cloned()
            .collect();
        let pre_defer_consumed = ledger.linear_consumed.clone();
        for action in actions {
            let disarmed = !action.auto_disarm.is_empty()
                && action
                    .auto_disarm
                    .iter()
                    .all(|occ| pre_defer_consumed.contains(occ) || escaping_linear.contains(occ));
            if disarmed {
                if !self.checked_defers.contains(&action.span)
                    && let Some(mut unwind_ledger) = action.arm_ledger.clone()
                {
                    unwind_ledger.holds.truncate(action.holds_len);
                    let mut defer_ctx = ctx.clone();
                    defer_ctx.file = action.file;
                    defer_ctx.scope = action.span;
                    defer_ctx.handlers = action.handlers;
                    defer_ctx.handled_effects = action.handled_effects;
                    defer_ctx.no_ctl = Some(action.span);
                    defer_ctx.ctl_boundary = action.ctl_boundary;
                    defer_ctx.defers.clear();
                    defer_ctx.reachable = true;
                    let result = self.expr(&mut defer_ctx, &mut unwind_ledger, action.expr);
                    self.discard(&unwind_ledger, &result);
                    self.checked_defers.insert(action.span);
                }
                continue;
            }
            ledger.holds.truncate(action.holds_len);
            let mut defer_ctx = ctx.clone();
            // A failed argument list did not transfer its inputs. A guard
            // registered by the owner can still consume its own value.
            defer_ctx
                .reserved_inputs
                .retain(|item| !action.auto_disarm.contains(item));
            defer_ctx.file = action.file;
            defer_ctx.scope = action.span;
            defer_ctx.handlers = action.handlers;
            defer_ctx.handled_effects = action.handled_effects;
            defer_ctx.no_ctl = Some(action.span);
            defer_ctx.ctl_boundary = action.ctl_boundary;
            defer_ctx.defers.clear();
            defer_ctx.reachable = true;
            let result = self.expr(&mut defer_ctx, ledger, action.expr);
            self.discard(ledger, &result);
            self.checked_defers.insert(action.span);
        }
    }
}
