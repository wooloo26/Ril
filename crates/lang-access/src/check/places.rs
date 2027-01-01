use super::*;

/// An unfinished aggregate reserves its inputs while their original cleanup
/// guards and linear obligations stay live. Each nested aggregate owns one
/// suffix of the reservations, just like an ordinary argument list.
pub(super) struct MemberHandoff {
    start: usize,
    sources: Vec<Origin>,
}

impl MemberHandoff {
    pub(super) fn new(ctx: &Context) -> Self {
        Self {
            start: ctx.reserved_inputs.len(),
            sources: Vec::new(),
        }
    }

    pub(super) fn finish(self, ctx: &mut Context, ledger: &mut Ledger) {
        if ctx.reserved_inputs.len() == self.start && self.sources.is_empty() {
            return;
        }
        let reserved = ctx.reserved_inputs.drain(self.start..);
        if ctx.reachable && !ledger.no_continuation {
            ledger.linear_consumed.extend(reserved);
            revoke_sources(ledger, &self.sources);
        }
    }
}

fn revoke_sources(ledger: &mut Ledger, sources: &[Origin]) {
    for root in sources {
        for &dependency in &root.dependencies {
            ledger.revoke(dependency, Some(root));
        }
    }
}

fn detach_consumed(value: &mut Datum) {
    value.clear_linear();
    value.transform(&mut |origin| {
        origin.dependencies.clear();
        origin.new = true;
    });
}

impl<'a> Analyzer<'a> {
    pub(super) fn check_live(
        &mut self,
        ctx: &Context,
        ledger: &Ledger,
        value: &Datum,
        span: Span,
        message: &'static str,
    ) {
        if !ctx.reachable {
            return;
        }
        if ledger.is_revoked(value) {
            self.error(Code::E0549, span, message);
        }
    }

    pub(super) fn reserve_member(
        &mut self,
        ctx: &mut Context,
        value: &mut Datum,
        span: Span,
        pending: &mut MemberHandoff,
    ) {
        if !self.program.is_must_consume(self.ty(span)) || !self.can_consume(ctx, value) {
            return;
        }
        ctx.reserved_inputs.extend(value.all_linear());
        pending.sources.extend(
            value
                .roots
                .iter()
                .filter(|root| !root.dependencies.is_empty())
                .cloned(),
        );
        detach_consumed(value);
    }

    fn can_consume(&mut self, ctx: &Context, value: &Datum) -> bool {
        if !ctx.reachable {
            return false;
        }
        if let Some(root) = value
            .roots
            .iter()
            .find(|root| root.mode == Access::Ref || root.call_scoped_access)
        {
            self.error(
                Code::E0553,
                root.region.source,
                "cannot consume a linear value through call-scoped ref or mut access",
            );
            return false;
        }
        true
    }

    pub(super) fn consume_linear(&mut self, ctx: &Context, ledger: &mut Ledger, value: &mut Datum) {
        if !self.can_consume(ctx, value) {
            return;
        }
        ledger.consume_datum_linear(value);
        revoke_sources(ledger, &value.roots);
        detach_consumed(value);
    }

    pub(super) fn place(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        id: ExprId,
        prior: Datum,
    ) -> Datum {
        let ast = self.ast(ctx.file);
        match &ast.expr(id).value {
            Expr::Member { base, member, .. } => {
                let value = self.expr(ctx, ledger, *base);
                let coordinate = self.coordinate(ctx, ledger, member);
                let (_, variable) = self.member_schema(ast.expr(*base).span, &coordinate);
                if variable || value.origins().any(|origin| origin.draft.is_some()) {
                    let check_ty = match ast.expr(*base).value {
                        Expr::Raw {
                            base: raw_base,
                            safe: false,
                        } => self.ty(ast.expr(raw_base).span),
                        _ => self.ty(ast.expr(*base).span),
                    };
                    if value
                        .origins()
                        .any(|origin| origin.draft.is_some() && !origin.region.selection.is_empty())
                        && let Ty::Adt(adt) = check_ty
                        && self.program.has_type_invariants(adt.definition)
                    {
                        self.error(
                            Code::E0536,
                            ast.expr(id).span,
                            "cannot mutate through a draft of a type with a static invariant; replace the whole value instead",
                        );
                        return Datum::default();
                    }
                    value.slot_projection(coordinate)
                } else {
                    Datum::default()
                }
            }
            Expr::Index { base, index, .. } => {
                let value = self.expr(ctx, ledger, *base);
                let coordinate =
                    self.collection_coordinate(ctx, self.ty(ast.expr(*base).span), *index);
                value.slot_projection(coordinate)
            }
            _ => prior,
        }
    }

    pub(super) fn write(
        &mut self,
        ctx: &Context,
        ledger: &mut Ledger,
        target: ExprId,
        prior: &Datum,
        value: Datum,
        span: Span,
    ) {
        let node = self.ast(ctx.file).expr(target);
        if let Expr::Path(path) = &node.value {
            if let Some(id) = self.declaration(path.span)
                && let Some((decl, mode, variable)) = ledger
                    .slots
                    .get(&id)
                    .map(|slot| (slot.decl, slot.mode, slot.variable))
            {
                if !variable {
                    let mut diag =
                        Diagnostic::error(Code::E0501, node.span, "binding cannot be reassigned");
                    if decl != node.span {
                        diag = diag.with_label(decl, "binding declared here without `var`");
                    }
                    diag = diag
                        .with_help("declare the binding with `var` if the slot must be replaced");
                    self.error_diag(diag);
                    return;
                }
                self.seed(ctx, Obligation::Replace(decl));
                for origin in value.origins() {
                    if origin.draft.is_some_and(|scope| {
                        !(scope.file == decl.file
                            && scope.start <= decl.start
                            && decl.end <= scope.end)
                    }) {
                        self.error(
                            Code::E0607,
                            span,
                            "draft cannot be assigned to an outer slot",
                        );
                    }
                }
                if !self.program.is_immediate_nogc_scalar(self.ty(node.span))
                    && value
                        .origins()
                        .any(|origin| !ctx.region_dominates_decl(origin.alloc_region, decl))
                {
                    self.error(
                        Code::E0608,
                        span,
                        "arena-allocated value cannot escape its Arena scope",
                    );
                }
                let mut value = value;
                if mode == Mode::Shared {
                    self.require_shared_replacement(&value, span, false);
                    self.shared_local_input(ctx, decl, &value, span);
                } else if mode == Mode::Mut {
                    self.check_exclusive_reception(&value, span);
                } else if mode == Mode::Ref {
                    if value.roots.iter().any(|root| root.mode != Access::Ref) {
                        self.error(
                            Code::E0357,
                            span,
                            "ref slot replacement requires a ref expression",
                        );
                    } else {
                        self.check_ref_binding(span, &value, true);
                        if let Some(scope) = self.binding_scopes.get(&decl).copied() {
                            self.check_ref_scope(span, &value, scope);
                        }
                    }
                }
                let captured = ctx.caller_slots.contains(&id);
                if captured {
                    self.check_publication_source(ctx, ledger, &value, span);
                }
                if mode == Mode::Plain {
                    self.freeze_value(ctx, ledger, &mut value, span);
                } else {
                    value.receive_binding(Access::from_mode(mode));
                }
                value.transform(&mut |origin| {
                    origin.dependencies.insert(decl.into());
                });
                if captured {
                    value.publications.insert(ctx.owner, true);
                }
                ledger.replace_slot(id, value, true);
                return;
            }
            self.error(
                Code::E0501,
                node.span,
                "assignment requires a replaceable local slot",
            );
            return;
        }
        let (Expr::Member { base, .. } | Expr::Index { base, .. }) = node.value else {
            self.error(Code::E0503, node.span, "invalid assignment target");
            return;
        };
        if let Expr::Raw {
            base: raw_base,
            safe: false,
        } = self.ast(ctx.file).expr(base).value
            && let Ty::Adt(adt) = self.ty(self.ast(ctx.file).expr(raw_base).span)
            && self.program.has_type_invariants(adt.definition)
            && !self.program.is_mutable_invariant_adt(adt.definition)
            && !prior
                .origins()
                .any(|o| o.draft.is_some() && o.region.selection.len() <= 1)
        {
            self.error(
                Code::E0406,
                self.ast(ctx.file).expr(base).span,
                "cannot take mutable access to payload of a type with a static invariant",
            );
            return;
        }
        if matches!(node.value, Expr::Index { .. } | Expr::Member { .. })
            && self.program.is_must_consume(self.ty(node.span))
        {
            self.error(
                Code::E0625,
                span,
                "cannot overwrite a must-consume slot; use Map::replace or destructure first",
            );
            return;
        }
        self.mutate(ctx, ledger, prior, span);
        self.check_draft_insertion(ctx, ledger, prior, &value, span);
        if let Some(coordinate) = prior
            .roots
            .first()
            .and_then(|origin| origin.region.selection.last())
        {
            let base_span = self.ast(ctx.file).expr(base).span;
            let mode = self.schema_mode(self.ty(base_span), coordinate).0;
            let is_sys_buf_copy = matches!(
                self.ty(base_span).erased_base(),
                Ty::Adt(adt) if self.program.hir.is_sys_buffer(adt.definition)
            );
            if ctx.reachable
                && !value.roots.is_empty()
                && results::carries_result(self.program, self.hir_scope(ctx), self.ty(node.span))
            {
                ledger.lose_collection_elements_at(prior);
            }
            if is_sys_buf_copy {
                let mut copied = value;
                copied.transform(&mut |o| {
                    if matches!(o.alloc_region, AllocRegion::Local { .. }) {
                        o.alloc_region = AllocRegion::OwnedHeap;
                    }
                });
                self.store_member((ctx, ledger), prior, copied, mode, span);
            } else {
                self.store_member((ctx, ledger), prior, value, mode, span);
            }
        }
    }

    pub(super) fn check_collection_growth(&mut self, ctx: &Context, target: &Datum, span: Span) {
        if ctx.reachable && !ctx.probing_defer {
            let growth_escape = target.roots.iter().any(|origin| {
                !ctx.region_dominates(ctx.active_region, origin.alloc_region)
                    && !ctx.region_dominates_decl(ctx.active_region, origin.region.source)
            });
            if growth_escape {
                self.error(
                    Code::E0608,
                    span,
                    "cannot grow outer collection inside inner Arena scope without `Arena::in_region`",
                );
            }
            if ctx.active_region == AllocRegion::CallerAlloc {
                for origin in &target.roots {
                    if ctx.formals.contains(&Some(origin.region.source)) {
                        self.seed(ctx, Obligation::AllocIntoMut(origin.region.source));
                    }
                }
            }
        }
    }

    // A via slot does not give the callee an exclusive writer. Relate its
    // actual storage mode to the incoming value in the published via domain.
    fn constrain_via_store(&mut self, ctx: &Context, place: &Datum, value: &Datum, span: Span) {
        if ctx.probing_defer || value.requires_new || value.trivially_fresh {
            return;
        }
        for root in &place.roots {
            let Some(axis) = self.schema_axis(&root.region).cloned() else {
                continue;
            };
            for source in &value.roots {
                if !crate::flow::compatible(&source.branches, &root.branches) {
                    continue;
                }
                let incoming = source.forwarded_mode().unwrap_or_else(|| {
                    let fixed = match source.mode {
                        Access::Immutable => Input::Plain,
                        Access::Ref => Input::Ref,
                        Access::Shared => Input::Shared,
                        Access::Mut => Input::Mut,
                    };
                    crate::ModeExpression::Input(fixed)
                });
                self.mode_constraints.push(domains::ModeConstraint {
                    owner: ctx.owner,
                    conditions: Vec::new(),
                    test: domains::ModeTest::Store(Box::new((axis.clone(), incoming))),
                    span,
                    message: "stored value cannot satisfy the collection member mode",
                    secondary: Some((source.region.source, "value originates here")),
                    help: Some(
                        "use a fresh value for an exclusive mutable slot or supply a matching view",
                    ),
                });
            }
        }
    }

    pub(super) fn store_member(
        &mut self,
        (ctx, ledger): (&Context, &mut Ledger),
        place: &Datum,
        value: Datum,
        mode: Mode,
        span: Span,
    ) {
        let snap_val = ledger.loop_snapshot(&value);
        if snap_val.origins().any(|origin| origin.draft.is_some()) {
            self.error(
                Code::E0607,
                span,
                "draft cannot be stored in an outer object",
            );
        }
        if !self.program.is_immediate_nogc_scalar(self.ty(span)) {
            let mut region_escape = false;
            for val_origin in snap_val.origins() {
                if !matches!(val_origin.alloc_region, AllocRegion::Local { .. }) {
                    continue;
                }
                if place.roots.iter().any(|p| {
                    !ctx.region_dominates(val_origin.alloc_region, p.alloc_region)
                        && !ctx.region_dominates_decl(val_origin.alloc_region, p.region.source)
                }) {
                    region_escape = true;
                    break;
                }
            }
            if region_escape {
                self.error(
                    Code::E0608,
                    span,
                    "arena-allocated value cannot be stored in an outer region without `Arena::in_region`",
                );
            }
        }
        if place.origins().any(|origin| {
            let source = origin.region.source;
            ctx.caller_sources.contains(&source)
                || ctx.formals.contains(&Some(source))
                    && (!ctx.new_formals.contains(&source) || !origin.new)
        }) {
            self.check_publication_source(ctx, ledger, &value, span);
        }
        if !ctx.reachable || value.roots.is_empty() {
            return;
        }
        let mut value = if mode == Mode::Via {
            self.constrain_via_store(ctx, place, &value, span);
            value
        } else {
            if mode == Mode::Ref {
                self.check_stored_views(&snap_val, true, span);
            }
            if mode == Mode::Shared {
                self.require_shared_replacement(&value, span, true);
            }
            self.receive_member(ctx, ledger, value, Access::from_mode(mode), span)
        };
        value
            .publications
            .insert(ctx.owner, place.roots.iter().any(|root| !root.new));
        ledger.replace_member(place, value, mode != Mode::Via);
    }

    pub(super) fn check_draft_insertion(
        &mut self,
        ctx: &Context,
        ledger: &Ledger,
        target: &Datum,
        value: &Datum,
        span: Span,
    ) {
        if target.roots.iter().any(|root| root.draft.is_some()) {
            let snapshot = ledger.loop_snapshot(value);
            let message =
                "draft insertion requires an immutable snapshot or an isolated local value";
            if snapshot.origins().any(|origin| {
                origin.new
                    && origin.mode != Access::Immutable
                    && ctx.caller_sources.contains(&origin.region.source)
            }) {
                self.error(Code::E0535, span, message);
            } else {
                self.require_snapshot((ctx, ledger), &snapshot, Code::E0535, span, message);
            }
        }
    }

    pub(super) fn mutate(&mut self, ctx: &Context, ledger: &Ledger, value: &Datum, span: Span) {
        if !value.writers() {
            let mut diag =
                Diagnostic::error(Code::E0520, span, "write requires writable authority");
            if let Some(root) = value.roots.iter().find(|r| !r.mode.writes())
                && root.region.source != span
            {
                let mode_desc = match root.mode {
                    Access::Ref => "read-only 'ref'",
                    Access::Immutable => "deeply immutable",
                    _ => "non-writable",
                };
                diag = diag.with_label(
                    root.region.source,
                    format!("binding has {mode_desc} access here"),
                );
            }
            diag = diag.with_help(
                "declare with 'mut' or '^mut', or use 'derive' for an updated immutable copy",
            );
            self.diagnostics.push(diag);
        }
        if ledger.slots.values().any(|slot| {
            slot.mode == Mode::Ref
                && slot.value.origins().any(|held| {
                    held.region.selection.iter().any(|coordinate| {
                        matches!(coordinate, Coordinate::Index(_) | Coordinate::Dynamic)
                    }) && value.origins().any(|written| held.overlaps(written))
                })
        }) {
            self.error(
                Code::E0537,
                span,
                "collection mutation overlaps a scoped element view",
            );
        }
        for (conflict, kind, held_span) in ledger.hold_conflicts_with_kind(value, Mode::Mut) {
            match kind {
                HoldKind::Iteration => {
                    let mut diag = Diagnostic::error(
                        Code::E0537,
                        span,
                        "collection mutation overlaps an active iteration",
                    );
                    if held_span != span {
                        diag = diag
                            .with_label(held_span, "iteration over this collection starts here");
                    }
                    self.error_diag(diag);
                }
                HoldKind::Handler => {
                    self.check_conflict(
                        ctx,
                        conflict,
                        None,
                        span,
                        "write overlaps an active lexical handler hold",
                    );
                }
            }
        }
        self.require_schema(ctx, value, SchemaRequirement::Writable);
        self.record_write(ctx, value);
    }

    pub(super) fn record_write(&mut self, ctx: &Context, value: &Datum) {
        for origin in &value.roots {
            if !origin.new {
                self.seed(ctx, Obligation::WriteExisting(origin.region.source));
            }
            for id in origin
                .dependency_spans()
                .chain(std::iter::once(origin.region.source))
            {
                self.seed(ctx, Obligation::Write(id));
            }
        }
    }

    pub(super) fn schema_requirements(
        &self,
        value: &Datum,
        mode: SchemaRequirement,
    ) -> BTreeSet<Obligation> {
        value
            .roots
            .iter()
            .flat_map(|origin| {
                origin
                    .reception
                    .iter()
                    .enumerate()
                    .filter_map(move |(index, step)| {
                        let Reception::Axis(path) = step else {
                            return None;
                        };
                        let axis = self.schema_axis(path)?.clone();
                        let mode = if index + 1 == origin.reception.len() {
                            mode
                        } else {
                            SchemaRequirement::Writable
                        };
                        Some(Obligation::Schema(axis, mode))
                    })
            })
            .collect()
    }

    pub(super) fn require_schema(&mut self, ctx: &Context, value: &Datum, mode: SchemaRequirement) {
        for obligation in self.schema_requirements(value, mode) {
            self.seed(ctx, obligation);
        }
    }

    pub(super) fn coordinate(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        member: &Member,
    ) -> Coordinate {
        match member {
            Member::Name(name) => Coordinate::Field(name.value.clone()),
            Member::Index(index) => Coordinate::Index(index.value.clone()),
            Member::Computed(id) => {
                self.expr(ctx, ledger, *id);
                if let Some(Value::Str(key)) = self
                    .program
                    .staging
                    .static_values
                    .get(&self.ast(ctx.file).expr(*id).span)
                {
                    Coordinate::Field(key.clone())
                } else {
                    self.index_coordinate(ctx, *id)
                }
            }
        }
    }

    pub(super) fn index_coordinate(&self, ctx: &Context, id: ExprId) -> Coordinate {
        match &self.ast(ctx.file).expr(id).value {
            Expr::Literal(value) if value.kind == LiteralKind::Int => {
                if let Ok(Value::Int(index)) = ty::literal(value) {
                    Coordinate::Index(index.to_string())
                } else {
                    Coordinate::Dynamic
                }
            }
            _ => Coordinate::Dynamic,
        }
    }

    pub(super) fn collection_coordinate(&self, ctx: &Context, ty: &Ty, id: ExprId) -> Coordinate {
        if matches!(ty, Ty::Map(..)) {
            self.constant_map_key(ctx, id)
                .unwrap_or(Coordinate::Dynamic)
        } else {
            self.index_coordinate(ctx, id)
        }
    }

    pub(super) fn project_index_with_ty(
        &mut self,
        ctx: &Context,
        ledger: &mut Ledger,
        value: &Datum,
        (ty, index, span): (&Ty, ExprId, Span),
        projected_ty: &Ty,
    ) -> Datum {
        if let Expr::Range {
            start,
            end,
            inclusive,
        } = self.ast(ctx.file).expr(index).value
        {
            let Some(element) = self.schema_member(ty, &Coordinate::Dynamic) else {
                return Datum::default();
            };
            let bound = |id| match self.index_coordinate(ctx, id) {
                Coordinate::Index(index) => index.parse::<usize>().ok(),
                _ => None,
            };
            let start = start.map_or(Some(0), bound);
            let end = end.map_or_else(
                || self.slice_source_length(ledger, value),
                |end| bound(end).and_then(|bound| bound.checked_add(usize::from(inclusive))),
            );
            return self.array_slice(ctx, ledger, value, &element, (start, end), span);
        }
        let coordinate = self.collection_coordinate(ctx, ty, index);
        let mode = self.schema_mode(ty, &coordinate).0;
        self.project_observed_with_ty(ctx, ledger, value, (coordinate, mode, span), projected_ty)
    }

    pub(super) fn finalize_immutable_projection(
        &self,
        base: &Datum,
        mut projected: Datum,
        projected_ty: &Ty,
        span: Span,
    ) -> Datum {
        if self.program.is_writable(projected_ty) != Some(false)
            || self.program.is_must_consume(projected_ty)
        {
            return projected;
        }
        let is_draft_or_confined = base.origins().any(|origin| origin.draft.is_some())
            || projected.origins().any(|origin| origin.draft.is_some());
        if is_draft_or_confined {
            return projected;
        }
        if self.program.is_detachable_immutable(projected_ty)
            && projected.all_linear().is_empty()
            && projected.results().is_empty()
        {
            let mut detached = Datum::source(span, Access::Immutable, false);
            if let Some(variant) = projected.known_variant() {
                detached.set_variant(variant);
            }
            return detached;
        }
        projected.requires_new = false;
        projected.trivially_fresh = false;
        projected.transform(&mut |origin| {
            origin.new = false;
            origin.mode = Access::Immutable;
        });
        projected
    }

    pub(super) fn project_observed(
        &mut self,
        ctx: &Context,
        ledger: &mut Ledger,
        base: &Datum,
        (coordinate, mode, span): (Coordinate, Mode, Span),
    ) -> Datum {
        let projected_ty = self.ty(span).clone();
        self.project_observed_with_ty(ctx, ledger, base, (coordinate, mode, span), &projected_ty)
    }

    pub(super) fn project_observed_with_ty(
        &mut self,
        ctx: &Context,
        ledger: &mut Ledger,
        base: &Datum,
        (coordinate, mode, span): (Coordinate, Mode, Span),
        projected_ty: &Ty,
    ) -> Datum {
        let mut selected = ledger.project_schema(base, coordinate.clone(), mode);
        if self.program.is_must_consume(projected_ty)
            && base
                .roots
                .iter()
                .any(|r| r.mode == Access::Ref || r.call_scoped_access)
        {
            for root in &mut selected.roots {
                if root.mode == Access::Immutable {
                    root.mode = Access::Ref;
                }
                root.call_scoped_access = true;
            }
        }
        let is_draft_or_confined = base.origins().any(|origin| origin.draft.is_some())
            || selected.origins().any(|origin| origin.draft.is_some());
        if self.program.is_writable(projected_ty) == Some(false)
            && !self.program.is_must_consume(projected_ty)
            && !matches!(projected_ty.erased_base(), Ty::Callable(_))
            && !is_draft_or_confined
        {
            if self.program.is_detachable_immutable(projected_ty) {
                return self.finalize_immutable_projection(base, selected, projected_ty, span);
            }
            selected.requires_new = false;
            selected.trivially_fresh = false;
            selected.transform(&mut |origin| {
                origin.new = false;
                origin.mode = Access::Immutable;
            });
        }
        if ctx.reachable
            && ctx.runtime
            && !ctx.probing_defer
            && ledger.storage_flow.as_ref().is_some_and(|flow| {
                flow.has_deferred_writes_for(base)
                    || base.origins().any(|o| o.storage_read.is_some())
            })
            && !self.program.is_value(projected_ty)
            && !selected.roots.is_empty()
        {
            let depends_on_caller = |origin: &super::Origin| {
                ctx.formals.contains(&Some(origin.region.source))
                    || ctx.caller_slots.contains(&origin.region.source)
                    || origin.callback_result.is_some()
                    || origin.storage_read.is_some()
            };
            if !base.capture_paths.is_empty()
                || base.origins().any(depends_on_caller)
                || selected.origins().any(depends_on_caller)
            {
                let index =
                    self.storage_read_index(storage::ReadSite::Source(span, coordinate.clone()));
                ledger.record_storage_read(index, base, coordinate, mode, &mut selected);
            }
        }
        selected
    }

    pub(super) fn storage_read_index(&mut self, site: storage::ReadSite) -> usize {
        let next = self.storage_read_sites.len();
        *self.storage_read_sites.entry(site).or_insert(next)
    }

    pub(super) fn slice_source_length(&self, ledger: &Ledger, array: &Datum) -> Option<usize> {
        // A deferred callback can change the length before the copy runs.
        ledger
            .storage_flow
            .is_none()
            .then(|| ledger.exact_array_length(array).or(array.array_len))
            .flatten()
    }

    pub(super) fn array_slice(
        &mut self,
        ctx: &Context,
        ledger: &mut Ledger,
        array: &Datum,
        element: &ty::Member,
        (start, end): (Option<usize>, Option<usize>),
        span: Span,
    ) -> Datum {
        let mut slice = Datum::source(span, Access::Mut, true);
        let length = start
            .zip(end)
            .and_then(|(start, end)| end.checked_sub(start));
        if let Some(length) = length {
            ledger.record_array_length(span, length);
        }
        if self.program.is_value(&element.ty)
            || length == Some(0)
            || (self.program.is_detachable_immutable(&element.ty)
                && !array.origins().any(|origin| origin.draft.is_some()))
        {
            return slice;
        }
        if element.mode.mode == Mode::Mut && ctx.reachable && !ctx.probing_defer {
            self.error(
                Code::E0510,
                span,
                "cannot slice an array with exclusive mut elements because the slice would alias them",
            );
            return slice;
        }
        let mut project = |ledger: &mut Ledger, coordinate| {
            let mut member = self.project_observed_with_ty(
                ctx,
                ledger,
                array,
                (coordinate, element.mode.mode, span),
                &element.ty,
            );
            // The result has a fresh container and still points to the
            // source's elements.
            member.requires_new = false;
            member.transform(&mut |origin| origin.new = false);
            member
        };
        if let (Some(start), Some(1)) = (start, length) {
            slice.members.insert(
                Coordinate::Index("0".into()),
                project(ledger, Coordinate::Index(start.to_string())),
            );
            return slice;
        }
        if let Some(start) = start {
            let source = ledger.snapshot(array);
            for coordinate in source.members.keys() {
                if let Coordinate::Index(index) = coordinate
                    && let Ok(index) = index.parse::<usize>()
                    && index >= start
                    && end.is_none_or(|end| index < end)
                {
                    let member = project(ledger, coordinate.clone());
                    slice
                        .members
                        .insert(Coordinate::Index((index - start).to_string()), member);
                }
            }
        }
        if length != Some(slice.members.len()) {
            let range = start.map_or(Coordinate::Dynamic, Coordinate::ArrayTail);
            slice
                .members
                .insert(Coordinate::Dynamic, project(ledger, range));
        }
        slice
    }

    pub(super) fn constant_map_key(&self, ctx: &Context, id: ExprId) -> Option<Coordinate> {
        let node = self.ast(ctx.file).expr(id);
        let value = if let Expr::Literal(literal) = &node.value {
            ty::literal(literal).ok()?
        } else {
            self.program.staging.static_values.get(&node.span)?.clone()
        };
        matches!(
            value,
            Value::Unit | Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Bytes(_)
        )
        .then(|| Coordinate::Index(ty::render(&value)))
    }

    pub(super) fn member_schema(&self, base: Span, coordinate: &Coordinate) -> (Access, bool) {
        self.schema(self.ty(base), coordinate)
    }

    pub(super) fn schema(&self, ty: &Ty, coordinate: &Coordinate) -> (Access, bool) {
        let (mode, variable) = self.schema_mode(ty, coordinate);
        (Access::from_mode(mode), variable)
    }

    pub(super) fn schema_mode(&self, ty: &Ty, coordinate: &Coordinate) -> (Mode, bool) {
        self.schema_member(ty, coordinate)
            .map_or((Mode::Plain, false), |member| {
                (member.mode.mode, member.mode.variable)
            })
    }

    pub(super) fn schema_member(&self, ty: &Ty, coordinate: &Coordinate) -> Option<ty::Member> {
        let mut cur = std::borrow::Cow::Borrowed(ty);
        let mut active: Vec<std::sync::Arc<lang_ty::Adt>> = Vec::new();
        loop {
            match cur.as_ref() {
                Ty::Refined(inner, _) => {
                    cur = std::borrow::Cow::Owned((**inner).clone());
                }
                Ty::Adt(adt) if adt.kind == AdtKind::Nominal => {
                    if active
                        .iter()
                        .rev()
                        .find(|outer| outer.definition == adt.definition)
                        .is_some_and(|outer| !lang_ty::nested_type_argument(outer, adt))
                    {
                        break;
                    }
                    active.push(std::sync::Arc::clone(adt));
                    let Some(layout) = self.program.nominal_layout(adt) else {
                        break;
                    };
                    cur = std::borrow::Cow::Owned(layout);
                }
                _ => break,
            }
        }
        match (cur.as_ref(), coordinate) {
            (Ty::Record(fields, _), Coordinate::Field(name)) => fields.get(name).cloned(),
            (Ty::Tuple(fields), Coordinate::Index(index)) => index
                .parse::<usize>()
                .ok()
                .and_then(|index| fields.get(index).cloned()),
            (Ty::Map(..) | Ty::Set(_), Coordinate::MapKey) => None,
            (Ty::Array(member) | Ty::Map(_, member), _) => Some((**member).clone()),
            _ => None,
        }
    }
}
