use super::*;

impl Analyzer<'_> {
    pub(super) fn bind(
        &mut self,
        ctx: &Context,
        ledger: &mut Ledger,
        id: PatternId,
        storage: &Storage,
        mut value: Datum,
        site: BindingSite,
    ) {
        let node = self.ast(ctx.file).pattern(id);
        match &node.value {
            Pattern::Binding(own, name) => {
                let binding = self
                    .definition(name.span)
                    .unwrap_or_else(|| lang_source::ice!("unresolved binding pattern"));
                let declaration = self.program.hir.definition(binding).name.span;
                if ctx.in_function {
                    self.binding_scopes.insert(declaration, ctx.scope);
                }
                let mode = if own.mode == Mode::Plain {
                    storage.mode
                } else {
                    own.mode
                };
                let variable = own.variable || storage.variable;
                let access = Access::from_mode(mode);
                let binding_ty = self.program.bindings.get(&binding);
                let binding_is_ctl = binding_ty.is_some_and(|ty| self.program.is_ctl_ty(ty));
                let binding_is_linear_root =
                    binding_ty.is_some_and(|ty| self.program.is_linear_root(ty));
                let binding_is_user_linear = binding_is_linear_root && !binding_is_ctl;
                let binding_is_must_consume =
                    binding_ty.is_some_and(|ty| self.program.is_must_consume(ty));
                let binding_is_collection =
                    binding_ty.is_some_and(|ty| matches!(ty, Ty::Array(_) | Ty::Map(..)));
                let is_scoped_linear_borrow = site == BindingSite::ScopedPattern
                    && binding_is_user_linear
                    && matches!(mode, Mode::Ref | Mode::Mut)
                    && value
                        .roots
                        .iter()
                        .any(|r| r.mode == Access::Ref || r.call_scoped_access);
                if variable {
                    self.requirement(
                        ctx,
                        name.span,
                        Obligation::Replace(declaration),
                        "var requires reachable slot replacement",
                    );
                }
                if matches!(mode, Mode::Mut | Mode::Shared) {
                    if !binding_is_user_linear {
                        self.require_schema(ctx, &value, SchemaRequirement::Writable);
                    }
                    self.requirement(
                        ctx,
                        name.span,
                        Obligation::Write(declaration),
                        "writable binding requires reachable use",
                    );
                }
                match mode {
                    Mode::Mut if site == BindingSite::Declaration => {
                        if !binding_is_user_linear {
                            self.check_exclusive_reception(&value, name.span);
                        }
                    }
                    Mode::Mut if !value.requires_new && !value.writers() => {
                        if !binding_is_user_linear {
                            self.error(
                                Code::E0520,
                                name.span,
                                "binding cannot manufacture write authority",
                            );
                        }
                    }
                    Mode::Shared => self.require_shared_local(ctx, declaration, &value),
                    Mode::Ref => {
                        if !is_scoped_linear_borrow {
                            self.check_ref_binding(name.span, &value, variable);
                            if variable {
                                self.check_ref_scope(name.span, &value, ctx.scope);
                            }
                        }
                    }
                    Mode::Via if ctx.via.is_empty() && !ctx.member_via => {
                        self.error(Code::E0412, name.span, "let via requires a mode template");
                    }
                    Mode::Via
                        if !value.origins().any(|origin| {
                            origin.inherits_mode
                                || origin
                                    .callback_result
                                    .is_some_and(|result| result.cap.is_none())
                                || !origin.reception.is_empty()
                        }) =>
                    {
                        self.error(
                            Code::E0550,
                            name.span,
                            "let via requires mode-dependent provenance",
                        );
                    }
                    _ => {}
                }
                if let Some(ty) = binding_ty {
                    if self.program.is_value(ty)
                        && !binding_is_user_linear
                        && matches!(mode, Mode::Mut | Mode::Shared | Mode::Ref)
                    {
                        self.error(
                            Code::E0402,
                            name.span,
                            "value-type binding cannot carry live access",
                        );
                    } else if binding_is_ctl && variable {
                        self.error(
                            Code::E0532,
                            name.span,
                            "ctl continuation cannot be stored in a reassignable slot",
                        );
                    } else if binding_is_ctl && mode != Mode::Plain {
                        self.error(
                            Code::E0402,
                            name.span,
                            "ctl continuation is linear and cannot carry an access mode",
                        );
                    } else if binding_is_must_consume && !ctx.in_function {
                        self.error(
                            Code::E0625,
                            name.span,
                            "must-consume value cannot be stored in a top-level binding",
                        );
                    } else if binding_is_must_consume && variable {
                        self.error(
                            Code::E0532,
                            name.span,
                            "must-consume value cannot be stored in a reassignable slot",
                        );
                    } else if binding_is_must_consume && mode == Mode::Shared {
                        self.error(
                            Code::E0510,
                            name.span,
                            "must-consume value cannot be shared",
                        );
                    } else if binding_is_user_linear
                        && mode == Mode::Ref
                        && !is_scoped_linear_borrow
                    {
                        self.error(
                            Code::E0402,
                            name.span,
                            "linear type cannot be bound with let ref; pass ref to a function parameter instead",
                        );
                    } else if binding_is_user_linear && mode == Mode::Via {
                        self.error(Code::E0550, name.span, "linear value cannot use via");
                    }
                }
                if binding_is_must_consume && mode != Mode::Ref && !is_scoped_linear_borrow {
                    let had_linear = !value.all_linear().is_empty();
                    let has_bound_dep = value.roots.iter().any(|r| !r.dependencies.is_empty());
                    if had_linear || has_bound_dep {
                        self.consume_linear(ctx, ledger, &mut value);
                        if had_linear || !binding_is_collection {
                            ledger.record_linear(&mut value, name.span, binding_is_collection);
                        }
                    }
                }
                if mode == Mode::Plain {
                    if !binding_is_must_consume {
                        if binding_ty.is_some_and(|ty| self.program.is_value(ty)) {
                            value = Datum::default();
                        } else {
                            self.freeze_value(ctx, ledger, &mut value, name.span);
                        }
                    }
                } else if mode != Mode::Via {
                    value.receive_binding(access);
                    if is_scoped_linear_borrow {
                        for root in &mut value.roots {
                            root.call_scoped_access = true;
                        }
                    }
                } else {
                    value.forget_collection_layout();
                }
                if binding_is_must_consume && value.roots.is_empty() {
                    let mut source = Datum::source(name.span, access, true);
                    source.linear = value.linear;
                    value = source;
                }
                value.transform(&mut |origin| {
                    origin.dependencies.insert(declaration.into());
                });
                ledger.stamp(&mut value);
                ledger.slots.insert(
                    declaration,
                    Slot {
                        decl: declaration,
                        variable,
                        mode,
                        value,
                    },
                );
            }
            Pattern::Wildcard => {
                self.discard(ledger, &value);
            }
            Pattern::Tuple(items) => {
                let linear_destruct =
                    storage.mode == Mode::Plain && self.program.is_must_consume(self.ty(node.span));
                if linear_destruct {
                    self.consume_linear(ctx, ledger, &mut value);
                }
                for (i, &item) in items.iter().enumerate() {
                    let coordinate = Coordinate::Index(i.to_string());
                    let mode = self.schema_mode(self.ty(node.span), &coordinate).0;
                    let span = self.ast(ctx.file).pattern(item).span;
                    let item_ty = self.ty(span);
                    let item_is_user_linear =
                        self.program.is_linear_root(item_ty) && !self.program.is_ctl_ty(item_ty);
                    let mut child =
                        self.project_observed(ctx, ledger, &value, (coordinate, mode, span));
                    if linear_destruct {
                        child.linear.clear();
                        for root in &mut child.roots {
                            root.region = Region::allocation(span);
                            root.dependencies.clear();
                        }
                        if self.program.is_must_consume(item_ty) {
                            ledger.record_linear(
                                &mut child,
                                span,
                                matches!(item_ty, Ty::Array(_) | Ty::Map(..)),
                            );
                        }
                    }
                    let item_storage = if site == BindingSite::ScopedPattern
                        && matches!(storage.mode, Mode::Ref | Mode::Mut)
                        && self.program.is_value(item_ty)
                        && !self.program.is_must_consume(item_ty)
                    {
                        Storage::default()
                    } else {
                        storage.clone()
                    };
                    if let Pattern::Binding(own, name) = &self.ast(ctx.file).pattern(item).value {
                        let requested = if own.mode == Mode::Plain {
                            item_storage.mode
                        } else {
                            own.mode
                        };
                        let member_mode = Access::from_mode(mode);
                        let linear_mut_ok = item_is_user_linear
                            && requested == Mode::Mut
                            && (linear_destruct
                                || (site == BindingSite::ScopedPattern && child.writers()));
                        if matches!(requested, Mode::Mut | Mode::Shared)
                            && mode != Mode::Via
                            && !member_mode.writes()
                            && !child.origins().any(|origin| origin.draft)
                            && !linear_mut_ok
                        {
                            self.error(
                                Code::E0551,
                                name.span,
                                "tuple slot cannot decompose with writable authority",
                            );
                        }
                    }
                    self.bind(ctx, ledger, item, &item_storage, child, site);
                }
            }
            Pattern::Slice { text, elements } => {
                let ast = self.ast(ctx.file);
                let (before, rest, after) = ast.slice_parts(elements);
                let mode = self.schema_mode(self.ty(node.span), &Coordinate::Dynamic).0;
                for (index, &item) in before.iter().enumerate() {
                    let child = self.project_observed(
                        ctx,
                        ledger,
                        &value,
                        (
                            Coordinate::Index(index.to_string()),
                            mode,
                            ast.pattern(item).span,
                        ),
                    );
                    self.bind(ctx, ledger, item, storage, child, site);
                }
                for &item in after {
                    let child = self.project_observed(
                        ctx,
                        ledger,
                        &value,
                        (Coordinate::Dynamic, mode, ast.pattern(item).span),
                    );
                    self.bind(ctx, ledger, item, storage, child, site);
                }
                if let Some(rest) = rest
                    && let Pattern::Rest(Some(name)) = &ast.pattern(rest).value
                {
                    let decl = self.declaration(name.span).unwrap_or(name.span);
                    if ctx.in_function {
                        self.binding_scopes.insert(decl, ctx.scope);
                    }
                    let mut slice = if let Ty::Array(element) = self.ty(node.span) {
                        let end = self
                            .slice_source_length(ledger, &value)
                            .and_then(|len| len.checked_sub(after.len()));
                        self.array_slice(
                            ctx,
                            ledger,
                            &value,
                            element,
                            (Some(before.len()), end),
                            ast.pattern(rest).span,
                        )
                    } else {
                        Datum::default()
                    };
                    slice.transform(&mut |origin| {
                        origin.dependencies.insert(decl.into());
                    });
                    ledger.slots.insert(
                        decl,
                        Slot {
                            decl,
                            variable: false,
                            mode: if *text { Mode::Plain } else { Mode::New },
                            value: slice,
                        },
                    );
                }
            }
            Pattern::Wrap(_, items) => {
                let linear_destruct =
                    storage.mode == Mode::Plain && self.program.is_must_consume(self.ty(node.span));
                if linear_destruct {
                    self.consume_linear(ctx, ledger, &mut value);
                }
                match items.as_slice() {
                    [] => {}
                    [inner] => {
                        if linear_destruct {
                            let inner_span = self.ast(ctx.file).pattern(*inner).span;
                            value.linear.clear();
                            for root in &mut value.roots {
                                root.region = Region::allocation(inner_span);
                                root.dependencies.clear();
                            }
                            let inner_ty = self.ty(inner_span);
                            if self.program.is_must_consume(inner_ty) {
                                ledger.record_linear(
                                    &mut value,
                                    inner_span,
                                    matches!(inner_ty, Ty::Array(_) | Ty::Map(..)),
                                );
                            }
                        }
                        self.bind(ctx, ledger, *inner, storage, value, site);
                    }
                    many => {
                        for (i, &item) in many.iter().enumerate() {
                            let coordinate = Coordinate::Index(i.to_string());
                            let mode = self.schema_mode(self.ty(node.span), &coordinate).0;
                            let span = self.ast(ctx.file).pattern(item).span;
                            let mut child = self.project_observed(
                                ctx,
                                ledger,
                                &value,
                                (coordinate, mode, span),
                            );
                            if linear_destruct {
                                child.linear.clear();
                                for root in &mut child.roots {
                                    root.region = Region::allocation(span);
                                    root.dependencies.clear();
                                }
                                let item_ty = self.ty(span);
                                if self.program.is_must_consume(item_ty) {
                                    ledger.record_linear(
                                        &mut child,
                                        span,
                                        matches!(item_ty, Ty::Array(_) | Ty::Map(..)),
                                    );
                                }
                            }
                            if let Pattern::Binding(own, name) =
                                &self.ast(ctx.file).pattern(item).value
                            {
                                let requested = if own.mode == Mode::Plain {
                                    storage.mode
                                } else {
                                    own.mode
                                };
                                let member_mode = Access::from_mode(mode);
                                if matches!(requested, Mode::Mut | Mode::Shared)
                                    && mode != Mode::Via
                                    && !member_mode.writes()
                                    && !child.origins().any(|origin| origin.draft)
                                {
                                    self.error(
                                        Code::E0551,
                                        name.span,
                                        "tuple slot cannot decompose with writable authority",
                                    );
                                }
                            }
                            self.bind(ctx, ledger, item, storage, child, site);
                        }
                    }
                }
            }
            Pattern::Constructor(_, payload) => {
                if payload.is_none() && self.program.subset_tags.contains_key(&node.span) {
                    if storage.mode == Mode::Plain
                        && self
                            .program
                            .subset_types
                            .get(&node.span)
                            .is_some_and(|ty| self.program.is_must_consume(ty))
                    {
                        self.error(
                            Code::E0625,
                            node.span,
                            "bare subset pattern cannot discard a must-consume sum payload",
                        );
                    }
                    return;
                }
                let items = payload.as_deref().unwrap_or(&[]);
                let linear_destruct =
                    storage.mode == Mode::Plain && self.program.is_must_consume(self.ty(node.span));
                if linear_destruct {
                    self.consume_linear(ctx, ledger, &mut value);
                }
                for (i, &item) in items.iter().enumerate() {
                    let item_span = self.ast(ctx.file).pattern(item).span;
                    let mut child = self.project_observed(
                        ctx,
                        ledger,
                        &value,
                        (Coordinate::Index(i.to_string()), Mode::Plain, item_span),
                    );
                    if linear_destruct {
                        child.clear_linear();
                        child.transform(&mut |origin| {
                            origin.dependencies.clear();
                        });
                        for root in &mut child.roots {
                            root.region = Region::allocation(item_span);
                        }
                        let item_ty = self.ty(item_span);
                        if self.program.is_must_consume(item_ty) {
                            ledger.record_linear(
                                &mut child,
                                item_span,
                                matches!(item_ty, Ty::Array(_) | Ty::Map(..)),
                            );
                        }
                    }
                    if items.len() > 1
                        && let Pattern::Binding(own, name) = &self.ast(ctx.file).pattern(item).value
                    {
                        let requested = if own.mode == Mode::Plain {
                            storage.mode
                        } else {
                            own.mode
                        };
                        let item_ty = self.ty(item_span);
                        let linear_mut_ok = linear_destruct
                            && requested == Mode::Mut
                            && self.program.is_linear_root(item_ty)
                            && !self.program.is_ctl_ty(item_ty);
                        if matches!(requested, Mode::Mut | Mode::Shared)
                            && !child.origins().any(|origin| origin.draft)
                            && !linear_mut_ok
                        {
                            self.error(
                                Code::E0551,
                                name.span,
                                "variant payload slot cannot decompose with writable authority",
                            );
                        }
                    }
                    self.bind(ctx, ledger, item, storage, child, site);
                }
            }
            Pattern::Record { fields, .. } => {
                let record_ty = self.ty(node.span).clone();
                let record_is_linear = self.program.is_must_consume(&record_ty);
                let mut all_must_consume_bound = true;
                if let Ty::Record(schema_fields, _) = &record_ty {
                    for (fname, member) in schema_fields {
                        if self.program.is_must_consume(&member.ty) {
                            let bound = fields.iter().any(|f| {
                                f.name.value == *fname
                                    && !f.pattern.is_some_and(|p| {
                                        matches!(
                                            self.ast(ctx.file).pattern(p).value,
                                            Pattern::Wildcard
                                        )
                                    })
                            });
                            if !bound {
                                all_must_consume_bound = false;
                            }
                        }
                    }
                }
                if record_is_linear && storage.mode == Mode::Plain && all_must_consume_bound {
                    self.consume_linear(ctx, ledger, &mut value);
                }
                for field in fields {
                    let coordinate = Coordinate::Field(field.name.value.clone());
                    let mode = self.schema_mode(self.ty(node.span), &coordinate).0;
                    let member_mode = Access::from_mode(mode);
                    let span = field.pattern.map_or(field.name.span, |item| {
                        self.ast(ctx.file).pattern(item).span
                    });
                    let mut child =
                        self.project_observed(ctx, ledger, &value, (coordinate, mode, span));
                    let mut received = field.storage.clone();
                    if received.mode == Mode::Plain {
                        received.mode = storage.mode;
                    }
                    let requested = field
                        .pattern
                        .and_then(|id| match &self.ast(ctx.file).pattern(id).value {
                            Pattern::Binding(binding, _) if binding.mode != Mode::Plain => {
                                Some(binding.mode)
                            }
                            _ => None,
                        })
                        .unwrap_or(received.mode);
                    let field_ty = self.ty(span);
                    let linear_field_mut_ok = record_is_linear
                        && storage.mode == Mode::Plain
                        && requested == Mode::Mut
                        && self.program.is_linear_root(field_ty)
                        && !self.program.is_ctl_ty(field_ty);
                    if matches!(requested, Mode::Mut | Mode::Shared)
                        && !linear_field_mut_ok
                        && !(child.writers()
                            && (member_mode.writes() || child.origins().any(|origin| origin.draft)))
                    {
                        self.error(
                            Code::E0521,
                            field.name.span,
                            "pattern field cannot receive writable authority",
                        );
                    }
                    if let Some(pattern) = field.pattern {
                        if field.storage.mode == Mode::Via {
                            self.check_via_pattern(ctx, pattern, Mode::Via);
                        }
                        if record_is_linear && storage.mode == Mode::Plain {
                            for root in &mut child.roots {
                                root.dependencies.clear();
                            }
                            let pat_ty = self.ty(span);
                            if self.program.is_must_consume(pat_ty) && child.all_linear().is_empty()
                            {
                                ledger.record_linear(
                                    &mut child,
                                    span,
                                    matches!(pat_ty, Ty::Array(_) | Ty::Map(..)),
                                );
                            }
                        }
                        self.bind(ctx, ledger, pattern, &received, child, site);
                    } else {
                        let decl = self.declaration(field.name.span).unwrap_or(field.name.span);
                        if requested == Mode::Via {
                            if ctx.via.is_empty() && !ctx.member_via {
                                self.error(
                                    Code::E0412,
                                    field.name.span,
                                    "let via requires a mode template",
                                );
                            } else if !child.origins().any(|origin| {
                                origin.inherits_mode
                                    || origin
                                        .callback_result
                                        .is_some_and(|result| result.cap.is_none())
                                    || !origin.reception.is_empty()
                            }) {
                                self.error(
                                    Code::E0550,
                                    field.name.span,
                                    "let via requires mode-dependent provenance",
                                );
                            } else {
                                child.forget_collection_layout();
                            }
                        }
                        if child.writers() {
                            match requested {
                                Mode::Mut if site == BindingSite::Declaration => {
                                    self.check_exclusive_reception(&child, decl);
                                }
                                Mode::Shared => self.require_shared_local(ctx, decl, &child),
                                _ => {}
                            }
                        }
                        if ctx.in_function {
                            self.binding_scopes.insert(decl, ctx.scope);
                        }
                        if record_is_linear && storage.mode == Mode::Plain {
                            for root in &mut child.roots {
                                root.dependencies.clear();
                            }
                            if let Some(ty) = self
                                .definition(field.name.span)
                                .and_then(|id| self.program.bindings.get(&id))
                                && self.program.is_must_consume(ty)
                                && child.all_linear().is_empty()
                            {
                                ledger.record_linear(
                                    &mut child,
                                    field.name.span,
                                    matches!(ty, Ty::Array(_) | Ty::Map(..)),
                                );
                            }
                        }
                        child.transform(&mut |origin| {
                            origin.dependencies.insert(decl.into());
                        });
                        ledger.slots.insert(
                            decl,
                            Slot {
                                decl,
                                variable: received.variable,
                                mode: requested,
                                value: child,
                            },
                        );
                    }
                }
            }
            Pattern::Or(items) => {
                let mut alternatives = Vec::new();
                for (index, &item) in items.iter().enumerate() {
                    let mut branch = ledger.clone();
                    branch.take_choice(node.span, index);
                    let mut value = value.clone();
                    branch.stamp(&mut value);
                    self.bind(ctx, &mut branch, item, storage, value, site);
                    alternatives.push(branch);
                }
                ledger.merge_bindings(&alternatives);
            }
            Pattern::Subset { binding, .. }
            | Pattern::Typed {
                pattern: binding, ..
            } => {
                let binding_span = self.ast(ctx.file).pattern(*binding).span;
                let subset_ty = self.ty(binding_span);
                if storage.mode == Mode::Plain
                    && self.program.is_must_consume(subset_ty)
                    && value.all_linear().is_empty()
                {
                    ledger.record_linear(
                        &mut value,
                        node.span,
                        matches!(subset_ty, Ty::Array(_) | Ty::Map(..)),
                    );
                }
                self.bind(ctx, ledger, *binding, storage, value, site);
            }
            Pattern::RangeBind { lo, hi, .. } => {
                for name in [lo, hi] {
                    let binding = self
                        .definition(name.span)
                        .unwrap_or_else(|| lang_source::ice!("unresolved range bind pattern"));
                    let declaration = self.program.hir.definition(binding).name.span;
                    if ctx.in_function {
                        self.binding_scopes.insert(declaration, ctx.scope);
                    }
                    ledger.slots.insert(
                        declaration,
                        Slot {
                            decl: declaration,
                            variable: false,
                            mode: Mode::Plain,
                            value: Datum::default(),
                        },
                    );
                }
            }
            Pattern::Range { start, end, .. } => {
                let consumed_before = ledger.linear_consumed.len();
                let mut bound_ctx = ctx.clone();
                for &bound in start.iter().chain(end) {
                    self.expr(&mut bound_ctx, ledger, bound);
                }
                if ledger.linear_consumed.len() > consumed_before {
                    self.error(
                        Code::E0548,
                        node.span,
                        "range pattern bound cannot consume a must-consume value",
                    );
                }
            }
            _ => {}
        }
    }

    pub(super) fn pattern_has_binding(ast: &Ast, id: PatternId) -> bool {
        match &ast.pattern(id).value {
            Pattern::Binding(..) | Pattern::Rest(Some(_)) | Pattern::RangeBind { .. } => true,
            Pattern::Wildcard
            | Pattern::Unit
            | Pattern::Literal(_)
            | Pattern::Range { .. }
            | Pattern::Type(_)
            | Pattern::TypeBinding(_)
            | Pattern::Rest(None) => false,
            Pattern::Tuple(items)
            | Pattern::Wrap(_, items)
            | Pattern::Slice {
                elements: items, ..
            }
            | Pattern::Or(items) => items
                .iter()
                .any(|&item| Self::pattern_has_binding(ast, item)),
            Pattern::Constructor(_, payload) => payload
                .as_deref()
                .unwrap_or(&[])
                .iter()
                .any(|&item| Self::pattern_has_binding(ast, item)),
            Pattern::Record { fields, .. } => fields.iter().any(|field| {
                field
                    .pattern
                    .is_none_or(|p| Self::pattern_has_binding(ast, p))
            }),
            Pattern::Subset { binding, .. }
            | Pattern::Typed {
                pattern: binding, ..
            } => Self::pattern_has_binding(ast, *binding),
        }
    }

    pub(super) fn check_via_pattern(&mut self, ctx: &Context, id: PatternId, mode: Mode) {
        if mode != Mode::Via {
            return;
        }
        let ast = self.ast(ctx.file);
        if !Self::pattern_has_binding(ast, id) {
            let span = ast.pattern(id).span;
            if ctx.via.is_empty() && !ctx.member_via {
                self.error(Code::E0412, span, "via pattern requires a mode template");
            } else {
                self.error(
                    Code::E0550,
                    span,
                    "via is redundant on a pattern that introduces no bindings",
                );
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn match_value(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        mode: Mode,
        value: &Datum,
        arms: &[MatchArm],
        span: Span,
        exit: Option<ExitContext<'_>>,
    ) -> Datum {
        let ast = self.ast(ctx.file);
        if mode == Mode::Via
            && !arms
                .iter()
                .any(|arm| Self::pattern_has_binding(ast, arm.pattern))
        {
            if ctx.via.is_empty() && !ctx.member_via {
                self.error(Code::E0412, span, "match via requires a mode template");
            } else {
                self.error(
                    Code::E0550,
                    span,
                    "via is redundant on a match that introduces no bindings",
                );
            }
        }
        let before = ledger.clone();
        let mut missed = Some(BTreeSet::new());
        let mut alternatives = Vec::new();
        let mut output = None;
        for (index, arm) in arms.iter().enumerate() {
            let Some(prefix) = missed else { break };
            let tests = self
                .pattern_tests(ctx, &before, arm.pattern, value)
                .after(&prefix);
            missed = tests.missed;
            let Some(inspected) = tests.matched else {
                continue;
            };
            let mut inside = before.clone();
            inside.mark_inspected(inspected);
            inside.take_choice(span, index);
            let mut local_ctx = ctx.clone();
            local_ctx.scope = ast.pattern(arm.pattern).span.join(ast.expr(arm.body).span);
            let storage = Storage {
                mode,
                ..Storage::default()
            };
            self.bind(
                &local_ctx,
                &mut inside,
                arm.pattern,
                &storage,
                value.clone(),
                BindingSite::ScopedPattern,
            );
            if let Some(guard) = &arm.guard {
                let consumed_before = inside.linear_consumed.len();
                let pre_guard_linear: std::collections::BTreeSet<_> =
                    inside.pending_linear().cloned().collect();
                let mut guard_takes_arm = true;
                let mut guard_always_true = true;
                for item in &guard.items {
                    match item {
                        lang_syntax::syntax::ConditionItem::Expr(expr) => {
                            self.expr(&mut local_ctx, &mut inside, *expr);
                            if inside.linear_consumed.len() > consumed_before {
                                self.error(
                                    Code::E0548,
                                    ast.expr(*expr).span,
                                    "match guard cannot consume a must-consume value",
                                );
                            }
                            let truth = self.literal_bool(&local_ctx, *expr);
                            if truth != Some(true) {
                                guard_always_true = false;
                                if !inside.no_continuation {
                                    self.check_linear(&inside, &pre_guard_linear);
                                }
                            }
                            if truth == Some(false) {
                                guard_takes_arm = false;
                                break;
                            }
                        }
                        lang_syntax::syntax::ConditionItem::Let {
                            mode,
                            pattern,
                            value,
                            ..
                        } => {
                            guard_always_true = false;
                            let val = self.expr(&mut local_ctx, &mut inside, *value);
                            if inside.linear_consumed.len() > consumed_before {
                                self.error(
                                    Code::E0548,
                                    ast.expr(*value).span,
                                    "match guard cannot consume a must-consume value",
                                );
                            }
                            if !inside.no_continuation {
                                self.check_linear(&inside, &pre_guard_linear);
                            }
                            self.check_via_pattern(&local_ctx, *pattern, *mode);
                            if !self.bind_on_match(
                                &local_ctx,
                                &mut inside,
                                *pattern,
                                &Storage {
                                    mode: *mode,
                                    ..Storage::default()
                                },
                                &val,
                                BindingSite::ScopedPattern,
                            ) {
                                guard_takes_arm = false;
                                break;
                            }
                        }
                    }
                }
                if !guard_always_true && !inside.no_continuation {
                    missed = results::alternatives(missed, Some(inside.inspected.clone()));
                }
                if !guard_takes_arm {
                    continue;
                }
            }
            self.consume_dbm_drained_containers(&mut inside, ast.expr(arm.body).span);
            let body = self.eval_expr_or_exit(&mut local_ctx, &mut inside, arm.body, exit);
            let prior = ctx.return_values.len();
            ctx.return_values
                .extend(local_ctx.return_values.into_iter().skip(prior));
            if self.ty(ast.expr(arm.body).span) != &Ty::Never && !inside.no_continuation {
                output = Some(
                    output.map_or_else(|| body.clone(), |value: Datum| value.joined(body.clone())),
                );
                alternatives.push(inside);
            }
        }
        ledger.merge(&before, &alternatives);
        output.unwrap_or_default()
    }

    pub(super) fn bind_on_match(
        &mut self,
        ctx: &Context,
        ledger: &mut Ledger,
        pattern: PatternId,
        storage: &Storage,
        value: &Datum,
        site: BindingSite,
    ) -> bool {
        let paths = self.pattern_paths(ctx, ledger, pattern, value, true);
        let alternatives = paths
            .into_iter()
            .map(|(mut path, selected)| {
                self.bind(ctx, &mut path, pattern, storage, selected, site);
                path
            })
            .collect();
        ledger.continue_at_pattern(alternatives)
    }

    pub(super) fn condition(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        condition: &Condition,
        matched: bool,
    ) -> bool {
        if let [single] = condition.items.as_slice() {
            return match single {
                lang_syntax::syntax::ConditionItem::Expr(value) => {
                    self.expr_with_truth(ctx, ledger, *value, Some(matched));
                    true
                }
                lang_syntax::syntax::ConditionItem::Let {
                    mode,
                    pattern,
                    value,
                    ..
                } => {
                    let value = self.expr(ctx, ledger, *value);
                    if matched {
                        self.check_via_pattern(ctx, *pattern, *mode);
                        return self.bind_on_match(
                            ctx,
                            ledger,
                            *pattern,
                            &Storage {
                                mode: *mode,
                                ..Storage::default()
                            },
                            &value,
                            BindingSite::ScopedPattern,
                        );
                    }
                    let alternatives = self
                        .pattern_paths(ctx, ledger, *pattern, &value, false)
                        .into_iter()
                        .map(|(mut ledger, _)| {
                            ledger.consume_datum_linear(&value);
                            ledger
                        })
                        .collect();
                    ledger.continue_at_pattern(alternatives)
                }
            };
        }

        if matched {
            for item in &condition.items {
                match item {
                    lang_syntax::syntax::ConditionItem::Expr(value) => {
                        self.expr_with_truth(ctx, ledger, *value, Some(true));
                    }
                    lang_syntax::syntax::ConditionItem::Let {
                        mode,
                        pattern,
                        value,
                        ..
                    } => {
                        let val = self.expr(ctx, ledger, *value);
                        self.check_via_pattern(ctx, *pattern, *mode);
                        if !self.bind_on_match(
                            ctx,
                            ledger,
                            *pattern,
                            &Storage {
                                mode: *mode,
                                ..Storage::default()
                            },
                            &val,
                            BindingSite::ScopedPattern,
                        ) {
                            return false;
                        }
                    }
                }
            }
            return true;
        }

        // Failure path of a multi-item chain: check each short-circuit failure point for leaked
        // chain-local linear bindings (E0625) and merge all reachable failure ledgers.
        let before = ledger.clone();
        let pre_linear: std::collections::BTreeSet<_> = before.pending_linear().cloned().collect();
        let mut running = before.clone();
        let mut failures = Vec::new();
        for item in &condition.items {
            match item {
                lang_syntax::syntax::ConditionItem::Expr(value) => {
                    self.expr(ctx, &mut running, *value);
                    if !running.no_continuation {
                        let fail_ledger = running.clone();
                        if ctx.reachable {
                            self.check_linear(&fail_ledger, &pre_linear);
                        }
                        failures.push(fail_ledger);
                    }
                }
                lang_syntax::syntax::ConditionItem::Let {
                    mode,
                    pattern,
                    value,
                    ..
                } => {
                    let val = self.expr(ctx, &mut running, *value);
                    let fail_paths = self.pattern_paths(ctx, &running, *pattern, &val, false);
                    for (mut alt, _) in fail_paths {
                        alt.consume_datum_linear(&val);
                        if ctx.reachable && !alt.no_continuation {
                            self.check_linear(&alt, &pre_linear);
                        }
                        if !alt.no_continuation {
                            failures.push(alt);
                        }
                    }
                    self.check_via_pattern(ctx, *pattern, *mode);
                    if !self.bind_on_match(
                        ctx,
                        &mut running,
                        *pattern,
                        &Storage {
                            mode: *mode,
                            ..Storage::default()
                        },
                        &val,
                        BindingSite::ScopedPattern,
                    ) {
                        break;
                    }
                }
            }
        }
        if failures.is_empty() {
            ledger.no_continuation = true;
            false
        } else {
            ledger.merge(&before, &failures);
            true
        }
    }

    fn detect_recur_collection_traversal(
        &self,
        ctx: &Context,
        ledger: &Ledger,
        inits: &[lang_syntax::syntax::RecurInit],
        body: ExprId,
        span: Span,
    ) -> Option<(RecurCollectionTraversal, Datum)> {
        let ast = self.ast(ctx.file);
        let varying_outer = self.program.proofs.recur_varying_outer.get(&span);

        // Optional `if lo < hi` guard in a two-endpoint `recur 0..len(xs) as i..end` loop.
        let two_end_guard = (|| -> Option<(Span, Span, Span)> {
            let Expr::Block { statements, .. } = &ast.expr(body).value else {
                return None;
            };
            let [only_stmt] = statements.as_slice() else {
                return None;
            };
            let StmtKind::Expr(if_expr_id) = ast.stmt(*only_stmt).value.kind else {
                return None;
            };
            let guard_if_span = ast.expr(if_expr_id).span;
            let Expr::If { condition, .. } = &ast.expr(if_expr_id).value else {
                return None;
            };
            let cond_id = condition.as_single_expr()?;
            let (cond_lo, cond_hi) = match &ast.expr(cond_id).value {
                Expr::Binary { left, op, right } => match op.value.as_str() {
                    "<" => (*left, *right),
                    ">" => (*right, *left),
                    _ => return None,
                },
                Expr::In {
                    value,
                    target:
                        lang_syntax::syntax::InTarget::Range {
                            start,
                            end: Some(hi_expr),
                            inclusive: false,
                            ..
                        },
                    ..
                } => {
                    let lo_ok = match start {
                        None => true,
                        Some(lo_e) => matches!(
                            &ast.expr(*lo_e).value,
                            Expr::Literal(lit) if lit.kind == LiteralKind::Int && lit.text == "0"
                        ),
                    };
                    if !lo_ok {
                        return None;
                    }
                    (*value, *hi_expr)
                }
                _ => return None,
            };
            let Expr::Path(cond_lo_path) = &ast.expr(cond_lo).value else {
                return None;
            };
            let Expr::Path(cond_hi_path) = &ast.expr(cond_hi).value else {
                return None;
            };
            Some((
                guard_if_span,
                self.declaration(cond_lo_path.span)?,
                self.declaration(cond_hi_path.span)?,
            ))
        })();

        for (slot_index, init) in inits.iter().enumerate() {
            let Expr::Range {
                start: Some(start_id),
                end: Some(end_id),
                inclusive: false,
            } = ast.expr(init.value).value
            else {
                continue;
            };
            let Expr::Literal(start_lit) = &ast.expr(start_id).value else {
                continue;
            };
            if start_lit.kind != LiteralKind::Int || start_lit.text != "0" {
                continue;
            }
            let Expr::Call { callee, args } = &ast.expr(end_id).value else {
                continue;
            };
            let Expr::Path(callee_path) = &ast.expr(*callee).value else {
                continue;
            };
            let Some(callee_def) = self.definition(callee_path.span) else {
                continue;
            };
            if self.program.hir.intrinsic(callee_def) != Some(lang_hir::Intrinsic::Len) {
                continue;
            }
            let [len_arg] = args.as_slice() else {
                continue;
            };
            let Expr::Path(coll_path) = &ast.expr(len_arg.value).value else {
                continue;
            };
            let Some(coll_decl) = self.declaration(coll_path.span) else {
                continue;
            };
            // Soundness: cannot discharge E0720 if `coll` is mutated/resized inside the loop.
            if varying_outer.is_some_and(|set| set.contains(&coll_decl)) {
                continue;
            }
            let pat = match &ast.pattern(init.pattern).value {
                Pattern::Typed { pattern, .. } => &ast.pattern(*pattern).value,
                other => other,
            };
            let (single_cursor, lo_decl, lo_name, hi_decl, guard_if_span) = match pat {
                Pattern::Binding(_, name) => (true, name.span, name.value.clone(), None, None),
                Pattern::RangeBind {
                    lo: lo_name,
                    hi: hi_name,
                    inclusive: false,
                } => {
                    let Some((guard_span, cond_lo_decl, cond_hi_decl)) = two_end_guard else {
                        continue;
                    };
                    if lo_name.span != cond_lo_decl || hi_name.span != cond_hi_decl {
                        continue;
                    }
                    (
                        false,
                        lo_name.span,
                        lo_name.value.clone(),
                        Some(hi_name.span),
                        Some(guard_span),
                    )
                }
                _ => continue,
            };
            let Some(coll_slot) = ledger.slots.get(&coll_decl) else {
                continue;
            };
            let collections = coll_slot.value.collection_results();
            let all_pending: BTreeSet<ResultOccurrence> = coll_slot
                .value
                .results()
                .into_iter()
                .filter(|item| ledger.result_pending(item))
                .collect();
            if all_pending.is_empty() {
                continue;
            }
            let covered = if !collections.is_empty() {
                coll_slot
                    .value
                    .guaranteed_collection_result(&ledger.choices)
                    .into_iter()
                    .collect()
            } else {
                all_pending.iter().cloned().collect()
            };
            let sample_targets = if !collections.is_empty() {
                collections
            } else {
                all_pending
            };
            return Some((
                RecurCollectionTraversal {
                    slot_index,
                    single_cursor,
                    coll_decl,
                    lo_decl,
                    hi_decl,
                    lo_name,
                    guard_if_span,
                    covered,
                    collections: sample_targets,
                },
                coll_slot.value.clone(),
            ));
        }
        None
    }

    fn try_unroll_const_recur(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        inits: &[lang_syntax::syntax::RecurInit],
        body: ExprId,
        exit: Option<ExprId>,
        span: Span,
    ) -> Option<Datum> {
        if exit.is_some() {
            return None;
        }
        let ast = self.ast(ctx.file);
        let [init] = inits else {
            return None;
        };
        let Expr::Range {
            start: Some(start_id),
            end: Some(end_id),
            inclusive,
        } = ast.expr(init.value).value
        else {
            return None;
        };
        let Expr::Literal(start_lit) = &ast.expr(start_id).value else {
            return None;
        };
        let Expr::Literal(end_lit) = &ast.expr(end_id).value else {
            return None;
        };
        if start_lit.kind != LiteralKind::Int || end_lit.kind != LiteralKind::Int {
            return None;
        }
        let start_val: i64 = start_lit.text.replace('_', "").parse().ok()?;
        let end_val: i64 = end_lit.text.replace('_', "").parse().ok()?;
        let count_i64 = end_val - start_val + i64::from(inclusive);
        if !(0..=8).contains(&count_i64) {
            return None;
        }
        let count = count_i64 as usize;

        let pat = match &ast.pattern(init.pattern).value {
            Pattern::Typed { pattern, .. } => &ast.pattern(*pattern).value,
            other => other,
        };
        let (single_cursor, lo_decl, lo_name, hi_decl, body_block_id) = match pat {
            Pattern::Binding(_, name) => (true, name.span, name.value.clone(), None, body),
            Pattern::RangeBind {
                lo: lo_name,
                hi: hi_name,
                inclusive: pat_inc,
            } => {
                if *pat_inc != inclusive {
                    return None;
                }
                let Expr::Block { statements, .. } = &ast.expr(body).value else {
                    return None;
                };
                let [only_stmt] = statements.as_slice() else {
                    return None;
                };
                let StmtKind::Expr(if_id) = ast.stmt(*only_stmt).value.kind else {
                    return None;
                };
                let Expr::If {
                    condition,
                    yes,
                    no: None,
                    ..
                } = &ast.expr(if_id).value
                else {
                    return None;
                };
                let cond_id = condition.as_single_expr()?;
                let (cond_lo, cond_hi) = match &ast.expr(cond_id).value {
                    Expr::Binary { left, op, right } => {
                        let expected_op = if inclusive { "<=" } else { "<" };
                        if op.value != expected_op {
                            return None;
                        }
                        (*left, *right)
                    }
                    Expr::In {
                        value,
                        target:
                            lang_syntax::syntax::InTarget::Range {
                                start,
                                end: Some(hi_expr),
                                inclusive: in_inc,
                                ..
                            },
                        ..
                    } => {
                        if *in_inc != inclusive {
                            return None;
                        }
                        let lo_ok = match start {
                            None => true,
                            Some(lo_e) => match &ast.expr(*lo_e).value {
                                Expr::Literal(lit) if lit.kind == LiteralKind::Int => lit
                                    .text
                                    .replace('_', "")
                                    .parse::<i64>()
                                    .is_ok_and(|v| v <= start_val),
                                _ => false,
                            },
                        };
                        if !lo_ok {
                            return None;
                        }
                        (*value, *hi_expr)
                    }
                    _ => return None,
                };
                let Expr::Path(lp) = &ast.expr(cond_lo).value else {
                    return None;
                };
                let Expr::Path(rp) = &ast.expr(cond_hi).value else {
                    return None;
                };
                if self.declaration(lp.span) != Some(lo_name.span)
                    || self.declaration(rp.span) != Some(hi_name.span)
                {
                    return None;
                }
                (
                    false,
                    lo_name.span,
                    lo_name.value.clone(),
                    Some(hi_name.span),
                    *yes,
                )
            }
            _ => return None,
        };

        let Expr::Block {
            statements: yes_stmts,
            helpers: yes_helpers,
        } = &ast.expr(body_block_id).value
        else {
            return None;
        };
        if !yes_helpers.is_empty() {
            return None;
        }
        let (&last_stmt, prefix_stmts) = yes_stmts.split_last()?;
        let StmtKind::Expr(jump_id) = ast.stmt(last_stmt).value.kind else {
            return None;
        };
        let Expr::RecurJump { args } = &ast.expr(jump_id).value else {
            return None;
        };
        let [jump_arg] = args.as_slice() else {
            return None;
        };
        let is_lo_plus_one = |e_id: ExprId| match &ast.expr(e_id).value {
            Expr::Binary { left, op, right } if op.value == "+" => {
                let is_lo = |e: ExprId| {
                    matches!(
                        &ast.expr(e).value,
                        Expr::Path(p) if self.declaration(p.span) == Some(lo_decl)
                    )
                };
                let is_one = |e: ExprId| {
                    matches!(
                        &ast.expr(e).value,
                        Expr::Literal(lit) if lit.kind == LiteralKind::Int && lit.text == "1"
                    )
                };
                (is_lo(*left) && is_one(*right)) || (is_one(*left) && is_lo(*right))
            }
            _ => false,
        };
        let valid_jump = if let Some(name) = &jump_arg.name {
            name.value == lo_name && is_lo_plus_one(jump_arg.value)
        } else if single_cursor {
            is_lo_plus_one(jump_arg.value)
        } else if let Expr::Range {
            start: Some(next_s),
            end: Some(next_e),
            inclusive: jump_inc,
        } = ast.expr(jump_arg.value).value
        {
            let same_hi = matches!(
                &ast.expr(next_e).value,
                Expr::Path(p) if hi_decl.is_some() && self.declaration(p.span) == hi_decl
            );
            jump_inc == inclusive && same_hi && is_lo_plus_one(next_s)
        } else {
            false
        };
        if !valid_jump {
            return None;
        }
        fn expr_has_transfer_or_recur(ast: &Ast, id: ExprId) -> bool {
            match &ast.expr(id).value {
                Expr::RecurJump { .. } | Expr::Transfer { .. } | Expr::RecurLoop { .. } => true,
                Expr::Block { statements, .. } => statements
                    .iter()
                    .any(|&s| stmt_has_transfer_or_recur(ast, s)),
                Expr::With {
                    handlers,
                    statements,
                    ..
                } => {
                    handlers
                        .iter()
                        .any(|h| expr_has_transfer_or_recur(ast, h.value))
                        || statements
                            .iter()
                            .any(|&s| stmt_has_transfer_or_recur(ast, s))
                }
                Expr::If {
                    condition, yes, no, ..
                } => {
                    let cond_has = condition.items.iter().any(|item| match item {
                        lang_syntax::syntax::ConditionItem::Expr(e)
                        | lang_syntax::syntax::ConditionItem::Let { value: e, .. } => {
                            expr_has_transfer_or_recur(ast, *e)
                        }
                    });
                    cond_has
                        || expr_has_transfer_or_recur(ast, *yes)
                        || no.is_some_and(|e| expr_has_transfer_or_recur(ast, e))
                }
                Expr::Match { value, arms, .. } => {
                    expr_has_transfer_or_recur(ast, *value)
                        || arms.iter().any(|arm| {
                            arm.guard.as_ref().is_some_and(|g| {
                                g.items.iter().any(|item| match item {
                                    lang_syntax::syntax::ConditionItem::Expr(e)
                                    | lang_syntax::syntax::ConditionItem::Let {
                                        value: e, ..
                                    } => expr_has_transfer_or_recur(ast, *e),
                                })
                            }) || expr_has_transfer_or_recur(ast, arm.body)
                        })
                }
                Expr::GuardMatch { .. } => true,
                Expr::Call { callee, args } => {
                    expr_has_transfer_or_recur(ast, *callee)
                        || args
                            .iter()
                            .any(|a| expr_has_transfer_or_recur(ast, a.value))
                }
                Expr::Wrap { args, .. } => args
                    .iter()
                    .any(|a| expr_has_transfer_or_recur(ast, a.value)),
                Expr::Pipeline { value, target, .. } => {
                    expr_has_transfer_or_recur(ast, *value)
                        || expr_has_transfer_or_recur(ast, *target)
                }
                Expr::Binary { left, right, .. } => {
                    expr_has_transfer_or_recur(ast, *left)
                        || expr_has_transfer_or_recur(ast, *right)
                }
                Expr::Unary { value, .. }
                | Expr::Cast { value, .. }
                | Expr::Raw(value)
                | Expr::Meta(value)
                | Expr::MetaBlock { body: value, .. } => expr_has_transfer_or_recur(ast, *value),
                Expr::Member { base, member, .. } => {
                    expr_has_transfer_or_recur(ast, *base)
                        || matches!(
                            member,
                            lang_syntax::syntax::Member::Computed(e)
                                if expr_has_transfer_or_recur(ast, *e)
                        )
                }
                Expr::Index { base, index, .. } => {
                    expr_has_transfer_or_recur(ast, *base)
                        || expr_has_transfer_or_recur(ast, *index)
                }
                Expr::In { value, target, .. } => {
                    expr_has_transfer_or_recur(ast, *value)
                        || match target {
                            lang_syntax::syntax::InTarget::Expr(e) => {
                                expr_has_transfer_or_recur(ast, *e)
                            }
                            lang_syntax::syntax::InTarget::Range { start, end, .. } => {
                                start.is_some_and(|e| expr_has_transfer_or_recur(ast, e))
                                    || end.is_some_and(|e| expr_has_transfer_or_recur(ast, e))
                            }
                        }
                }
                Expr::Range { start, end, .. } => {
                    start.is_some_and(|e| expr_has_transfer_or_recur(ast, e))
                        || end.is_some_and(|e| expr_has_transfer_or_recur(ast, e))
                }
                Expr::Record { fields, .. } => fields
                    .iter()
                    .any(|f| f.value.is_some_and(|v| expr_has_transfer_or_recur(ast, v))),
                Expr::MappedRecord { value, .. } | Expr::MappedTuple { value, .. } => {
                    expr_has_transfer_or_recur(ast, *value)
                }
                Expr::DynamicMember { args, .. } => args
                    .iter()
                    .flatten()
                    .any(|a| expr_has_transfer_or_recur(ast, a.value)),
                Expr::Array(items) | Expr::Tuple(items) => {
                    items.iter().any(|&e| expr_has_transfer_or_recur(ast, e))
                }
                Expr::Map(entries) => entries.iter().any(|&(k, v)| {
                    expr_has_transfer_or_recur(ast, k) || expr_has_transfer_or_recur(ast, v)
                }),
                Expr::Interpolated(parts) => parts.iter().any(|part| match part {
                    lang_syntax::syntax::StringPart::Interpolation(e) => {
                        expr_has_transfer_or_recur(ast, *e)
                    }
                    lang_syntax::syntax::StringPart::Text(_) => false,
                }),
                Expr::Closure { .. }
                | Expr::Path(_)
                | Expr::Unit
                | Expr::Literal(_)
                | Expr::Quote(_)
                | Expr::Accessor(_)
                | Expr::Hole => false,
            }
        }
        fn stmt_has_transfer_or_recur(ast: &Ast, id: StmtId) -> bool {
            match &ast.stmt(id).value.kind {
                StmtKind::Defer(_) => true,
                StmtKind::Expr(e) => expr_has_transfer_or_recur(ast, *e),
                StmtKind::With(handler) => expr_has_transfer_or_recur(ast, handler.value),
                StmtKind::WithExpr { desugared, .. } => expr_has_transfer_or_recur(ast, *desugared),
                StmtKind::Binding(binding) => {
                    binding
                        .value
                        .is_some_and(|v| expr_has_transfer_or_recur(ast, v))
                        || binding
                            .fallback
                            .is_some_and(|f| expr_has_transfer_or_recur(ast, f))
                }
                StmtKind::Function(_)
                | StmtKind::Type(_)
                | StmtKind::Effect { .. }
                | StmtKind::Sub { .. }
                | StmtKind::Import(_)
                | StmtKind::Resource(_)
                | StmtKind::Error => false,
            }
        }
        // Only unroll when prefix statements do not contain nested recur jumps or early transfers.
        for &stmt_id in prefix_stmts {
            if stmt_has_transfer_or_recur(ast, stmt_id) {
                return None;
            }
        }
        let entry = ledger.clone();
        let scope = ctx.scope;
        let program = self.program;
        let local_data = |s: Span| {
            s.file == scope.file
                && s.start >= scope.start
                && s.end <= scope.end
                && program.types.get(&s).is_some_and(|ty| {
                    !matches!(
                        ty,
                        Ty::Callable(_) | Ty::Unknown | Ty::Param(_) | Ty::Infer(_)
                    )
                })
        };
        let yes_span = ast.expr(body_block_id).span;
        for iter_idx in 0..count {
            let mut local = Box::new(ctx.clone());
            local.scope = yes_span;
            self.bind(
                &local,
                ledger,
                init.pattern,
                &Storage::default(),
                Datum::default(),
                BindingSite::Declaration,
            );
            for &stmt_id in prefix_stmts {
                self.statement(&mut local, ledger, stmt_id, false);
            }
            let start_ret = ctx.return_values.len();
            ctx.return_values
                .extend(local.return_values.into_iter().skip(start_ret));
            if !local.reachable || ledger.no_continuation {
                ledger.slots.retain(|id, _| entry.slots.contains_key(id));
                ledger.holds.truncate(entry.holds.len());
                ctx.reachable = false;
                break;
            }
            if iter_idx + 1 < count {
                ledger.loop_backedge_with_datums(
                    span,
                    yes_span,
                    &entry,
                    local_data,
                    false,
                    &mut [],
                );
            } else {
                ledger.slots.retain(|id, _| entry.slots.contains_key(id));
                ledger.holds.truncate(entry.holds.len());
            }
        }
        Some(Datum::default())
    }

    #[inline(never)]
    pub(super) fn check_recur_loop(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        inits: &[lang_syntax::syntax::RecurInit],
        body: ExprId,
        exit: Option<ExprId>,
        span: Span,
    ) -> Datum {
        let ast = self.ast(ctx.file);
        let mut init_datums = Vec::with_capacity(inits.len());
        let mut slot_infos = Vec::with_capacity(inits.len());
        for init in inits {
            let pat = match &ast.pattern(init.pattern).value {
                Pattern::Typed { pattern, .. } => &ast.pattern(*pattern).value,
                other => other,
            };
            if let Expr::Range {
                start: Some(s),
                end: Some(e),
                ..
            } = ast.expr(init.value).value
            {
                self.expr(ctx, ledger, s);
                self.expr(ctx, ledger, e);
                init_datums.push(Datum::default());
                let (single_cursor, lo_name, hi_name, decl) = match pat {
                    Pattern::Binding(_, name) => {
                        (true, Some(name.value.clone()), None, Some(name.span))
                    }
                    Pattern::RangeBind { lo, hi, .. } => (
                        false,
                        Some(lo.value.clone()),
                        Some(hi.value.clone()),
                        Some(lo.span),
                    ),
                    _ => (false, None, None, None),
                };
                slot_infos.push(RecurSlotAccess {
                    is_range: true,
                    single_cursor,
                    mode: Mode::Plain,
                    name: lo_name.clone(),
                    lo_name,
                    hi_name,
                    decl,
                    is_must_consume: false,
                });
            } else {
                let mut val = self.expr(ctx, ledger, init.value);
                let val_span = ast.expr(init.value).span;
                let (slot_mode, slot_name, slot_decl) = match pat {
                    Pattern::Binding(storage, name) => {
                        (storage.mode, Some(name.value.clone()), Some(name.span))
                    }
                    _ => (Mode::Plain, None, None),
                };
                let pat_ty = self.ty(ast.pattern(init.pattern).span);
                let is_must_consume = self.program.is_must_consume(pat_ty);
                if is_must_consume {
                    self.consume_linear(ctx, ledger, &mut val);
                }
                match slot_mode {
                    Mode::Plain => {
                        if !is_must_consume
                            && val.all_linear().is_empty()
                            && val
                                .roots
                                .iter()
                                .all(|r| r.new || r.mode == Access::Immutable)
                        {
                            val.freeze();
                        } else if !is_must_consume && val.writers() {
                            self.error(
                                Code::E0510,
                                val_span,
                                "plain recur state slot requires an immutable snapshot or new value",
                            );
                        }
                    }
                    Mode::Ref => {
                        val.receive_binding(Access::Ref);
                    }
                    Mode::Shared => {
                        if !val.roots.is_empty() && !val.writers() {
                            self.error(
                                Code::E0510,
                                val_span,
                                "^mut recur state slot requires writable authority",
                            );
                        }
                        if let Some(decl) = slot_decl
                            && val.writers()
                        {
                            self.require_shared_local(ctx, decl, &val);
                        }
                        val.receive_binding(Access::Shared);
                    }
                    Mode::Mut => {
                        let is_exclusive_new = val.requires_new || val.roots.iter().all(|r| r.new);
                        if !val.roots.is_empty() && !is_exclusive_new {
                            self.error(
                                Code::E0510,
                                val_span,
                                "mut recur state slot requires an exclusive new value",
                            );
                        }
                    }
                    Mode::Via | Mode::New | Mode::Infer => {}
                }
                init_datums.push(val);
                slot_infos.push(RecurSlotAccess {
                    is_range: false,
                    single_cursor: false,
                    mode: slot_mode,
                    name: slot_name,
                    lo_name: None,
                    hi_name: None,
                    decl: slot_decl,
                    is_must_consume,
                });
            }
        }

        if let Some(unrolled) = self.try_unroll_const_recur(ctx, ledger, inits, body, exit, span) {
            return unrolled;
        }

        if let Some((trav, coll_val)) =
            self.detect_recur_collection_traversal(ctx, ledger, inits, body, span)
        {
            let paths = ledger.iterable_result_paths(&coll_val);
            if !paths.is_empty() {
                let before = Box::new(ledger.clone());
                let mut alternatives = Vec::with_capacity(paths.len());
                let mut joined_val = Datum::default();
                let mut any_exit = false;
                for (mut path_ledger, selected) in paths {
                    if let Some(slot) = path_ledger.slots.get_mut(&trav.coll_decl) {
                        slot.value = selected.clone();
                    }
                    let mut path_trav = trav.clone();
                    let sel_colls = selected.collection_results();
                    let sel_pending: BTreeSet<ResultOccurrence> = selected
                        .results()
                        .into_iter()
                        .filter(|item| path_ledger.result_pending(item))
                        .collect();
                    path_trav.covered = if !sel_colls.is_empty() {
                        selected
                            .guaranteed_collection_result(&path_ledger.choices)
                            .into_iter()
                            .collect()
                    } else {
                        sel_pending.iter().cloned().collect()
                    };
                    path_trav.collections = if !sel_colls.is_empty() {
                        sel_colls
                    } else {
                        sel_pending
                    };
                    let mut path_ctx = Box::new(ctx.clone());
                    let val = self.check_recur_loop_core(
                        &mut path_ctx,
                        &mut path_ledger,
                        inits,
                        init_datums.clone(),
                        &slot_infos,
                        body,
                        exit,
                        span,
                        Some(path_trav),
                    );
                    let count = ctx.return_values.len();
                    ctx.return_values
                        .extend(path_ctx.return_values.into_iter().skip(count));
                    if path_ctx.reachable && !path_ledger.no_continuation {
                        any_exit = true;
                        joined_val = joined_val.joined(val);
                        alternatives.push(path_ledger);
                    }
                }
                if any_exit {
                    ledger.merge(&before, &alternatives);
                    return joined_val;
                }
                ctx.reachable = false;
                ledger.no_continuation = true;
                return Datum::default();
            }
            return self.check_recur_loop_core(
                ctx,
                ledger,
                inits,
                init_datums,
                &slot_infos,
                body,
                exit,
                span,
                Some(trav),
            );
        }

        self.check_recur_loop_core(
            ctx,
            ledger,
            inits,
            init_datums,
            &slot_infos,
            body,
            exit,
            span,
            None,
        )
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn check_recur_loop_core(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        inits: &[lang_syntax::syntax::RecurInit],
        init_datums: Vec<Datum>,
        slot_infos: &[RecurSlotAccess],
        body: ExprId,
        exit: Option<ExprId>,
        span: Span,
        traversal: Option<RecurCollectionTraversal>,
    ) -> Datum {
        let ast = self.ast(ctx.file);
        let entry = Box::new(ledger.clone());
        let body_span = ast.expr(body).span;
        let has_single_cursor = slot_infos.iter().any(|s| s.single_cursor);
        let scope = ctx.scope;
        let program = self.program;
        let local_data = |s: Span| {
            s.file == scope.file
                && s.start >= scope.start
                && s.end <= scope.end
                && program.types.get(&s).is_some_and(|ty| {
                    !matches!(
                        ty,
                        Ty::Callable(_) | Ty::Unknown | Ty::Param(_) | Ty::Infer(_)
                    )
                })
        };
        let max_passes = 64 + entry.slots.len();
        let mut head = Box::new((*entry).clone());
        head.take_choice(span, 0);
        let mut head_datums = init_datums;
        let mut size_limit = None;
        let mut last_exit: Option<(Ledger, Datum)> = None;

        for _ in 1..=max_passes {
            self.recur_traversal_samples.remove(&span);
            self.recur_traversal_invalid.remove(&span);
            let mut inside = Box::new((*head).clone());
            let mut local = Box::new(ctx.clone());
            local.scope = body_span;
            local.recur_owner = Some(span);
            local.recur_slots = slot_infos.to_vec();
            local.recur_defer_depth = Some(local.defers.len());
            local.recur_traversal = traversal.clone();
            for ((init, datum), slot_info) in
                inits.iter().zip(head_datums.iter()).zip(slot_infos.iter())
            {
                let mut bound_val = datum.clone();
                if slot_info.is_must_consume {
                    bound_val.clear_linear();
                    let pat_span = ast.pattern(init.pattern).span;
                    let pat_ty = self.ty(pat_span);
                    inside.record_linear(
                        &mut bound_val,
                        pat_span,
                        matches!(pat_ty, Ty::Array(_) | Ty::Map(..)),
                    );
                }
                self.bind(
                    &local,
                    &mut inside,
                    init.pattern,
                    &Storage {
                        mode: slot_info.mode,
                        ..Storage::default()
                    },
                    bound_val,
                    BindingSite::Declaration,
                );
            }
            let exit_val = if local.reachable {
                self.expr(&mut local, &mut inside, body)
            } else {
                Datum::default()
            };
            let jumps = self.recur_jumps.remove(&span).unwrap_or_default();
            let samples = self
                .recur_traversal_samples
                .remove(&span)
                .unwrap_or_default();
            let traversal_invalid = self.recur_traversal_invalid.remove(&span);
            if local.reachable && !inside.no_continuation {
                last_exit = Some((*inside, exit_val));
            }
            let all_jumps_cover = !samples.is_empty()
                && jumps.iter().all(|(backedge, _)| {
                    samples.iter().all(|item| {
                        backedge.inspected.contains(item)
                            && !backedge.lost_results.contains(&item.span)
                    })
                });
            if !jumps.is_empty() {
                let mut backedges = Vec::with_capacity(jumps.len() + 1);
                let mut next_datums = head_datums.clone();
                for (mut backedge, mut j_datums) in jumps {
                    if !samples.is_empty() {
                        backedge.forget_result_samples(&samples);
                    }
                    backedge.loop_backedge_with_datums(
                        span,
                        span,
                        &entry,
                        local_data,
                        true,
                        &mut j_datums,
                    );
                    backedge.take_choice(span, 1);
                    backedges.push(backedge);
                    for (slot_d, mut j_d) in next_datums.iter_mut().zip(j_datums) {
                        if j_d.all_linear().is_empty() && j_d.results().is_empty() {
                            j_d.transform(&mut |origin| {
                                origin.branches.clear();
                                if origin.region.selection.len() > 1 {
                                    origin.region.selection.clear();
                                }
                            });
                        }
                        let mut merged = std::mem::take(slot_d).joined(j_d);
                        merged.compact_snapshot(local_data);
                        if merged.all_linear().is_empty()
                            && merged.results().is_empty()
                            && merged.size() > 16
                        {
                            merged.widen_snapshot_graph();
                        }
                        *slot_d = merged;
                    }
                }
                backedges.push((*head).clone());
                let mut next = Box::new((*head).clone());
                next.merge(&entry, &backedges);
                if *next != *head || next_datums != head_datums {
                    let size = next.size();
                    let limit = *size_limit
                        .get_or_insert_with(|| (entry.size() + size).saturating_mul(8).max(4096));
                    if size > limit {
                        break;
                    }
                    head = next;
                    head_datums = next_datums;
                    continue;
                }
            }
            ctx.return_values = local.return_values;

            if has_single_cursor {
                let mut guard_exit_ledger = (*head).clone();
                let guard_exit_val = if let Some(exit_expr) = exit {
                    let mut exit_ctx = Box::new(ctx.clone());
                    exit_ctx.scope = ast.expr(exit_expr).span;
                    for ((init, datum), slot_info) in
                        inits.iter().zip(head_datums.iter()).zip(slot_infos.iter())
                    {
                        let mut bound_val = datum.clone();
                        if slot_info.is_must_consume {
                            bound_val.clear_linear();
                            let pat_span = ast.pattern(init.pattern).span;
                            let pat_ty = self.ty(pat_span);
                            guard_exit_ledger.record_linear(
                                &mut bound_val,
                                pat_span,
                                matches!(pat_ty, Ty::Array(_) | Ty::Map(..)),
                            );
                        }
                        self.bind(
                            &exit_ctx,
                            &mut guard_exit_ledger,
                            init.pattern,
                            &Storage {
                                mode: slot_info.mode,
                                ..Storage::default()
                            },
                            bound_val,
                            BindingSite::Declaration,
                        );
                    }
                    let val = self.expr(&mut exit_ctx, &mut guard_exit_ledger, exit_expr);
                    let start = ctx.return_values.len();
                    ctx.return_values
                        .extend(exit_ctx.return_values.into_iter().skip(start));
                    guard_exit_ledger
                        .slots
                        .retain(|id, _| entry.slots.contains_key(id));
                    val
                } else {
                    guard_exit_ledger
                        .slots
                        .retain(|id, _| entry.slots.contains_key(id));
                    Datum::default()
                };

                let mut alternatives = Vec::new();
                let mut out_val: Option<Datum> = None;
                if !guard_exit_ledger.no_continuation {
                    if !samples.is_empty() {
                        if let Some(trav) = &traversal
                            && !traversal_invalid
                            && all_jumps_cover
                            && !trav.covered.is_empty()
                        {
                            guard_exit_ledger.mark_inspected(trav.covered.iter().cloned());
                        }
                        guard_exit_ledger.forget_result_samples(&samples);
                    }
                    alternatives.push(guard_exit_ledger);
                    out_val = Some(guard_exit_val);
                }
                if let Some((mut body_exit_ledger, body_exit_val)) = last_exit {
                    if !samples.is_empty() {
                        body_exit_ledger.forget_result_samples(&samples);
                    }
                    body_exit_ledger
                        .slots
                        .retain(|id, _| entry.slots.contains_key(id));
                    alternatives.push(body_exit_ledger);
                    out_val = Some(match out_val {
                        Some(prev) => prev.joined(body_exit_val),
                        None => body_exit_val,
                    });
                }
                if !alternatives.is_empty() {
                    ledger.merge(&entry, &alternatives);
                    return out_val.unwrap_or_default();
                }
                ctx.reachable = false;
                ledger.no_continuation = true;
                return Datum::default();
            }

            if let Some((mut exit_ledger, exit_val)) = last_exit {
                if !samples.is_empty() {
                    if let Some(trav) = &traversal
                        && !traversal_invalid
                        && all_jumps_cover
                        && !trav.covered.is_empty()
                    {
                        exit_ledger.mark_inspected(trav.covered.iter().cloned());
                    }
                    exit_ledger.forget_result_samples(&samples);
                }
                *ledger = exit_ledger;
                return exit_val;
            }
            ctx.reachable = false;
            ledger.no_continuation = true;
            return Datum::default();
        }
        self.diagnostics.push(Diagnostic::unsupported_at(
            span,
            "could not stabilize recur loop provenance",
        ));
        Datum::default()
    }

    pub(super) fn literal_bool(&self, ctx: &Context, id: ExprId) -> Option<bool> {
        match &self.ast(ctx.file).expr(id).value {
            Expr::Literal(value) if value.kind == LiteralKind::Bool => Some(value.text == "true"),
            Expr::Unary { op, value } if op.value == "!" => {
                self.literal_bool(ctx, *value).map(|value| !value)
            }
            _ => None,
        }
    }

    pub(super) fn result_constructor(&self, ctx: &Context, id: ExprId) -> bool {
        let ast = self.ast(ctx.file);
        let Expr::Call { callee, .. } = ast.expr(id).value else {
            return false;
        };
        let Expr::Path(path) = &ast.expr(callee).value else {
            return false;
        };
        let Some(def_id) = self
            .program
            .hir
            .resolve(path.span)
            .and_then(|r| r.definition())
        else {
            return false;
        };
        matches!(
            self.program.hir.definition(def_id).kind,
            DefinitionKind::Variant(parent)
                if self.program.hir.std_type(parent) == Some(lang_hir::StdType::Result)
        )
    }
}
