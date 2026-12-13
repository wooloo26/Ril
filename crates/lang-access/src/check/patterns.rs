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
                    } else if self.program.is_let_type(ty)
                        && matches!(mode, Mode::Mut | Mode::Shared)
                    {
                        self.error(
                            Code::E0402,
                            name.span,
                            "let type binding cannot carry mutable or shared ^mut access",
                        );
                    } else if self.program.is_let_type(ty) && mode == Mode::Via {
                        self.error(
                            Code::E0550,
                            name.span,
                            "via is invalid on a let type binding",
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
            Pattern::Wildcard | Pattern::Rest(None) => {
                self.discard(ledger, &value);
            }
            Pattern::Tuple(items) => {
                let linear_destruct =
                    storage.mode == Mode::Plain && self.program.is_must_consume(self.ty(node.span));
                if linear_destruct {
                    self.consume_linear(ctx, ledger, &mut value);
                }
                let (before, rest_span, after) = {
                    let ast = self.ast(ctx.file);
                    let (b, r, a) = ast.slice_parts(items);
                    (b.to_vec(), r.map(|id| ast.pattern(id).span), a.to_vec())
                };
                let skipped: Vec<Ty> = rest_span
                    .and_then(|s| self.program.rest_pattern_skipped.get(&s))
                    .cloned()
                    .unwrap_or_default();
                let indexed = before.iter().copied().enumerate().chain(
                    after
                        .iter()
                        .copied()
                        .enumerate()
                        .map(|(j, item)| (before.len() + skipped.len() + j, item)),
                );
                for (i, item) in indexed {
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
                            && !child.origins().any(|origin| origin.draft.is_some())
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
                if let Some(rest_span) = rest_span {
                    for (offset, skipped_ty) in skipped.iter().enumerate() {
                        let slot_idx = before.len() + offset;
                        let coordinate = Coordinate::Index(slot_idx.to_string());
                        let mode = self.schema_mode(self.ty(node.span), &coordinate).0;
                        let mut child = self.project_observed_with_ty(
                            ctx,
                            ledger,
                            &value,
                            (coordinate, mode, rest_span),
                            skipped_ty,
                        );
                        if linear_destruct {
                            child.linear.clear();
                            for root in &mut child.roots {
                                root.region = Region::allocation(rest_span);
                                root.dependencies.clear();
                            }
                            if self.program.is_must_consume(skipped_ty) {
                                ledger.record_linear(
                                    &mut child,
                                    rest_span,
                                    matches!(skipped_ty, Ty::Array(_) | Ty::Map(..)),
                                );
                            }
                        }
                        self.discard(ledger, &child);
                    }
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
                let (before, rest_span, after) = {
                    let ast = self.ast(ctx.file);
                    let (b, r, a) = ast.slice_parts(items);
                    (b.to_vec(), r.map(|id| ast.pattern(id).span), a.to_vec())
                };
                let skipped: Vec<Ty> = rest_span
                    .and_then(|s| self.program.rest_pattern_skipped.get(&s))
                    .cloned()
                    .unwrap_or_default();
                let total_arity = before.len() + skipped.len() + after.len();
                match total_arity {
                    0 => {}
                    1 => {
                        if let Some(&inner) = before.first().or_else(|| after.first()) {
                            let inner_span = self.ast(ctx.file).pattern(inner).span;
                            if linear_destruct {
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
                            let value = self.finalize_let_type_projection(
                                &value,
                                value.clone(),
                                self.ty(inner_span),
                                inner_span,
                            );
                            self.bind(ctx, ledger, inner, storage, value, site);
                        } else if let (Some(rest_span), Some(skipped_ty)) =
                            (rest_span, skipped.first())
                        {
                            if linear_destruct {
                                value.linear.clear();
                                for root in &mut value.roots {
                                    root.region = Region::allocation(rest_span);
                                    root.dependencies.clear();
                                }
                                if self.program.is_must_consume(skipped_ty) {
                                    ledger.record_linear(
                                        &mut value,
                                        rest_span,
                                        matches!(skipped_ty, Ty::Array(_) | Ty::Map(..)),
                                    );
                                }
                            }
                            self.discard(ledger, &value);
                        }
                    }
                    _ => {
                        let indexed = before.iter().copied().enumerate().chain(
                            after
                                .iter()
                                .copied()
                                .enumerate()
                                .map(|(j, item)| (before.len() + skipped.len() + j, item)),
                        );
                        for (i, item) in indexed {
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
                                    && !child.origins().any(|origin| origin.draft.is_some())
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
                        if let Some(rest_span) = rest_span {
                            for (offset, skipped_ty) in skipped.iter().enumerate() {
                                let slot_idx = before.len() + offset;
                                let coordinate = Coordinate::Index(slot_idx.to_string());
                                let mode = self.schema_mode(self.ty(node.span), &coordinate).0;
                                let mut child = self.project_observed_with_ty(
                                    ctx,
                                    ledger,
                                    &value,
                                    (coordinate, mode, rest_span),
                                    skipped_ty,
                                );
                                if linear_destruct {
                                    child.linear.clear();
                                    for root in &mut child.roots {
                                        root.region = Region::allocation(rest_span);
                                        root.dependencies.clear();
                                    }
                                    if self.program.is_must_consume(skipped_ty) {
                                        ledger.record_linear(
                                            &mut child,
                                            rest_span,
                                            matches!(skipped_ty, Ty::Array(_) | Ty::Map(..)),
                                        );
                                    }
                                }
                                self.discard(ledger, &child);
                            }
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
                let packed_tuple = self.program.packed_tuple_patterns.contains(&node.span);
                let source_value = if packed_tuple {
                    self.project_observed_with_ty(
                        ctx,
                        ledger,
                        &value,
                        (Coordinate::Index("0".to_owned()), Mode::Plain, node.span),
                        &Ty::Unknown,
                    )
                } else {
                    value
                };
                let (before, rest_span, after) = {
                    let ast = self.ast(ctx.file);
                    let (b, r, a) = ast.slice_parts(items);
                    (b.to_vec(), r.map(|id| ast.pattern(id).span), a.to_vec())
                };
                let skipped: Vec<Ty> = rest_span
                    .and_then(|s| self.program.rest_pattern_skipped.get(&s))
                    .cloned()
                    .unwrap_or_default();
                let total_arity = before.len() + skipped.len() + after.len();
                let indexed = before.iter().copied().enumerate().chain(
                    after
                        .iter()
                        .copied()
                        .enumerate()
                        .map(|(j, item)| (before.len() + skipped.len() + j, item)),
                );
                for (i, item) in indexed {
                    let item_span = self.ast(ctx.file).pattern(item).span;
                    let mut child = self.project_observed(
                        ctx,
                        ledger,
                        &source_value,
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
                    if total_arity > 1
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
                            && !child.origins().any(|origin| origin.draft.is_some())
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
                if let Some(rest_span) = rest_span {
                    for (offset, skipped_ty) in skipped.iter().enumerate() {
                        let slot_idx = before.len() + offset;
                        let mut child = self.project_observed_with_ty(
                            ctx,
                            ledger,
                            &source_value,
                            (
                                Coordinate::Index(slot_idx.to_string()),
                                Mode::Plain,
                                rest_span,
                            ),
                            skipped_ty,
                        );
                        if linear_destruct {
                            child.clear_linear();
                            child.transform(&mut |origin| {
                                origin.dependencies.clear();
                            });
                            for root in &mut child.roots {
                                root.region = Region::allocation(rest_span);
                            }
                            if self.program.is_must_consume(skipped_ty) {
                                ledger.record_linear(
                                    &mut child,
                                    rest_span,
                                    matches!(skipped_ty, Ty::Array(_) | Ty::Map(..)),
                                );
                            }
                        }
                        self.discard(ledger, &child);
                    }
                }
            }
            Pattern::Record { fields, rest } => {
                let record_ty = self.ty(node.span).clone();
                let record_is_linear = self.program.is_must_consume(&record_ty);
                let rest_binding = rest.binding();
                let mut all_must_consume_bound = true;
                let mut rest_has_linear = false;
                if let Ty::Record(schema_fields, _) = &record_ty {
                    for (fname, member) in schema_fields {
                        if self.program.is_must_consume(&member.ty) {
                            let explicitly_mentioned =
                                fields.iter().any(|f| f.name.value == *fname);
                            if explicitly_mentioned {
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
                            } else if rest_binding.is_some() {
                                rest_has_linear = true;
                            } else {
                                all_must_consume_bound = false;
                            }
                        }
                    }
                }
                if rest_has_linear
                    && storage.mode != Mode::Plain
                    && let Some(rest_name) = rest_binding
                {
                    self.error(
                        Code::E0528,
                        rest_name.span,
                        "cannot extract linear fields into rest pattern through ref or mut access",
                    );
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
                            && (member_mode.writes()
                                || child.origins().any(|origin| origin.draft.is_some())))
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
                if let Some(rest_name) = rest_binding {
                    let decl = self.declaration(rest_name.span).unwrap_or(rest_name.span);
                    let mut rest_datum = Datum::source(rest_name.span, Access::Mut, true);
                    let matched: std::collections::HashSet<&str> =
                        fields.iter().map(|f| f.name.value.as_str()).collect();
                    if let Ty::Record(schema_fields, _) = &record_ty {
                        for (fname, member) in schema_fields {
                            if matched.contains(fname.as_str()) {
                                continue;
                            }
                            let coordinate = Coordinate::Field(fname.clone());
                            let mut child = self.project_observed_with_ty(
                                ctx,
                                ledger,
                                &value,
                                (coordinate.clone(), member.mode.mode, rest_name.span),
                                &member.ty,
                            );
                            if value.requires_new {
                                child.requires_new = true;
                            }
                            let target_access = Access::from_mode(member.mode.mode);
                            let child = self.receive_member(
                                ctx,
                                ledger,
                                child,
                                target_access,
                                rest_name.span,
                            );
                            rest_datum.members.insert(coordinate, child);
                        }
                    }
                    let rest_mode = storage.mode;
                    let rest_access = Access::from_mode(rest_mode);
                    for root in &mut rest_datum.roots {
                        root.fix_mode(rest_access);
                    }
                    if record_is_linear && storage.mode == Mode::Plain && rest_has_linear {
                        for root in &mut rest_datum.roots {
                            root.dependencies.clear();
                        }
                        if rest_datum.all_linear().is_empty() {
                            ledger.record_linear(&mut rest_datum, rest_name.span, false);
                        }
                    }
                    if ctx.in_function {
                        self.binding_scopes.insert(decl, ctx.scope);
                    }
                    rest_datum.transform(&mut |origin| {
                        origin.dependencies.insert(decl.into());
                    });
                    ledger.slots.insert(
                        decl,
                        Slot {
                            decl,
                            variable: false,
                            mode: rest_mode,
                            value: rest_datum,
                        },
                    );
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
            Pattern::Record { fields, rest } => {
                rest.binding().is_some()
                    || fields.iter().any(|field| {
                        field
                            .pattern
                            .is_none_or(|p| Self::pattern_has_binding(ast, p))
                    })
            }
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
}
