use lang_syntax::syntax::{PatternField, RecordRest};

use super::super::*;
use super::BindArgs;

impl Analyzer<'_> {
    pub(super) fn bind_tuple(
        &mut self,
        args: &BindArgs<'_>,
        ledger: &mut Ledger,
        items: &[PatternId],
        mut value: Datum,
    ) {
        let BindArgs {
            ctx,
            storage,
            site,
            span,
        } = *args;
        let linear_destruct =
            storage.mode == Mode::Plain && self.program.is_must_consume(self.ty(span));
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
            let mode = self.schema_mode(self.ty(span), &coordinate).0;
            let span = self.ast(ctx.file).pattern(item).span;
            let item_ty = self.ty(span);
            let item_is_user_linear =
                self.program.is_linear_root(item_ty) && !self.program.is_no_borrow_ty(item_ty);
            let mut child = self.project_observed(ctx, ledger, &value, (coordinate, mode, span));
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
            let item_storage = self.scoped_child_storage(site, storage, item_ty);
            if let Pattern::Binding(own, name) = &self.ast(ctx.file).pattern(item).value {
                let requested = if own.mode == Mode::Plain {
                    item_storage.mode
                } else {
                    own.mode
                };
                let member_mode = Access::from_mode(mode);
                let linear_mut_ok = item_is_user_linear
                    && requested == Mode::Mut
                    && (linear_destruct || (site == BindingSite::ScopedPattern && child.writers()));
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
                let mode = self.schema_mode(self.ty(span), &coordinate).0;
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

    pub(super) fn bind_slice(
        &mut self,
        args: &BindArgs<'_>,
        ledger: &mut Ledger,
        text: bool,
        elements: &[PatternId],
        value: Datum,
    ) {
        let BindArgs {
            ctx,
            storage,
            site,
            span,
        } = *args;
        let ast = self.ast(ctx.file);
        let (before, rest, after) = ast.slice_parts(elements);
        let mode = self.schema_mode(self.ty(span), &Coordinate::Dynamic).0;
        for (index, &item) in before.iter().enumerate() {
            let item_span = ast.pattern(item).span;
            let child = self.project_observed(
                ctx,
                ledger,
                &value,
                (Coordinate::Index(index.to_string()), mode, item_span),
            );
            let item_storage = self.scoped_child_storage(site, storage, self.ty(item_span));
            self.bind(ctx, ledger, item, &item_storage, child, site);
        }
        for &item in after {
            let item_span = ast.pattern(item).span;
            let child =
                self.project_observed(ctx, ledger, &value, (Coordinate::Dynamic, mode, item_span));
            let item_storage = self.scoped_child_storage(site, storage, self.ty(item_span));
            self.bind(ctx, ledger, item, &item_storage, child, site);
        }
        if let Some(rest) = rest
            && let Pattern::Rest(Some(name)) = &ast.pattern(rest).value
        {
            let decl = self.declaration(name.span).unwrap_or(name.span);
            if ctx.in_function {
                self.binding_scopes.insert(decl, ctx.scope);
            }
            let mut slice = if let Ty::Array(element) = self.ty(span) {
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
                    mode: if text { Mode::Plain } else { Mode::New },
                    value: slice,
                },
            );
        }
    }

    pub(super) fn bind_wrap(
        &mut self,
        args: &BindArgs<'_>,
        ledger: &mut Ledger,
        items: &[PatternId],
        mut value: Datum,
    ) {
        let BindArgs {
            ctx,
            storage,
            site,
            span,
        } = *args;
        let linear_destruct =
            storage.mode == Mode::Plain && self.program.is_must_consume(self.ty(span));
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
                    let inner_ty = self.ty(inner_span);
                    let value = self.finalize_immutable_projection(
                        &value,
                        value.clone(),
                        inner_ty,
                        inner_span,
                    );
                    let item_storage = self.scoped_child_storage(site, storage, inner_ty);
                    self.bind(ctx, ledger, inner, &item_storage, value, site);
                } else if let (Some(rest_span), Some(skipped_ty)) = (rest_span, skipped.first()) {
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
                    let mode = self.schema_mode(self.ty(span), &coordinate).0;
                    let span = self.ast(ctx.file).pattern(item).span;
                    let mut child =
                        self.project_observed(ctx, ledger, &value, (coordinate, mode, span));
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
                    let item_ty = self.ty(span);
                    let item_storage = self.scoped_child_storage(site, storage, item_ty);
                    if let Pattern::Binding(own, name) = &self.ast(ctx.file).pattern(item).value {
                        let requested = if own.mode == Mode::Plain {
                            item_storage.mode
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
                    self.bind(ctx, ledger, item, &item_storage, child, site);
                }
                if let Some(rest_span) = rest_span {
                    for (offset, skipped_ty) in skipped.iter().enumerate() {
                        let slot_idx = before.len() + offset;
                        let coordinate = Coordinate::Index(slot_idx.to_string());
                        let mode = self.schema_mode(self.ty(span), &coordinate).0;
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

    pub(super) fn bind_dynamic_constructor(
        &mut self,
        args: &BindArgs<'_>,
        ledger: &mut Ledger,
        payload: Option<PatternId>,
        mut value: Datum,
    ) {
        let BindArgs {
            ctx,
            storage,
            site,
            span,
        } = *args;
        let linear_destruct =
            storage.mode == Mode::Plain && self.program.is_must_consume(self.ty(span));
        if linear_destruct {
            self.consume_linear(ctx, ledger, &mut value);
        }
        let Some(pat_id) = payload else {
            return;
        };
        let pat_span = self.ast(ctx.file).pattern(pat_id).span;
        let pat_ty = self.ty(pat_span);
        let mut child = if matches!(pat_ty.erased_base(), Ty::Unit) {
            Datum::default()
        } else if matches!(pat_ty.erased_base(), Ty::Tuple(_)) {
            value
        } else {
            self.project_observed(
                ctx,
                ledger,
                &value,
                (Coordinate::Index("0".to_owned()), Mode::Plain, pat_span),
            )
        };
        if linear_destruct {
            child.clear_linear();
            child.transform(&mut |origin| {
                origin.dependencies.clear();
            });
            for root in &mut child.roots {
                root.region = Region::allocation(pat_span);
            }
            if self.program.is_must_consume(pat_ty) {
                ledger.record_linear(
                    &mut child,
                    pat_span,
                    matches!(pat_ty, Ty::Array(_) | Ty::Map(..)),
                );
            }
        }
        self.bind(ctx, ledger, pat_id, storage, child, site);
    }

    pub(super) fn bind_constructor(
        &mut self,
        args: &BindArgs<'_>,
        ledger: &mut Ledger,
        variant_name: Option<&str>,
        payload: Option<&[PatternId]>,
        mut value: Datum,
    ) {
        let BindArgs {
            ctx,
            storage,
            site,
            span,
        } = *args;
        if payload.is_none() && self.program.subset_tags.contains_key(&span) {
            if storage.mode == Mode::Plain
                && self
                    .program
                    .subset_types
                    .get(&span)
                    .is_some_and(|ty| self.program.is_must_consume(ty))
            {
                self.error(
                    Code::E0625,
                    span,
                    "bare subset pattern cannot discard a must-consume sum payload",
                );
            }
            return;
        }
        let items = payload.unwrap_or(&[]);
        let linear_destruct =
            storage.mode == Mode::Plain && self.program.is_must_consume(self.ty(span));
        if linear_destruct {
            self.consume_linear(ctx, ledger, &mut value);
        }
        let sum_ty = self.ty(span).clone();
        let variant_has_live =
            variant_name.is_some_and(|v| self.program.sum_variant_has_live_slot(&sum_ty, v));
        let packed_tuple = self.program.packed_tuple_patterns.contains(&span);
        let source_value = if packed_tuple {
            let wrapper_mode = if variant_has_live {
                if !value.roots.is_empty() && value.roots.iter().all(|r| r.mode == Access::Shared) {
                    Mode::Shared
                } else {
                    Mode::Mut
                }
            } else {
                Mode::Plain
            };
            self.project_observed_with_ty(
                ctx,
                ledger,
                &value,
                (Coordinate::Index("0".to_owned()), wrapper_mode, span),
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
            let slot_mode = variant_name.map_or(Mode::Plain, |v| {
                self.program.sum_variant_slot_mode(&sum_ty, v, i).mode
            });
            let coord = Coordinate::Index(i.to_string());
            let transparent_via_payload = !packed_tuple
                && total_arity == 1
                && slot_mode == Mode::Plain
                && self.program.is_writable(self.ty(item_span)) != Some(false)
                && !source_value.roots.is_empty()
                && source_value
                    .roots
                    .iter()
                    .all(|r| r.inherits_mode || !r.reception.is_empty());
            let mut child = if transparent_via_payload && !source_value.members.contains_key(&coord)
            {
                source_value.transparent_payload_projection(coord)
            } else {
                self.project_observed(ctx, ledger, &source_value, (coord, slot_mode, item_span))
            };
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
            let item_ty = self.ty(item_span);
            let item_storage = self.scoped_child_storage(site, storage, item_ty);
            if total_arity > 1
                && let Pattern::Binding(own, name) = &self.ast(ctx.file).pattern(item).value
            {
                let requested = if own.mode == Mode::Plain {
                    item_storage.mode
                } else {
                    own.mode
                };
                let member_mode = Access::from_mode(slot_mode);
                let linear_mut_ok = linear_destruct
                    && requested == Mode::Mut
                    && self.program.is_linear_root(item_ty)
                    && !self.program.is_no_borrow_ty(item_ty);
                if matches!(requested, Mode::Mut | Mode::Shared)
                    && slot_mode != Mode::Via
                    && !member_mode.writes()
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
            self.bind(ctx, ledger, item, &item_storage, child, site);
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

    pub(super) fn bind_record(
        &mut self,
        args: &BindArgs<'_>,
        ledger: &mut Ledger,
        fields: &[PatternField],
        rest: &RecordRest,
        mut value: Datum,
    ) {
        let BindArgs {
            ctx,
            storage,
            site,
            span,
        } = *args;
        let record_ty = self.ty(span).clone();
        let record_is_linear = self.program.is_must_consume(&record_ty);
        let rest_binding = rest.binding();
        let mut all_must_consume_bound = true;
        let mut rest_has_linear = false;
        if let Ty::Record(schema_fields, _) = &record_ty {
            for (fname, member) in schema_fields {
                if self.program.is_must_consume(&member.ty) {
                    let explicitly_mentioned = fields.iter().any(|f| f.name.value == *fname);
                    if explicitly_mentioned {
                        let bound = fields.iter().any(|f| {
                            f.name.value == *fname
                                && !f.pattern.is_some_and(|p| {
                                    matches!(self.ast(ctx.file).pattern(p).value, Pattern::Wildcard)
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
                Code::E0553,
                rest_name.span,
                "cannot extract linear fields into rest pattern through ref or mut access",
            );
        }
        if record_is_linear && storage.mode == Mode::Plain && all_must_consume_bound {
            self.consume_linear(ctx, ledger, &mut value);
        }
        for field in fields {
            let coordinate = Coordinate::Field(field.name.value.clone());
            let mode = self.schema_mode(self.ty(span), &coordinate).0;
            let member_mode = Access::from_mode(mode);
            let span = field.pattern.map_or(field.name.span, |item| {
                self.ast(ctx.file).pattern(item).span
            });
            let field_ty = if field.pattern.is_some() {
                self.ty(span).clone()
            } else {
                self.definition(field.name.span)
                    .and_then(|id| self.program.bindings.get(&id))
                    .cloned()
                    .unwrap_or_else(|| self.ty(span).clone())
            };
            let mut child = self.project_observed_with_ty(
                ctx,
                ledger,
                &value,
                (coordinate, mode, span),
                &field_ty,
            );
            let mut received = field.storage.clone();
            if received.mode == Mode::Plain {
                received.mode = self.scoped_child_storage(site, storage, &field_ty).mode;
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
            let linear_field_mut_ok = record_is_linear
                && storage.mode == Mode::Plain
                && requested == Mode::Mut
                && self.program.is_linear_root(&field_ty)
                && !self.program.is_no_borrow_ty(&field_ty);
            if matches!(requested, Mode::Mut | Mode::Shared)
                && !linear_field_mut_ok
                && !(child.writers()
                    && (member_mode.writes()
                        || child.origins().any(|origin| origin.draft.is_some())))
            {
                self.error(
                    Code::E0551,
                    field.name.span,
                    "pattern field cannot receive writable authority",
                );
            }
            if record_is_linear && storage.mode == Mode::Plain {
                for root in &mut child.roots {
                    root.dependencies.clear();
                }
                let pat_ty = if field.pattern.is_some() {
                    Some(self.ty(span))
                } else {
                    self.definition(field.name.span)
                        .and_then(|id| self.program.bindings.get(&id))
                };
                if let Some(ty) = pat_ty
                    && self.program.is_must_consume(ty)
                    && child.all_linear().is_empty()
                {
                    ledger.record_linear(
                        &mut child,
                        span,
                        matches!(ty, Ty::Array(_) | Ty::Map(..)),
                    );
                }
            }
            if let Some(pattern) = field.pattern {
                if field.storage.mode == Mode::Via {
                    self.check_via_pattern(ctx, pattern, Mode::Via);
                }
                self.bind(ctx, ledger, pattern, &received, child, site);
            } else {
                let parent_storage = Storage {
                    mode: if field.storage.mode == Mode::Plain {
                        received.mode
                    } else {
                        storage.mode
                    },
                    ..storage.clone()
                };
                let field_args = BindArgs {
                    ctx,
                    storage: &parent_storage,
                    site,
                    span: field.name.span,
                };
                self.bind_binding(&field_args, ledger, &field.storage, &field.name, child);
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
                    let child =
                        self.receive_member(ctx, ledger, child, target_access, rest_name.span);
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

    fn scoped_child_storage(&self, site: BindingSite, storage: &Storage, item_ty: &Ty) -> Storage {
        if site == BindingSite::ScopedPattern
            && matches!(storage.mode, Mode::Ref | Mode::Mut | Mode::Via)
            && self.program.is_writable(item_ty) == Some(false)
            && !self.program.is_must_consume(item_ty)
        {
            Storage::default()
        } else {
            storage.clone()
        }
    }
}
