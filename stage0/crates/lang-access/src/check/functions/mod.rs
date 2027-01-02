mod finish;
mod linearity;
mod signature;

use super::*;

pub(in crate::check) struct FixClosure<'a> {
    pub(in crate::check) rules: &'a [Rule<Fact>],
    pub(in crate::check) facts: &'a BTreeSet<Fact>,
    pub(in crate::check) derived_by: &'a BTreeMap<Fact, usize>,
}

impl Analyzer<'_> {
    pub(in crate::check) fn function(&mut self, fun: &Function, outer: &Ledger) {
        let Some(id) = self.definition(fun.name.span) else {
            return;
        };
        if self.tainted_defs.contains(&id) || self.done.contains(&id) {
            return;
        }
        let Some(callable) = self.program.callables.get(&id) else {
            return;
        };
        let Some(body) = fun.body else {
            if self.program.hir.is_decl_fn(id) {
                self.done.insert(id);
            }
            return;
        };
        let mut ctx = ContextInner::new(fun.name.span);
        if let Some(statement) = self.program.hir.definition(id).stmt {
            ctx.scope = self.ast(ctx.file).stmt(statement).span;
        }
        let is_nested = outer.slots.keys().any(|decl| {
            self.binding_scopes.get(decl).is_some_and(|scope| {
                scope.file == ctx.scope.file
                    && scope.start <= ctx.scope.start
                    && ctx.scope.end <= scope.end
            })
        });
        self.done.insert(id);
        let filtered_outer;
        let outer = if is_nested {
            outer
        } else {
            let mut clean = Box::new(Ledger::default());
            for (&decl, slot) in &outer.slots {
                if decl.file == ctx.file && !self.binding_scopes.contains_key(&decl) {
                    clean.slots.insert(decl, slot.clone());
                }
            }
            filtered_outer = clean;
            &*filtered_outer
        };
        ctx.in_function = true;
        ctx.is_with_fn = fun.is_with;
        ctx.set_caller_storage(outer);
        ctx.runtime = !fun.is_meta;
        ctx.expected = fun.signature.result_mode;
        ctx.formals = fun
            .signature
            .params
            .iter()
            .map(|p| p.name.as_ref().map(|name| name.span))
            .collect();
        ctx.returns = fun
            .signature
            .result_sources
            .iter()
            .filter_map(|name| self.declaration(name.span))
            .collect();
        ctx.declared_contained = self.declared_sources(&fun.signature);
        ctx.return_ty = fun.signature.result;
        let mut capture_modes = BTreeMap::new();
        let mut capture_decls = BTreeMap::new();
        let mut invalid_captures = BTreeSet::new();
        for (storage, path) in fun
            .signature
            .obligations
            .state
            .iter()
            .filter(|clause| clause.kind == StateKind::Environment)
            .flat_map(|clause| &clause.bindings)
        {
            let mut capture_invalid = false;
            let mut is_value_binding = false;
            if let Some(def_id) = self.definition(path.span)
                && let Some(ty) = self.program.bindings.get(&def_id)
            {
                is_value_binding = self.program.is_value(ty);
                if self.program.is_must_consume(ty) {
                    self.error(
                        Code::E0625,
                        path.span,
                        "named local function cannot capture a must-consume value",
                    );
                    capture_invalid = true;
                }
                if ty.contains_any_open_effect_callable() {
                    self.error(
                        Code::E0547,
                        path.span,
                        "named local function cannot capture an open-effect callable via '&up(...)'; pass it as a parameter, use a closure, or declare '<@E>'",
                    );
                    capture_invalid = true;
                }
            }
            if let Some(binding) = self.declaration(path.span) {
                let outer_slot = outer.slots.get(&binding);
                let is_draft =
                    outer_slot.is_some_and(|s| s.value.origins().any(|o| o.draft.is_some()));
                if is_draft {
                    if storage.variable {
                        self.error(
                            Code::E0510,
                            path.span,
                            "derive draft cannot be captured as 'var' via '&up(...)'",
                        );
                        capture_invalid = true;
                    } else if storage.mode == Mode::Shared {
                        self.error(
                            Code::E0528,
                            path.span,
                            "derive draft cannot be captured as '^mut' via '&up(...)'",
                        );
                        capture_invalid = true;
                    } else if !matches!(storage.mode, Mode::Mut | Mode::Ref) {
                        self.error(
                            Code::E0510,
                            path.span,
                            "derive draft must be captured as 'mut' or 'ref' via '&up(...)'",
                        );
                        capture_invalid = true;
                    }
                } else if !capture_invalid && let Some(outer_slot) = outer_slot {
                    if storage.variable {
                        if !outer_slot.variable {
                            self.error(
                                Code::E0510,
                                path.span,
                                "non-var outer binding cannot be captured as 'var' via '&up(...)'",
                            );
                            capture_invalid = true;
                        } else if storage.mode != outer_slot.mode {
                            self.error(
                                Code::E0510,
                                path.span,
                                "var capture in '&up(...)' must match outer binding mode",
                            );
                            capture_invalid = true;
                        }
                    } else {
                        match storage.mode {
                            Mode::Shared => {
                                if !outer_slot.value.writers() {
                                    self.error(
                                        Code::E0520,
                                        path.span,
                                        "read-only outer binding cannot be captured as '^mut' via '&up(...)'",
                                    );
                                    capture_invalid = true;
                                } else if outer_slot
                                    .value
                                    .roots
                                    .iter()
                                    .any(|o| o.call_scoped_access && o.mode.writes())
                                {
                                    self.error(
                                        Code::E0528,
                                        path.span,
                                        "call-scoped mutable binding cannot be captured as '^mut' via '&up(...)'",
                                    );
                                    capture_invalid = true;
                                }
                            }
                            Mode::Mut => {
                                if !outer_slot.value.writers() {
                                    self.error(
                                        Code::E0520,
                                        path.span,
                                        "read-only outer binding cannot be captured as 'mut' via '&up(...)'",
                                    );
                                    capture_invalid = true;
                                } else if outer_slot.mode == Mode::Shared {
                                    self.error(
                                        Code::E0510,
                                        path.span,
                                        "shared outer binding must be captured as '^mut' or 'ref' via '&up(...)'",
                                    );
                                    capture_invalid = true;
                                }
                            }
                            Mode::Ref if is_value_binding => {
                                self.error(
                                    Code::E0510,
                                    path.span,
                                    "value-type binding cannot be captured as 'ref' via '&up(...)'",
                                );
                                capture_invalid = true;
                            }
                            Mode::Plain if outer_slot.mode != Mode::Plain => {
                                self.error(
                                    Code::E0510,
                                    path.span,
                                    "live binding in '&up(...)' requires an explicit access mode ('ref', 'mut', or '^mut')",
                                );
                                capture_invalid = true;
                            }
                            _ => {}
                        }
                    }
                }
                if capture_invalid {
                    invalid_captures.insert(binding);
                }
                capture_modes.insert(binding, storage.mode);
                capture_decls.insert(binding, (storage.variable, storage.mode));
            }
        }
        let captures: BTreeSet<_> = capture_modes.keys().copied().collect();
        ctx.capture_modes = Some(capture_modes);
        let mut ledger = Box::new(outer.clone());
        for (&binding, &(decl_var, decl_mode)) in &capture_decls {
            if invalid_captures.contains(&binding) {
                continue;
            }
            let Some(slot) = ledger.slots.get_mut(&binding) else {
                continue;
            };
            slot.variable = decl_var;
            match decl_mode {
                Mode::Ref => {
                    slot.mode = Mode::Ref;
                    slot.value.requires_new = false;
                    slot.value.transform(&mut |origin| {
                        if origin.mode.writes() {
                            origin.fix_mode(Access::Ref);
                        }
                        origin.new = false;
                    });
                }
                Mode::Mut => {
                    slot.mode = Mode::Mut;
                    for root in &mut slot.value.roots {
                        if root.mode.writes() {
                            root.call_scoped_access = true;
                        }
                    }
                }
                Mode::Shared => {
                    slot.mode = Mode::Shared;
                    for root in &mut slot.value.roots {
                        if root.mode.writes() {
                            root.fix_mode(Access::Shared);
                        }
                    }
                }
                Mode::Plain => {
                    slot.mode = Mode::Plain;
                }
                _ => {}
            }
        }
        ledger.enter_capture_storage(ctx.owner, &ctx.formals, |binding| {
            captures.contains(&binding)
        });
        ledger.clear_result_obligations();
        ledger.clear_linear_obligations();
        ledger.clear_array_extents();
        ledger.inspected.clear();
        ledger.reset_revocations();
        ledger.no_continuation = false;
        ledger.holds.clear();
        let body_span = self.ast(ctx.file).expr(body).span;
        for (ast_param, param) in fun.signature.params.iter().zip(&callable.parameters) {
            let span = ast_param.name.as_ref().map_or(ctx.owner, |name| name.span);
            self.binding_scopes.insert(span, ctx.scope);
            let param_via = param.is_via_like();
            if param_via {
                ctx.via.insert(span);
            }
            if param
                .ty
                .any_nested_callable(&|c| c.result_mode == Mode::Via)
            {
                ctx.via_callback_formals.insert(span);
            }
            if param.mode == Mode::Via
                && (self.program.is_writable(&param.ty) == Some(false)
                    || self.program.is_linear_root(&param.ty))
            {
                self.error(
                    Code::E0550,
                    span,
                    "via is invalid on a non-writable or linear parameter",
                );
            }
            if param.mode == Mode::Via || param.ty.has_via_members() {
                let used = ast_param
                    .name
                    .as_ref()
                    .filter(|name| name.value != "_")
                    .and_then(|name| self.definition(name.span))
                    .is_some_and(|def_id| {
                        self.program
                            .hir
                            .references_within(body_span)
                            .any(|(_, id)| id == def_id)
                    });
                if !used {
                    self.error(Code::E0550, span, "via is redundant on an unused parameter");
                }
            }
            let is_linear_root = self.program.is_linear_root(&param.ty);
            if param.mode == Mode::New
                && (self.program.is_writable(&param.ty) == Some(false) || is_linear_root)
            {
                self.error(
                    if is_linear_root {
                        Code::E0553
                    } else {
                        Code::E0401
                    },
                    span,
                    "new parameter requires a non-linear writable type",
                );
            }
            if param.mode == Mode::New {
                ctx.new_formals.insert(span);
            }
            let is_region_token = matches!(
                param.ty.erased_base(),
                Ty::Adt(adt) if self.program.hir.is_sys_region_token(adt.definition)
            );
            let effective_param_mode = if param_via { Mode::Via } else { param.mode };
            let mut value = if self.program.is_value(&param.ty)
                && !self.program.is_must_consume(&param.ty)
                && !is_region_token
            {
                Datum::default()
            } else {
                let alloc_reg = if is_region_token {
                    AllocRegion::StaticOrGc
                } else {
                    AllocRegion::CallerAlloc
                };
                let mut datum = Datum::source_in(
                    span,
                    Access::from_mode(effective_param_mode),
                    effective_param_mode == Mode::New,
                    alloc_reg,
                );
                if effective_param_mode == Mode::New {
                    datum.requires_new = false;
                }
                datum
            };
            value.transform(&mut |origin| {
                origin.dependencies.insert(span.into());
                origin.enter_formal(ctx.owner, effective_param_mode);
            });
            value = results::receive_results(
                self.program,
                self.hir_scope(&ctx),
                &mut ledger,
                &param.ty,
                value,
                span,
            );
            if matches!(effective_param_mode, Mode::Plain | Mode::New)
                && self.program.is_must_consume(&param.ty)
            {
                ledger.record_linear(
                    &mut value,
                    span,
                    matches!(param.ty, Ty::Array(_) | Ty::Map(..) | Ty::Set(_)),
                );
            }
            ledger.slots.insert(
                span,
                Slot {
                    decl: span,
                    variable: false,
                    mode: effective_param_mode,
                    value,
                },
            );
            if param.mode == Mode::Mut {
                self.requirement(
                    &ctx,
                    span,
                    Obligation::Write(span),
                    "mut parameter requires reachable write or forwarding",
                );
            }
            if param.mode == Mode::Shared {
                self.requirement(
                    &ctx,
                    span,
                    Obligation::Retain(span),
                    "shared parameter must be retained",
                );
            }
            if param.mode == Mode::Via
                && let Some(param_def) = self.definition(span)
                && self
                    .program
                    .proofs
                    .via_non_shared_required
                    .get(&id)
                    .is_some_and(|set| set.contains(&param_def))
            {
                self.mode_constraints.push(domains::ModeConstraint {
                    owner: ctx.owner,
                    conditions: Vec::new(),
                    test: domains::ModeTest::NonShared(
                        BTreeSet::from([crate::ModeExpression::Axis(Region::root(span))]),
                        Code::E0520,
                    ),
                    span,
                    message: "via parameter whose length is proved across an open call cannot accept ^mut",
                    secondary: None,
                    help: None,
                });
            }
        }
        let member_axes = member_axes(callable, &ctx.formals);
        self.register_member_axes(&member_axes);
        ctx.member_via = !member_axes.is_empty();
        for clause in &fun.signature.obligations.state {
            if clause.kind == StateKind::Environment && clause.bindings.is_empty() {
                self.error(
                    Code::E0538,
                    clause.span,
                    "named state groups require source bindings",
                );
            }
        }
        for &helper in &fun.helpers {
            self.statement(&mut ctx, &mut ledger, helper, false);
        }
        let prior_slots = ctx.caller_slots.clone();
        let prior_holds = ledger.holds.len();
        let mut value = self.eval_exit_expr(
            &mut ctx,
            &mut ledger,
            body,
            ExitContext {
                prior_slots: &prior_slots,
                prior_holds,
                prior_defers: 0,
                exiting_function: true,
                tail_return: true,
                in_tail_branch: false,
            },
        );
        let body_span = self.ast(ctx.file).expr(body).span;
        if ctx.reachable && !ledger.no_continuation && self.ty(body_span) != &Ty::Never {
            self.run_defers_with_escaping(&mut ctx, &mut ledger, 0, &[&value]);
            self.check_live(
                &ctx,
                &ledger,
                &value,
                body_span,
                "returned value was consumed by defer",
            );
            ledger.holds.truncate(prior_holds);
            self.try_promote_exit_new(&ctx, &ledger, &mut value, &prior_slots, prior_holds, true);
            self.returned(&mut ctx, &mut ledger, value, body_span);
            self.check_results(&ledger, &BTreeSet::new());
            self.check_linear(&ledger, &BTreeSet::new());
        }
        let mut region_to_return_set = BTreeSet::new();
        let mut returns_caller_alloc = false;
        for value in &ctx.return_values {
            for origin in value.origins() {
                if origin.alloc_region == AllocRegion::CallerAlloc {
                    returns_caller_alloc = true;
                }
                if let Some(formal) = ctx
                    .formals
                    .iter()
                    .position(|param| *param == Some(origin.region.source))
                {
                    region_to_return_set.insert(formal);
                }
            }
        }
        let region_to_return: Vec<usize> = region_to_return_set.into_iter().collect();
        let mut return_sources = BTreeSet::new();
        for value in &ctx.return_values {
            value.visit_origins(&mut Vec::new(), &mut |result_path, origin| {
                let Some(formal) = ctx
                    .formals
                    .iter()
                    .position(|param| *param == Some(origin.region.source))
                else {
                    return;
                };
                let access = if result_path.is_empty() {
                    match ctx.expected {
                        Mode::Ref | Mode::Shared => Access::from_mode(ctx.expected),
                        Mode::Via => origin.mode,
                        _ => return,
                    }
                } else if !origin.new {
                    origin.mode
                } else {
                    return;
                };
                return_sources.insert(ReturnSource {
                    formal,
                    source_path: origin.region.selection.clone(),
                    result_path: result_path.to_vec(),
                    access,
                });
            });
        }
        if ctx.runtime && ctx.expected != Mode::Via && !ctx.return_values.is_empty() {
            let excess = ctx.declared_contained.iter().any(|&(mode, source)| {
                mode == Access::Immutable
                    || ctx
                        .formals
                        .iter()
                        .position(|decl| *decl == Some(source))
                        .is_none_or(|index| {
                            !return_sources.iter().any(|entry| {
                                entry.formal == index
                                    && entry.access == mode
                                    && !entry.result_path.is_empty()
                            })
                        })
            });
            if excess {
                self.error(
                    Code::E0529,
                    ctx.owner,
                    "unused or immutable-only contained return source",
                );
            }
        }
        if ctx.runtime
            && ctx.expected == Mode::Via
            && !ctx.returns.is_empty()
            && !ctx.return_values.is_empty()
        {
            let mut used_via = BTreeSet::new();
            for value in &ctx.return_values {
                used_via.extend(self.collect_via_return_sources(&ctx, value));
            }
            if ctx.returns.iter().any(|src| !used_via.contains(src)) {
                self.error(
                    Code::E0529,
                    ctx.owner,
                    "unused return source in '-> via(...)'",
                );
            }
        }
        let exits = self.storage_exits.remove(&ctx.owner).unwrap_or_default();
        let storage::StorageExit {
            mut updates,
            flow: mut storage_flow,
        } = storage::StorageExit::join(&exits);
        if storage_flow
            .as_ref()
            .is_some_and(|flow| flow.is_redundant(&ctx.return_values, &updates))
        {
            storage_flow = None;
        }
        let returned_new = !ctx.return_values.is_empty()
            && ctx.return_values.iter().all(|value| value.requires_new);
        if ctx.runtime
            && ctx.expected == Mode::Plain
            && !self.program.is_linear_root(&callable.result)
            && !ctx.return_values.is_empty()
            && ctx
                .return_values
                .iter()
                .all(|value| value.requires_new || value.trivially_fresh)
            && ctx.return_values.iter().any(|value| value.requires_new)
        {
            self.error(
                Code::E0510,
                ctx.owner,
                "fresh writable return must declare -> new",
            );
        }
        let all_value_params = callable
            .parameters
            .iter()
            .all(|p| p.mode == Mode::Plain && self.program.is_value(&p.ty));
        let mut update_regions: BTreeSet<Region> = updates
            .values()
            .flat_map(|u| {
                u.value
                    .origins()
                    .filter(|o| o.mode.writes())
                    .map(|o| o.region.allocation_root())
            })
            .chain(
                storage_flow
                    .iter()
                    .flat_map(StorageFlow::values)
                    .flat_map(|v| {
                        v.origins()
                            .filter(|o| o.mode.writes())
                            .map(|o| o.region.allocation_root())
                    }),
            )
            .collect();
        let is_external = |source: Span| {
            ctx.formals.contains(&Some(source))
                || ctx.caller_slots.contains(&source)
                || captures.contains(&source)
        };
        if ctx.expected == Mode::New
            && returned_new
            && return_sources.is_empty()
            && ctx.via.is_empty()
            && member_axes.is_empty()
            && captures.is_empty()
            && ctx.return_values.iter().all(|d| {
                d.members.values().all(|m| m.results().is_empty())
                    && d.is_compactable_fresh_return(all_value_params, is_external)
            })
            && ctx.return_values.iter().all(|d| {
                d.origins().all(|o| {
                    !o.mode.writes() || !update_regions.contains(&o.region.allocation_root())
                })
            })
        {
            let root_access = ctx
                .return_values
                .iter()
                .flat_map(|v| v.roots.iter().map(|r| r.mode))
                .max()
                .unwrap_or(Access::Immutable);
            if ctx
                .return_values
                .iter()
                .all(|d| d.is_pure_fresh_return(all_value_params, is_external))
            {
                let reg = if returns_caller_alloc {
                    AllocRegion::CallerAlloc
                } else {
                    AllocRegion::StaticOrGc
                };
                ctx.return_values = vec![Datum::source_in(ctx.owner, root_access, true, reg)];
            } else if ctx.return_values.len() > 1
                || ctx.return_values.iter().all(|d| {
                    d.members.is_empty()
                        || d.size() > 8
                        || d.members.values().all(|m| {
                            (m.roots.is_empty() && m.members.is_empty())
                                || m.origins().any(|o| !o.new || o.opaque_new)
                        })
                })
            {
                let mut compact = Datum::opaque_new(ctx.owner);
                for root in &mut compact.roots {
                    root.mode = root_access;
                    if returns_caller_alloc {
                        root.alloc_region = AllocRegion::CallerAlloc;
                    }
                }
                let idx0 = Coordinate::Index("0".into());
                let sum_variants = match callable.result.base_ty() {
                    Ty::Adt(adt) if adt.kind == lang_ty::AdtKind::Sum => {
                        self.program.sum_variants_instantiated(adt)
                    }
                    _ => None,
                };
                if let Some(variants) = sum_variants {
                    let any_fresh_payload = ctx
                        .return_values
                        .iter()
                        .any(|d| d.members.get(&idx0).is_some_and(|m| m.requires_new));
                    let all_payloads_fresh_or_non_writable = ctx.return_values.iter().all(|d| {
                        let Some(m) = d.members.get(&idx0) else {
                            return true;
                        };
                        if m.requires_new
                            || m.trivially_fresh
                            || (m.roots.is_empty() && m.members.is_empty())
                        {
                            return true;
                        }
                        d.known_variant().is_some_and(|vname| {
                            variants.iter().any(|(name, payload)| {
                                name == vname
                                    && payload.first().is_none_or(|ty| {
                                        self.program.is_writable(ty) == Some(false)
                                    })
                            })
                        })
                    });
                    if any_fresh_payload && all_payloads_fresh_or_non_writable {
                        let reg = if returns_caller_alloc {
                            AllocRegion::CallerAlloc
                        } else {
                            AllocRegion::StaticOrGc
                        };
                        compact = Datum::source_in(ctx.owner, root_access, true, reg);
                        let mut payload = Datum::opaque_new(ctx.owner);
                        for root in &mut payload.roots {
                            root.mode = Access::Mut;
                            root.alloc_region = reg;
                        }
                        compact.members.insert(idx0, payload);
                    }
                }
                ctx.return_values = vec![compact];
            }
        }
        if storage_flow.is_none() {
            for ret in &mut ctx.return_values {
                ret.compact_immutable_subtrees(is_external);
            }
        }
        if storage_flow.is_none() && !updates.is_empty() {
            let return_regions: BTreeSet<Region> = ctx
                .return_values
                .iter()
                .flat_map(|d| {
                    d.origins()
                        .filter(|o| o.mode.writes())
                        .map(|o| o.region.allocation_root())
                })
                .collect();
            let mut region_counts: BTreeMap<Region, usize> = BTreeMap::new();
            for update in updates.values() {
                let mut seen_here = BTreeSet::new();
                for o in update.value.origins().filter(|o| o.mode.writes()) {
                    let root = o.region.allocation_root();
                    if seen_here.insert(root.clone()) {
                        *region_counts.entry(root).or_default() += 1;
                    }
                }
            }
            for update in updates.values_mut() {
                update.value.compact_immutable_subtrees(is_external);
                if update.value.size() > 16
                    && update.value.results().is_empty()
                    && update.value.is_pure_fresh_update(is_external)
                    && update.value.origins().all(|o| {
                        if !o.mode.writes() {
                            return true;
                        }
                        let root = o.region.allocation_root();
                        !return_regions.contains(&root)
                            && region_counts.get(&root).copied().unwrap_or(0) <= 1
                    })
                {
                    let root_access = update
                        .value
                        .roots
                        .iter()
                        .map(|r| r.mode)
                        .max()
                        .unwrap_or(Access::Immutable);
                    let pubs = std::mem::take(&mut update.value.publications);
                    let mut compact = Datum::source(ctx.owner, root_access, true);
                    compact.publications = pubs;
                    update.value = compact;
                }
            }
            update_regions.clear();
        }
        let return_count = ctx
            .return_values
            .iter()
            .filter(|value| {
                ctx.expected != Mode::Plain
                    || !value.results().is_empty()
                    || value.has_array_layout()
            })
            .count();
        let mut capture_spans = captures.clone();
        capture_spans.extend(&ctx.caller_slots);
        capture_spans.extend(&ctx.caller_sources);
        calls::seal_call_allocations(
            &mut self.callback_results,
            ctx.return_values
                .iter_mut()
                .filter(|value| {
                    ctx.expected != Mode::Plain
                        || !value.results().is_empty()
                        || value.has_array_layout()
                })
                .chain(updates.values_mut().map(|update| &mut update.value))
                .chain(storage_flow.iter_mut().flat_map(StorageFlow::values_mut)),
            body_span,
            &ctx.formals,
            return_count,
            &capture_spans,
        );
        let (has_holes, has_pruned_meta) = self.scan_body_flags(ctx.file, body);
        let has_pruned_meta = has_pruned_meta || !ctx.runtime;
        let outer_slots = outer
            .slots
            .iter()
            .map(|(&decl, slot)| {
                let def_ty = self
                    .definition(decl)
                    .and_then(|def_id| self.program.bindings.get(&def_id));
                let live = slot.variable
                    || slot.mode != Mode::Plain
                    || def_ty.is_some_and(|ty| {
                        self.program.is_must_consume(ty) || ty.contains_any_open_effect_callable()
                    })
                    || slot.value.contains_live_callable_environment()
                    || !slot.value.all_linear().is_empty()
                    || slot.value.latent_open_effect
                    || slot.value.latent_direct_open_effect
                    || !slot.value.latent_effect_vars.is_empty()
                    || !slot.value.latent_direct_effect_vars.is_empty()
                    || slot
                        .value
                        .origins()
                        .any(|o| o.mode != Access::Immutable || o.draft.is_some());
                let draft_source = slot.value.origins().find_map(|o| o.draft);
                (
                    decl,
                    OuterSlotInfo {
                        mode: slot.mode,
                        live,
                        draft_source,
                    },
                )
            })
            .collect();
        self.functions.push(DefinitionCheck {
            owner: ctx.owner,
            id,
            formals: ctx.formals,
            declared: (**callable).clone(),
            via: ctx.via,
            member_axes,
            return_sources: return_sources.into_iter().collect(),
            region_to_return,
            returns_caller_alloc,
            returned_new,
            returns: ctx.return_values,
            updates,
            storage_flow,
            normal_exit: !exits.is_empty() || (has_holes && callable.result != Ty::Never),
            capture_names: captures,
            capture_decls,
            invalid_captures,
            outer_slots,
            is_meta: fun.is_meta,
            has_holes,
            has_pruned_meta,
        });
    }

    pub(in crate::check) fn check_return_static_proof_liveness(
        &mut self,
        ctx: &Context,
        ledger: &Ledger,
        return_ty: lang_syntax::syntax::TypeId,
    ) {
        if !ctx.runtime || ctx.probing_defer || !ctx.reachable {
            return;
        }
        let ast = self.ast(ctx.file);
        let mut guards: Vec<lang_syntax::syntax::Path> = ast
            .refined_named_guards(return_ty)
            .into_iter()
            .cloned()
            .collect();
        let peeled = lang_hir::Program::peel_refined_ty(ast, return_ty);
        match &ast.ty(peeled).value {
            lang_syntax::syntax::Type::Option(inner) => {
                guards.extend(ast.refined_named_guards(*inner).into_iter().cloned());
            }
            lang_syntax::syntax::Type::Result(ok, err) => {
                guards.extend(ast.refined_named_guards(*ok).into_iter().cloned());
                guards.extend(ast.refined_named_guards(*err).into_iter().cloned());
            }
            _ => {}
        }
        for guard in &guards {
            if self.program.hir.resolve_static_proof_guard(guard).is_none() {
                continue;
            }
            for (ref_span, def_id) in self.program.hir.references_within(guard.span) {
                let def = self.program.hir.definition(def_id);
                if def.kind == lang_hir::DefinitionKind::Local
                    && let Some(slot) = ledger.slots.get(&def.name.span)
                {
                    let slot_val = slot.value.clone();
                    self.check_live(
                        ctx,
                        ledger,
                        &slot_val,
                        ref_span,
                        "static return proof references a consumed parameter",
                    );
                }
            }
        }
    }

    pub(in crate::check) fn collect_via_return_sources(
        &self,
        ctx: &Context,
        datum: &Datum,
    ) -> BTreeSet<Span> {
        let mut out = BTreeSet::new();
        datum.visit_origins(&mut Vec::new(), &mut |result_path, origin| {
            if let Some(cb) = &origin.callback_result {
                if let Some(record) = self.callback_results.get(cb.template) {
                    for r in record.receiver.origins() {
                        if ctx.formals.contains(&Some(r.region.source)) {
                            out.insert(r.region.source);
                        }
                    }
                }
            } else if !origin.new && ctx.formals.contains(&Some(origin.region.source)) {
                let is_via_source = origin.forwarded_mode().is_some()
                    || ctx.via.contains(&origin.region.source)
                    || ctx.via_callback_formals.contains(&origin.region.source);
                let is_live_root = result_path.is_empty() && origin.mode != Access::Immutable;
                if is_via_source || is_live_root {
                    out.insert(origin.region.source);
                }
            }
        });
        out
    }

    pub(in crate::check) fn declared_sources(&self, signature: &Signature) -> Vec<(Access, Span)> {
        signature
            .result_contained
            .iter()
            .filter_map(|(storage, path)| {
                self.declaration(path.span)
                    .map(|span| (Access::from_mode(storage.mode), span))
            })
            .collect()
    }
}
