use super::*;

pub(super) struct FixClosure<'a> {
    pub(super) rules: &'a [Rule<Fact>],
    pub(super) facts: &'a BTreeSet<Fact>,
    pub(super) derived_by: &'a BTreeMap<Fact, usize>,
}

impl Analyzer<'_> {
    pub(super) fn function(&mut self, fun: &Function, outer: &Ledger) {
        let Some(id) = self.definition(fun.name.span) else {
            return;
        };
        if self.done.contains(&id) {
            return;
        }
        let Some(callable) = self.program.callables.get(&id) else {
            return;
        };
        let Some(body) = fun.body else {
            return;
        };
        let mut ctx = Box::new(Context::new(fun.name.span));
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
        ctx.set_caller_storage(outer);
        ctx.runtime = !fun.is_meta;
        ctx.expected = fun.signature.result_mode;
        ctx.formals = fun
            .signature
            .params
            .iter()
            .map(|p| p.name.as_ref().map(|name| name.span))
            .collect();
        ctx.plain_formals = fun
            .signature
            .params
            .iter()
            .filter(|p| p.mode == Mode::Plain)
            .filter_map(|p| p.name.as_ref().map(|name| name.span))
            .collect();
        ctx.returns = fun
            .signature
            .result_sources
            .iter()
            .filter_map(|name| self.declaration(name.span))
            .collect();
        ctx.declared_contained = self.declared_sources(&fun.signature);
        ctx.return_guards = fun.signature.guards.clone();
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
            if param.mode == Mode::Via {
                ctx.via.insert(span);
                if self.program.is_value(&param.ty)
                    || self.program.is_linear_root(&param.ty)
                    || self.program.is_let_type(&param.ty)
                {
                    self.error(
                        Code::E0550,
                        span,
                        "via is invalid on a value-type, linear, or let type parameter",
                    );
                }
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
            if param.mode == Mode::New
                && (self.program.is_value(&param.ty)
                    || self.program.is_linear_root(&param.ty)
                    || self.program.is_let_type(&param.ty))
            {
                self.error(
                    Code::E0411,
                    span,
                    "new parameter requires a non-linear shared object",
                );
            }
            if param.mode == Mode::New {
                ctx.new_formals.insert(span);
            }
            let mut value =
                if self.program.is_value(&param.ty) && !self.program.is_must_consume(&param.ty) {
                    Datum::default()
                } else {
                    let mut datum =
                        Datum::source(span, Access::from_mode(param.mode), param.mode == Mode::New);
                    if param.mode == Mode::New {
                        datum.requires_new = false;
                    }
                    datum
                };
            value.transform(&mut |origin| {
                origin.dependencies.insert(span.into());
                origin.enter_formal(ctx.owner, param.mode);
            });
            value = results::receive_results(
                self.program,
                self.hir_scope(&ctx),
                &mut ledger,
                &param.ty,
                value,
                span,
            );
            if matches!(param.mode, Mode::Plain | Mode::New)
                && self.program.is_must_consume(&param.ty)
            {
                ledger.record_linear(
                    &mut value,
                    span,
                    matches!(param.ty, Ty::Array(_) | Ty::Map(..)),
                );
            }
            ledger.slots.insert(
                span,
                Slot {
                    decl: span,
                    variable: false,
                    mode: param.mode,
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
            if matches!(clause.kind, StateKind::Environment | StateKind::Return)
                && clause.bindings.is_empty()
            {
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
            },
        );
        let body_span = self.ast(ctx.file).expr(body).span;
        if ctx.reachable && !ledger.no_continuation && self.ty(body_span) != &Ty::Never {
            self.run_defers(&mut ctx, &mut ledger, 0);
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
                        Mode::Infer => origin.mode,
                        _ => return,
                    }
                } else if !origin.new && ctx.expected != Mode::Plain {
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
        if ctx.runtime && ctx.expected != Mode::Infer && !ctx.return_values.is_empty() {
            let excess = ctx.declared_contained.iter().any(|&(mode, source)| {
                ctx.formals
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
                self.error(Code::E0529, ctx.owner, "unused contained return source");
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
                ctx.return_values = vec![Datum::source(ctx.owner, root_access, true)];
            } else if ctx.return_values.len() > 1
                || ctx.return_values.iter().all(|d| {
                    d.members.is_empty()
                        || d.size() > 8
                        || d.members
                            .values()
                            .all(|m| m.origins().any(|o| !o.new || o.opaque_new))
                })
            {
                let mut compact = Datum::opaque_new(ctx.owner);
                for root in &mut compact.roots {
                    root.mode = root_access;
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
            returned_new,
            returns: ctx.return_values,
            updates,
            storage_flow,
            normal_exit: !exits.is_empty(),
            capture_names: captures,
            capture_decls,
            invalid_captures,
            outer_slots,
            is_meta: fun.is_meta,
            has_holes,
            has_pruned_meta,
        });
    }

    pub(super) fn check_return_static_proof_liveness(
        &mut self,
        ctx: &Context,
        ledger: &Ledger,
        guards: &[lang_syntax::syntax::Path],
    ) {
        if !ctx.runtime || ctx.probing_defer || !ctx.reachable {
            return;
        }
        for guard in guards {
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

    pub(super) fn declared_sources(&self, signature: &Signature) -> Vec<(Access, Span)> {
        signature
            .obligations
            .state
            .iter()
            .filter(|clause| clause.kind == StateKind::Return)
            .flat_map(|clause| &clause.bindings)
            .filter_map(|(storage, path)| {
                self.declaration(path.span)
                    .map(|span| (Access::from_mode(storage.mode), span))
            })
            .collect()
    }

    pub(super) fn finish_function(
        &mut self,
        facts: &BTreeSet<Fact>,
        fun: &DefinitionCheck,
    ) -> Summary {
        let mut summary = Summary {
            return_sources: fun.return_sources.clone(),
            return_allocations: Datum::return_allocations(&fun.returns),
            constructs: fun.returned_new,
            nonreturning: !fun.normal_exit,
            invocations: self
                .invocation_summaries
                .remove(&fun.owner)
                .into_iter()
                .flatten()
                .collect(),
            mode_calls: self
                .mode_call_summaries
                .remove(&fun.owner)
                .into_iter()
                .flatten()
                .collect(),
            callback_returns: fun
                .returns
                .iter()
                .flat_map(|value| self.callback_return_contracts(&fun.formals, value))
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect(),
            storage_updates: self.storage_contracts(fun),
            snapshot_inputs: self.snapshots.inputs(fun.owner, &fun.formals),
            ..Summary::default()
        };
        self.publish_snapshot_contract(fun, &mut summary);
        let mut up = BTreeSet::new();
        let mut used_effect_vars = BTreeSet::new();
        let mut used_open_effect = false;
        let mut used_direct_open_effect = false;
        for fact in facts.iter().filter(|fact| fact.owner == fun.owner) {
            match &fact.obligation {
                Obligation::Write(span) => {
                    if let Some(param) = fun.formals.iter().position(|decl| *decl == Some(*span))
                        && fun
                            .declared
                            .parameters
                            .get(param)
                            .is_some_and(|formal| formal.mode != Mode::New)
                    {
                        summary.writes.push(param);
                    }
                }
                Obligation::WriteExisting(span) => {
                    if let Some(param) = fun.formals.iter().position(|decl| *decl == Some(*span)) {
                        summary.writes.push(param);
                    }
                }
                Obligation::Share(span) | Obligation::StoreShare(span) => {
                    if let Some(param) = fun.formals.iter().position(|decl| *decl == Some(*span)) {
                        summary.retained.push(param);
                        if matches!(fact.obligation, Obligation::Share(_)) {
                            summary.independent_retention.push(param);
                        }
                    }
                }
                Obligation::ReadUp(span) => {
                    if fun.outer_slots.get(span).is_none_or(|info| info.live) {
                        up.insert(*span);
                    }
                }
                Obligation::Invoke(span) => {
                    if let Some(formal) = fun.formals.iter().position(|decl| *decl == Some(*span)) {
                        summary.invoked.push(formal);
                    }
                }
                Obligation::EffectVar(var) => {
                    used_effect_vars.insert(*var);
                }
                Obligation::OpenEffect => {
                    used_open_effect = true;
                }
                Obligation::DirectOpenEffect => {
                    used_direct_open_effect = true;
                }
                Obligation::Effect(effect) => {
                    self.record_effect_use(fun, &mut summary, effect, None);
                }
                Obligation::Operation(operation) => {
                    self.record_effect_use(
                        fun,
                        &mut summary,
                        &operation.effect,
                        Some(operation.id),
                    );
                }
                Obligation::Capture => summary.captures = true,
                _ => {}
            }
        }
        summary.writes.sort_unstable();
        summary.writes.dedup();
        summary.retained.sort_unstable();
        summary.retained.dedup();
        summary.independent_retention.sort_unstable();
        summary.invoked.sort_unstable();
        summary.effects.sort();
        summary.effects.dedup();
        summary.effect_uses.sort_unstable();
        summary.effect_uses.dedup();
        summary.normalize_invocations();
        let name = fun.owner;
        let sig = &fun.declared;
        let exercised = |slots: &[usize]| {
            slots.iter().any(|&i| {
                fun.formals
                    .get(i)
                    .and_then(|decl| *decl)
                    .is_some_and(|span| !fun.via.contains(&span))
            })
        };
        let fn_syntax = self.function_syntax(fun.id);
        for (state, actual, ast_kind) in [
            (
                ty::StateClause::Share,
                exercised(&summary.retained),
                StateKind::Share,
            ),
            (
                ty::StateClause::Capture,
                summary.captures,
                StateKind::Capture,
            ),
        ] {
            let declared = sig.state.contains(&state);
            if actual && !declared {
                let mut diag =
                    Diagnostic::error(Code::E0510, name, format!("missing &{state} obligation"));
                if state == ty::StateClause::Share {
                    for &slot_idx in &summary.retained {
                        if let Some(Some(param_span)) = fun.formals.get(slot_idx)
                            && !fun.via.contains(param_span)
                            && *param_span != name
                        {
                            diag = diag.with_label(
                                *param_span,
                                "shared '^mut' parameter retained by this function",
                            );
                        }
                    }
                }
                diag = diag.with_help(format!(
                    "add '&{state}' to the signature (or run `ril fix --signatures`)"
                ));
                self.diagnostics.push(diag);
            } else if !actual && declared && fun.via.is_empty() {
                let mut diag =
                    Diagnostic::error(Code::E0529, name, format!("unused &{state} obligation"));
                if let Some(syntax) = fn_syntax
                    && let Some(clause) = syntax
                        .signature
                        .obligations
                        .state
                        .iter()
                        .find(|c| c.kind == ast_kind)
                    && clause.span != name
                {
                    diag = diag.with_label(clause.span, "unused state clause declared here");
                }
                diag = diag.with_help(format!("remove '&{state}' from the signature"));
                self.diagnostics.push(diag);
            }
        }
        for effect in &summary.effects {
            if !sig
                .effects
                .iter()
                .any(|declared| self.program.effect_covers(declared, effect))
            {
                self.error(Code::E0612, name, format!("unhandled @{effect}"));
            }
        }
        for effect in &sig.effects {
            if !summary
                .effects
                .iter()
                .any(|actual| self.program.effect_covers(effect, actual))
            {
                self.error(
                    Code::E0626,
                    name,
                    format!("declared @{effect} is never exercised"),
                );
            }
        }
        for &var in &used_effect_vars {
            if !sig.effect_vars.contains(&var) {
                let var_name = &self.program.hir.definition(var).name.value;
                self.error(Code::E0612, name, format!("unhandled @{var_name}"));
            }
        }
        for &var in &sig.effect_vars {
            if !used_effect_vars.contains(&var) {
                let var_name = &self.program.hir.definition(var).name.value;
                self.error(
                    Code::E0626,
                    name,
                    format!("declared @{var_name} is never exercised"),
                );
            }
        }
        let has_unrestricted_open_param = sig.has_unrestricted_open_effect_param();
        let has_direct_open_param = sig.has_direct_open_effect_param();
        if used_open_effect && !has_unrestricted_open_param {
            if has_direct_open_param {
                self.error(
                    Code::E0616,
                    name,
                    "open '@' callback may perform ctl and cannot be covered by '@fn'",
                );
            } else {
                self.error(
                    Code::E0612,
                    name,
                    "unhandled open-effect callback invocation",
                );
            }
        }
        if used_direct_open_effect && !has_unrestricted_open_param && !has_direct_open_param {
            self.error(
                Code::E0612,
                name,
                "unhandled direct open-effect callback invocation",
            );
        }
        let missing_up: Vec<Span> = up.difference(&fun.capture_names).copied().collect();
        let (up_replaced, up_written, up_shared) =
            if !missing_up.is_empty() || !fun.capture_names.is_empty() {
                self.collect_up_usage(fun, facts)
            } else {
                (BTreeSet::new(), BTreeSet::new(), BTreeSet::new())
            };
        if !missing_up.is_empty() {
            let mut entries: Vec<String> = missing_up
                .iter()
                .filter_map(|&span| {
                    let binding_name = self.binding_name_for_span(span)?;
                    let (variable, mode) =
                        Self::infer_up_mode(fun, span, &up_replaced, &up_written, &up_shared);
                    Some(Self::format_up_entry(&binding_name, variable, mode))
                })
                .collect();
            entries.sort();
            entries.dedup();
            let message = if entries.is_empty() {
                "missing &up dependency".to_owned()
            } else {
                format!("missing &up({})", entries.join(", "))
            };
            let mut diag = Diagnostic::error(Code::E0510, name, &message);
            for &decl_span in &missing_up {
                if decl_span != name {
                    diag = diag.with_label(decl_span, "captured outer binding declared here");
                }
            }
            if !entries.is_empty() {
                diag = diag.with_help(format!(
                    "add '&up({})' to the signature",
                    entries.join(", ")
                ));
            }
            self.diagnostics.push(diag);
        }
        let unused_up: Vec<Span> = fun.capture_names.difference(&up).copied().collect();
        if !unused_up.is_empty() {
            let mut entries: Vec<String> = unused_up
                .iter()
                .filter_map(|&span| {
                    let binding_name = self.binding_name_for_span(span)?;
                    let (variable, mode) = fun
                        .capture_decls
                        .get(&span)
                        .copied()
                        .unwrap_or((false, Mode::Plain));
                    Some(Self::format_up_entry(&binding_name, variable, mode))
                })
                .collect();
            entries.sort();
            entries.dedup();
            let message = if entries.is_empty() {
                "unused &up dependency".to_owned()
            } else {
                format!("unused &up({})", entries.join(", "))
            };
            let mut diag = Diagnostic::error(Code::E0529, name, &message);
            if let Some(syntax) = fn_syntax
                && let Some(clause) = syntax
                    .signature
                    .obligations
                    .state
                    .iter()
                    .find(|c| c.kind == StateKind::Environment)
                && clause.span != name
            {
                diag = diag.with_label(clause.span, "declared in '&up(...)' here");
            }
            diag = diag.with_help("remove unused captures from '&up(...)'");
            self.diagnostics.push(diag);
        }
        for &span in up.intersection(&fun.capture_names) {
            if fun.invalid_captures.contains(&span) {
                continue;
            }
            let Some(&(decl_var, decl_mode)) = fun.capture_decls.get(&span) else {
                continue;
            };
            let Some(binding_name) = self.binding_name_for_span(span) else {
                continue;
            };
            if !decl_var && up_replaced.contains(&span) {
                let code = if decl_mode == Mode::Plain {
                    Code::E0501
                } else {
                    Code::E0502
                };
                self.error(
                    code,
                    name,
                    format!(
                        "captured binding '{binding_name}' cannot be reassigned without 'var' in '&up(...)'"
                    ),
                );
                continue;
            }
            if decl_mode == Mode::Ref && (up_written.contains(&span) || up_shared.contains(&span)) {
                self.error(
                    Code::E0520,
                    name,
                    format!("read-only '&up(ref {binding_name})' capture cannot be mutated"),
                );
                continue;
            }
            if decl_mode == Mode::Mut && up_shared.contains(&span) {
                self.error(
                    Code::E0528,
                    name,
                    format!(
                        "mutable '&up(mut {binding_name})' capture cannot be shared without '^mut'"
                    ),
                );
                continue;
            }
            let (need_var, need_mode) =
                Self::infer_up_mode(fun, span, &up_replaced, &up_written, &up_shared);
            let mode_rank = |m: Mode| match m {
                Mode::Plain => 0,
                Mode::Ref => 1,
                Mode::Mut => 2,
                Mode::Shared => 3,
                _ => 0,
            };
            if (decl_var && !need_var) || mode_rank(decl_mode) > mode_rank(need_mode) {
                let declared_text = Self::format_up_entry(&binding_name, decl_var, decl_mode);
                let needed_text = Self::format_up_entry(&binding_name, need_var, need_mode);
                let mut diag = Diagnostic::error(
                    Code::E0529,
                    name,
                    format!("excessive &up({declared_text}); use &up({needed_text})"),
                );
                if let Some(syntax) = fn_syntax
                    && let Some(clause) = syntax
                        .signature
                        .obligations
                        .state
                        .iter()
                        .find(|c| c.kind == StateKind::Environment)
                    && clause.span != name
                {
                    diag = diag.with_label(clause.span, "narrow this '&up(...)' capture mode");
                }
                self.diagnostics.push(diag);
            }
        }
        if let Some(syntax) = self.function_syntax(fun.id)
            && let Some(body) = syntax.body
            && !syntax.generics.is_empty()
        {
            let (drop_set, dup_set, suspend_set) =
                self.compute_generic_linearity(syntax, body, &summary);
            summary.forbids_linear_drop = drop_set;
            summary.forbids_linear_dup = dup_set;
            summary.forbids_linear_suspend = suspend_set;
        }
        summary
    }

    fn binding_name_for_span(&self, span: Span) -> Option<String> {
        let name = self
            .definition(span)
            .map(|id| self.program.hir.definition(id).name.value.clone())?;
        (!name.is_empty()).then_some(name)
    }

    fn collect_up_usage(
        &self,
        fun: &DefinitionCheck,
        facts: &BTreeSet<Fact>,
    ) -> (BTreeSet<Span>, BTreeSet<Span>, BTreeSet<Span>) {
        let mut up_replaced = BTreeSet::new();
        let mut up_written = BTreeSet::new();
        let mut up_shared = BTreeSet::new();
        for fact in facts.iter().filter(|f| f.owner == fun.owner) {
            match &fact.obligation {
                Obligation::Replace(span) => {
                    up_replaced.insert(*span);
                }
                Obligation::Write(span) | Obligation::WriteExisting(span) => {
                    up_written.insert(*span);
                }
                Obligation::Share(span)
                | Obligation::StoreShare(span)
                | Obligation::NeedsSharing(span) => {
                    up_shared.insert(*span);
                }
                _ => {}
            }
        }
        for (&decl, info) in &fun.outer_slots {
            if let Some(draft_span) = info.draft_source {
                if up_written.contains(&draft_span) {
                    up_written.insert(decl);
                }
                if up_shared.contains(&draft_span) {
                    up_shared.insert(decl);
                }
            }
        }
        (up_replaced, up_written, up_shared)
    }

    fn infer_up_mode(
        fun: &DefinitionCheck,
        span: Span,
        up_replaced: &BTreeSet<Span>,
        up_written: &BTreeSet<Span>,
        up_shared: &BTreeSet<Span>,
    ) -> (bool, Mode) {
        let outer_info = fun
            .outer_slots
            .get(&span)
            .copied()
            .unwrap_or(OuterSlotInfo {
                mode: Mode::Plain,
                live: true,
                draft_source: None,
            });
        let variable = up_replaced.contains(&span);
        let mode = if up_shared.contains(&span) {
            Mode::Shared
        } else if up_written.contains(&span) {
            if outer_info.mode == Mode::Shared {
                Mode::Shared
            } else {
                Mode::Mut
            }
        } else if variable {
            outer_info.mode
        } else if outer_info.mode != Mode::Plain {
            Mode::Ref
        } else {
            Mode::Plain
        };
        (variable, mode)
    }

    fn format_up_entry(name: &str, variable: bool, mode: Mode) -> String {
        let var_prefix = if variable { "var " } else { "" };
        let mode_prefix = match mode {
            Mode::Mut => "mut ",
            Mode::Shared => "^mut ",
            Mode::Ref => "ref ",
            _ => "",
        };
        format!("{var_prefix}{mode_prefix}{name}")
    }

    pub(super) fn storage_contracts(&self, fun: &DefinitionCheck) -> Vec<StorageUpdate> {
        self.describe_storage_updates(&fun.formals, &fun.updates)
    }

    pub(super) fn describe_storage_updates(
        &self,
        formals: &[Option<Span>],
        entries: &BTreeMap<Region, Replacement>,
    ) -> Vec<StorageUpdate> {
        let formal_index = |source| formals.iter().position(|formal| *formal == Some(source));
        let mut updates: Vec<_> = entries
            .iter()
            .filter_map(|(region, update)| {
                let formal = formal_index(region.source)?;
                let mut sources = BTreeSet::new();
                update
                    .value
                    .visit_origins(&mut Vec::new(), &mut |result_path, origin| {
                        if let Some(formal) = formal_index(origin.region.source) {
                            sources.insert(ReturnSource {
                                formal,
                                source_path: origin.region.selection.clone(),
                                result_path: result_path.to_vec(),
                                access: origin.mode,
                            });
                        }
                    });
                Some(StorageUpdate {
                    formal,
                    path: region.selection.clone(),
                    sources: sources.into_iter().collect(),
                    callback_returns: self.callback_return_contracts(formals, &update.value),
                    snapshot_projections: Vec::new(),
                    allocations: Datum::return_allocations(std::slice::from_ref(&update.value)),
                    definite: update.definite,
                    constructs: update.value.requires_new,
                })
            })
            .collect();
        updates.sort_unstable();
        updates
    }

    fn compute_generic_linearity(
        &self,
        fun: &Function,
        body: ExprId,
        summary: &Summary,
    ) -> (Vec<usize>, Vec<usize>, Vec<usize>) {
        let generic_index: BTreeMap<DefinitionId, usize> = fun
            .generics
            .iter()
            .enumerate()
            .filter_map(|(idx, g)| self.definition(g.name.span).map(|id| (id, idx)))
            .collect();
        if generic_index.is_empty() {
            return (Vec::new(), Vec::new(), Vec::new());
        }

        let mut walker = GenericLinearityWalker {
            analyzer: self,
            ast: self.ast(fun.name.span.file),
            generic_index: &generic_index,
            forbids_drop: BTreeSet::new(),
            forbids_dup: BTreeSet::new(),
            local_generics: BTreeMap::new(),
        };

        let mut param_defs: BTreeMap<DefinitionId, (Mode, BTreeSet<usize>)> = BTreeMap::new();
        for p in &fun.signature.params {
            if p.is_meta {
                continue;
            }
            if let Some(name) = &p.name
                && let Some(def_id) = self.definition(name.span)
                && let Some(ty) = self.program.bindings.get(&def_id)
            {
                let indices = walker.collect_generic_indices(ty);
                if !indices.is_empty() {
                    if name.value == "_" {
                        if matches!(p.mode, Mode::Plain | Mode::New | Mode::Via) {
                            walker.forbids_drop.extend(indices.iter().copied());
                        }
                    } else {
                        if matches!(p.mode, Mode::Plain | Mode::New | Mode::Via) {
                            walker.local_generics.insert(def_id, indices.clone());
                        }
                        param_defs.insert(def_id, (p.mode, indices));
                    }
                }
            }
        }

        let reads = walker.walk_expr(body);
        for (def_id, (mode, indices)) in &param_defs {
            let count = reads.get(def_id).copied().unwrap_or(0);
            if matches!(mode, Mode::Plain | Mode::New | Mode::Via) {
                if count == 0 {
                    walker.forbids_drop.extend(indices.iter().copied());
                } else if count > 1 {
                    walker.forbids_dup.extend(indices.iter().copied());
                }
            }
        }
        for (def_id, indices) in &walker.local_generics {
            if reads.get(def_id).copied().unwrap_or(0) > 1 {
                walker.forbids_dup.extend(indices.iter().copied());
            }
        }

        let mut forbids_suspend = BTreeSet::new();
        let has_ctl = summary
            .effects
            .iter()
            .any(|eff| self.program.effect_has_ctl(eff));
        if has_ctl {
            for (mode, indices) in param_defs.values() {
                if matches!(mode, Mode::Plain | Mode::New) {
                    forbids_suspend.extend(indices.iter().copied());
                }
            }
        }
        (
            walker.forbids_drop.into_iter().collect(),
            walker.forbids_dup.into_iter().collect(),
            forbids_suspend.into_iter().collect(),
        )
    }

    pub(super) fn solve_fix_effect_closure(
        &self,
        base_facts: &BTreeSet<Fact>,
    ) -> (Vec<Rule<Fact>>, BTreeSet<Fact>, BTreeMap<Fact, usize>) {
        let mut fix_rules = self.rules.clone();
        let mut distinct_effects = BTreeSet::new();
        let mut distinct_ops = BTreeSet::new();
        for fact in base_facts {
            match &fact.obligation {
                Obligation::Effect(effect) => {
                    distinct_effects.insert(effect.clone());
                }
                Obligation::Operation(op) => {
                    distinct_ops.insert(op.clone());
                }
                _ => {}
            }
        }
        for edge in &self.call_edges {
            for effect in &distinct_effects {
                let ops = self.effect_operations(effect);
                let handled = !ops.is_empty() && ops.iter().all(|op| edge.handled_ops.contains(op));
                if !handled {
                    fix_rules.push(Rule {
                        premises: vec![Fact {
                            owner: edge.callee_owner,
                            obligation: Obligation::Effect(effect.clone()),
                        }],
                        conclusion: Fact {
                            owner: edge.caller_owner,
                            obligation: Obligation::Effect(effect.clone()),
                        },
                    });
                }
            }
            for op in &distinct_ops {
                if !edge.handled_ops.contains(op) {
                    fix_rules.push(Rule {
                        premises: vec![Fact {
                            owner: edge.callee_owner,
                            obligation: Obligation::Operation(op.clone()),
                        }],
                        conclusion: Fact {
                            owner: edge.caller_owner,
                            obligation: Obligation::Operation(op.clone()),
                        },
                    });
                }
            }
        }
        let (fix_facts, derived_by) = horn::solve_with_witnesses(&fix_rules);
        (fix_rules, fix_facts, derived_by)
    }

    pub(super) fn build_inferred_signature(
        &self,
        fun: &DefinitionCheck,
        summary: &Summary,
        base_facts: &BTreeSet<Fact>,
        fix: FixClosure<'_>,
        owner_names: &BTreeMap<Span, String>,
    ) -> crate::InferredSignature {
        let FixClosure {
            rules: fix_rules,
            facts: fix_facts,
            derived_by,
        } = fix;
        let def = self.program.hir.definition(fun.id);
        let is_local_where = !def
            .stmt
            .is_some_and(|stmt| self.is_top_level_stmt(fun.owner.file, stmt));
        let is_main = !is_local_where
            && def.name.value == "main"
            && self.program.hir.file(fun.owner.file).kind
                == lang_syntax::parser::FileKind::Executable;

        let mut effect_fact_map: BTreeMap<String, Vec<Fact>> = BTreeMap::new();
        for fact in fix_facts.iter().filter(|f| f.owner == fun.owner) {
            match &fact.obligation {
                Obligation::Effect(effect) => {
                    effect_fact_map
                        .entry(effect.clone())
                        .or_default()
                        .push(fact.clone());
                }
                Obligation::Operation(op) => {
                    effect_fact_map
                        .entry(op.effect.clone())
                        .or_default()
                        .push(fact.clone());
                }
                _ => {}
            }
        }
        let all_effects: Vec<String> = effect_fact_map.keys().cloned().collect();
        let mut effects = Vec::new();
        for eff in &all_effects {
            let covered_by_other = all_effects
                .iter()
                .any(|other| other != eff && self.program.effect_covers(other, eff));
            if !covered_by_other {
                effects.push(eff.clone());
            }
        }

        let mut effect_causes = BTreeMap::new();
        for eff in &effects {
            if let Some(candidate_facts) = effect_fact_map.get(eff) {
                let mut best_chain: Option<Vec<String>> = None;
                for fact in candidate_facts {
                    let chain =
                        Self::extract_causal_chain(fact, fix_rules, derived_by, owner_names);
                    if best_chain
                        .as_ref()
                        .is_none_or(|cur| chain.len() < cur.len())
                    {
                        best_chain = Some(chain);
                    }
                }
                if let Some(chain) = best_chain {
                    effect_causes.insert(eff.clone(), chain);
                }
            }
        }

        let exercised = |slots: &[usize]| {
            slots.iter().any(|&i| {
                fun.formals
                    .get(i)
                    .and_then(|decl| *decl)
                    .is_some_and(|span| !fun.via.contains(&span))
            })
        };
        let needs_mut = exercised(&summary.writes);
        let needs_shared_mut = exercised(&summary.retained);
        let needs_capture = summary.captures;

        let (up_replaced, up_written, up_shared) = self.collect_up_usage(fun, base_facts);
        let mut up_spans = BTreeSet::new();
        for fact in base_facts.iter().filter(|f| f.owner == fun.owner) {
            if let Obligation::ReadUp(span) = &fact.obligation {
                up_spans.insert(*span);
            }
        }

        let mut up_captures = Vec::new();
        for span in up_spans {
            if fun.outer_slots.get(&span).is_some_and(|info| !info.live) {
                continue;
            }
            let Some(name) = self.binding_name_for_span(span) else {
                continue;
            };
            let (variable, mode) =
                Self::infer_up_mode(fun, span, &up_replaced, &up_written, &up_shared);
            up_captures.push(crate::InferredUpCapture {
                binding_span: span,
                name,
                variable,
                mode,
            });
        }
        up_captures.sort_by(|a, b| a.name.cmp(&b.name));

        let return_mode = if fun.returned_new
            && !self.program.is_value(&fun.declared.result)
            && !self.program.is_must_consume(&fun.declared.result)
        {
            Some(crate::InferredReturnMode::New)
        } else {
            None
        };

        let mut return_contained_set = BTreeSet::new();
        for entry in &fun.return_sources {
            if entry.result_path.is_empty() {
                continue;
            }
            if entry.access == Access::Immutable
                && fun
                    .declared
                    .parameters
                    .get(entry.formal)
                    .is_some_and(|p| p.mode == Mode::Plain)
            {
                continue;
            }
            if let Some(Some(formal_span)) = fun.formals.get(entry.formal)
                && let Some(param_id) = self.definition(*formal_span)
            {
                let param_name = self.program.hir.definition(param_id).name.value.clone();
                return_contained_set.insert((entry.access, param_name));
            }
        }
        let return_contained: Vec<_> = return_contained_set.into_iter().collect();

        crate::InferredSignature {
            def_id: fun.id,
            owner_span: fun.owner,
            visibility: def.visibility,
            is_local_where,
            is_main,
            is_meta: fun.is_meta,
            has_holes: fun.has_holes,
            has_pruned_meta: fun.has_pruned_meta,
            has_via: !fun.via.is_empty() || !fun.member_axes.is_empty(),
            effects,
            effect_causes,
            needs_mut,
            needs_shared_mut,
            needs_capture,
            up_captures,
            return_mode,
            return_contained,
        }
    }

    fn extract_causal_chain(
        root: &Fact,
        rules: &[Rule<Fact>],
        derived_by: &BTreeMap<Fact, usize>,
        owner_names: &BTreeMap<Span, String>,
    ) -> Vec<String> {
        let mut chain = Vec::new();
        let mut visited = BTreeSet::new();
        let mut current = root.clone();
        loop {
            if let Some(name) = owner_names.get(&current.owner)
                && chain.last() != Some(name)
            {
                chain.push(name.clone());
            }
            if !visited.insert(current.clone()) {
                break;
            }
            let Some(&rule_idx) = derived_by.get(&current) else {
                break;
            };
            let Some(rule) = rules.get(rule_idx) else {
                break;
            };
            let next = rule
                .premises
                .iter()
                .find(|p| p.owner != current.owner)
                .or_else(|| rule.premises.first());
            match next {
                Some(premise) => current = premise.clone(),
                None => break,
            }
        }
        chain
    }

    fn is_top_level_stmt(&self, file: FileId, target: StmtId) -> bool {
        fn contains_stmt(ast: &Ast, items: &[StmtId], target: StmtId) -> bool {
            for &item in items {
                if item == target {
                    return true;
                }
                if let StmtKind::Sub {
                    items: sub_items, ..
                } = &ast.stmt(item).value.kind
                    && contains_stmt(ast, sub_items, target)
                {
                    return true;
                }
            }
            false
        }
        let ast = self.ast(file);
        contains_stmt(ast, &ast.items, target)
    }

    fn scan_body_flags(&self, file: FileId, body: ExprId) -> (bool, bool) {
        use lang_syntax::visit::{AstVisitor, WithExprMode, walk_expr};

        struct BodyFlagsScanner {
            holes: bool,
            meta: bool,
        }

        impl<'ast> AstVisitor<'ast> for BodyFlagsScanner {
            fn with_expr_mode(&self) -> WithExprMode {
                WithExprMode::Desugared
            }

            fn visit_ty(&mut self, _ast: &'ast Ast, _id: lang_syntax::syntax::TypeId) {}

            fn visit_expr(&mut self, ast: &'ast Ast, id: ExprId) {
                match &ast.expr(id).value {
                    Expr::Hole => self.holes = true,
                    Expr::If { is_meta: true, .. }
                    | Expr::Match { is_meta: true, .. }
                    | Expr::GuardMatch { is_meta: true, .. } => {
                        self.meta = true;
                        walk_expr(self, ast, id);
                    }
                    _ => walk_expr(self, ast, id),
                }
            }
        }

        let mut scanner = BodyFlagsScanner {
            holes: false,
            meta: false,
        };
        scanner.visit_expr(self.ast(file), body);
        (scanner.holes, scanner.meta)
    }
}

struct GenericLinearityWalker<'a> {
    analyzer: &'a Analyzer<'a>,
    ast: &'a Ast,
    generic_index: &'a BTreeMap<DefinitionId, usize>,
    forbids_drop: BTreeSet<usize>,
    forbids_dup: BTreeSet<usize>,
    local_generics: BTreeMap<DefinitionId, BTreeSet<usize>>,
}

impl GenericLinearityWalker<'_> {
    fn collect_generic_indices(&self, ty: &Ty) -> BTreeSet<usize> {
        let mut params = BTreeSet::new();
        self.analyzer.program.collect_type_params(ty, &mut params);
        params
            .into_iter()
            .filter_map(|pid| self.generic_index.get(&pid).copied())
            .collect()
    }

    fn mark_drop(&mut self, ty: &Ty) {
        self.forbids_drop.extend(self.collect_generic_indices(ty));
    }

    fn mark_dup(&mut self, ty: &Ty) {
        self.forbids_dup.extend(self.collect_generic_indices(ty));
    }

    fn record_local_binding(&mut self, id: DefinitionId) {
        if let Some(ty) = self.analyzer.program.bindings.get(&id) {
            let set = self.collect_generic_indices(ty);
            if !set.is_empty() {
                self.local_generics.insert(id, set);
            }
        }
    }

    fn is_defined_inside(&self, def_id: DefinitionId, span: Span) -> bool {
        let dspan = self.analyzer.program.hir.definition(def_id).name.span;
        dspan.file == span.file && dspan.start >= span.start && dspan.end <= span.end
    }

    fn mark_outer_drop_if_absent(
        &mut self,
        branch: &BTreeMap<DefinitionId, usize>,
        other: Option<&BTreeMap<DefinitionId, usize>>,
        branch_span: Span,
    ) {
        for &def_id in branch.keys() {
            if other.is_some_and(|o| o.contains_key(&def_id)) {
                continue;
            }
            if !self.is_defined_inside(def_id, branch_span)
                && self.local_generics.contains_key(&def_id)
                && let Some(ty) = self.analyzer.program.bindings.get(&def_id)
            {
                self.mark_drop(ty);
            }
        }
    }

    fn walk_pattern(&mut self, pat: PatternId) {
        let node = self.ast.pattern(pat);
        match &node.value {
            Pattern::Wildcard => self.mark_drop(self.analyzer.ty(node.span)),
            Pattern::Rest(None) => {
                if let Some(skipped) = self.analyzer.program.rest_pattern_skipped.get(&node.span) {
                    for ty in skipped {
                        self.mark_drop(ty);
                    }
                }
            }
            Pattern::Binding(_, name) => {
                if let Some(id) = self.analyzer.definition(name.span) {
                    self.record_local_binding(id);
                }
            }
            Pattern::Tuple(items)
            | Pattern::Wrap(_, items)
            | Pattern::Or(items)
            | Pattern::Constructor(_, Some(items))
            | Pattern::Slice {
                elements: items, ..
            } => {
                for &item in items {
                    self.walk_pattern(item);
                }
            }
            Pattern::Record { fields, rest } => {
                for field in fields {
                    if let Some(p) = field.pattern {
                        self.walk_pattern(p);
                    } else if let Some(id) = self.analyzer.definition(field.name.span) {
                        self.record_local_binding(id);
                    }
                }
                if let Some(rest_name) = rest.binding()
                    && let Some(id) = self.analyzer.definition(rest_name.span)
                {
                    self.record_local_binding(id);
                }
            }
            Pattern::Subset { binding, .. }
            | Pattern::Typed {
                pattern: binding, ..
            } => self.walk_pattern(*binding),
            _ => {}
        }
    }

    fn walk_condition(
        &mut self,
        condition: &lang_syntax::syntax::Condition,
        reads: &mut BTreeMap<DefinitionId, usize>,
    ) {
        for item in &condition.items {
            match item {
                lang_syntax::syntax::ConditionItem::Expr(e) => {
                    merge_read_sum(reads, self.walk_expr(*e));
                }
                lang_syntax::syntax::ConditionItem::Let { pattern, value, .. } => {
                    merge_read_sum(reads, self.walk_expr(*value));
                    self.walk_pattern(*pattern);
                }
            }
        }
    }

    fn walk_expr(&mut self, id: ExprId) -> BTreeMap<DefinitionId, usize> {
        let node = self.ast.expr(id);
        let mut reads = BTreeMap::new();
        match &node.value {
            Expr::Path(path) => {
                if let Some(def_id) = self.analyzer.definition(path.span) {
                    *reads.entry(def_id).or_insert(0) += 1;
                }
            }
            Expr::Unary { value, .. } | Expr::Cast { value, .. } => {
                reads = self.walk_expr(*value);
            }
            Expr::Binary { op, left, right } => {
                if op.value == "=" && matches!(self.ast.expr(*left).value, Expr::Index { .. }) {
                    self.mark_drop(self.analyzer.ty(self.ast.expr(*left).span));
                }
                merge_read_sum(&mut reads, self.walk_expr(*left));
                merge_read_sum(&mut reads, self.walk_expr(*right));
            }
            Expr::Block { statements, .. } | Expr::With { statements, .. } => {
                for (i, &stmt_id) in statements.iter().enumerate() {
                    let is_tail = i + 1 == statements.len();
                    match &self.ast.stmt(stmt_id).value.kind {
                        StmtKind::Binding(binding) if let Some(expr) = binding.value => {
                            merge_read_sum(&mut reads, self.walk_expr(expr));
                            self.walk_pattern(binding.pattern);
                            if let Some(fb) = binding.fallback {
                                merge_read_sum(&mut reads, self.walk_expr(fb));
                            }
                        }
                        StmtKind::Expr(expr) => {
                            merge_read_sum(&mut reads, self.walk_expr(*expr));
                            if !is_tail {
                                self.mark_drop(self.analyzer.ty(self.ast.expr(*expr).span));
                            }
                        }
                        StmtKind::Defer(expr) => {
                            merge_read_sum(&mut reads, self.walk_expr(*expr));
                        }
                        StmtKind::WithExpr { desugared, .. } => {
                            merge_read_sum(&mut reads, self.walk_expr(*desugared));
                            break;
                        }
                        _ => {}
                    }
                }
            }
            Expr::If {
                condition, yes, no, ..
            } => {
                self.walk_condition(condition, &mut reads);
                let mut branch_reads = self.walk_expr(*yes);
                let yes_span = self.ast.expr(*yes).span;
                if let Some(no_expr) = no {
                    let no_reads = self.walk_expr(*no_expr);
                    let no_span = self.ast.expr(*no_expr).span;
                    self.mark_outer_drop_if_absent(&branch_reads, Some(&no_reads), yes_span);
                    self.mark_outer_drop_if_absent(&no_reads, Some(&branch_reads), no_span);
                    merge_read_max(&mut branch_reads, no_reads);
                } else {
                    self.mark_outer_drop_if_absent(&branch_reads, None, yes_span);
                }
                merge_read_sum(&mut reads, branch_reads);
            }
            Expr::RecurLoop {
                inits, body, exit, ..
            } => {
                for init in inits {
                    merge_read_sum(&mut reads, self.walk_expr(init.value));
                    self.walk_pattern(init.pattern);
                }
                let loop_reads = self.walk_expr(*body);
                for &def_id in loop_reads.keys() {
                    if !self.is_defined_inside(def_id, node.span)
                        && self.local_generics.contains_key(&def_id)
                        && let Some(ty) = self.analyzer.program.bindings.get(&def_id)
                    {
                        self.mark_drop(ty);
                        self.mark_dup(ty);
                    }
                }
                merge_read_sum(&mut reads, loop_reads);
                if let Some(exit) = exit {
                    merge_read_sum(&mut reads, self.walk_expr(*exit));
                }
            }
            Expr::RecurJump { args } => {
                for arg in args {
                    merge_read_sum(&mut reads, self.walk_expr(arg.value));
                }
            }
            Expr::Match { value, arms, .. } => {
                merge_read_sum(&mut reads, self.walk_expr(*value));
                let mut arm_reads = BTreeMap::new();
                for arm in arms {
                    self.walk_pattern(arm.pattern);
                    let mut one = BTreeMap::new();
                    if let Some(g) = &arm.guard {
                        self.walk_condition(g, &mut one);
                    }
                    merge_read_sum(&mut one, self.walk_expr(arm.body));
                    merge_read_max(&mut arm_reads, one);
                }
                merge_read_sum(&mut reads, arm_reads);
            }
            Expr::GuardMatch { arms, helpers, .. } => {
                for &h in helpers {
                    if let StmtKind::Binding(binding) = &self.ast.stmt(h).value.kind {
                        self.walk_pattern(binding.pattern);
                        if let Some(v) = binding.value {
                            merge_read_sum(&mut reads, self.walk_expr(v));
                        }
                        if let Some(fb) = binding.fallback {
                            merge_read_sum(&mut reads, self.walk_expr(fb));
                        }
                    }
                }
                let mut arm_reads = BTreeMap::new();
                for arm in arms {
                    let mut one = BTreeMap::new();
                    match arm {
                        lang_syntax::syntax::GuardArm::Wildcard(body) => {
                            merge_read_sum(&mut one, self.walk_expr(*body));
                        }
                        lang_syntax::syntax::GuardArm::Cond { condition, body } => {
                            self.walk_condition(condition, &mut one);
                            merge_read_sum(&mut one, self.walk_expr(*body));
                        }
                    }
                    merge_read_max(&mut arm_reads, one);
                }
                merge_read_sum(&mut reads, arm_reads);
            }
            Expr::Member { base, .. } => {
                self.mark_dup(self.analyzer.ty(node.span));
                merge_read_sum(&mut reads, self.walk_expr(*base));
            }
            Expr::Index { base, index, .. } => {
                match self.analyzer.ty(self.ast.expr(*base).span) {
                    Ty::Array(item) | Ty::Map(_, item) => self.mark_dup(&item.ty),
                    _ => self.mark_dup(self.analyzer.ty(node.span)),
                }
                merge_read_sum(&mut reads, self.walk_expr(*base));
                merge_read_sum(&mut reads, self.walk_expr(*index));
            }
            Expr::Tuple(items) | Expr::Array(items) => {
                for &item in items {
                    merge_read_sum(&mut reads, self.walk_expr(item));
                }
            }
            Expr::Record { fields, spread, .. } => {
                for f in fields {
                    if let Some(expr) = f.value {
                        merge_read_sum(&mut reads, self.walk_expr(expr));
                    } else if let Some(def_id) = self.analyzer.definition(f.name.span) {
                        *reads.entry(def_id).or_insert(0) += 1;
                    }
                }
                if let Some(spread_id) = spread {
                    merge_read_sum(&mut reads, self.walk_expr(*spread_id));
                }
            }
            Expr::Map(entries) => {
                for &(k, v) in entries {
                    merge_read_sum(&mut reads, self.walk_expr(k));
                    merge_read_sum(&mut reads, self.walk_expr(v));
                }
            }
            Expr::Call { callee, args } => {
                merge_read_sum(&mut reads, self.walk_expr(*callee));
                for arg in args {
                    merge_read_sum(&mut reads, self.walk_expr(arg.value));
                }
            }
            Expr::Wrap { args, .. } => {
                for arg in args {
                    merge_read_sum(&mut reads, self.walk_expr(arg.value));
                }
            }
            Expr::Pipeline { value, target, .. } => {
                merge_read_sum(&mut reads, self.walk_expr(*value));
                merge_read_sum(&mut reads, self.walk_expr(*target));
            }
            Expr::Transfer {
                value: Some(expr), ..
            } => {
                merge_read_sum(&mut reads, self.walk_expr(*expr));
            }
            Expr::In { value, target, .. } => {
                merge_read_sum(&mut reads, self.walk_expr(*value));
                match target {
                    lang_syntax::syntax::InTarget::Expr(target_expr) => {
                        merge_read_sum(&mut reads, self.walk_expr(*target_expr));
                    }
                    lang_syntax::syntax::InTarget::Range { start, end, .. } => {
                        if let Some(lo) = start {
                            merge_read_sum(&mut reads, self.walk_expr(*lo));
                        }
                        if let Some(hi) = end {
                            merge_read_sum(&mut reads, self.walk_expr(*hi));
                        }
                    }
                }
            }
            Expr::Closure { body, .. } => {
                let body_span = self.ast.expr(*body).span;
                for (_, ref_id) in self.analyzer.program.hir.references_within(body_span) {
                    let def = self.analyzer.program.hir.definition(ref_id);
                    if def.kind == DefinitionKind::Local
                        && (def.name.span.start < node.span.start
                            || def.name.span.end > node.span.end)
                        && let Some(ty) = self.analyzer.program.bindings.get(&ref_id)
                    {
                        self.mark_dup(ty);
                    }
                }
            }
            _ => {}
        }
        reads
    }
}

fn merge_read_sum(dst: &mut BTreeMap<DefinitionId, usize>, src: BTreeMap<DefinitionId, usize>) {
    for (k, v) in src {
        *dst.entry(k).or_insert(0) += v;
    }
}

fn merge_read_max(dst: &mut BTreeMap<DefinitionId, usize>, src: BTreeMap<DefinitionId, usize>) {
    for (k, v) in src {
        let entry = dst.entry(k).or_insert(0);
        *entry = (*entry).max(v);
    }
}
