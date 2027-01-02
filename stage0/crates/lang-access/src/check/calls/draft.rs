use std::collections::{BTreeMap, BTreeSet};

use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{ExprId, Mode, Name};

use super::{
    Access, Analyzer, CallEntry, CallEnvironment, CallStorage, ClosureModes, Context, Coordinate,
    Datum, InvocationSite, Ledger, Origin, Region, Slot, StorageFlow, seal_call_allocations,
    snapshot_invocations::known_provider,
};
use crate::flow::StorageRead;

impl Analyzer<'_> {
    pub(in crate::check) fn check_derive_expr(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        base: ExprId,
        draft: &Name,
        body: ExprId,
        span: Span,
    ) -> Datum {
        let ast = self.ast(ctx.file);
        let base_span = ast.expr(base).span;
        let body_span = ast.expr(body).span;
        let base_val = self.expr(ctx, ledger, base);
        let mut snapshot = ledger.snapshot(&base_val);
        let msg = "derive requires an immutable snapshot";
        if self.require_snapshot((ctx, ledger), &snapshot, Code::E0536, base_span, msg) {
            snapshot.specialize_snapshot_sources();
        }
        snapshot.freeze();
        self.snapshots.freeze(ledger, &snapshot);

        let before_ledger = ledger.clone();
        let prior_slots: BTreeSet<Span> = ledger.slots.keys().copied().collect();
        let prior_holds = ledger.holds.len();
        let cursor = ledger.begin_draft((span, &[]), &snapshot);

        let mut local_ctx = ctx.clone();
        local_ctx.no_ctl = Some(span);
        for op in local_ctx.handlers.keys() {
            if self.program.hir.is_ctl_operation(op.id) {
                local_ctx.outer_ctl_handlers.insert(op.clone());
            }
        }
        let prior_defers = local_ctx.defers.len();
        let start_returns = local_ctx.return_values.len();

        let draft_decl = if draft.value != "_" {
            self.program
                .hir
                .def_by_name_span(draft.span)
                .map(|id| self.program.hir.definition(id).name.span)
        } else {
            None
        };
        if let Some(decl) = draft_decl {
            self.binding_scopes.insert(decl, span);
            ledger.slots.insert(
                decl,
                Slot {
                    decl,
                    variable: false,
                    mode: Mode::Mut,
                    value: cursor.clone(),
                },
            );
        }

        let body_val = self.expr(&mut local_ctx, ledger, body);
        self.discard(ledger, &body_val);
        if body_val.origins().any(|origin| origin.draft.is_some()) {
            self.error(Code::E0607, body_span, "draft escapes derive block");
        }

        if local_ctx.reachable && !ledger.no_continuation {
            self.run_defers(&mut local_ctx, ledger, prior_defers);
        } else if local_ctx.defers.len() > prior_defers {
            let unchecked = local_ctx
                .defers
                .get(prior_defers..)
                .unwrap_or_default()
                .iter()
                .any(|d| !self.checked_defers.contains(&d.span));
            if unchecked {
                let mut unwind_ledger = ledger.clone();
                self.run_defers(&mut local_ctx, &mut unwind_ledger, prior_defers);
            }
        }
        local_ctx.defers.truncate(prior_defers);
        ledger.slots.retain(|id, _| prior_slots.contains(id));
        ledger.holds.truncate(prior_holds);
        ctx.return_values
            .extend(local_ctx.return_values.into_iter().skip(start_returns));
        ctx.reachable &= local_ctx.reachable && !ledger.no_continuation;

        if !ctx.runtime || !ctx.reachable || ctx.probing_defer {
            let _ = ledger.finish_draft(&cursor);
            return snapshot;
        }
        if !ledger.has_deferred_draft_access(&cursor) {
            return ledger.finish_draft(&cursor).unwrap_or(snapshot);
        }

        // An unresolved callback parameter touched the draft cursor; synthesize a replayable
        // ClosureModes summary for this inline derive block and defer StorageAction::Derive.
        let index = self.storage_read_index(crate::check::storage::ReadSite::Derive(span));
        let updater = self.synthesize_inline_derive_updater(
            ctx,
            &before_ledger,
            draft_decl,
            body,
            span,
            body_span,
        );
        let _ = ledger.finish_draft(&cursor);
        let mut deferred = before_ledger;
        deferred.defer_storage_derive(index, &snapshot, &updater);
        *ledger = deferred;
        let mut pending = Datum::source(span, Access::Immutable, false);
        pending.transform(&mut |root| {
            root.detached_snapshot = true;
            root.storage_read = Some(StorageRead {
                index,
                path: Vec::new(),
            });
        });
        pending
    }

    fn synthesize_inline_derive_updater(
        &mut self,
        ctx: &Context,
        before_ledger: &Ledger,
        draft_decl: Option<Span>,
        body: ExprId,
        span: Span,
        body_span: Span,
    ) -> Datum {
        let diag_len = self.diagnostics.len();
        let rules_len = self.rules.len();
        let req_len = self.requirements.len();
        let def_err_len = self.deferred_errors.len();
        let cc_len = self.capture_conflicts.len();
        let mc_len = self.mode_constraints.len();
        let ma_len = self.mode_applications.len();
        let vc_len = self.via_callable_coercions.len();
        let mu_len = self.mode_uses.len();
        let glc_len = self.generic_linear_calls.len();

        let mut probe_ctx = crate::check::ContextInner::new(body_span);
        probe_ctx.hir_scope = Some(self.hir_scope(ctx));
        probe_ctx.in_function = true;
        probe_ctx.set_caller_storage(before_ledger);
        probe_ctx.expected = Mode::Via;
        probe_ctx.runtime = ctx.runtime;
        probe_ctx.reachable = ctx.reachable;
        probe_ctx.via.clone_from(&ctx.via);
        probe_ctx.member_via = ctx.member_via;
        probe_ctx.handlers.clone_from(&ctx.handlers);
        probe_ctx.local_effects.clone_from(&ctx.local_effects);
        probe_ctx.no_ctl = Some(span);
        probe_ctx.file = ctx.file;
        probe_ctx.formals = vec![draft_decl];

        let mut probe_ledger = before_ledger.clone();
        probe_ledger.enter_capture_storage(body_span, &probe_ctx.formals, |_| true);
        probe_ledger.clear_result_obligations();
        probe_ledger.clear_linear_obligations();
        probe_ledger.clear_array_extents();
        probe_ledger.inspected.clear();
        probe_ledger.reset_revocations();
        probe_ledger.no_continuation = false;
        probe_ledger.holds.clear();

        if let Some(decl) = draft_decl {
            let mut param_val = Datum::source(decl, Access::Mut, false);
            param_val.transform(&mut |origin| {
                origin.dependencies.insert(decl.into());
                origin.enter_formal(body_span, Mode::Mut);
                origin.draft = Some(span);
                origin.call_scoped_access = true;
            });
            probe_ledger.slots.insert(
                decl,
                Slot {
                    decl,
                    variable: false,
                    mode: Mode::Mut,
                    value: param_val,
                },
            );
        }

        let _ = self.expr(&mut probe_ctx, &mut probe_ledger, body);
        let mut updates =
            probe_ledger.call_updates(probe_ctx.owner, &probe_ctx.formals, &probe_ctx.caller_slots);
        let mut storage_flow = probe_ledger.storage_flow.clone();

        let captures: Vec<(Span, bool)> = before_ledger
            .slots
            .iter()
            .filter(|&(&decl, _)| Some(decl) != draft_decl)
            .map(|(&decl, slot)| (decl, slot.variable))
            .collect();
        let capture_set: BTreeSet<Span> = captures.iter().map(|&(b, _)| b).collect();
        seal_call_allocations(
            &mut self.callback_results,
            updates
                .values_mut()
                .map(|u| &mut u.value)
                .chain(storage_flow.iter_mut().flat_map(StorageFlow::values_mut)),
            body_span,
            &probe_ctx.formals,
            0,
            &capture_set,
        );

        self.diagnostics.truncate(diag_len);
        self.effect_origins.split_off(&rules_len);
        self.rules.truncate(rules_len);
        self.requirements.truncate(req_len);
        self.deferred_errors.truncate(def_err_len);
        self.capture_conflicts.truncate(cc_len);
        self.mode_constraints.truncate(mc_len);
        self.mode_applications.truncate(ma_len);
        self.via_callable_coercions.truncate(vc_len);
        self.mode_uses.truncate(mu_len);
        self.generic_linear_calls.truncate(glc_len);

        let models_publication = updates
            .keys()
            .all(|region| probe_ctx.formals.contains(&Some(region.source)));
        self.closure_modes.insert(
            body_span,
            ClosureModes {
                local_effects: None,
                formals: probe_ctx.formals,
                via: BTreeSet::new(),
                implicit_via: false,
                member_axes: Vec::new(),
                returns: Vec::new(),
                updates,
                storage_flow,
                models_publication,
                captures: captures.clone(),
            },
        );

        let mut updater = Datum::source(body_span, Access::Immutable, false);
        for root in &mut updater.roots {
            root.snapshot_provider = Some(body_span);
        }
        let mut bindings = BTreeMap::new();
        for (index, (decl, _)) in captures.into_iter().enumerate() {
            if let Some(slot) = before_ledger.slots.get(&decl) {
                let mut cap = before_ledger.loop_snapshot(&slot.value).into_owned();
                cap.transform(&mut |origin| origin.new = false);
                updater
                    .members
                    .insert(Coordinate::Index(index.to_string()), cap);
                let sources = std::iter::once(decl)
                    .chain(slot.value.root_dependencies())
                    .collect();
                bindings.insert(decl, sources);
            }
        }
        if !updater.members.is_empty() {
            updater.environments.insert(body_span);
            for root in &mut updater.roots {
                root.region = Region::allocation(body_span);
            }
            updater.invocations.insert(body_span, bindings);
        }
        updater
    }

    pub(super) fn derive_storage(
        &mut self,
        ctx: &Context,
        ledger: &mut Ledger,
        (base, callback): (&Datum, &Datum),
        (span, invocation, index): (Span, &[InvocationSite], usize),
    ) -> Datum {
        let mut before = ledger.clone();
        let cursor = before.begin_draft((span, invocation), base);
        let arguments = [(0, Mode::Mut, cursor.clone())];
        let entry = CallEntry {
            arguments: &arguments,
            spans: &[span],
            ledger: &before,
            span,
            invocation,
            environment: None,
        };
        let mut alternatives = Vec::new();
        let mut results = Vec::new();
        for origin in &callback.roots {
            let mut after = before.clone();
            let applied = self.apply_draft_updater(ctx, (callback, origin), &entry, &mut after);
            if applied && !after.has_deferred_draft_access(&cursor) {
                results.extend(after.finish_draft(&cursor));
            } else {
                // An unresolved nested call can still use the private cursor.
                // Replay the whole update when that call is known.
                after = ledger.clone();
                let mut updater = callback.clone();
                updater.retain_compatible_origins(&origin.branches);
                updater.roots.retain(|root| root == origin);
                after.defer_storage_derive(index, base, &updater);
                let mut pending = Datum::source(span, Access::Immutable, false);
                pending.transform(&mut |root| {
                    root.detached_snapshot = true;
                    root.storage_read = Some(StorageRead {
                        index,
                        path: Vec::new(),
                    });
                });
                results.push(pending);
            }
            alternatives.push(after);
        }
        if !alternatives.is_empty() {
            let mut joined = ledger.clone();
            joined.merge(ledger, &alternatives);
            *ledger = joined;
        }
        results
            .into_iter()
            .reduce(Datum::join_draft_results)
            .unwrap_or_else(|| base.clone())
    }

    fn apply_draft_updater(
        &mut self,
        ctx: &Context,
        (receiver, origin): (&Datum, &Origin),
        entry: &CallEntry<'_>,
        after: &mut Ledger,
    ) -> bool {
        let Some(owner) = known_provider(origin) else {
            return false;
        };
        if let Some(closure) = self.closure_modes.get(&owner).cloned() {
            let captures = Self::closure_captures(entry.ledger, receiver, origin, &closure);
            let storage = CallStorage {
                formals: closure.formals,
                via: closure.via,
                updates: closure.updates,
                flow: closure.storage_flow,
                ..CallStorage::default()
            };
            let entry = CallEntry {
                environment: Some(CallEnvironment {
                    owner,
                    bindings: Some(&captures),
                }),
                ..*entry
            };
            self.apply_callable_storage(ctx, storage, &entry, after, false);
        } else if let Some(call) = self.provider_storage_call((owner, origin, receiver), entry) {
            let entry = CallEntry {
                arguments: &call.arguments,
                spans: &call.spans,
                ..*entry
            };
            self.apply_callable_storage(ctx, call.storage, &entry, after, true);
        } else {
            let named = self
                .definition(owner)
                .and_then(|id| self.function_syntax(id))
                .filter(|function| function.body.is_some());
            if let Some(function) = named {
                self.function(function, entry.ledger);
            }
            let storage = self
                .functions
                .iter()
                .find(|fun| fun.owner == owner)
                .map(CallStorage::updates_of)
                .or_else(|| {
                    if named.is_some() {
                        self.recursive_calls.insert(owner);
                        self.recursive_storage.get(&owner).cloned()
                    } else {
                        self.imported_draft_storage(owner, entry)
                    }
                });
            let Some(storage) = storage else {
                return false;
            };
            let entry = CallEntry {
                environment: Some(CallEnvironment {
                    owner,
                    bindings: None,
                }),
                ..*entry
            };
            self.apply_callable_storage(ctx, storage, &entry, after, false);
        }
        true
    }
}
