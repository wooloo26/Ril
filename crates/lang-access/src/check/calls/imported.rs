use std::collections::{BTreeMap, BTreeSet};

use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{Function, Mode};

use lang_ty::{Callable, Ty};

use super::{Analyzer, CallArgument, CallEntry, CallbackResult, Context, Datum, Ledger, Rule};
use crate::{
    Access, CallbackReturn, Coordinate, Input, InvocationMode, ReturnAllocation, ReturnSource,
    SnapshotProjection, Summary,
    check::{Fact, Obligation, SchemaRequirement, member_axes, storage::CallStorage},
    flow::{AllocationIdentity, CallbackOrigin, InvocationSite, Origin, Region, Replacement},
    iface::Export,
};

pub(super) struct PublishedValue<'a> {
    pub(super) sources: &'a [ReturnSource],
    pub(super) callbacks: &'a [CallbackReturn],
    pub(super) projections: &'a [SnapshotProjection],
    pub(super) allocations: &'a [ReturnAllocation],
    pub(super) constructs: bool,
}

fn imported_parameters(
    function: &Function,
    signature: Option<&Callable>,
) -> (Vec<Option<Span>>, BTreeSet<Span>) {
    let mut formals = Vec::new();
    let mut via = BTreeSet::new();
    for (index, parameter) in function.signature.params.iter().enumerate() {
        let span = parameter.name.as_ref().map(|name| name.span);
        formals.push(span);
        let is_via = signature
            .and_then(|sig| sig.parameters.get(index))
            .map_or(parameter.mode == Mode::Via, lang_ty::Parameter::is_via_like);
        if is_via {
            via.extend(span);
        }
    }
    (formals, via)
}

impl<'program> Analyzer<'program> {
    pub(in crate::check) fn load_interface_calls(&mut self) {
        for (&id, export) in &self.imports.functions {
            let Some(fun) = self.function_syntax(id).filter(|fun| fun.body.is_none()) else {
                continue;
            };
            let owner = fun.name.span;
            let formals: Vec<_> = fun
                .signature
                .params
                .iter()
                .map(|param| param.name.as_ref().map(|name| name.span))
                .collect();
            let signature = self.program.callables.get(&id);
            let mut via_axis = 0;
            for (index, param) in fun.signature.params.iter().enumerate() {
                let is_via = signature
                    .and_then(|sig| sig.parameters.get(index))
                    .map_or(param.mode == Mode::Via, lang_ty::Parameter::is_via_like);
                if let Some(formal) = formals.get(index).copied().flatten() {
                    for (selected, obligation) in [
                        (
                            export.summary.writes.contains(&index),
                            Obligation::Write(formal),
                        ),
                        (
                            export.summary.retained.contains(&index),
                            Obligation::StoreShare(formal),
                        ),
                        (
                            export.summary.alloc_into_mut.contains(&index),
                            Obligation::AllocIntoMut(formal),
                        ),
                    ] {
                        if selected {
                            self.rules.push(Rule {
                                premises: Vec::new(),
                                conclusion: Fact { owner, obligation },
                            });
                        }
                    }
                    if is_via
                        && !export.domain.is_empty()
                        && export
                            .domain
                            .all_at(via_axis, |actual| actual == Input::Shared)
                    {
                        self.rules.push(Rule {
                            premises: Vec::new(),
                            conclusion: Fact {
                                owner,
                                obligation: Obligation::NeedsSharing(formal),
                            },
                        });
                    }
                }
                if is_via {
                    via_axis += 1;
                }
            }
            if !export.domain.is_empty()
                && let Some(signature) = self.program.callables.get(&id)
            {
                for (index, (_, axis)) in member_axes(signature, &formals).into_iter().enumerate() {
                    for required in [
                        SchemaRequirement::Writable,
                        SchemaRequirement::Exclusive,
                        SchemaRequirement::Shared,
                    ] {
                        if export
                            .domain
                            .all_at(via_axis + index, |mode| required.accepts(mode.access()))
                        {
                            self.rules.push(Rule {
                                premises: Vec::new(),
                                conclusion: Fact {
                                    owner,
                                    obligation: Obligation::Schema(axis.clone(), required),
                                },
                            });
                        }
                    }
                }
            }
            self.import_snapshot_contract(owner, &formals, &export.summary);
            self.higher_order
                .add_interface(owner, formals, &export.summary);
        }
    }

    pub(super) fn imported_call(
        &mut self,
        ctx: &Context,
        ledger: &mut Ledger,
        function: &Function,
        signature: Option<&'program Callable>,
        export: &Export,
        (arguments, spans, span, invocation): (&[CallArgument], &[Span], Span, &[InvocationSite]),
    ) -> Datum {
        let (formals, via) = imported_parameters(function, signature);
        let frozen = ledger.clone();
        let entry = CallEntry {
            arguments,
            spans,
            span,
            invocation,
            environment: None,
            ledger: &frozen,
        };
        let summary = if export.domain.is_empty() {
            Some(&export.summary)
        } else {
            signature.and_then(|signature| {
                self.select_imported_summary(export, signature, &formals, &entry)
            })
        };
        let Some(summary) = summary else {
            if ctx.reachable && !ctx.probing_defer {
                self.error(
                    Code::E0520,
                    span,
                    "arguments do not match a published via mode",
                );
            }
            return self.snapshot_value(span);
        };
        self.record_snapshot_call(
            ctx,
            (function.name.span, &formals),
            (span, &frozen),
            (arguments, spans),
        );
        // Replaying storage must not re-perform the callback's effects
        // outside the handlers at its original invocation.
        if invocation.is_empty()
            && let Some(signature) = signature
        {
            self.charge_imported_effects(
                ctx,
                &frozen,
                function.name.span,
                signature,
                summary,
                span,
            );
        }
        if ctx.reachable && !ctx.probing_defer {
            if let Some(signature) = signature {
                self.record_callable_arguments(
                    ctx,
                    (function.name.span, &formals),
                    signature,
                    arguments,
                    spans,
                    (span, ledger),
                );
                for (index, axis) in member_axes(signature, &formals) {
                    if let Some(((.., argument), &argument_span)) = arguments
                        .iter()
                        .zip(spans)
                        .find(|((position, ..), _)| *position == index)
                    {
                        self.link_schema_argument(
                            ctx,
                            function.name.span,
                            axis,
                            argument,
                            argument_span,
                        );
                    }
                }
            }
            for ((position, mode, argument), &argument_span) in arguments.iter().zip(spans) {
                if *mode == Mode::Via
                    && let Some(formal) = formals.get(*position).copied().flatten()
                {
                    self.forward_via_input(
                        ctx,
                        ledger,
                        argument,
                        (function.name.span, formal),
                        argument_span,
                    );
                }
                let formal_param_ty = self.callback_parameter(
                    ctx.application(span),
                    function.name.span,
                    *position,
                    signature,
                );
                let invoked = summary.invoked.contains(position);
                let guard = self.imported_condition(
                    function.name.span,
                    crate::EffectSubject::Invoke(*position),
                    span,
                );
                if invoked {
                    let first = self.rules.len();
                    self.link_invocation(ctx, argument);
                    for source in argument.root_dependencies() {
                        self.seed(ctx, Obligation::Invoke(source));
                    }
                    self.condition_range(first, span, &guard);
                }
                if let Some(formal_ty) = &formal_param_ty
                    && formal_ty.contains_any_open_effect_callable()
                {
                    let arg_ty = self.ty(argument_span).clone();
                    let first = self.rules.len();
                    let cb_unhandled = self.charge_open_callback_arg(
                        ctx,
                        &frozen,
                        super::named::OpenCallbackArg {
                            formal_ty,
                            arg_ty: &arg_ty,
                            value: argument,
                            arg_span: argument_span,
                            invocation: None,
                            charge: invoked,
                        },
                    );
                    self.condition_range(first, span, &guard);
                    if cb_unhandled {
                        for ((_, other_mode, other_val), &other_span) in arguments.iter().zip(spans)
                        {
                            if matches!(other_mode, Mode::Mut | Mode::Ref) {
                                let code = if *other_mode == Mode::Mut {
                                    Code::E0523
                                } else {
                                    Code::E0524
                                };
                                if other_val
                                    .roots
                                    .iter()
                                    .any(|root| root.mode == Access::Shared)
                                {
                                    self.error(
                                        code,
                                        other_span,
                                        "shared writable source cannot downgrade to mut/ref across an unhandled effect or open @..",
                                    );
                                }
                                self.record_non_shared_downgrade(
                                    ctx,
                                    other_val,
                                    code,
                                    Vec::new(),
                                    other_span,
                                );
                            }
                        }
                    }
                }
                if summary.writes.contains(position) {
                    self.mutate(ctx, &frozen, argument, argument_span);
                    if matches!(mode, Mode::Mut | Mode::Shared | Mode::New | Mode::Via) {
                        for origin in argument.origins().filter(|origin| {
                            origin.mode.writes()
                                && (!origin.new
                                    || *mode == Mode::New
                                        && ctx.formals.contains(&Some(origin.region.source)))
                        }) {
                            self.seed(ctx, Obligation::WriteExisting(origin.region.source));
                            for dep in origin.dependency_spans() {
                                self.seed(ctx, Obligation::Write(dep));
                            }
                        }
                    }
                }
                if summary.alloc_into_mut.contains(position) {
                    let growth_escape = argument.roots.iter().any(|origin| {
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
                    if ctx.active_region == crate::flow::AllocRegion::CallerAlloc {
                        for origin in &argument.roots {
                            if ctx.formals.contains(&Some(origin.region.source)) {
                                self.seed(ctx, Obligation::AllocIntoMut(origin.region.source));
                            }
                        }
                    }
                }
                if summary.independent_retention.contains(position) {
                    ledger.mark_retained(argument);
                    for source in argument.root_dependencies() {
                        self.seed(ctx, Obligation::Retain(source));
                        self.seed(ctx, Obligation::Share(source));
                    }
                }
            }
            let storage = self.decode_imported_storage(
                function.name.span,
                signature,
                summary,
                formals.clone(),
                via.clone(),
            );
            if (!storage.updates.is_empty() || storage.flow.is_some())
                && !self.apply_callable_storage(ctx, storage, &entry, ledger, false)
            {
                self.error(
                    Code::E0520,
                    span,
                    "published storage update has no writable target",
                );
            }
            ledger.no_continuation |= summary.nonreturning || self.ty(span) == &Ty::Never;
        }
        let observed = frozen.with_storage_samples(ledger);
        let entry = CallEntry {
            ledger: &observed,
            ..entry
        };
        let mut out = self.imported_result(
            function.name.span,
            &formals,
            &via,
            summary,
            self.ty(span),
            &entry,
        );
        if summary.returns_caller_alloc {
            for root in &mut out.roots {
                if root.alloc_region == crate::flow::AllocRegion::StaticOrGc {
                    root.alloc_region = ctx.active_region;
                }
            }
        }
        for &param_idx in &summary.region_to_return {
            if let Some((_, _, arg_datum)) = arguments.iter().find(|(pos, _, _)| *pos == param_idx)
            {
                for origin in arg_datum.origins() {
                    if matches!(origin.alloc_region, crate::flow::AllocRegion::Local { .. }) {
                        let extra = Datum::source_in(
                            function.name.span,
                            Access::Immutable,
                            false,
                            origin.alloc_region,
                        );
                        let key = Coordinate::Field(format!("__region_{}", out.members.len()));
                        out.members.insert(key, extra);
                    }
                }
            }
        }
        if function.signature.result_mode == Mode::Ref && !function.is_with {
            out.requires_new = false;
            out.trivially_fresh = false;
            for member in out.members.values_mut() {
                member.requires_new = false;
                member.trivially_fresh = false;
                member.transform(&mut |origin| {
                    origin.fix_mode(origin.mode.project(Access::Ref));
                    origin.new = false;
                });
            }
            let has_live_member = out
                .members
                .values()
                .flat_map(Datum::origins)
                .any(|o| o.mode != Access::Immutable);
            let all_fresh_or_immutable_roots = !out.roots.is_empty()
                && out
                    .roots
                    .iter()
                    .all(|root| root.new || root.mode == Access::Immutable);
            for root in &mut out.roots {
                let next = if all_fresh_or_immutable_roots {
                    if has_live_member {
                        Access::Ref
                    } else {
                        Access::Immutable
                    }
                } else {
                    root.mode.project(Access::Ref)
                };
                root.fix_mode(next);
                root.new = false;
            }
        } else if function.is_with
            && matches!(
                function.signature.result_mode,
                Mode::Mut | Mode::Ref | Mode::Shared
            )
        {
            let access = Access::from_mode(function.signature.result_mode);
            out.requires_new = false;
            out.trivially_fresh = false;
            if out.roots.is_empty() {
                out = Datum::source_in(span, access, false, ctx.active_region);
            }
            for root in &mut out.roots {
                root.fix_mode(access);
                root.new = false;
                if matches!(access, Access::Mut | Access::Ref) {
                    root.call_scoped_access = true;
                    root.anchor_scopes.insert(ctx.scope);
                }
            }
            if matches!(access, Access::Mut | Access::Ref) {
                for member in out.members.values_mut() {
                    member.requires_new = false;
                    member.trivially_fresh = false;
                    for root in &mut member.roots {
                        root.new = false;
                        root.call_scoped_access = true;
                        root.anchor_scopes.insert(ctx.scope);
                    }
                }
            }
        }
        out
    }

    pub(super) fn imported_draft_storage(
        &mut self,
        owner: Span,
        entry: &CallEntry<'_>,
    ) -> Option<CallStorage> {
        let id = self.definition(owner)?;
        let function = self.function_syntax(id)?;
        let signature = self.program.callables.get(&id)?.as_ref();
        let export = self.imports.functions.get(&id)?;
        let (formals, via) = imported_parameters(function, Some(signature));
        let summary = if export.domain.is_empty() {
            &export.summary
        } else {
            self.select_imported_summary(export, signature, &formals, entry)?
        };
        Some(self.decode_imported_storage(owner, Some(signature), summary, formals, via))
    }

    fn decode_imported_storage(
        &mut self,
        owner: Span,
        signature: Option<&'program Callable>,
        summary: &Summary,
        formals: Vec<Option<Span>>,
        via: BTreeSet<Span>,
    ) -> CallStorage {
        let updates = summary
            .storage_updates
            .iter()
            .filter_map(|update| {
                let source = formals.get(update.formal).copied().flatten()?;
                let mut ty = signature?.parameters.get(update.formal)?.ty.clone();
                for coordinate in &update.path {
                    ty = self
                        .schema_member(&ty, coordinate)
                        .map_or(Ty::Unknown, |member| member.ty);
                }
                let value = self.exported_value(
                    owner,
                    &formals,
                    PublishedValue {
                        sources: &update.sources,
                        callbacks: &update.callback_returns,
                        projections: &update.snapshot_projections,
                        allocations: &update.allocations,
                        constructs: update.constructs,
                    },
                    &ty,
                );
                let mut region = Region::root(source);
                region.selection.clone_from(&update.path);
                Some((
                    region,
                    Replacement {
                        value,
                        definite: update.definite,
                    },
                ))
            })
            .collect();
        let flow = summary.storage_flow.as_ref().map(|flow| {
            self.load_storage_flow((owner, owner), &formals, flow, |update| {
                let source = formals.get(update.formal).copied().flatten()?;
                let mut target = Region::root(source);
                target.selection.clone_from(&update.path);
                Some(target)
            })
        });
        CallStorage {
            formals,
            via,
            updates,
            flow,
            ..CallStorage::default()
        }
    }

    pub(super) fn imported_callback_result(
        &mut self,
        function: &Function,
        signature: &'program Callable,
        export: &Export,
        entry: &CallEntry<'_>,
    ) -> Option<Datum> {
        let (formals, via) = imported_parameters(function, Some(signature));
        let summary = if export.domain.is_empty() {
            &export.summary
        } else {
            self.select_imported_summary(export, signature, &formals, entry)?
        };
        let owner = function.name.span;
        if !self.resolving_interface_results.insert(owner) {
            return None;
        }
        let result = self.imported_result(owner, &formals, &via, summary, &signature.result, entry);
        self.resolving_interface_results.remove(&owner);
        Some(result)
    }

    fn imported_result(
        &mut self,
        owner: Span,
        formals: &[Option<Span>],
        via: &BTreeSet<Span>,
        summary: &Summary,
        ty: &'program Ty,
        entry: &CallEntry<'_>,
    ) -> Datum {
        if summary.return_sources.is_empty()
            && summary.callback_returns.is_empty()
            && summary.snapshot_returns.is_empty()
            && summary.return_allocations.is_empty()
            && !summary.constructs
        {
            return if self.program.is_value(ty) {
                Datum::default()
            } else {
                Datum::source(entry.span, Access::Immutable, false)
            };
        }
        let template = self.exported_value(
            owner,
            formals,
            PublishedValue {
                sources: &summary.return_sources,
                callbacks: &summary.callback_returns,
                projections: &summary.snapshot_returns,
                allocations: &summary.return_allocations,
                constructs: summary.constructs,
            },
            ty,
        );
        let mut result = self.instantiate_return(formals, via, entry, &template, &mut Vec::new());
        self.prune_immutable_members(ty, &mut result);
        result
    }

    pub(in crate::check) fn charge_imported_effects(
        &mut self,
        ctx: &Context,
        ledger: &Ledger,
        owner: Span,
        signature: &Callable,
        summary: &Summary,
        span: Span,
    ) {
        self.charge_row_arguments(
            ctx,
            ledger,
            signature,
            span,
            super::named::RowSource::Imported(owner, summary),
        );
        for (subject, obligation) in
            self.imported_effect_obligations(owner, signature, summary, ctx.application(span))
        {
            let start = self.rules.len();
            self.use_effect(ctx, ledger, obligation, span, None);
            let guard = self.imported_condition(owner, subject, span);
            self.condition_range(start, span, &guard);
        }
    }

    pub(in crate::check) fn imported_effect_obligations(
        &self,
        owner: Span,
        signature: &Callable,
        summary: &Summary,
        span: Span,
    ) -> Vec<(crate::EffectSubject, Obligation)> {
        let mount = self
            .program
            .hir
            .file(owner.file)
            .path
            .iter()
            .next()
            .and_then(std::ffi::OsStr::to_str)
            .unwrap_or("pkg");
        let mut obligations = Vec::new();
        for (index, applied) in self.applied_labels(signature, span).iter().enumerate() {
            let mut uses = summary
                .effect_uses
                .iter()
                .filter(|term| term.declaration == index)
                .peekable();
            if uses.peek().is_none() {
                obligations.push((
                    crate::EffectSubject::Effect(index, None),
                    Obligation::Effect(applied.clone()),
                ));
            }
            for term in uses {
                if let Some(name) = &term.operation {
                    let actual = name
                        .strip_prefix("pkg/")
                        .map_or_else(|| name.clone(), |relative| format!("{mount}/{relative}"));
                    if let Some(operation) = self
                        .effect_operations(applied)
                        .into_iter()
                        .find(|operation| self.program.hir.export_name(operation.id) == actual)
                    {
                        let name = self.program.hir.definition(operation.id).name.value.clone();
                        obligations.push((
                            crate::EffectSubject::Effect(index, Some(name)),
                            Obligation::Operation(operation),
                        ));
                        continue;
                    }
                }
                obligations.push((
                    crate::EffectSubject::Effect(index, None),
                    Obligation::Effect(applied.clone()),
                ));
            }
        }
        obligations
    }

    fn select_imported_summary<'a>(
        &self,
        export: &'a Export,
        signature: &Callable,
        formals: &[Option<Span>],
        entry: &CallEntry<'_>,
    ) -> Option<&'a Summary> {
        let mut actual = Vec::new();
        for (index, formal) in signature.parameters.iter().enumerate() {
            if formal.is_via_like() {
                let (_, mode, _) = entry
                    .arguments
                    .iter()
                    .find(|(position, ..)| *position == index)?;
                actual.push(Input::from_mode(*mode));
            }
        }
        for (index, axis) in member_axes(signature, formals) {
            let (_, &span) = entry
                .arguments
                .iter()
                .zip(entry.spans)
                .find(|((position, ..), _)| *position == index)?;
            let mut ty = self.ty(span).clone();
            let mut mode = Mode::Plain;
            for coord in &axis.selection {
                let member = self.schema_member(&ty, coord)?;
                ty = member.ty;
                mode = member.mode.mode;
            }
            actual.push(Input::from_mode(mode));
        }
        let summary = export.domain.select(&actual)?;
        Some(if actual.iter().any(Option::is_none) {
            &export.summary
        } else {
            summary
        })
    }

    pub(super) fn exported_value(
        &mut self,
        owner: Span,
        formals: &[Option<Span>],
        PublishedValue {
            sources,
            callbacks,
            projections,
            allocations,
            constructs,
        }: PublishedValue<'_>,
        ty: &Ty,
    ) -> Datum {
        let implicit = constructs && allocations.is_empty();
        let mut value = if implicit
            && sources.iter().all(|source| !source.result_path.is_empty())
            && callbacks
                .iter()
                .all(|callback| !callback.result_path.is_empty())
        {
            Datum::source(owner, Access::Mut, true)
        } else {
            let mut d = Datum::default();
            if constructs {
                d.requires_new = true;
            }
            d
        };
        for source in sources {
            let Some(formal) = formals.get(source.formal).copied().flatten() else {
                continue;
            };
            let mut origin = Datum::source(
                formal,
                source.access,
                constructs && source.result_path.is_empty(),
            );
            for root in &mut origin.roots {
                root.region.selection.clone_from(&source.source_path);
            }
            self.exported_path(&mut value, &source.result_path, ty, owner, implicit)
                .roots
                .extend(origin.into_inner().roots);
        }
        for callback in callbacks {
            let results = self.exported_callback(owner, formals, callback);
            self.exported_path(&mut value, &callback.result_path, ty, owner, implicit)
                .roots
                .extend(results);
        }
        let mut qualification = BTreeMap::new();
        let mut array_layouts = BTreeMap::new();
        for allocation in allocations {
            let mut source = Datum::source(owner, allocation.access, allocation.new);
            for root in &mut source.roots {
                root.return_allocation = Some(AllocationIdentity {
                    index: allocation.index,
                    summarized: allocation.summarized,
                });
                root.array_extent = allocation.array_extent;
                root.clone_member = allocation.clone_member;
                root.opaque_new = allocation.opaque_new;
            }
            self.exported_path(&mut value, &allocation.path, ty, owner, false)
                .roots
                .extend(source.into_inner().roots);
            if !allocation.path.is_empty() {
                *qualification.entry(&allocation.path).or_insert(true) &= allocation.qualified;
            }
            array_layouts
                .entry(&allocation.path)
                .and_modify(|len| {
                    if *len != allocation.array_len {
                        *len = None;
                    }
                })
                .or_insert(allocation.array_len);
        }
        for (path, qualified) in qualification {
            let node = self.exported_path(&mut value, path, ty, owner, false);
            node.requires_new = qualified && node.roots.iter().all(|root| root.new);
        }
        for projection in projections {
            let node = self.exported_path(&mut value, &projection.path, ty, owner, implicit);
            let preserve_unobserved = projection.observation.is_some()
                && projections.iter().any(|other| {
                    other.observation.is_none()
                        && other.path == projection.path
                        && other.origin.source == projection.origin.source
                        && other.allocation == projection.allocation
                });
            self.restore_snapshot_projection(owner, formals, node, projection, preserve_unobserved);
        }
        if value.roots.is_empty() && !projections.is_empty() && !value.members.is_empty() {
            value.roots = Datum::source(owner, Access::Immutable, false)
                .into_inner()
                .roots;
        }
        for (path, len) in array_layouts {
            if let Some(len) = len
                && !sources
                    .iter()
                    .any(|source| path.starts_with(&source.result_path))
                && !callbacks
                    .iter()
                    .any(|callback| path.starts_with(&callback.result_path))
            {
                let node = self.exported_path(&mut value, path, ty, owner, false);
                if len <= node.members.len()
                    && (0..len).all(|index| {
                        node.members
                            .contains_key(&Coordinate::Index(index.to_string()))
                    })
                {
                    node.array_len = Some(len);
                }
            }
        }
        value
    }

    fn exported_path<'value>(
        &self,
        mut node: &'value mut Datum,
        path: &[Coordinate],
        ty: &Ty,
        owner: Span,
        constructs: bool,
    ) -> &'value mut Datum {
        let mut ty = ty.clone();
        for (depth, coord) in path.iter().enumerate() {
            let schema = self.schema_member(&ty, coord);
            ty = match (&ty, coord) {
                (Ty::Map(key, _) | Ty::Set(key), Coordinate::MapKey) => (**key).clone(),
                _ => schema
                    .as_ref()
                    .map_or(Ty::Unknown, |member| member.ty.clone()),
            };
            node = node.members.entry(coord.clone()).or_insert_with(|| {
                if constructs && depth + 1 < path.len() {
                    let mode = schema.as_ref().map_or(Mode::Mut, |member| member.mode.mode);
                    Datum::source(owner, Access::from_mode(mode), true)
                } else {
                    Datum::default()
                }
            });
        }
        node
    }

    fn exported_callback(
        &mut self,
        owner: Span,
        formals: &[Option<Span>],
        callback: &CallbackReturn,
    ) -> Vec<Origin> {
        let Some(source) = formals.get(callback.receiver).copied().flatten() else {
            return Vec::new();
        };
        let mut receiver = Datum::source(source, Access::Mut, false);
        for root in &mut receiver.roots {
            root.region.selection.clone_from(&callback.receiver_path);
        }
        let mut inputs = vec![Vec::new()];
        for argument in &callback.arguments {
            let value = self.exported_value(
                owner,
                formals,
                PublishedValue {
                    sources: &argument.sources,
                    callbacks: &argument.callback_returns,
                    projections: &argument.snapshot_projections,
                    allocations: &argument.allocations,
                    constructs: argument.constructs,
                },
                &Ty::Unknown,
            );
            let alternatives: Vec<_> = argument
                .modes
                .iter()
                .map(|mode| {
                    let mut value = value.clone();
                    let mode = match *mode {
                        InvocationMode::Input(input) => input.mode(),
                        InvocationMode::Formal(index) => {
                            let formal = formals.get(index).copied().flatten();
                            for root in &mut value.roots {
                                root.inherits_mode = formal == Some(root.region.source);
                            }
                            Mode::Via
                        }
                    };
                    (argument.position, mode, value)
                })
                .collect();
            inputs = inputs
                .into_iter()
                .flat_map(|args| {
                    alternatives.iter().map(move |input| {
                        let mut args = args.clone();
                        args.push(input.clone());
                        args
                    })
                })
                .collect();
        }
        let mut origins = Vec::new();
        for arguments in inputs {
            let spans = vec![owner; arguments.len()];
            let template = self.callback_template(CallbackResult {
                receiver: receiver.clone(),
                arguments,
                spans,
                site: vec![InvocationSite {
                    span: owner,
                    ordinal: callback.invocation,
                }],
                ordinal: callback.invocation,
            });
            let mut placeholder = Datum::source(owner, Access::Ref, false);
            for root in &mut placeholder.roots {
                root.region.selection.clone_from(&callback.source_path);
                root.callback_result = Some(CallbackOrigin {
                    template,
                    cap: callback.cap,
                });
            }
            origins.extend(placeholder.into_inner().roots);
        }
        origins
    }
}
