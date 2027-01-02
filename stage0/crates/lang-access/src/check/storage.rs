use std::collections::{BTreeMap, BTreeSet};

use lang_source::span::Span;

use super::{
    Analyzer, CallEdge, Datum, DefinitionCheck, Ledger, Region, Replacement, collect,
    collect_scoped,
};
use crate::flow::{Coordinate, InvocationSite, StorageFlow};
use lang_ty::TypedProgram;

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum ReadSite {
    Source(Span, Coordinate),
    Derive(Span),
    Clone(Span),
    Imported(Span, usize),
    Forwarded(Span, Vec<InvocationSite>, usize),
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum ReplaySite {
    Callback(Span),
    Derive(usize),
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct CallStorage {
    pub formals: Vec<Option<Span>>,
    pub via: BTreeSet<Span>,
    pub updates: BTreeMap<Region, Replacement>,
    pub flow: Option<StorageFlow>,
    pub result: Option<Datum>,
    pub normal_exit: bool,
}

impl CallStorage {
    pub(super) fn updates_of(function: &DefinitionCheck) -> Self {
        Self {
            formals: function.formals.clone(),
            via: function.via.clone(),
            updates: function.updates.clone(),
            flow: function.storage_flow.clone(),
            normal_exit: function.normal_exit,
            result: None,
        }
    }

    fn join(self, other: Self) -> Self {
        if !self.normal_exit {
            return other;
        }
        if !other.normal_exit {
            return self;
        }
        Self {
            flow: join_flows([(&self.updates, &self.flow), (&other.updates, &other.flow)]),
            updates: Ledger::join_updates(vec![&self.updates, &other.updates]),
            result: self
                .result
                .into_iter()
                .chain(other.result)
                .reduce(Datum::joined),
            ..self
        }
    }

    fn values(&self) -> impl Iterator<Item = &Datum> {
        self.updates
            .values()
            .map(|update| &update.value)
            .chain(&self.result)
            .chain(self.flow.iter().flat_map(StorageFlow::values))
    }

    fn clear_activation_choices(&mut self) {
        let values = self
            .updates
            .values_mut()
            .map(|update| &mut update.value)
            .chain(&mut self.result);
        let values = values.chain(self.flow.iter_mut().flat_map(StorageFlow::values_mut));
        for value in values {
            value.transform(&mut |origin| origin.branches.clear());
        }
    }

    fn total_size(&self) -> usize {
        self.values().map(Datum::size).sum()
    }

    fn representable(&self, depth: usize, max_size: usize) -> bool {
        self.updates
            .keys()
            .all(|target| target.selection.len() <= depth)
            && self.values().all(|value| {
                value_depth(value) <= depth
                    && value.size() <= max_size
                    && value
                        .origins()
                        .all(|origin| origin.callback_result.is_none())
            })
            && self.total_size() <= max_size
    }
}

pub(super) struct StorageExit {
    pub updates: BTreeMap<Region, Replacement>,
    pub flow: Option<StorageFlow>,
}

impl StorageExit {
    pub(super) fn join(exits: &[Self]) -> Self {
        Self {
            updates: Ledger::join_updates(exits.iter().map(|exit| &exit.updates).collect()),
            flow: join_flows(exits.iter().map(|exit| (&exit.updates, &exit.flow))),
        }
    }
}

fn join_flows<'a>(
    paths: impl IntoIterator<Item = (&'a BTreeMap<Region, Replacement>, &'a Option<StorageFlow>)>,
) -> Option<StorageFlow> {
    let paths: Vec<_> = paths.into_iter().collect();
    paths.iter().any(|(_, flow)| flow.is_some()).then(|| {
        StorageFlow::join(paths.into_iter().map(|(updates, flow)| {
            flow.clone()
                .unwrap_or_else(|| StorageFlow::writes(updates.clone()))
        }))
    })
}

fn value_depth(value: &Datum) -> usize {
    let paths = value
        .roots
        .iter()
        .map(|root| root.region.selection.len().max(root.reception.len()));
    paths
        .chain(value.members.values().map(|member| 1 + value_depth(member)))
        .max()
        .unwrap_or_default()
}

fn function_depth(function: &DefinitionCheck) -> usize {
    function
        .updates
        .iter()
        .map(|(target, update)| target.selection.len().max(value_depth(&update.value)))
        .chain(function.returns.iter().map(value_depth))
        .chain(
            function
                .storage_flow
                .iter()
                .flat_map(StorageFlow::values)
                .map(value_depth),
        )
        .max()
        .unwrap_or_default()
}

// The base point for recursive calls has no finite normal execution. Each pass
// adds the continuations justified by the previous pass and repeats the ordinary
// ledger transfer, so sites following a call see the stabilized values.
#[allow(clippy::too_many_arguments)]
pub(super) fn solve_recursive_storage<'a>(
    program: &'a TypedProgram,
    imports: &'a crate::ImportedAccess,
    no: lang_source::target::NoProfile,
    reachable_stdlib: Option<&std::collections::HashSet<lang_hir::DefinitionId>>,
    tainted_defs: &'a BTreeSet<lang_hir::DefinitionId>,
    tainted_stmt_spans: &BTreeSet<Span>,
    prior_error_spans: &[Span],
) -> Analyzer<'a> {
    let discovery = collect(
        program,
        imports,
        no,
        reachable_stdlib,
        tainted_defs,
        tainted_stmt_spans,
        prior_error_spans,
        BTreeMap::new(),
        BTreeMap::new(),
    );
    let mut targets = discovery.recursive_calls.clone();
    if targets.is_empty() {
        return discovery;
    }
    let mut opaque = BTreeSet::new();
    let mut reads = discovery.storage_read_sites.clone();
    // Compute the transitive call closure starting from recursive targets so intermediate
    // fixpoint passes only re-analyze recursive functions and their transitive callees.
    let active_owners_for = |targets: &BTreeSet<Span>, edges: &[CallEdge]| -> BTreeSet<Span> {
        let mut active = targets.clone();
        let mut worklist: Vec<Span> = targets.iter().copied().collect();
        while let Some(caller) = worklist.pop() {
            for edge in edges {
                if edge.caller_owner == caller && active.insert(edge.callee_owner) {
                    worklist.push(edge.callee_owner);
                }
            }
        }
        active
    };
    let mut active_owners = active_owners_for(&targets, &discovery.call_edges);
    loop {
        let mut summaries: BTreeMap<_, _> = targets
            .difference(&opaque)
            .map(|&owner| (owner, CallStorage::default()))
            .collect();
        if summaries.is_empty() {
            return discovery;
        }
        // Allow compositions of the tracked paths. A recursively growing heap
        // path, expanding value graph, or invocation-local callback ID needs
        // an opaque call model.
        let depth = discovery
            .functions
            .iter()
            .filter(|function| targets.contains(&function.owner))
            .map(function_depth)
            .max()
            .unwrap_or_default()
            .saturating_add(targets.len().min(3))
            .min(8);
        const MAX_SUMMARY_SIZE: usize = 64;
        const MAX_PASSES: usize = 8;
        let mut passes = 0;
        loop {
            passes += 1;
            let pass = collect_scoped(
                program,
                imports,
                no,
                reachable_stdlib,
                tainted_defs,
                tainted_stmt_spans,
                prior_error_spans,
                summaries.clone(),
                reads,
                Some(&active_owners),
            );
            reads = pass.storage_read_sites.clone();
            let old_len = targets.len();
            targets.extend(pass.recursive_calls.iter().copied());
            if old_len != targets.len() {
                active_owners = active_owners_for(&targets, &discovery.call_edges);
                for edge in &pass.call_edges {
                    if active_owners.contains(&edge.caller_owner) {
                        active_owners.insert(edge.callee_owner);
                    }
                }
                break;
            }
            let mut next = BTreeMap::new();
            for (&owner, previous) in &summaries {
                let Some(function) = pass
                    .functions
                    .iter()
                    .find(|function| function.owner == owner)
                else {
                    next.insert(owner, previous.clone());
                    continue;
                };
                let mut current = CallStorage::updates_of(function);
                current.result = function.returns.iter().cloned().reduce(Datum::joined);
                current.clear_activation_choices();
                let expanded = previous.clone().join(current);
                let prev_size = previous.total_size();
                let next_size = expanded.total_size();
                let exploding = passes >= 2 && next_size > prev_size.saturating_mul(2).max(32);
                if !expanded.representable(depth, MAX_SUMMARY_SIZE)
                    || exploding
                    || (passes >= MAX_PASSES && &expanded != previous)
                {
                    opaque.insert(owner);
                }
                next.insert(owner, expanded);
            }
            if next.keys().any(|owner| opaque.contains(owner)) {
                // An opaque callee may add normal paths. Restart its callers
                // from the base point before relying on any write guarantees.
                break;
            }
            if next == summaries {
                // Summaries have stabilized over the recursive closure; run one final
                // full-program pass with the converged recursive summaries.
                return collect(
                    program,
                    imports,
                    no,
                    reachable_stdlib,
                    tainted_defs,
                    tainted_stmt_spans,
                    prior_error_spans,
                    summaries,
                    reads,
                );
            }
            summaries = next;
        }
    }
}
