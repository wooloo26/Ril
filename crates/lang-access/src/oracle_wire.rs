//! Canonical typed wire DTO for the Lean 4 `HornOracle` boundary (`formal/HornOracle.lean`).
//!
//! Keeps the Rust summary representation (`crate::summary`) and the Lean 4 oracle JSON schema
//! locked together via typed `Serialize`/`Deserialize` structs rather than ad-hoc `json!` maps.

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::{
    Access, CallbackArgument, CallbackModeCall, CallbackReturn, Coordinate, EffectUse, Input,
    Invocation, InvocationMode, ReturnAllocation, ReturnSource, SnapshotArgument, SnapshotCall,
    SnapshotGraph, SnapshotInput, SnapshotOrigin, SnapshotProjection, SnapshotProvider,
    StorageStep, StorageTransfer, StorageUpdate, Summary, ViaDomain,
};

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct WireCoordinate {
    pub kind: String,
    pub key: String,
}

impl From<&Coordinate> for WireCoordinate {
    fn from(coordinate: &Coordinate) -> Self {
        match coordinate {
            Coordinate::Field(key) => Self {
                kind: "field".to_owned(),
                key: key.clone(),
            },
            Coordinate::Index(key) => Self {
                kind: "index".to_owned(),
                key: key.clone(),
            },
            Coordinate::Dynamic => Self {
                kind: "dynamic".to_owned(),
                key: String::new(),
            },
            Coordinate::MapKey => Self {
                kind: "map-key".to_owned(),
                key: String::new(),
            },
            Coordinate::ArrayTail(start) => Self {
                kind: "array-tail".to_owned(),
                key: start.to_string(),
            },
        }
    }
}

pub fn access_number(access: Access) -> usize {
    match access {
        Access::Immutable => 0,
        Access::Ref => 1,
        Access::Mut => 2,
        Access::Shared => 3,
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct WireSource {
    pub formal: usize,
    pub source_path: Vec<WireCoordinate>,
    pub result_path: Vec<WireCoordinate>,
    pub access: usize,
}

impl From<&ReturnSource> for WireSource {
    fn from(source: &ReturnSource) -> Self {
        Self {
            formal: source.formal,
            source_path: source
                .source_path
                .iter()
                .map(WireCoordinate::from)
                .collect(),
            result_path: source
                .result_path
                .iter()
                .map(WireCoordinate::from)
                .collect(),
            access: access_number(source.access),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct WireInvocation {
    pub receiver: usize,
    pub parameter: usize,
    pub input: Option<Input>,
    pub formal: Option<usize>,
    pub preserves_input: bool,
}

impl From<&Invocation> for WireInvocation {
    fn from(invoke: &Invocation) -> Self {
        let (input, formal) = match invoke.mode {
            InvocationMode::Input(input) => (Some(input), None),
            InvocationMode::Formal(formal) => (None, Some(formal)),
        };
        Self {
            receiver: invoke.receiver,
            parameter: invoke.parameter,
            input,
            formal,
            preserves_input: invoke.preserves_input,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct WireSnapshotInput {
    pub formal: usize,
    pub path: Vec<WireCoordinate>,
    pub replaced: Vec<Vec<WireCoordinate>>,
}

impl From<&SnapshotInput> for WireSnapshotInput {
    fn from(input: &SnapshotInput) -> Self {
        Self {
            formal: input.formal,
            path: input.path.iter().map(WireCoordinate::from).collect(),
            replaced: input
                .replaced
                .iter()
                .map(|path| path.iter().map(WireCoordinate::from).collect())
                .collect(),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct WireSnapshotOrigin {
    pub shape: Value,
    pub provider: Option<usize>,
}

impl From<&SnapshotOrigin> for WireSnapshotOrigin {
    fn from(root: &SnapshotOrigin) -> Self {
        Self {
            shape: json!([
                root.source,
                root.access,
                root.new,
                root.call_scoped,
                root.forwarded,
                root.detached
            ]),
            provider: root.provider,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct WireSnapshotProjection {
    pub shape: Value,
    pub live_callable_state: bool,
    pub origin: WireSnapshotOrigin,
}

impl From<&SnapshotProjection> for WireSnapshotProjection {
    fn from(projection: &SnapshotProjection) -> Self {
        Self {
            shape: json!([
                projection.path,
                projection.qualified,
                projection.allocation,
                projection.observation
            ]),
            live_callable_state: projection.live_callable_state,
            origin: WireSnapshotOrigin::from(&projection.origin),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct WireCallbackReturn {
    pub shape: CallbackReturn,
    pub projections: Vec<Vec<WireSnapshotProjection>>,
}

impl From<&CallbackReturn> for WireCallbackReturn {
    fn from(callback: &CallbackReturn) -> Self {
        fn take_projections(
            callback: &mut CallbackReturn,
            projections: &mut Vec<Vec<WireSnapshotProjection>>,
        ) {
            for argument in &mut callback.arguments {
                projections.push(
                    std::mem::take(&mut argument.snapshot_projections)
                        .iter()
                        .map(WireSnapshotProjection::from)
                        .collect(),
                );
                for nested in &mut argument.callback_returns {
                    take_projections(nested, projections);
                }
            }
        }
        let mut shape = callback.clone();
        let mut projections = Vec::new();
        take_projections(&mut shape, &mut projections);
        Self { shape, projections }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct WireSnapshotNode {
    pub shape: Value,
    pub roots: Vec<WireSnapshotOrigin>,
}

fn collect_snapshot_nodes(
    graph: &SnapshotGraph,
    path: &mut Vec<Coordinate>,
    nodes: &mut Vec<WireSnapshotNode>,
) {
    let roots = graph.roots.iter().map(WireSnapshotOrigin::from).collect();
    nodes.push(WireSnapshotNode {
        shape: json!([path, graph.new_root, graph.environment, graph.replaced]),
        roots,
    });
    for (key, child) in &graph.members {
        path.push(key.clone());
        collect_snapshot_nodes(child, path, nodes);
        path.pop();
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct WireSnapshotArgument {
    pub shape: Value,
    pub graph: Vec<WireSnapshotNode>,
}

impl From<&SnapshotArgument> for WireSnapshotArgument {
    fn from(argument: &SnapshotArgument) -> Self {
        let mut graph = Vec::new();
        collect_snapshot_nodes(&argument.graph, &mut Vec::new(), &mut graph);
        Self {
            shape: json!([argument.position, argument.mode, argument.whole_graph]),
            graph,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct WireSnapshotFactoryStep {
    pub shape: Value,
    pub arguments: Vec<WireSnapshotArgument>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct WireSnapshotCall {
    pub shape: Value,
    pub arguments: Vec<WireSnapshotArgument>,
    pub factory_steps: Vec<WireSnapshotFactoryStep>,
}

impl From<&SnapshotCall> for WireSnapshotCall {
    fn from(call: &SnapshotCall) -> Self {
        let factory_steps = call
            .factory_steps
            .iter()
            .map(|step| WireSnapshotFactoryStep {
                shape: json!([step.path, step.cap]),
                arguments: step
                    .arguments
                    .iter()
                    .map(WireSnapshotArgument::from)
                    .collect(),
            })
            .collect();
        Self {
            shape: json!([call.receiver, call.recursive_path]),
            arguments: call
                .arguments
                .iter()
                .map(WireSnapshotArgument::from)
                .collect(),
            factory_steps,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct WireStorageUpdate {
    pub formal: usize,
    pub path: Vec<WireCoordinate>,
    pub sources: Vec<WireSource>,
    pub callback_returns: Vec<WireCallbackReturn>,
    pub snapshot_projections: Vec<WireSnapshotProjection>,
    pub allocations: Vec<ReturnAllocation>,
    pub definite: bool,
    pub constructs: bool,
}

impl From<&StorageUpdate> for WireStorageUpdate {
    fn from(update: &StorageUpdate) -> Self {
        Self {
            formal: update.formal,
            path: update.path.iter().map(WireCoordinate::from).collect(),
            sources: update.sources.iter().map(WireSource::from).collect(),
            callback_returns: update
                .callback_returns
                .iter()
                .map(WireCallbackReturn::from)
                .collect(),
            snapshot_projections: update
                .snapshot_projections
                .iter()
                .map(WireSnapshotProjection::from)
                .collect(),
            allocations: update.allocations.clone(),
            definite: update.definite,
            constructs: update.constructs,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct WireStorageOperand {
    pub shape: Value,
    pub projections: Vec<WireSnapshotProjection>,
    pub callback_returns: Vec<WireCallbackReturn>,
}

impl From<&CallbackArgument> for WireStorageOperand {
    fn from(operand: &CallbackArgument) -> Self {
        Self {
            shape: json!([
                operand.position,
                operand.modes,
                operand.sources,
                operand.allocations,
                operand.constructs
            ]),
            projections: operand
                .snapshot_projections
                .iter()
                .map(WireSnapshotProjection::from)
                .collect(),
            callback_returns: operand
                .callback_returns
                .iter()
                .map(WireCallbackReturn::from)
                .collect(),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct WireStorageInvocation {
    pub receiver: WireStorageOperand,
    pub arguments: Vec<WireStorageOperand>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct WireStorageRead {
    pub shape: Value,
    pub base: WireStorageOperand,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct WireStorageObservedWrite {
    pub shape: Value,
    pub value: WireStorageOperand,
    pub definite: bool,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct WireStorageDerivation {
    pub index: usize,
    pub base: WireStorageOperand,
    pub updater: WireStorageOperand,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct WireStorageClone {
    pub index: usize,
    pub base: WireStorageOperand,
}

#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
pub struct WireStorageStep {
    pub write: Option<WireStorageUpdate>,
    pub invoke: Option<WireStorageInvocation>,
    pub read: Option<WireStorageRead>,
    pub write_observed: Option<WireStorageObservedWrite>,
    pub derivation: Option<WireStorageDerivation>,
    pub clone: Option<WireStorageClone>,
}

impl From<&StorageStep> for WireStorageStep {
    fn from(step: &StorageStep) -> Self {
        match step {
            StorageStep::Write(update) => Self {
                write: Some(WireStorageUpdate::from(update)),
                ..Self::default()
            },
            StorageStep::Invoke {
                receiver,
                arguments,
            } => Self {
                invoke: Some(WireStorageInvocation {
                    receiver: WireStorageOperand::from(receiver),
                    arguments: arguments.iter().map(WireStorageOperand::from).collect(),
                }),
                ..Self::default()
            },
            StorageStep::Read {
                index,
                base,
                coordinate,
                mode,
            } => Self {
                read: Some(WireStorageRead {
                    shape: json!([index, coordinate, mode]),
                    base: WireStorageOperand::from(base),
                }),
                ..Self::default()
            },
            StorageStep::WriteObserved {
                parent,
                member,
                value,
                definite,
            } => Self {
                write_observed: Some(WireStorageObservedWrite {
                    shape: json!([parent, member]),
                    value: WireStorageOperand::from(value),
                    definite: *definite,
                }),
                ..Self::default()
            },
            StorageStep::Derive {
                index,
                base,
                updater,
            } => Self {
                derivation: Some(WireStorageDerivation {
                    index: *index,
                    base: WireStorageOperand::from(base),
                    updater: WireStorageOperand::from(updater),
                }),
                ..Self::default()
            },
            StorageStep::Clone { index, base } => Self {
                clone: Some(WireStorageClone {
                    index: *index,
                    base: WireStorageOperand::from(base),
                }),
                ..Self::default()
            },
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct WireStorageFlow {
    pub interleaved: bool,
    pub paths: Vec<Vec<WireStorageStep>>,
}

impl From<&StorageTransfer> for WireStorageFlow {
    fn from(flow: &StorageTransfer) -> Self {
        match flow {
            StorageTransfer::Paths(paths) => Self {
                interleaved: false,
                paths: paths
                    .iter()
                    .map(|path| path.iter().map(WireStorageStep::from).collect())
                    .collect(),
            },
            StorageTransfer::Interleaved(steps) => Self {
                interleaved: true,
                paths: vec![steps.iter().map(WireStorageStep::from).collect()],
            },
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct WireSnapshotProvider {
    pub via_parameters: Vec<bool>,
    pub inputs: Vec<WireSnapshotInput>,
    pub calls: Vec<WireSnapshotCall>,
    pub captured_slots: Vec<bool>,
    pub storage_updates: Vec<WireStorageUpdate>,
    pub storage_flow: Option<WireStorageFlow>,
    pub returns: Vec<WireSnapshotProjection>,
    pub callback_returns: Vec<WireCallbackReturn>,
    pub returns_new: bool,
}

impl From<&SnapshotProvider> for WireSnapshotProvider {
    fn from(provider: &SnapshotProvider) -> Self {
        Self {
            via_parameters: provider.via_parameters.clone(),
            inputs: provider
                .inputs
                .iter()
                .map(WireSnapshotInput::from)
                .collect(),
            calls: provider.calls.iter().map(WireSnapshotCall::from).collect(),
            captured_slots: provider.captured_slots.clone(),
            storage_updates: provider
                .storage_updates
                .iter()
                .map(WireStorageUpdate::from)
                .collect(),
            storage_flow: provider.storage_flow.as_ref().map(WireStorageFlow::from),
            returns: provider
                .returns
                .iter()
                .map(WireSnapshotProjection::from)
                .collect(),
            callback_returns: provider
                .callback_returns
                .iter()
                .map(WireCallbackReturn::from)
                .collect(),
            returns_new: provider.returns_new,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct WireSummary {
    pub writes: Vec<usize>,
    pub retained: Vec<usize>,
    pub independent_retention: Vec<usize>,
    pub snapshot_inputs: Vec<WireSnapshotInput>,
    pub snapshot_calls: Vec<WireSnapshotCall>,
    pub snapshot_providers: Vec<WireSnapshotProvider>,
    pub snapshot_returns: Vec<WireSnapshotProjection>,
    pub return_sources: Vec<WireSource>,
    pub return_allocations: Vec<ReturnAllocation>,
    pub effects: Vec<usize>,
    pub effect_uses: Vec<EffectUse>,
    pub invocations: Vec<WireInvocation>,
    pub mode_calls: Vec<CallbackModeCall>,
    pub invoked: Vec<usize>,
    pub callback_returns: Vec<WireCallbackReturn>,
    pub storage_updates: Vec<WireStorageUpdate>,
    pub storage_flow: Option<WireStorageFlow>,
    pub captures: bool,
    pub constructs: bool,
    pub nonreturning: bool,
    pub forbids_linear_drop: Vec<usize>,
    pub forbids_linear_dup: Vec<usize>,
    pub forbids_linear_suspend: Vec<usize>,
    pub alloc_into_mut: Vec<usize>,
    pub region_to_return: Vec<usize>,
    pub returns_caller_alloc: bool,
}

impl WireSummary {
    pub fn from_summary(summary: &Summary, effect_ids: &BTreeMap<&String, usize>) -> Self {
        Self {
            writes: summary.writes.clone(),
            retained: summary.retained.clone(),
            independent_retention: summary.independent_retention.clone(),
            snapshot_inputs: summary
                .snapshot_inputs
                .iter()
                .map(WireSnapshotInput::from)
                .collect(),
            snapshot_calls: summary
                .snapshot_calls
                .iter()
                .map(WireSnapshotCall::from)
                .collect(),
            snapshot_providers: summary
                .snapshot_providers
                .iter()
                .map(WireSnapshotProvider::from)
                .collect(),
            snapshot_returns: summary
                .snapshot_returns
                .iter()
                .map(WireSnapshotProjection::from)
                .collect(),
            return_sources: summary
                .return_sources
                .iter()
                .map(WireSource::from)
                .collect(),
            return_allocations: summary.return_allocations.clone(),
            effects: summary
                .effects
                .iter()
                .filter_map(|name| effect_ids.get(name).copied())
                .collect(),
            effect_uses: summary.effect_uses.clone(),
            invocations: summary
                .invocations
                .iter()
                .map(WireInvocation::from)
                .collect(),
            mode_calls: summary.mode_calls.clone(),
            invoked: summary.invoked.clone(),
            callback_returns: summary
                .callback_returns
                .iter()
                .map(WireCallbackReturn::from)
                .collect(),
            storage_updates: summary
                .storage_updates
                .iter()
                .map(WireStorageUpdate::from)
                .collect(),
            storage_flow: summary.storage_flow.as_ref().map(WireStorageFlow::from),
            captures: summary.captures,
            constructs: summary.constructs,
            nonreturning: summary.nonreturning,
            forbids_linear_drop: summary.forbids_linear_drop.clone(),
            forbids_linear_dup: summary.forbids_linear_dup.clone(),
            forbids_linear_suspend: summary.forbids_linear_suspend.clone(),
            alloc_into_mut: summary.alloc_into_mut.clone(),
            region_to_return: summary.region_to_return.clone(),
            returns_caller_alloc: summary.returns_caller_alloc,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct WireSummaryComparison {
    pub baseline: WireSummary,
    pub revision: WireSummary,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct WireViaInstance {
    pub modes: Vec<Input>,
    pub summary: WireSummary,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct WireDomainComparison {
    pub baseline: Vec<WireViaInstance>,
    pub revision: Vec<WireViaInstance>,
}

impl WireViaInstance {
    pub fn from_domain(
        domain: &ViaDomain,
        effect_ids: &BTreeMap<&String, usize>,
    ) -> Vec<WireViaInstance> {
        domain
            .iter()
            .map(|row| WireViaInstance {
                modes: row.modes.to_vec(),
                summary: WireSummary::from_summary(row.summary, effect_ids),
            })
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn oracle_wire_roundtrips_clone_step_and_omits_legacy_fields() {
        let summary = Summary {
            writes: vec![0],
            effects: vec!["io".to_owned()],
            storage_flow: Some(StorageTransfer::Paths(vec![vec![StorageStep::Clone {
                index: 3,
                base: CallbackArgument {
                    position: 0,
                    modes: vec![InvocationMode::Input(Input::Ref)],
                    sources: Vec::new(),
                    callback_returns: Vec::new(),
                    snapshot_projections: Vec::new(),
                    allocations: Vec::new(),
                    constructs: false,
                },
            }]])),
            ..Summary::default()
        };
        let io = "io".to_owned();
        let effects = BTreeMap::from([(&io, 0usize)]);
        let wire = WireSummary::from_summary(&summary, &effects);
        let encoded = serde_json::to_string(&wire).unwrap();
        assert!(!encoded.contains("no_ctl_params"));
        let decoded: WireSummary = serde_json::from_str(&encoded).unwrap();
        assert_eq!(decoded, wire);
        let step = &decoded.storage_flow.as_ref().unwrap().paths[0][0];
        assert!(step.clone.is_some());
        assert!(step.read.is_none());
        assert_eq!(step.clone.as_ref().unwrap().index, 3);
    }
}
