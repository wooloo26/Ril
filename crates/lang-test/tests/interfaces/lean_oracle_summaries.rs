use std::{collections::BTreeSet, path::Path};

use lang_access::{Access, iface::Interface};
use lang_driver::Driver;
use lang_test::{Unit, VirtualPackage, parse_suite};

use super::lean_oracle::{access_number, query, require_horn_oracle};

#[test]
#[ignore = "requires HORN_ORACLE; run via `just formal-verify`"]
fn exported_summaries_and_via_domains_agree_with_lean() {
    use lang_access::{
        CallbackArgument, CallbackReturn, Coordinate, Input, InvocationMode, ModeAxis,
        ReturnAllocation, ReturnSource, SnapshotArgument, SnapshotCall, SnapshotGraph,
        SnapshotInput, SnapshotOrigin, SnapshotProjection, SnapshotProvider, StorageStep,
        StorageTransfer, StorageUpdate, Summary, ViaDomain,
    };
    use serde_json::{Value, json};

    let oracle = require_horn_oracle();
    let source = include_str!("../../../../tests/via.ril");
    let suite = parse_suite(Path::new("via.ril"), source).unwrap();
    let mut summaries = vec![
        Summary::default(),
        Summary {
            retained: vec![0],
            effects: vec!["io".into()],
            ..Summary::default()
        },
        Summary {
            return_sources: vec![ReturnSource {
                formal: 2,
                source_path: vec![Coordinate::Field("count".into())],
                result_path: vec![Coordinate::Index("0".into())],
                access: Access::Ref,
            }],
            constructs: true,
            ..Summary::default()
        },
    ];
    let mut copy_library = VirtualPackage::new(Unit::Lib);
    copy_library.insert(
        copy_library.entry.clone(),
        b"pub fn duplicate(values: []int) -> new []int { clone(values) }".to_vec(),
    );
    summaries.extend(
        Driver
            .interface(&copy_library)
            .unwrap()
            .functions
            .into_values()
            .map(|export| export.summary),
    );
    for live_callable_state in [false, true] {
        summaries.push(Summary {
            snapshot_returns: vec![SnapshotProjection {
                path: vec![Coordinate::Index("0".into())],
                origin: SnapshotOrigin {
                    source: None,
                    provider: None,
                    access: Access::Immutable,
                    new: false,
                    call_scoped: false,
                    forwarded: false,
                    detached: false,
                },
                qualified: false,
                live_callable_state,
                allocation: None,
                observation: None,
            }],
            ..Summary::default()
        });
    }
    let calls_provider = |provider| SnapshotCall {
        factory_steps: Vec::new(),
        receiver: ModeAxis {
            parameter: 0,
            path: Vec::new(),
        },
        recursive_path: None,
        arguments: vec![SnapshotArgument {
            position: 0,
            mode: Some(Input::Plain),
            whole_graph: false,
            graph: SnapshotGraph {
                new_root: false,
                environment: false,
                replaced: Vec::new(),
                members: Vec::new(),
                roots: vec![SnapshotOrigin {
                    source: None,
                    access: Access::Immutable,
                    new: false,
                    call_scoped: false,
                    forwarded: false,
                    detached: false,
                    provider: Some(provider),
                }],
            },
        }],
    };
    let cyclic_summary = |root, constrained| {
        let inputs = if constrained {
            vec![SnapshotInput {
                formal: 1,
                path: Vec::new(),
                replaced: Vec::new(),
            }]
        } else {
            Vec::new()
        };
        let mut snapshot_providers = vec![
            SnapshotProvider {
                via_parameters: vec![false, false],
                inputs: Vec::new(),
                calls: vec![calls_provider(1 - root)],
                captured_slots: Vec::new(),
                storage_updates: Vec::new(),
                storage_flow: None,
                returns: Vec::new(),
                callback_returns: Vec::new(),
                returns_new: false,
            },
            SnapshotProvider {
                via_parameters: vec![false, false],
                inputs,
                calls: vec![calls_provider(root)],
                captured_slots: Vec::new(),
                storage_updates: Vec::new(),
                storage_flow: None,
                returns: Vec::new(),
                callback_returns: Vec::new(),
                returns_new: false,
            },
        ];
        if root == 1 {
            snapshot_providers.swap(0, 1);
        }
        Summary {
            snapshot_providers,
            snapshot_calls: vec![calls_provider(root)],
            ..Summary::default()
        }
    };
    let old = cyclic_summary(0, false);
    let renumbered = cyclic_summary(1, false);
    let tightened = cyclic_summary(1, true);
    assert!(old.subsumes(&renumbered) && renumbered.subsumes(&old));
    assert!(!old.subsumes(&tightened) && tightened.subsumes(&old));
    summaries.extend([old, renumbered, tightened]);
    let shared = ReturnAllocation {
        path: vec![Coordinate::Field("next".into())],
        index: 0,
        access: Access::Shared,
        new: false,
        qualified: false,
        summarized: true,
        clone_member: false,
        opaque_new: false,
        array_len: None,
        array_extent: None,
    };
    for index in [0, 1] {
        let allocations = vec![
            shared.clone(),
            ReturnAllocation {
                path: vec![
                    Coordinate::Field("next".into()),
                    Coordinate::Field("next".into()),
                ],
                index,
                ..shared.clone()
            },
        ];
        summaries.push(Summary {
            return_allocations: allocations.clone(),
            storage_updates: vec![StorageUpdate {
                formal: 0,
                path: vec![Coordinate::Field("head".into())],
                sources: Vec::new(),
                callback_returns: Vec::new(),
                snapshot_projections: Vec::new(),
                allocations: allocations.clone(),
                definite: true,
                constructs: false,
            }],
            ..Summary::default()
        });
        summaries.push(Summary {
            callback_returns: vec![CallbackReturn {
                invocation: 0,
                receiver: 0,
                receiver_path: Vec::new(),
                source_path: Vec::new(),
                result_path: Vec::new(),
                cap: None,
                arguments: vec![CallbackArgument {
                    position: 0,
                    modes: vec![InvocationMode::Input(Input::Shared)],
                    sources: Vec::new(),
                    callback_returns: Vec::new(),
                    snapshot_projections: Vec::new(),
                    allocations,
                    constructs: false,
                }],
            }],
            ..Summary::default()
        });
    }
    let packages: Vec<_> = suite
        .cases
        .into_iter()
        .flat_map(|case| case.baseline.into_iter().chain(std::iter::once(case.pkg)))
        .collect();
    let workers = std::thread::available_parallelism()
        .map(std::num::NonZeroUsize::get)
        .unwrap_or(1)
        .min(4)
        .min(packages.len().max(1));
    let chunk_size = packages.len().div_ceil(workers);
    let decoded_interfaces: Vec<_> = std::thread::scope(|scope| {
        let handles: Vec<_> = packages
            .chunks(chunk_size)
            .map(|chunk| {
                scope.spawn(move || {
                    chunk
                        .iter()
                        .filter_map(|pkg| {
                            Driver.interface(pkg).ok().map(|interface| {
                                Interface::decode(&interface.encode().unwrap()).unwrap()
                            })
                        })
                        .collect::<Vec<_>>()
                })
            })
            .collect();
        handles
            .into_iter()
            .flat_map(|handle| handle.join().unwrap())
            .collect()
    });
    let mut domains = vec![ViaDomain::default()];
    for decoded in decoded_interfaces {
        for function in decoded.functions.into_values() {
            summaries.push(function.summary);
            for instance in &function.domain {
                if !summaries.contains(instance.summary) {
                    summaries.push(instance.summary.clone());
                }
            }
            if !domains.contains(&function.domain) {
                domains.push(function.domain);
            }
        }
    }
    let effects: std::collections::BTreeMap<_, _> = summaries
        .iter()
        .flat_map(|summary| &summary.effects)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .enumerate()
        .map(|(index, effect)| (effect, index))
        .collect();
    let wire_coordinate = |coordinate: &Coordinate| match coordinate {
        Coordinate::Field(key) => json!({"kind": "field", "key": key}),
        Coordinate::Index(key) => json!({"kind": "index", "key": key}),
        Coordinate::Dynamic => json!({"kind": "dynamic", "key": ""}),
        Coordinate::MapKey => json!({"kind": "map-key", "key": ""}),
        Coordinate::ArrayTail(start) => json!({"kind": "array-tail", "key": start.to_string()}),
    };
    let wire_source = |source: &ReturnSource| {
        json!({
            "formal": source.formal,
            "source_path": source.source_path.iter().map(wire_coordinate).collect::<Vec<_>>(),
            "result_path": source.result_path.iter().map(wire_coordinate).collect::<Vec<_>>(),
            "access": access_number(source.access),
        })
    };
    let wire_snapshot_input = |input: &SnapshotInput| {
        json!({
            "formal": input.formal,
            "path": input.path.iter().map(wire_coordinate).collect::<Vec<_>>(),
            "replaced": input.replaced.iter()
                .map(|path| path.iter().map(wire_coordinate).collect::<Vec<_>>())
                .collect::<Vec<_>>(),
        })
    };
    fn wire_snapshot_origin(root: &SnapshotOrigin) -> Value {
        json!({
            "shape": [&json!(root.source), &json!(root.access), &json!(root.new), &json!(root.call_scoped), &json!(root.forwarded), &json!(root.detached)],
            "provider": root.provider,
        })
    }
    fn wire_projection(projection: &SnapshotProjection) -> Value {
        json!({
            "shape": [&json!(projection.path), &json!(projection.qualified), &json!(projection.allocation), &json!(projection.observation)],
            "live_callable_state": projection.live_callable_state,
            "origin": wire_snapshot_origin(&projection.origin),
        })
    }
    fn wire_callback_return(callback: &CallbackReturn) -> Value {
        fn take_projections(callback: &mut CallbackReturn, projections: &mut Vec<Vec<Value>>) {
            for argument in &mut callback.arguments {
                projections.push(
                    std::mem::take(&mut argument.snapshot_projections)
                        .iter()
                        .map(wire_projection)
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
        json!({"shape": shape, "projections": projections})
    }
    fn wire_snapshot_nodes(
        graph: &SnapshotGraph,
        path: &mut Vec<Coordinate>,
        nodes: &mut Vec<Value>,
    ) {
        let roots: Vec<_> = graph.roots.iter().map(wire_snapshot_origin).collect();
        nodes.push(json!({
            "shape": [&json!(path), &json!(graph.new_root), &json!(graph.environment), &json!(graph.replaced)],
            "roots": roots,
        }));
        for (key, child) in &graph.members {
            path.push(key.clone());
            wire_snapshot_nodes(child, path, nodes);
            path.pop();
        }
    }
    let wire_snapshot_arguments = |arguments: &[SnapshotArgument]| {
        arguments.iter().map(|argument| {
            let mut graph = Vec::new();
            wire_snapshot_nodes(&argument.graph, &mut Vec::new(), &mut graph);
            json!({
                "shape": [&json!(argument.position), &json!(argument.mode), &json!(argument.whole_graph)],
                "graph": graph,
            })
        }).collect::<Vec<_>>()
    };
    let wire_snapshot_call = |call: &SnapshotCall| {
        let factory_steps: Vec<_> = call
            .factory_steps
            .iter()
            .map(|step| {
                json!({
                    "shape": [&json!(step.path), &json!(step.cap)],
                    "arguments": wire_snapshot_arguments(&step.arguments),
                })
            })
            .collect();
        json!({
            "shape": [&json!(call.receiver), &json!(call.recursive_path)],
            "arguments": wire_snapshot_arguments(&call.arguments),
            "factory_steps": factory_steps,
        })
    };
    let wire_storage_update = |update: &StorageUpdate| {
        json!({
            "formal": update.formal,
            "path": update.path.iter().map(wire_coordinate).collect::<Vec<_>>(),
            "sources": update.sources.iter().map(wire_source).collect::<Vec<_>>(),
            "callback_returns": update.callback_returns.iter().map(wire_callback_return).collect::<Vec<_>>(),
            "snapshot_projections": update.snapshot_projections.iter().map(wire_projection).collect::<Vec<_>>(),
            "allocations": update.allocations,
            "definite": update.definite,
            "constructs": update.constructs,
        })
    };
    let wire_storage_operand = |operand: &CallbackArgument| {
        json!({
            "shape": [&json!(operand.position), &json!(operand.modes), &json!(operand.sources), &json!(operand.allocations), &json!(operand.constructs)],
            "projections": operand.snapshot_projections.iter().map(wire_projection).collect::<Vec<_>>(),
            "callback_returns": operand.callback_returns.iter().map(wire_callback_return).collect::<Vec<_>>(),
        })
    };
    let wire_storage_step = |step: &StorageStep| match step {
        StorageStep::Write(update) => {
            json!({"write": wire_storage_update(update), "invoke": null, "read": null})
        }
        StorageStep::Invoke {
            receiver,
            arguments,
        } => json!({"write": null, "read": null, "invoke": {
            "receiver": wire_storage_operand(receiver),
            "arguments": arguments.iter().map(wire_storage_operand).collect::<Vec<_>>(),
        }}),
        StorageStep::Read {
            index,
            base,
            coordinate,
            mode,
        } => json!({"write": null, "invoke": null, "read": {
            "shape": [json!(index), json!(coordinate), json!(mode)],
            "base": wire_storage_operand(base),
        }}),
        StorageStep::WriteObserved {
            parent,
            member,
            value,
            definite,
        } => json!({
            "write_observed": {
                "shape": [json!(parent), json!(member)],
                "value": wire_storage_operand(value),
                "definite": definite,
            }
        }),
        StorageStep::Derive {
            index,
            base,
            updater,
        } => json!({
            "derivation": {
                "index": index,
                "base": wire_storage_operand(base),
                "updater": wire_storage_operand(updater),
            }
        }),
        StorageStep::Clone { index, base } => json!({"read": {
            "shape": [json!("clone"), json!(index)],
            "base": wire_storage_operand(base),
        }}),
    };
    let wire_storage_flow = |flow: &StorageTransfer| match flow {
        StorageTransfer::Paths(paths) => {
            json!({"interleaved": false, "paths": paths.iter().map(|path| path.iter().map(wire_storage_step).collect::<Vec<_>>()).collect::<Vec<_>>() })
        }
        StorageTransfer::Interleaved(steps) => {
            json!({"interleaved": true, "paths": [steps.iter().map(wire_storage_step).collect::<Vec<_>>()] })
        }
    };
    let wire = |summary: &Summary| -> Value {
        let effects: Vec<_> = summary
            .effects
            .iter()
            .map(|name| effects.get(name).copied().unwrap())
            .collect();
        let return_sources: Vec<_> = summary.return_sources.iter().map(wire_source).collect();
        let snapshot_inputs: Vec<_> = summary
            .snapshot_inputs
            .iter()
            .map(wire_snapshot_input)
            .collect();
        let snapshot_calls: Vec<_> = summary
            .snapshot_calls
            .iter()
            .map(wire_snapshot_call)
            .collect();
        let snapshot_providers: Vec<_> = summary
            .snapshot_providers
            .iter()
            .map(|provider| {
                json!({
                    "via_parameters": provider.via_parameters,
                    "inputs": provider.inputs.iter().map(wire_snapshot_input).collect::<Vec<_>>(),
                    "calls": provider.calls.iter().map(wire_snapshot_call).collect::<Vec<_>>(),
                    "captured_slots": provider.captured_slots,
                    "storage_updates": provider.storage_updates.iter().map(wire_storage_update).collect::<Vec<_>>(),
                    "storage_flow": provider.storage_flow.as_ref().map(wire_storage_flow),
                    "returns": provider.returns.iter().map(wire_projection).collect::<Vec<_>>(),
                    "callback_returns": provider.callback_returns.iter().map(wire_callback_return).collect::<Vec<_>>(),
                    "returns_new": provider.returns_new,
                })
            })
            .collect();
        let invocations: Vec<_> = summary
            .invocations
            .iter()
            .map(|invoke| {
                let (input, formal) = match invoke.mode {
                    InvocationMode::Input(input) => (Some(input), None),
                    InvocationMode::Formal(formal) => (None, Some(formal)),
                };
                json!({
                    "receiver": invoke.receiver,
                    "parameter": invoke.parameter,
                    "input": input,
                    "formal": formal,
                    "preserves_input": invoke.preserves_input,
                })
            })
            .collect();
        let storage_updates: Vec<_> = summary
            .storage_updates
            .iter()
            .map(wire_storage_update)
            .collect();
        json!({
            "writes": summary.writes,
            "retained": summary.retained,
            "independent_retention": summary.independent_retention,
            "snapshot_inputs": snapshot_inputs,
            "snapshot_calls": snapshot_calls,
            "snapshot_providers": snapshot_providers,
            "snapshot_returns": summary.snapshot_returns.iter().map(wire_projection).collect::<Vec<_>>(),
            "return_sources": return_sources,
            "return_allocations": summary.return_allocations,
            "effects": effects,
            "effect_uses": summary.effect_uses,
            "invocations": invocations,
            "mode_calls": summary.mode_calls,
            "invoked": summary.invoked,
            "callback_returns": summary.callback_returns.iter().map(wire_callback_return).collect::<Vec<_>>(),
            "storage_updates": storage_updates,
            "storage_flow": summary.storage_flow.as_ref().map(wire_storage_flow),
            "captures": summary.captures,
            "constructs": summary.constructs,
            "nonreturning": summary.nonreturning,
            "forbids_linear_drop": summary.forbids_linear_drop,
            "forbids_linear_dup": summary.forbids_linear_dup,
            "forbids_linear_suspend": summary.forbids_linear_suspend,
        })
    };
    let cases: Vec<_> = summaries
        .iter()
        .flat_map(|baseline| summaries.iter().map(move |revision| (baseline, revision)))
        .collect();
    let input: Vec<_> = cases
        .iter()
        .map(|(baseline, revision)| json!({"baseline": wire(baseline), "revision": wire(revision)}))
        .collect();
    let expected: Vec<_> = cases
        .iter()
        .map(|(baseline, revision)| baseline.subsumes(revision))
        .collect();

    let output = query(&oracle, "summary", &serde_json::to_vec(&input).unwrap()).unwrap();
    assert_eq!(
        serde_json::from_slice::<Vec<bool>>(&output).unwrap(),
        expected
    );

    assert!(domains.len() > 4);
    let domain_wire = |rows: &ViaDomain| {
        rows.iter()
            .map(|row| json!({"modes": row.modes, "summary": wire(row.summary)}))
            .collect::<Vec<_>>()
    };
    let cases: Vec<_> = domains
        .iter()
        .flat_map(|baseline| domains.iter().map(move |revision| (baseline, revision)))
        .collect();
    let input: Vec<_> = cases.iter().map(|(baseline, revision)| {
        json!({"baseline": domain_wire(baseline), "revision": domain_wire(revision)})
    }).collect();
    let actual = query(&oracle, "domain", &serde_json::to_vec(&input).unwrap()).unwrap();
    let expected: Vec<_> = cases
        .iter()
        .map(|(baseline, revision)| baseline.subsumes(revision))
        .collect();
    assert_eq!(
        serde_json::from_slice::<Vec<bool>>(&actual).unwrap(),
        expected
    );
}
