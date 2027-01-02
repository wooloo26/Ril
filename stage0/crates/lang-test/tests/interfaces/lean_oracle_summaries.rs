use std::{collections::BTreeSet, path::Path};

use lang_access::{Access, iface::Interface};
use lang_driver::Driver;
use lang_test::{Unit, VirtualPackage, parse_suite};

use super::lean_oracle::{query, require_horn_oracle};

#[test]
#[ignore = "requires HORN_ORACLE; run via `just formal-verify`"]
fn exported_summaries_and_via_domains_agree_with_lean() {
    use lang_access::{
        CallbackArgument, CallbackReturn, Coordinate, Input, InvocationMode, ModeAxis,
        ReturnAllocation, ReturnSource, SnapshotArgument, SnapshotCall, SnapshotGraph,
        SnapshotInput, SnapshotOrigin, SnapshotProjection, SnapshotProvider, StorageStep,
        StorageTransfer, StorageUpdate, Summary, ViaDomain,
        oracle_wire::{WireDomainComparison, WireSummary, WireSummaryComparison, WireViaInstance},
    };

    let oracle = require_horn_oracle();
    let source = include_str!("../../../../../tests/via.ril");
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
    // Explicit StorageStep::Clone parity cases (matching vs mismatched index).
    for index in [0, 1] {
        summaries.push(Summary {
            storage_flow: Some(StorageTransfer::Paths(vec![vec![StorageStep::Clone {
                index,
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
        });
    }
    let effects: std::collections::BTreeMap<_, _> = summaries
        .iter()
        .flat_map(|summary| &summary.effects)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .enumerate()
        .map(|(index, effect)| (effect, index))
        .collect();
    let cases: Vec<_> = summaries
        .iter()
        .flat_map(|baseline| summaries.iter().map(move |revision| (baseline, revision)))
        .collect();
    let input: Vec<WireSummaryComparison> = cases
        .iter()
        .map(|(baseline, revision)| WireSummaryComparison {
            baseline: WireSummary::from_summary(baseline, &effects),
            revision: WireSummary::from_summary(revision, &effects),
        })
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
    let cases: Vec<_> = domains
        .iter()
        .flat_map(|baseline| domains.iter().map(move |revision| (baseline, revision)))
        .collect();
    let input: Vec<WireDomainComparison> = cases
        .iter()
        .map(|(baseline, revision)| WireDomainComparison {
            baseline: WireViaInstance::from_domain(baseline, &effects),
            revision: WireViaInstance::from_domain(revision, &effects),
        })
        .collect();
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
