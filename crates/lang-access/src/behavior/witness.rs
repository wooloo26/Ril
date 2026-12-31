use std::collections::{BTreeMap, BTreeSet};

use lang_hir::DefinitionId;
use lang_ty::TypedProgram;

use super::{
    BFact, BKind, BehaviorAnalysis, BehaviorSummary, BehaviorWitnesses, ClosureMeta,
    ClosureSiteFact, Collector, DeferPanicSite, DirectBehaviorSite, FactoryFieldTarget,
    FieldBehavior, Owner, RuleOrigin, WitnessCause, WitnessStep,
};
use crate::horn;

impl<'a> Collector<'a> {
    fn extract_owner_witnesses(
        &self,
        owner: Owner,
        summary: &BehaviorSummary,
        derived_by: &BTreeMap<BFact, usize>,
    ) -> BehaviorWitnesses {
        let get = |flag: bool, kind: BKind| {
            if flag {
                extract_witness(
                    self.program,
                    BFact { owner, kind },
                    &self.rules,
                    &self.origins,
                    derived_by,
                )
            } else {
                Vec::new()
            }
        };
        let gc_witness = if summary.may_gc {
            let primary = BFact {
                owner,
                kind: BKind::Gc,
            };
            let fact = if derived_by.contains_key(&primary) {
                primary
            } else {
                BFact {
                    owner,
                    kind: BKind::GcAlloc,
                }
            };
            extract_witness(self.program, fact, &self.rules, &self.origins, derived_by)
        } else {
            Vec::new()
        };
        let alloc_witness = if summary.may_alloc {
            let primary = BFact {
                owner,
                kind: BKind::Alloc,
            };
            let gc_primary = BFact {
                owner,
                kind: BKind::Gc,
            };
            let fact = if derived_by.contains_key(&primary) {
                primary
            } else if derived_by.contains_key(&gc_primary) {
                gc_primary
            } else {
                BFact {
                    owner,
                    kind: BKind::GcAlloc,
                }
            };
            extract_witness(self.program, fact, &self.rules, &self.origins, derived_by)
        } else {
            Vec::new()
        };
        BehaviorWitnesses {
            may_gc: gc_witness,
            may_alloc: alloc_witness,
            may_ctl: get(summary.may_ctl, BKind::Ctl),
            may_block: get(summary.may_block, BKind::Block),
            may_panic: get(summary.may_panic, BKind::Panic),
            may_abort: get(summary.may_abort, BKind::Abort),
            may_diverge: get(summary.may_diverge, BKind::Diverge),
        }
    }

    pub(super) fn solve_and_extract(mut self, all_fns: Vec<DefinitionId>) -> BehaviorAnalysis {
        let (direct_facts, derived_by) = horn::solve_with_witnesses(&self.rules);
        let facts = self.latent.upper_facts();
        let own_rules: Vec<horn::Rule<BFact>> =
            self.rules
                .iter()
                .zip(&self.origins)
                .filter(|(r, origin)| {
                    matches!(r.conclusion.kind, BKind::Gc | BKind::GcAlloc | BKind::Alloc)
                        && origin.cause != Some(WitnessCause::IndirectCall)
                        && !(origin.cause == Some(WitnessCause::External)
                            && match r.conclusion.owner {
                                Owner::Fn(id) => self.imports.behaviors.get(&id).is_some_and(|b| {
                                    match r.conclusion.kind {
                                        BKind::Gc | BKind::GcAlloc => !b.own_may_gc,
                                        BKind::Alloc => !b.own_may_alloc,
                                        _ => false,
                                    }
                                }),
                                _ => false,
                            })
                })
                .map(|(r, _)| r.clone())
                .collect();
        let own_facts = horn::solve(&own_rules);

        let mut out = BehaviorAnalysis {
            direct_gcs: self.direct_gcs.clone(),
            direct_aborts: self.direct_aborts.clone(),
            direct_diverges: self.direct_diverges.clone(),
            with_sites: self.with_sites.clone(),
            effect_calls: self.effect_calls.clone(),
            ..BehaviorAnalysis::default()
        };

        // Include imported functions in `summaries`.
        for (&def_id, imported) in &self.imports.behaviors {
            out.summaries.insert(def_id, imported.clone());
        }

        // Extract summaries & shortest witnesses for every local/stdlib function.
        for fn_id in all_fns {
            let owner = Owner::Fn(fn_id);
            let mut returned_fields = BTreeMap::new();
            for (field_name, target) in self.factory_record_fields(fn_id) {
                let target_owner = match target {
                    FactoryFieldTarget::Fn(target_id) => {
                        let has_callbacks = self
                            .analysis
                            .summaries
                            .get(&target_id)
                            .is_some_and(|s| !s.invoked.is_empty())
                            || self
                                .defer_effects
                                .get(&target_id)
                                .is_some_and(|s| !s.is_empty());
                        let has_non_io_effects =
                            self.program.callables.get(&target_id).is_some_and(|c| {
                                c.effect_heads().any(|e| e != "io")
                                    || c.open_effects
                                    || !c.effect_vars.is_empty()
                                    || !c.effect_infers.is_empty()
                            });
                        if has_callbacks || has_non_io_effects {
                            continue;
                        }
                        Owner::Fn(target_id)
                    }
                    FactoryFieldTarget::Closure(closure_span) => Owner::Closure(closure_span),
                };
                let field_may_gc = facts.contains(&BFact {
                    owner: target_owner,
                    kind: BKind::Gc,
                }) || facts.contains(&BFact {
                    owner: target_owner,
                    kind: BKind::GcAlloc,
                });
                returned_fields.insert(
                    field_name,
                    FieldBehavior {
                        may_gc: field_may_gc,
                        may_alloc: field_may_gc
                            || facts.contains(&BFact {
                                owner: target_owner,
                                kind: BKind::Alloc,
                            }),
                        may_ctl: facts.contains(&BFact {
                            owner: target_owner,
                            kind: BKind::Ctl,
                        }),
                        may_block: facts.contains(&BFact {
                            owner: target_owner,
                            kind: BKind::Block,
                        }),
                        may_panic: facts.contains(&BFact {
                            owner: target_owner,
                            kind: BKind::Panic,
                        }),
                        may_abort: facts.contains(&BFact {
                            owner: target_owner,
                            kind: BKind::Abort,
                        }),
                        may_diverge: facts.contains(&BFact {
                            owner: target_owner,
                            kind: BKind::Diverge,
                        }),
                    },
                );
            }
            let fn_may_gc = facts.contains(&BFact {
                owner,
                kind: BKind::Gc,
            }) || facts.contains(&BFact {
                owner,
                kind: BKind::GcAlloc,
            });
            let fn_own_may_gc = own_facts.contains(&BFact {
                owner,
                kind: BKind::Gc,
            }) || own_facts.contains(&BFact {
                owner,
                kind: BKind::GcAlloc,
            });
            let mut installed_ops = BTreeMap::new();
            if let Some(ops) = self.with_fn_ops.get(&fn_id) {
                for (op_export, op_owner) in ops {
                    let op_owner = *op_owner;
                    let op_may_gc = facts.contains(&BFact {
                        owner: op_owner,
                        kind: BKind::Gc,
                    }) || facts.contains(&BFact {
                        owner: op_owner,
                        kind: BKind::GcAlloc,
                    });
                    let fb = FieldBehavior {
                        may_gc: op_may_gc,
                        may_alloc: op_may_gc
                            || facts.contains(&BFact {
                                owner: op_owner,
                                kind: BKind::Alloc,
                            }),
                        may_ctl: facts.contains(&BFact {
                            owner: op_owner,
                            kind: BKind::Ctl,
                        }),
                        may_block: facts.contains(&BFact {
                            owner: op_owner,
                            kind: BKind::Block,
                        }),
                        may_panic: facts.contains(&BFact {
                            owner: op_owner,
                            kind: BKind::Panic,
                        }),
                        may_abort: facts.contains(&BFact {
                            owner: op_owner,
                            kind: BKind::Abort,
                        }),
                        may_diverge: facts.contains(&BFact {
                            owner: op_owner,
                            kind: BKind::Diverge,
                        }),
                    };
                    if fb.may_gc
                        || fb.may_alloc
                        || fb.may_ctl
                        || fb.may_block
                        || fb.may_panic
                        || fb.may_abort
                        || fb.may_diverge
                    {
                        installed_ops.insert(op_export.clone(), fb);
                    }
                }
            }
            let (direct_behaviors, behavior_inputs) = self.latent.summary(self.program, owner);
            let summary = BehaviorSummary {
                may_io: self
                    .analysis
                    .inferred_io
                    .contains(&self.program.hir.definition(fn_id).name.span)
                    || self
                        .analysis
                        .summaries
                        .get(&fn_id)
                        .is_some_and(|s| s.effects.iter().any(|e| e == "io"))
                    || self
                        .program
                        .callables
                        .get(&fn_id)
                        .is_some_and(|c| c.effects.iter().any(|e| e == "io")),
                effect_conditions: self
                    .analysis
                    .effect_conditions
                    .get(&self.program.hir.definition(fn_id).name.span)
                    .cloned()
                    .unwrap_or_default(),
                may_gc: fn_may_gc,
                may_alloc: fn_may_gc
                    || facts.contains(&BFact {
                        owner,
                        kind: BKind::Alloc,
                    }),
                own_may_gc: fn_own_may_gc,
                own_may_alloc: fn_own_may_gc
                    || own_facts.contains(&BFact {
                        owner,
                        kind: BKind::Alloc,
                    }),
                may_ctl: facts.contains(&BFact {
                    owner,
                    kind: BKind::Ctl,
                }),
                may_block: facts.contains(&BFact {
                    owner,
                    kind: BKind::Block,
                }),
                may_panic: facts.contains(&BFact {
                    owner,
                    kind: BKind::Panic,
                }),
                may_abort: facts.contains(&BFact {
                    owner,
                    kind: BKind::Abort,
                }),
                may_diverge: facts.contains(&BFact {
                    owner,
                    kind: BKind::Diverge,
                }),
                direct_behaviors,
                behavior_inputs,
                returned_behavior: self.latent.returned(self.program, self.analysis, owner),
                suspension: self
                    .program
                    .callables
                    .get(&fn_id)
                    .and_then(|c| self.latent.suspension_summary(self.program, owner, c)),
                defer_effects: self
                    .defer_effects
                    .get(&fn_id)
                    .into_iter()
                    .flatten()
                    .filter_map(|op| {
                        let sig = self.program.callables.get(&fn_id)?;
                        Some(crate::EffectUse {
                            declaration: sig
                                .effects
                                .iter()
                                .position(|label| label == &op.effect)?,
                            effect: op.effect.clone(),
                            operation: Some(self.program.hir.definition(op.id).name.value.clone()),
                        })
                    })
                    .collect(),
                returned_fields,
                installed_ops,
            };
            let witnesses = self.extract_owner_witnesses(owner, &summary, &derived_by);
            out.summaries.insert(fn_id, summary);
            out.witnesses.insert(fn_id, witnesses);
        }

        // Extract closure site facts (user files only).
        for ClosureMeta {
            span,
            enclosing,
            captures,
            effect_ops,
        } in &self.closures_meta
        {
            let owner = Owner::Closure(*span);
            let closure_may_gc = facts.contains(&BFact {
                owner,
                kind: BKind::Gc,
            }) || facts.contains(&BFact {
                owner,
                kind: BKind::GcAlloc,
            });
            let closure_own_may_gc = own_facts.contains(&BFact {
                owner,
                kind: BKind::Gc,
            }) || own_facts.contains(&BFact {
                owner,
                kind: BKind::GcAlloc,
            });
            let (direct_behaviors, behavior_inputs) = self.latent.summary(self.program, owner);
            let signature = self
                .program
                .types
                .get(span)
                .and_then(|t| match t.base_ty() {
                    lang_ty::Ty::Callable(c) => Some(c.as_ref()),
                    _ => None,
                });
            let behavior = BehaviorSummary {
                may_io: self.analysis.inferred_io.contains(span)
                    || signature.is_some_and(|c| c.effects.iter().any(|e| e == "io")),
                effect_conditions: self
                    .analysis
                    .effect_conditions
                    .get(span)
                    .cloned()
                    .unwrap_or_default(),
                suspension: signature
                    .and_then(|c| self.latent.suspension_summary(self.program, owner, c)),
                may_gc: closure_may_gc,
                may_alloc: closure_may_gc
                    || facts.contains(&BFact {
                        owner,
                        kind: BKind::Alloc,
                    }),
                own_may_gc: closure_own_may_gc,
                own_may_alloc: closure_own_may_gc
                    || own_facts.contains(&BFact {
                        owner,
                        kind: BKind::Alloc,
                    }),
                may_ctl: facts.contains(&BFact {
                    owner,
                    kind: BKind::Ctl,
                }),
                may_block: facts.contains(&BFact {
                    owner,
                    kind: BKind::Block,
                }),
                may_panic: facts.contains(&BFact {
                    owner,
                    kind: BKind::Panic,
                }),
                may_abort: facts.contains(&BFact {
                    owner,
                    kind: BKind::Abort,
                }),
                may_diverge: facts.contains(&BFact {
                    owner,
                    kind: BKind::Diverge,
                }),
                direct_behaviors,
                behavior_inputs,
                returned_behavior: self.latent.returned(self.program, self.analysis, owner),
                defer_effects: Vec::new(),
                returned_fields: BTreeMap::new(),
                installed_ops: BTreeMap::new(),
            };
            let witnesses = self.extract_owner_witnesses(owner, &behavior, &derived_by);
            out.closures.push(ClosureSiteFact {
                span: *span,
                enclosing: *enclosing,
                captures: captures.clone(),
                effect_ops: effect_ops.clone(),
                behavior,
                witnesses,
            });
        }

        // Extract hard `E0628` defer-panic sites (implicit `@no(ctl, panic)`) for user-file `defer` statements,
        // and record proved `DeferDoublePanic` direct abort origins.
        let facts = direct_facts;
        for &(defer_span, enclosing_fn, defer_owner, post_owner, nested_in_defer) in
            &self.defer_records
        {
            let defer_panics = facts.contains(&BFact {
                owner: defer_owner,
                kind: BKind::Panic,
            });
            if defer_panics
                && (nested_in_defer
                    || facts.contains(&BFact {
                        owner: post_owner,
                        kind: BKind::Panic,
                    }))
            {
                out.direct_aborts.push(DirectBehaviorSite {
                    span: defer_span,
                    enclosing_fn,
                    cause: WitnessCause::DeferDoublePanic,
                    detail: Some("panic in defer during unwind".into()),
                    explicit: false,
                });
            }
            if self.program.hir.is_stdlib_file(defer_span.file) {
                continue;
            }
            if defer_panics {
                let witness = extract_witness(
                    self.program,
                    BFact {
                        owner: defer_owner,
                        kind: BKind::Panic,
                    },
                    &self.rules,
                    &self.origins,
                    &derived_by,
                );
                out.defer_panics.push(DeferPanicSite {
                    defer_span,
                    enclosing_fn,
                    witness,
                });
            }
        }
        // Evaluate `@no(...)` contracts and `no = ["gc"]` package requirements.
        for check in &self.forbid_checks {
            let kind = BKind::from_forbidden(check.behavior);
            match check.target {
                super::ForbidTarget::Value(file, expr)
                    if self
                        .latent
                        .proves_value(self.program, (file, expr), check.behavior) => {}
                super::ForbidTarget::Value(..) | super::ForbidTarget::OpaqueMissing => {
                    out.forbid_violations.push(super::ForbidViolation {
                        span: check.span,
                        behavior: check.behavior,
                        message: check.message.clone(),
                        witness: Vec::new(),
                        is_coercion: check.is_coercion,
                    });
                }
                super::ForbidTarget::Owner(owner) => {
                    let fact = BFact { owner, kind };
                    if self.latent.lacks_exclusion(owner, check.behavior) && !facts.contains(&fact)
                    {
                        out.forbid_violations.push(super::ForbidViolation {
                            span: check.span,
                            behavior: check.behavior,
                            message: format!(
                                "{} through a callback or continuation lacking this guarantee",
                                check.message
                            ),
                            witness: Vec::new(),
                            is_coercion: check.is_coercion,
                        });
                        continue;
                    }
                    let matched_fact = if facts.contains(&fact) {
                        Some(fact)
                    } else if kind == BKind::Gc {
                        let alloc_fact = BFact {
                            owner,
                            kind: BKind::GcAlloc,
                        };
                        facts.contains(&alloc_fact).then_some(alloc_fact)
                    } else if kind == BKind::Alloc {
                        let gc_fact = BFact {
                            owner,
                            kind: BKind::Gc,
                        };
                        let gc_alloc_fact = BFact {
                            owner,
                            kind: BKind::GcAlloc,
                        };
                        if facts.contains(&gc_fact) {
                            Some(gc_fact)
                        } else {
                            facts.contains(&gc_alloc_fact).then_some(gc_alloc_fact)
                        }
                    } else {
                        None
                    };
                    if let Some(violated_fact) = matched_fact {
                        let witness = extract_witness(
                            self.program,
                            violated_fact,
                            &self.rules,
                            &self.origins,
                            &derived_by,
                        );
                        out.forbid_violations.push(super::ForbidViolation {
                            span: check.span,
                            behavior: check.behavior,
                            message: check.message.clone(),
                            witness,
                            is_coercion: check.is_coercion,
                        });
                    }
                }
            }
        }

        // A leaf may have both a contextual and an explicit contract
        // (for example, a function argument inside a typed array).
        let mut reported = BTreeSet::new();
        out.forbid_violations
            .retain(|v| !v.is_coercion || reported.insert((v.span, v.behavior)));
        out
    }
}

const MAX_WITNESS_HOPS: usize = 8;

/// Reconstructs a shortest, cycle-free witness chain from the BFS derivation tree,
/// collapsing consecutive stdlib hops so user code + leaf root cause stay crystal clear.
fn extract_witness(
    program: &TypedProgram,
    start: BFact,
    rules: &[horn::Rule<BFact>],
    origins: &[RuleOrigin],
    derived_by: &BTreeMap<BFact, usize>,
) -> Vec<WitnessStep> {
    let mut steps = Vec::new();
    let mut visited = BTreeSet::new();
    let mut cur = start;
    let mut skipped_stdlib = 0usize;

    while visited.insert(cur) {
        let Some(&rule_idx) = derived_by.get(&cur) else {
            break;
        };
        let Some(rule) = rules.get(rule_idx) else {
            break;
        };
        let Some(origin) = origins.get(rule_idx) else {
            break;
        };
        let is_leaf = origin.follow_premise.is_none() || rule.premises.is_empty();
        let is_stdlib_hop = !is_leaf
            && origin
                .at
                .is_some_and(|s| program.hir.is_stdlib_file(s.file));

        if is_stdlib_hop {
            skipped_stdlib += 1;
        } else {
            let mut detail = origin.detail.clone();
            if skipped_stdlib > 0 {
                let note = format!("via {skipped_stdlib} stdlib hop(s)");
                detail = Some(match detail {
                    Some(existing) => format!("{existing} ({note})"),
                    None => note,
                });
                skipped_stdlib = 0;
            }
            steps.push(WitnessStep {
                at: origin.at,
                call: origin.call.clone(),
                cause: origin.cause,
                detail,
            });
            if steps.len() >= MAX_WITNESS_HOPS && !is_leaf {
                steps.push(WitnessStep {
                    at: None,
                    call: None,
                    cause: Some(WitnessCause::Truncated),
                    detail: Some("witness depth limit reached".into()),
                });
                break;
            }
        }

        if let Some(p_idx) = origin.follow_premise
            && let Some(&next) = rule.premises.get(p_idx)
        {
            cur = next;
        } else {
            break;
        }
    }
    steps
}
