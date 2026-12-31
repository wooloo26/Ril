use std::collections::{BTreeMap, BTreeSet};

use crate::check::Operation;
use lang_hir::DefinitionId;
use lang_source::span::Span;

use super::{
    BKind, Collector, DirectBehaviorSite, Owner, RuleOrigin, WitnessCause, walk::display_def_name,
};

impl<'a> Collector<'a> {
    pub(super) fn seed_imported_behaviors(&mut self) {
        for (&def_id, imported) in &self.imports.behaviors {
            let name = self.program.hir.export_name(def_id);
            let owner = Owner::Fn(def_id);
            for contribution in imported
                .direct_behaviors
                .iter()
                .filter(|e| !e.cleanup_only && e.via_handlers.is_empty())
            {
                if !contribution.when.is_empty() {
                    self.rule_guards.insert(
                        self.rules.len(),
                        crate::guard::Guard::import(&contribution.when),
                    );
                }
                self.seed(
                    owner,
                    contribution.kind,
                    RuleOrigin {
                        at: None,
                        call: Some(name.clone()),
                        cause: Some(WitnessCause::External),
                        detail: None,
                        follow_premise: None,
                    },
                );
            }
            if !imported.installed_ops.is_empty()
                && let Some(callable) = self.program.callables.get(&def_id)
            {
                for (index, eff) in callable.with_effects.iter().enumerate() {
                    if let Some(eff_def) = self.program.effect_definition(eff) {
                        for op_id in self.program.hir.effect_operations(eff_def) {
                            let op_name = &self.program.hir.definition(op_id).name.value;
                            if let Some(fb) =
                                imported.installed_ops.get(&format!("{index}/{op_name}"))
                            {
                                let op_owner = Owner::WithOp(def_id, index, op_id);
                                let op_export = self.program.hir.export_name(op_id);
                                let origin = RuleOrigin {
                                    at: None,
                                    call: Some(op_export),
                                    cause: Some(WitnessCause::External),
                                    detail: None,
                                    follow_premise: None,
                                };
                                for (flag, kind) in [
                                    (fb.may_gc, BKind::Gc),
                                    (fb.may_alloc, BKind::Alloc),
                                    (fb.may_ctl, BKind::Ctl),
                                    (fb.may_block, BKind::Block),
                                    (fb.may_panic, BKind::Panic),
                                    (fb.may_abort, BKind::Abort),
                                    (fb.may_diverge, BKind::Diverge),
                                ] {
                                    if flag {
                                        self.seed(op_owner, kind, origin.clone());
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    /// Every edge in a cycle is a separate possible trigger. A proof
    /// about one branch must not discharge a different recursive call.
    pub(super) fn seed_recursion(
        &mut self,
        edges: &super::CallEdges,
        direct: &super::CallEdges,
    ) -> bool {
        let components = recursive_components(edges);
        let mut reported = BTreeSet::new();
        let start = self.rules.len();
        for (&(owner, callee, site), when) in edges {
            if when.impossible()
                || components.get(&owner) != components.get(&callee)
                || !matches!(callee, Owner::Fn(_) | Owner::Closure(_))
            {
                continue;
            }
            let enclosing = match owner {
                Owner::Fn(id) => Some(id),
                Owner::Closure(span) => self
                    .closures_meta
                    .iter()
                    .find(|c| c.span == span)
                    .and_then(|c| c.enclosing),
                _ => None,
            };
            let proved = if direct.contains_key(&(owner, callee, site)) {
                match owner {
                    Owner::Fn(id) => Some(id),
                    Owner::Closure(span) => self
                        .program
                        .proofs
                        .execution
                        .inline_sct_owners
                        .get(&span)
                        .copied(),
                    _ => None,
                }
            } else {
                None
            };
            let name = enclosing.map_or_else(
                || "closure".to_owned(),
                |id| display_def_name(&self.program.hir, id),
            );
            let terminates =
                proved.is_some_and(|id| self.program.proofs.proved_terminating_fns.contains(&id));
            let stack_safe = (self.tail_calls.contains(&site)
                && direct.contains_key(&(owner, callee, site)))
                || proved
                    .is_some_and(|id| self.program.proofs.proved_type_acyclic_fns.contains(&id));
            for (kind, cause, safe) in [
                (BKind::Diverge, WitnessCause::Recursion, terminates),
                (BKind::Abort, WitnessCause::StackOverflow, stack_safe),
            ] {
                if safe {
                    continue;
                }
                self.rule_guards.insert(self.rules.len(), when.clone());
                self.seed(
                    owner,
                    kind,
                    RuleOrigin {
                        at: Some(site),
                        call: Some(name.clone()),
                        cause: Some(cause),
                        detail: Some("recursive call cycle".into()),
                        follow_premise: None,
                    },
                );
                if reported.insert((owner, kind)) {
                    let origin = DirectBehaviorSite {
                        span: site,
                        enclosing_fn: enclosing,
                        cause,
                        detail: Some(format!("recursive call cycle in `{name}`")),
                        explicit: false,
                    };
                    if kind == BKind::Abort {
                        self.direct_aborts.push(origin);
                    } else {
                        self.direct_diverges.push(origin);
                    }
                }
            }
        }
        self.rules.len() != start
    }

    pub(super) fn applied_labels(&self, callee: DefinitionId, site: Span) -> &[String] {
        self.program
            .effects
            .instantiated_labels
            .get(&site)
            .or_else(|| self.program.callables.get(&callee).map(|sig| &sig.effects))
            .map_or(&[], Vec::as_slice)
    }

    fn applied_deferred_op(
        &self,
        callee: DefinitionId,
        site: Span,
        mut op: Operation,
    ) -> Operation {
        if let Some(sig) = self.program.callables.get(&callee)
            && let Some(index) = sig
                .effects
                .iter()
                .position(|template| template == &op.effect)
            && let Some(actual) = self.applied_labels(callee, site).get(index)
        {
            op.effect.clone_from(actual);
        }
        op
    }

    pub(super) fn applied_operations(
        &self,
        callee: DefinitionId,
        site: Span,
    ) -> BTreeSet<Operation> {
        // Open rows and function-value specializations need not occur
        // among the syntactic labels on the named declaration.
        let mut ops: BTreeSet<_> = self
            .analysis
            .handled_conditions
            .get(&site)
            .into_iter()
            .flat_map(|conditions| conditions.keys().cloned())
            .collect();
        let declared = self.applied_labels(callee, site);
        let row = self.program.effects.effect_applications.get(&site);
        let summary = self.analysis.summaries.get(&callee);
        for (index, label) in declared.iter().chain(row.into_iter().flatten()).enumerate() {
            let Some(parent) = self.program.effect_definition(label) else {
                continue;
            };
            if index >= declared.len() && declared.contains(label) {
                continue;
            }
            for id in self.program.hir.effect_operations(parent) {
                if index < declared.len()
                    && let Some(summary) = summary
                {
                    let mut uses = summary
                        .effect_uses
                        .iter()
                        .filter(|term| term.declaration == index)
                        .peekable();
                    if uses.peek().is_some()
                        && !uses.any(|term| {
                            term.operation.as_deref().is_none_or(|name| {
                                name.rsplit("::").next()
                                    == Some(self.program.hir.definition(id).name.value.as_str())
                            })
                        })
                    {
                        continue;
                    }
                }
                ops.insert(Operation {
                    id,
                    effect: label.clone(),
                });
            }
        }
        ops
    }

    pub(super) fn propagate_defer_effects(&mut self) {
        for (&def_id, imported) in &self.imports.behaviors {
            let Some(call) = self.program.callables.get(&def_id) else {
                continue;
            };
            for usage in &imported.defer_effects {
                if let Some(label) = call.effects.get(usage.declaration)
                    && let Some(parent) = self.program.effect_definition(label)
                {
                    for id in self.program.hir.effect_operations(parent) {
                        if usage
                            .operation
                            .as_ref()
                            .is_none_or(|name| *name == self.program.hir.definition(id).name.value)
                        {
                            self.defer_effects
                                .entry(def_id)
                                .or_default()
                                .insert(Operation {
                                    id,
                                    effect: label.clone(),
                                });
                        }
                    }
                }
            }
        }
        loop {
            let mut changed = false;
            for (_, caller_opt, callee_id, call_span, active_handlers) in &self.call_site_handlers {
                let Some(caller_id) = *caller_opt else {
                    continue;
                };
                let Some(callee_ops) = self.defer_effects.get(callee_id).cloned() else {
                    continue;
                };
                for op in callee_ops {
                    let op = self.applied_deferred_op(*callee_id, *call_span, op);
                    let handled = active_handlers.iter().any(|(k, _, _)| *k == op);
                    if !handled && self.defer_effects.entry(caller_id).or_default().insert(op) {
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        let mut recorded_defer_handlers = BTreeSet::new();
        let call_sites = std::mem::take(&mut self.call_site_handlers);
        for (caller, caller_opt, callee_id, call_span, active_handlers) in call_sites {
            // A handler installed inside a returned closure runs when that
            // closure runs, even when the enclosing function has returned.
            if !active_handlers.is_empty() {
                for op in self.applied_operations(callee_id, call_span) {
                    if let Some((key, _, Some(owner))) =
                        active_handlers.iter().rev().find(|(k, _, _)| *k == op)
                    {
                        let origin = RuleOrigin {
                            at: Some(call_span),
                            call: Some(key.label(self.program)),
                            cause: None,
                            detail: None,
                            follow_premise: Some(0),
                        };
                        let start = self.rules.len();
                        for kind in BKind::ALL {
                            self.link(*owner, caller, kind, origin.clone());
                        }
                        if let Some(when) = self
                            .analysis
                            .handled_conditions
                            .get(&call_span)
                            .and_then(|uses| uses.get(key))
                        {
                            for idx in start..self.rules.len() {
                                self.rule_guards.insert(idx, when.clone());
                            }
                        }
                    }
                }
            }
            let Some(callee_ops) = self.defer_effects.get(&callee_id).cloned() else {
                continue;
            };
            for op in callee_ops {
                let op = self.applied_deferred_op(callee_id, call_span, op);
                let bound = active_handlers.iter().rev().find(|(k, _, _)| *k == op);
                if let Some((op_key, with_span, handler_owner)) = bound {
                    let op_label = op_key.label(self.program);
                    let defer_owner = Owner::Defer(*with_span);
                    if let Some(owner) = *handler_owner {
                        self.link(
                            owner,
                            defer_owner,
                            BKind::Panic,
                            RuleOrigin {
                                at: Some(call_span),
                                call: Some(op_label.clone()),
                                cause: None,
                                detail: Some(format!(
                                    "handler for '{op_label}' is invoked inside defer cleanup"
                                )),
                                follow_premise: Some(0),
                            },
                        );
                    }
                    if recorded_defer_handlers.insert(*with_span) {
                        self.defer_records.push((
                            *with_span,
                            caller_opt,
                            defer_owner,
                            defer_owner,
                            false,
                        ));
                    }
                }
            }
        }
    }
}

fn recursive_components(calls: &super::CallEdges) -> BTreeMap<Owner, usize> {
    let mut edges = BTreeMap::<Owner, BTreeSet<Owner>>::new();
    for (&(caller, callee, _), guard) in calls {
        if !guard.impossible() {
            edges.entry(caller).or_default().insert(callee);
        }
    }
    struct Tarjan<'a> {
        edges: &'a BTreeMap<Owner, BTreeSet<Owner>>,
        index: usize,
        indices: BTreeMap<Owner, usize>,
        lowlink: BTreeMap<Owner, usize>,
        stack: Vec<Owner>,
        on_stack: BTreeSet<Owner>,
        sccs: Vec<Vec<Owner>>,
    }

    impl Tarjan<'_> {
        fn visit(&mut self, v: Owner) {
            let idx = self.index;
            self.index += 1;
            self.indices.insert(v, idx);
            self.lowlink.insert(v, idx);
            self.stack.push(v);
            self.on_stack.insert(v);

            if let Some(neighbors) = self.edges.get(&v) {
                let targets: Vec<Owner> = neighbors.iter().copied().collect();
                for w in targets {
                    if !self.indices.contains_key(&w) {
                        self.visit(w);
                        if let Some(&lw) = self.lowlink.get(&w)
                            && let Some(lv) = self.lowlink.get_mut(&v)
                        {
                            *lv = (*lv).min(lw);
                        }
                    } else if self.on_stack.contains(&w)
                        && let Some(&iw) = self.indices.get(&w)
                        && let Some(lv) = self.lowlink.get_mut(&v)
                    {
                        *lv = (*lv).min(iw);
                    }
                }
            }

            if self.lowlink.get(&v) == self.indices.get(&v) {
                let mut comp = Vec::new();
                while let Some(w) = self.stack.pop() {
                    self.on_stack.remove(&w);
                    comp.push(w);
                    if w == v {
                        break;
                    }
                }
                self.sccs.push(comp);
            }
        }
    }

    let mut nodes: BTreeSet<Owner> = edges.keys().copied().collect();
    for targets in edges.values() {
        for &t in targets {
            nodes.insert(t);
        }
    }
    let mut tarjan = Tarjan {
        edges: &edges,
        index: 0,
        indices: BTreeMap::new(),
        lowlink: BTreeMap::new(),
        stack: Vec::new(),
        on_stack: BTreeSet::new(),
        sccs: Vec::new(),
    };
    for node in nodes {
        if !tarjan.indices.contains_key(&node) {
            tarjan.visit(node);
        }
    }

    tarjan
        .sccs
        .into_iter()
        .enumerate()
        .flat_map(|(index, component)| component.into_iter().map(move |owner| (owner, index)))
        .collect()
}
