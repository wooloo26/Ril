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
            if imported.may_gc {
                self.seed(
                    owner,
                    BKind::Gc,
                    RuleOrigin {
                        at: None,
                        call: Some(name.clone()),
                        cause: Some(WitnessCause::External),
                        detail: None,
                        follow_premise: None,
                    },
                );
            }
            if imported.may_alloc {
                self.seed(
                    owner,
                    BKind::Alloc,
                    RuleOrigin {
                        at: None,
                        call: Some(name.clone()),
                        cause: Some(WitnessCause::External),
                        detail: None,
                        follow_premise: None,
                    },
                );
            }
            if imported.may_ctl {
                self.seed(
                    owner,
                    BKind::Ctl,
                    RuleOrigin {
                        at: None,
                        call: Some(name.clone()),
                        cause: Some(WitnessCause::External),
                        detail: None,
                        follow_premise: None,
                    },
                );
            }
            if imported.may_block {
                self.seed(
                    owner,
                    BKind::Block,
                    RuleOrigin {
                        at: None,
                        call: Some(name.clone()),
                        cause: Some(WitnessCause::External),
                        detail: None,
                        follow_premise: None,
                    },
                );
            }
            if imported.may_panic {
                self.seed(
                    owner,
                    BKind::Panic,
                    RuleOrigin {
                        at: None,
                        call: Some(name.clone()),
                        cause: Some(WitnessCause::External),
                        detail: None,
                        follow_premise: None,
                    },
                );
            }
            if imported.may_abort {
                self.seed(
                    owner,
                    BKind::Abort,
                    RuleOrigin {
                        at: None,
                        call: Some(name.clone()),
                        cause: Some(WitnessCause::External),
                        detail: None,
                        follow_premise: None,
                    },
                );
            }
            if imported.may_diverge {
                self.seed(
                    owner,
                    BKind::Diverge,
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

    pub(super) fn seed_recursion(&mut self) {
        let (diverging, aborting) = find_recursive_functions(&self.call_edges);
        for (fn_id, call_span) in diverging {
            let name = display_def_name(&self.program.hir, fn_id);
            if !self.program.proofs.proved_terminating_fns.contains(&fn_id) {
                self.seed(
                    Owner::Fn(fn_id),
                    BKind::Diverge,
                    RuleOrigin {
                        at: Some(call_span),
                        call: Some(name.clone()),
                        cause: Some(WitnessCause::Recursion),
                        detail: None,
                        follow_premise: None,
                    },
                );
                self.direct_diverges.push(DirectBehaviorSite {
                    span: call_span,
                    enclosing_fn: Some(fn_id),
                    cause: WitnessCause::Recursion,
                    detail: Some(format!("recursive call cycle in `{name}`")),
                    explicit: false,
                });
            }
        }
        for (fn_id, call_span) in aborting {
            if self.program.proofs.proved_type_acyclic_fns.contains(&fn_id) {
                continue;
            }
            let name = display_def_name(&self.program.hir, fn_id);
            self.seed(
                Owner::Fn(fn_id),
                BKind::Abort,
                RuleOrigin {
                    at: Some(call_span),
                    call: Some(name.clone()),
                    cause: Some(WitnessCause::StackOverflow),
                    detail: Some("recursive call cycle".into()),
                    follow_premise: None,
                },
            );
            self.direct_aborts.push(DirectBehaviorSite {
                span: call_span,
                enclosing_fn: Some(fn_id),
                cause: WitnessCause::StackOverflow,
                detail: Some(format!("recursive call cycle in `{name}`")),
                explicit: false,
            });
        }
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
        let mut ops = BTreeSet::new();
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
                        for kind in BKind::ALL {
                            self.link(*owner, caller, kind, origin.clone());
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
        // Call-site specialized handler linking for wrapper functions (`host`, etc.)
        // that install `with` handlers before invoking a callback parameter.
        let wrapper_sites = std::mem::take(&mut self.wrapper_cb_sites);
        for (caller_owner, post_defers, callee_id, cb_idx, call_span, cb_heads) in wrapper_sites {
            let Some(handlers) = self
                .param_installed_handlers
                .get(&(callee_id, cb_idx))
                .cloned()
            else {
                continue;
            };
            let mut seen_ops = BTreeSet::new();
            for (op_key, handler_owner) in handlers.into_iter().rev() {
                if !seen_ops.insert(op_key.clone()) {
                    continue;
                }
                let matches = match &cb_heads {
                    Some(labels) => {
                        let applied = self
                            .program
                            .callables
                            .get(&callee_id)
                            .and_then(|sig| sig.parameters.get(cb_idx))
                            .and_then(|param| match param.ty.base_ty() {
                                lang_ty::Ty::Callable(cb) => {
                                    cb.effects.iter().position(|e| e == &op_key.effect)
                                }
                                _ => None,
                            })
                            .and_then(|index| {
                                let ty = self
                                    .program
                                    .effects
                                    .callback_types
                                    .get(&(call_span, callee_id, cb_idx))?;
                                let lang_ty::Ty::Callable(cb) = ty.base_ty() else {
                                    return None;
                                };
                                cb.effects.get(index)
                            });
                        labels.contains(applied.unwrap_or(&op_key.effect))
                    }
                    None => true,
                };
                if !matches {
                    continue;
                }
                let origin = RuleOrigin {
                    at: Some(call_span),
                    call: Some(op_key.label(self.program)),
                    cause: None,
                    detail: None,
                    follow_premise: Some(0),
                };
                for kind in BKind::ALL {
                    self.link(handler_owner, caller_owner, kind, origin.clone());
                }
                for &post in &post_defers {
                    self.link(handler_owner, post, BKind::Panic, origin.clone());
                }
            }
        }
    }
}

type RecursiveSeedSets = (Vec<(DefinitionId, Span)>, Vec<(DefinitionId, Span)>);

fn find_recursive_functions(
    edges: &BTreeMap<DefinitionId, BTreeSet<(DefinitionId, Span, bool)>>,
) -> RecursiveSeedSets {
    struct Tarjan<'a> {
        edges: &'a BTreeMap<DefinitionId, BTreeSet<(DefinitionId, Span, bool)>>,
        index: usize,
        indices: BTreeMap<DefinitionId, usize>,
        lowlink: BTreeMap<DefinitionId, usize>,
        stack: Vec<DefinitionId>,
        on_stack: BTreeSet<DefinitionId>,
        sccs: Vec<Vec<DefinitionId>>,
    }

    impl Tarjan<'_> {
        fn visit(&mut self, v: DefinitionId) {
            let idx = self.index;
            self.index += 1;
            self.indices.insert(v, idx);
            self.lowlink.insert(v, idx);
            self.stack.push(v);
            self.on_stack.insert(v);

            if let Some(neighbors) = self.edges.get(&v) {
                let targets: Vec<DefinitionId> = neighbors.iter().map(|(w, _, _)| *w).collect();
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

    let mut nodes: BTreeSet<DefinitionId> = edges.keys().copied().collect();
    for targets in edges.values() {
        for &(t, _, _) in targets {
            nodes.insert(t);
        }
    }
    let mut tarjan = Tarjan {
        edges,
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

    let mut diverging = Vec::new();
    let mut aborting = Vec::new();
    for comp in tarjan.sccs {
        let member_set: BTreeSet<DefinitionId> = comp.iter().copied().collect();
        if comp.len() > 1 {
            for fn_id in comp {
                if let Some(ns) = edges.get(&fn_id) {
                    if let Some((_, span, _)) = ns.iter().find(|(t, _, _)| member_set.contains(t)) {
                        diverging.push((fn_id, *span));
                    }
                    if let Some((_, span, _)) = ns
                        .iter()
                        .find(|(t, _, is_tail)| !is_tail && member_set.contains(t))
                    {
                        aborting.push((fn_id, *span));
                    }
                }
            }
        } else if let Some(&fn_id) = comp.first()
            && let Some(ns) = edges.get(&fn_id)
        {
            if let Some((_, span, _)) = ns.iter().find(|(t, _, _)| *t == fn_id) {
                diverging.push((fn_id, *span));
            }
            if let Some((_, span, _)) = ns.iter().find(|(t, _, is_tail)| !is_tail && *t == fn_id) {
                aborting.push((fn_id, *span));
            }
        }
    }
    diverging.sort_by_key(|(id, _)| *id);
    aborting.sort_by_key(|(id, _)| *id);
    (diverging, aborting)
}
