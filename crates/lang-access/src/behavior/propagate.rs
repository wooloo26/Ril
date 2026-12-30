use std::collections::{BTreeMap, BTreeSet};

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
                let mount = self
                    .program
                    .hir
                    .file(self.program.hir.definition(def_id).name.span.file)
                    .path
                    .components()
                    .next()
                    .and_then(|c| c.as_os_str().to_str())
                    .unwrap_or("pkg");
                for eff in &callable.with_effects {
                    if let Some(eff_def) = self.program.effect_definition(eff) {
                        for op_id in self.program.hir.effect_operations(eff_def) {
                            let op_export = self.program.hir.export_name(op_id);
                            let fb = imported.installed_ops.get(&op_export).or_else(|| {
                                let pkg_key = op_export
                                    .strip_prefix(&format!("{mount}/"))
                                    .map(|rest| format!("pkg/{rest}"));
                                pkg_key.and_then(|k| imported.installed_ops.get(&k))
                            });
                            if let Some(fb) = fb {
                                let op_owner = Owner::WithOp(def_id, op_id);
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

    pub(super) fn propagate_defer_effects(&mut self) {
        for (&def_id, imported) in &self.imports.behaviors {
            if !imported.defer_effects.is_empty() {
                self.defer_effects
                    .entry(def_id)
                    .or_default()
                    .extend(imported.defer_effects.iter().cloned());
            }
        }
        loop {
            let mut changed = false;
            for (caller_opt, callee_id, _call_span, active_handlers) in &self.call_site_handlers {
                let Some(caller_id) = *caller_opt else {
                    continue;
                };
                let Some(callee_ops) = self.defer_effects.get(callee_id).cloned() else {
                    continue;
                };
                for op in callee_ops {
                    let handled = active_handlers.iter().any(|(k, _, _)| k.matches_op(&op));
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
        for (caller_opt, callee_id, call_span, active_handlers) in call_sites {
            // Cross-function `with` handler behavior linking: when `callee_id` performs an
            // effect handled by an active `with` handler in `caller_opt`, link that handler's
            // behaviors (including `BKind::Gc`) into `caller_opt`!
            if let Some(caller_id) = caller_opt
                && !active_handlers.is_empty()
            {
                let mut eff_heads: BTreeSet<String> = BTreeSet::new();
                if let Some(callable) = self.program.callables.get(&callee_id) {
                    for head in callable.effect_heads() {
                        eff_heads.insert(head.to_string());
                    }
                }
                if let Some(callee_summary) = self.analysis.summaries.get(&callee_id) {
                    for eff in &callee_summary.effects {
                        let stripped = eff.strip_prefix('@').unwrap_or(eff.as_str());
                        let base = stripped.split('<').next().unwrap_or(stripped);
                        let head = base.rsplit("::").next().unwrap_or(base);
                        eff_heads.insert(head.to_string());
                    }
                }
                for eff_head in eff_heads {
                    if eff_head == "io" {
                        continue;
                    }
                    let mut seen_ops = BTreeSet::new();
                    for (op_key, _, handler_owner) in active_handlers.iter().rev() {
                        if op_key.effect_head() == eff_head
                            && seen_ops.insert(op_key.op.as_str())
                            && let Some(owner) = *handler_owner
                        {
                            let op_label = op_key.label();
                            let origin = RuleOrigin {
                                at: Some(call_span),
                                call: Some(op_label),
                                cause: None,
                                detail: None,
                                follow_premise: Some(0),
                            };
                            self.link(owner, Owner::Fn(caller_id), BKind::Gc, origin.clone());
                            self.link(owner, Owner::Fn(caller_id), BKind::GcAlloc, origin.clone());
                            self.link(owner, Owner::Fn(caller_id), BKind::Alloc, origin.clone());
                            self.link(owner, Owner::Fn(caller_id), BKind::Ctl, origin.clone());
                            self.link(owner, Owner::Fn(caller_id), BKind::Block, origin.clone());
                            self.link(owner, Owner::Fn(caller_id), BKind::Panic, origin.clone());
                            self.link(owner, Owner::Fn(caller_id), BKind::Abort, origin.clone());
                            self.link(owner, Owner::Fn(caller_id), BKind::Diverge, origin);
                        }
                    }
                }
            }
            let Some(callee_ops) = self.defer_effects.get(&callee_id).cloned() else {
                continue;
            };
            for op in callee_ops {
                let bound = active_handlers
                    .iter()
                    .rev()
                    .find(|(k, _, _)| k.matches_op(&op));
                if let Some((op_key, with_span, handler_owner)) = bound {
                    let op_label = op_key.label();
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
                if !seen_ops.insert(op_key.op.clone()) {
                    continue;
                }
                let matches = match &cb_heads {
                    Some(heads) => heads.iter().any(|h| h == op_key.effect_head()),
                    None => true,
                };
                if !matches {
                    continue;
                }
                let origin = RuleOrigin {
                    at: Some(call_span),
                    call: Some(op_key.label()),
                    cause: None,
                    detail: None,
                    follow_premise: Some(0),
                };
                self.link(handler_owner, caller_owner, BKind::Gc, origin.clone());
                self.link(handler_owner, caller_owner, BKind::Alloc, origin.clone());
                self.link(handler_owner, caller_owner, BKind::Ctl, origin.clone());
                self.link(handler_owner, caller_owner, BKind::Block, origin.clone());
                self.link(handler_owner, caller_owner, BKind::Panic, origin.clone());
                for &post in &post_defers {
                    self.link(handler_owner, post, BKind::Panic, origin.clone());
                }
                self.link(handler_owner, caller_owner, BKind::Abort, origin.clone());
                self.link(handler_owner, caller_owner, BKind::Diverge, origin);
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
