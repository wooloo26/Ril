//! Retain the entry conditions of effect and invocation obligations until
//! the caller has supplied actual arguments. Other access rules (borrowing,
//! consumption and mutation) are intentionally unchanged.

use super::*;
use crate::guard::{EffectCondition, EffectSubject, Guard};

impl Fact {
    pub(super) fn guarded(&self) -> bool {
        matches!(
            self.obligation,
            Obligation::Effect(_)
                | Obligation::DirectEffect(_)
                | Obligation::Operation(_)
                | Obligation::Handled(_, _)
                | Obligation::EffectVar(_)
                | Obligation::DirectEffectVar(_)
                | Obligation::Invoke(_)
                | Obligation::OpenEffect
                | Obligation::DirectOpenEffect
        )
    }
}

impl Analyzer<'_> {
    pub(super) fn condition_at(&mut self, span: Span) {
        self.effect_origins
            .insert(self.rules.len(), (span, Guard::at(self.program, span)));
    }

    pub(super) fn imported_condition(&self, owner: Span, key: EffectSubject, site: Span) -> Guard {
        self.published_guard(owner, key, site).unwrap_or_default()
    }

    pub(super) fn published_guard(
        &self,
        owner: Span,
        key: EffectSubject,
        site: Span,
    ) -> Option<Guard> {
        self.definition(owner)
            .and_then(|def| self.imports.behaviors.get(&def))
            .and_then(|summary| summary.effect_conditions.iter().find(|c| c.subject == key))
            .map(|c| Guard::import(&c.when).apply(self.program, None, site))
    }

    pub(super) fn condition_range(&mut self, start: usize, site: Span, guard: &Guard) {
        let guard = Guard::at(self.program, site).and(guard);
        for (index, rule) in self.rules.iter().enumerate().skip(start) {
            if rule.conclusion.guarded() {
                self.effect_origins.insert(index, (site, guard.clone()));
            }
        }
    }

    fn edge_condition(
        &self,
        index: usize,
        rule: &Rule<Fact>,
        known: &BTreeMap<Fact, Guard>,
    ) -> Guard {
        let site = self.effect_origins.get(&index);
        let mut guard = site.map(|(_, g)| g.clone()).unwrap_or_default();
        for premise in rule.premises.iter().filter(|fact| fact.guarded()) {
            let Some(required) = known.get(premise) else {
                return Guard::never();
            };
            if required.impossible() {
                return Guard::never();
            }
            if required.unconditional() {
                continue;
            }
            let inherited = if let Some((at, _)) = site {
                let formals = self.program.proofs.execution.parameters.get(&premise.owner);
                required.apply(self.program, formals, *at)
            } else if premise.owner == rule.conclusion.owner {
                required.clone()
            } else {
                Guard::default()
            };
            guard = guard.and(&inherited);
        }
        guard
    }

    pub(super) fn solve_effect_conditions(
        &mut self,
        analysis: &mut crate::Analysis,
    ) -> BTreeMap<Fact, Guard> {
        let mut known = BTreeMap::new();
        let selected: Vec<_> = self
            .rules
            .iter()
            .enumerate()
            .filter(|(_, rule)| rule.conclusion.guarded())
            .collect();
        loop {
            let mut changed = false;
            for &(index, rule) in &selected {
                let candidate = self.edge_condition(index, rule, &known);
                if !candidate.impossible() {
                    changed |= known
                        .entry(rule.conclusion.clone())
                        .or_insert_with(Guard::never)
                        .join(&candidate);
                }
            }
            if !changed {
                break;
            }
        }
        for &(_, rule) in &selected {
            if let Obligation::Handled(site, op) = &rule.conclusion.obligation {
                let when = analysis
                    .handled_conditions
                    .entry((*site, op.clone()))
                    .or_insert_with(Guard::never);
                if let Some(guard) = known.get(&rule.conclusion) {
                    when.join(guard);
                }
            }
        }
        // Access checks keep Invoke even on paths proved dead by the
        // refinement solver. Publish the impossible activation explicitly
        // so an interface consumer never mistakes it for an unrestricted use.
        for &(_, rule) in &selected {
            if matches!(rule.conclusion.obligation, Obligation::Invoke(_)) {
                known
                    .entry(rule.conclusion.clone())
                    .or_insert_with(Guard::never);
            }
        }
        let inactive: BTreeSet<_> = selected
            .iter()
            .filter_map(|&(idx, rule)| {
                // Invoke is also a premise for writes, storage and access.
                // Only its effect consequences are eligible for discharge.
                (!matches!(rule.conclusion.obligation, Obligation::Invoke(_))
                    && self.edge_condition(idx, rule, &known).impossible())
                .then_some(idx)
            })
            .collect();
        if !inactive.is_empty() {
            self.rules = std::mem::take(&mut self.rules)
                .into_iter()
                .enumerate()
                .filter_map(|(idx, rule)| (!inactive.contains(&idx)).then_some(rule))
                .collect();
        }
        known
    }

    pub(super) fn published_conditions(
        &self,
        fun: &DefinitionCheck,
        guards: &BTreeMap<Fact, Guard>,
    ) -> Vec<EffectCondition> {
        let signature = &fun.declared;
        let mut published = BTreeMap::new();
        for (fact, guard) in guards.iter().filter(|(fact, _)| fact.owner == fun.owner) {
            let key = match &fact.obligation {
                Obligation::Effect(e) | Obligation::DirectEffect(e) => signature
                    .effects
                    .iter()
                    .position(|label| label == e)
                    .map(|pos| EffectSubject::Effect(pos, None)),
                Obligation::Operation(op) => signature
                    .effects
                    .iter()
                    .position(|label| label == &op.effect)
                    .map(|pos| {
                        EffectSubject::Effect(
                            pos,
                            Some(self.program.hir.definition(op.id).name.value.clone()),
                        )
                    }),
                Obligation::DirectEffectVar(var) => signature
                    .effect_vars
                    .iter()
                    .position(|v| v == var)
                    .map(EffectSubject::DirectRow),
                Obligation::EffectVar(var) => signature
                    .effect_vars
                    .iter()
                    .position(|v| v == var)
                    .map(EffectSubject::Row),
                Obligation::Invoke(param) => fun
                    .formals
                    .iter()
                    .position(|p| p.as_ref() == Some(param))
                    .map(EffectSubject::Invoke),
                _ => None,
            };
            if let Some(key) = key {
                published
                    .entry(key)
                    .or_insert_with(Guard::never)
                    .join(guard);
            }
        }
        let params = self.program.proofs.execution.parameters.get(&fun.owner);
        published
            .into_iter()
            .filter_map(|(subject, guard)| {
                let when = guard.export(params);
                // A direct activation may coexist with a conditional
                // full-row activation. Publish its presence even if true.
                (!when.is_empty() || matches!(subject, EffectSubject::DirectRow(_)))
                    .then_some(EffectCondition { subject, when })
            })
            .collect()
    }
}
