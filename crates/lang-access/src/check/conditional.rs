//! Effect sites carry the same entry conditions and argument substitutions
//! as implicit behaviors. A formal invocation is kept separate from an
//! unconditional event, even when they contribute the same outward label.

use super::*;
use crate::guard::{CallArguments, EffectCondition, EffectInput, EffectSubject, Guard};

type Conditions = BTreeMap<Fact, Activation>;

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
struct Input {
    parameter: usize,
    arguments: CallArguments,
}

#[derive(Clone, Debug)]
pub(super) struct Activation(BTreeMap<Option<Input>, Guard>);

impl Default for Activation {
    fn default() -> Self {
        Self(BTreeMap::from([(None, Guard::default())]))
    }
}

impl Activation {
    fn never() -> Self {
        Self(BTreeMap::new())
    }

    fn single(input: Option<Input>, guard: Guard) -> Self {
        let mut result = Self::never();
        result.add(input, guard);
        result
    }

    fn add(&mut self, input: Option<Input>, guard: Guard) -> bool {
        if guard.impossible() {
            return false;
        }
        if let Some(existing) = self.0.get(&None)
            && existing.unconditional()
        {
            return false;
        }
        if input.is_none() && guard.unconditional() {
            *self = Self::default();
            return true;
        }
        self.0
            .entry(input)
            .or_insert_with(Guard::never)
            .join(&guard)
    }

    fn join(&mut self, other: &Self) -> bool {
        let mut changed = false;
        for (input, guard) in &other.0 {
            changed |= self.add(input.clone(), guard.clone());
        }
        changed
    }

    fn and(&self, other: &Self) -> Self {
        let mut out = Self::never();
        for (first, left) in &self.0 {
            for (second, right) in &other.0 {
                // A joint prerequisite must satisfy both guards. Retaining
                // one input when distinct prerequisites meet is conservative.
                out.add(first.as_ref().or(second.as_ref()).cloned(), left.and(right));
            }
        }
        out
    }

    fn upper(&self) -> Guard {
        let mut guard = Guard::never();
        for when in self.0.values() {
            guard.join(when);
        }
        guard
    }

    fn impossible(&self) -> bool {
        self.0.is_empty()
    }

    fn import(conditions: &[EffectCondition], key: &EffectSubject) -> Option<Self> {
        let mut out = Self::never();
        let mut found = false;
        for c in conditions.iter().filter(|c| &c.subject == key) {
            found = true;
            let input = c.input.as_ref().map(|item| Input {
                parameter: item.parameter,
                arguments: CallArguments::import(&item.arguments),
            });
            out.add(input, Guard::import(&c.when));
        }
        found.then_some(out)
    }
}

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

    fn effect(&self) -> Option<(&str, Option<DefinitionId>)> {
        match &self.obligation {
            Obligation::Effect(label) | Obligation::DirectEffect(label) => Some((label, None)),
            Obligation::Operation(op) | Obligation::Handled(_, op) => {
                Some((&op.effect, Some(op.id)))
            }
            _ => None,
        }
    }
}

impl Analyzer<'_> {
    pub(super) fn condition_at(&mut self, span: Span) {
        self.effect_origins
            .insert(self.rules.len(), (span, Activation::default()));
    }

    pub(super) fn imported_condition(&self, owner: Span, key: EffectSubject) -> Activation {
        self.published_guard(owner, key).unwrap_or_default()
    }

    pub(super) fn published_guard(&self, owner: Span, key: EffectSubject) -> Option<Activation> {
        let summary = self.imports.behaviors.get(&self.definition(owner)?)?;
        Activation::import(&summary.effect_conditions, &key)
    }

    pub(super) fn condition_range(&mut self, start: usize, site: Span, uses: &Activation) {
        for (index, rule) in self.rules.iter().enumerate().skip(start) {
            if rule.conclusion.guarded() {
                self.effect_origins.insert(index, (site, uses.clone()));
            }
        }
    }

    fn source_effect(
        &self,
        known: &Conditions,
        span: Span,
        conclusion: &Fact,
    ) -> Option<(Span, Guard)> {
        let (label, operation) = conclusion.effect()?;
        let (owner, signature, id) = if let Some(id) = self.definition(span) {
            let def = self.program.hir.definition(id);
            if def.kind != DefinitionKind::Function
                || self.program.hir.operation_effect(id).is_some()
            {
                return None;
            }
            (
                def.name.span,
                self.program.callables.get(&id)?.as_ref(),
                Some(id),
            )
        } else {
            if !self.program.proofs.execution.parameters.contains_key(&span) {
                return None;
            }
            let Ty::Callable(c) = self.ty(span).base_ty() else {
                return None;
            };
            (span, c.as_ref(), None)
        };
        // A further generic or open instantiation can contribute other
        // labels. Keep the declared bound until that instance is known.
        if signature.open_effects
            || !signature.effect_vars.is_empty()
            || !signature.effect_infers.is_empty()
        {
            return None;
        }
        let mut guard = Guard::never();
        if let Some(id) = id
            && let Some(export) = self.imports.functions.get(&id)
        {
            for (index, declared) in signature.effects.iter().enumerate() {
                if declared != label {
                    if self.program.effect_covers(declared, label)
                        || self.program.effect_covers(label, declared)
                    {
                        return None;
                    }
                    continue;
                }
                let mut uses = export
                    .summary
                    .effect_uses
                    .iter()
                    .filter(|u| u.declaration == index)
                    .peekable();
                uses.peek()?;
                for usage in uses {
                    let op = usage
                        .operation
                        .as_deref()
                        .and_then(|s| s.rsplit("::").next());
                    if let (Some(op), Some(requested)) = (op, operation)
                        && op != self.program.hir.definition(requested).name.value
                    {
                        continue;
                    }
                    let key = EffectSubject::Effect(index, op.map(String::from));
                    guard.join(&self.imported_condition(owner, key).upper());
                }
            }
            return Some((owner, guard));
        }
        if let Some(id) = id
            && self.function_syntax(id).is_none_or(|f| f.body.is_none())
        {
            return None;
        }
        if signature.effects.iter().any(|e| {
            e != label
                && (self.program.effect_covers(e, label) || self.program.effect_covers(label, e))
        }) {
            return None;
        }
        let mut include = |obligation| {
            if let Some(uses) = known.get(&Fact { owner, obligation }) {
                guard.join(&uses.upper());
            }
        };
        include(Obligation::Effect(label.to_owned()));
        include(Obligation::DirectEffect(label.to_owned()));
        for op in self.effect_operations(label) {
            if operation.is_none_or(|id| id == op.id) {
                include(Obligation::Operation(op));
            }
        }
        Some((owner, guard))
    }

    fn instantiate_activation(
        &self,
        activation: &Activation,
        owner: Option<Span>,
        site: Span,
        conclusion: &Fact,
        known: &Conditions,
    ) -> Activation {
        let flow = &self.program.proofs.execution;
        let params = owner.and_then(|o| flow.parameters.get(&o));
        let mut out = Activation::never();
        for (source, guard) in &activation.0 {
            let mut when = guard.apply(self.program, params, site);
            if when.impossible() {
                continue;
            }
            let mut forwarded = None;
            if let Some(input) = source
                && let Some(&Some(actual)) = flow.callbacks.get(&(site, input.parameter))
            {
                let args = input.arguments.apply(self.program, params, site);
                if let Some(def) = self.definition(actual)
                    && let Some(&parameter) = flow
                        .parameters
                        .get(&conclusion.owner)
                        .and_then(|params| params.get(&def))
                {
                    forwarded = Some(Input {
                        parameter,
                        arguments: args,
                    });
                } else if let Some((body, required)) = self.source_effect(known, actual, conclusion)
                {
                    let exercised = required
                        .as_value(flow.parameters.get(&body))
                        .invoke(&args, site);
                    when = when.and(&exercised);
                }
            }
            out.add(forwarded, when);
        }
        out
    }

    fn edge_condition(&self, index: usize, rule: &Rule<Fact>, known: &Conditions) -> Activation {
        let site = self.effect_origins.get(&index);
        let mut activation = if let Some((at, import)) = site {
            let flow = &self.program.proofs.execution;
            let input = flow.invoked.get(at).copied().flatten().and_then(|id| {
                let parameter = *flow.parameters.get(&rule.conclusion.owner)?.get(&id)?;
                Some(Input {
                    parameter,
                    arguments: CallArguments::at(self.program, *at),
                })
            });
            let current = Activation::single(input, Guard::at(self.program, *at));
            current.and(&self.instantiate_activation(import, None, *at, &rule.conclusion, known))
        } else {
            Activation::default()
        };
        for premise in rule.premises.iter().filter(|fact| fact.guarded()) {
            let Some(required) = known.get(premise) else {
                return Activation::never();
            };
            if required.impossible() {
                return Activation::never();
            }
            let inherited = if let Some((at, _)) = site {
                self.instantiate_activation(
                    required,
                    Some(premise.owner),
                    *at,
                    &rule.conclusion,
                    known,
                )
            } else if premise.owner == rule.conclusion.owner {
                required.clone()
            } else {
                Activation::default()
            };
            activation = activation.and(&inherited);
        }
        activation
    }
    pub(super) fn solve_effect_conditions(&mut self, analysis: &mut crate::Analysis) -> Conditions {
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
                        .or_insert_with(Activation::never)
                        .join(&candidate);
                }
            }
            if !changed {
                break;
            }
        }
        let mut inactive = BTreeSet::new();
        for &(idx, rule) in &selected {
            let live = self.edge_condition(idx, rule, &known);
            // Invoke is also a premise for writes, storage and access.
            // Keep that rule, but publish impossible effect activations.
            if matches!(rule.conclusion.obligation, Obligation::Invoke(_)) {
                known
                    .entry(rule.conclusion.clone())
                    .or_insert_with(Activation::never);
            } else if live.impossible() {
                inactive.insert(idx);
            }
            let Some(&(site, _)) = self.effect_origins.get(&idx) else {
                continue;
            };
            let outward = match &rule.conclusion.obligation {
                Obligation::Handled(_, op) => {
                    analysis
                        .handled_conditions
                        .entry(site)
                        .or_default()
                        .entry(op.clone())
                        .or_insert_with(Guard::never)
                        .join(&live.upper());
                    if !self.program.hir.is_ctl_operation(op.id) {
                        continue;
                    }
                    false
                }
                Obligation::Operation(op) if self.program.hir.is_ctl_operation(op.id) => true,
                Obligation::Effect(label) if self.program.effect_has_ctl(label) => true,
                Obligation::EffectVar(_) | Obligation::OpenEffect => true,
                _ => continue,
            };
            let residual = analysis
                .outward_control
                .entry(site)
                .or_insert_with(Guard::never);
            if outward {
                residual.join(&live.upper());
            }
        }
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
        guards: &Conditions,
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
                    .or_insert_with(Activation::never)
                    .join(guard);
            }
        }
        let params = self.program.proofs.execution.parameters.get(&fun.owner);
        let mut conditions = Vec::new();
        for (subject, activation) in published {
            if activation.impossible() {
                conditions.push(EffectCondition {
                    subject,
                    input: None,
                    when: Guard::never().export(params),
                });
                continue;
            }
            for (source, guard) in activation.0 {
                let input = source.map(|use_| EffectInput {
                    parameter: use_.parameter,
                    arguments: use_.arguments.export(params),
                });
                let when = guard.export(params);
                if input.is_some()
                    || !when.is_empty()
                    || matches!(subject, EffectSubject::DirectRow(_))
                {
                    conditions.push(EffectCondition {
                        subject: subject.clone(),
                        input,
                        when,
                    });
                } else {
                    // An unguarded alternative must dominate all the
                    // restricted branches including across an interface.
                    conditions.retain(|c| c.subject != subject);
                    break;
                }
            }
        }
        conditions
    }

    /// An unknown row can contain any effect the source did not exclude.
    /// Only rows whose use remains reachable participate in this check.
    pub(super) fn check_abstract_effects(
        &mut self,
        fun: &DefinitionCheck,
        known: &Conditions,
    ) -> bool {
        let signature = &fun.declared;
        let possible = |label: Option<&str>| {
            let control_only = label.is_some_and(|effect| {
                let ops = self.effect_operations(effect);
                !ops.is_empty()
                    && ops
                        .iter()
                        .all(|op| self.program.hir.is_ctl_operation(op.id))
            });
            known
                .iter()
                .filter(|(fact, _)| {
                    fact.owner == fun.owner
                        && matches!(
                            fact.obligation,
                            Obligation::EffectVar(_)
                                | Obligation::DirectEffectVar(_)
                                | Obligation::OpenEffect
                                | Obligation::DirectOpenEffect
                        )
                })
                .any(|(fact, uses)| {
                    if control_only
                        && matches!(
                            fact.obligation,
                            Obligation::DirectEffectVar(_) | Obligation::DirectOpenEffect
                        )
                    {
                        return false;
                    }
                    uses.0.keys().any(|input| {
                        let excludes = |c: &Callable| {
                            c.forbid_all_effects
                                || label.is_some_and(|label| {
                                    c.forbid_effects.iter().any(|denied| {
                                        self.program.effect_covers(denied, label)
                                            || self.program.effect_covers(label, denied)
                                    })
                                })
                        };
                        if let Some(input) = input
                            && let Some(param) = signature.parameters.get(input.parameter)
                            && let Ty::Callable(call) = param.ty.base_ty()
                        {
                            return !excludes(call);
                        }
                        if matches!(
                            fact.obligation,
                            Obligation::OpenEffect | Obligation::DirectOpenEffect
                        ) {
                            return signature.parameters.iter().any(|p| {
                                p.ty.any_nested_callable(&|c| c.open_effects && !excludes(c))
                            }) || !signature
                                .parameters
                                .iter()
                                .any(|p| p.ty.contains_any_open_effect_callable());
                        }
                        true
                    })
                })
        };
        let may_io = possible(Some("io"));
        let mut errors = Vec::new();
        if signature.forbid_all_effects && possible(None) {
            errors.push("all".to_owned());
        }
        for label in &signature.forbid_effects {
            if possible(Some(label)) {
                errors.push(label.clone());
            }
        }
        for label in errors {
            self.error(Code::E0628,fun.owner,format!("invoked effect row does not establish `@no({label})` required by the enclosing function"));
        }
        may_io
    }
}
