//! Effect sites carry the same entry conditions and argument substitutions
//! as implicit behaviors. A formal invocation is kept separate from an
//! unconditional event, even when they contribute the same outward label.

use super::*;
use crate::behavior::{ActionInput as Input, ActionTarget, Projection};
use crate::guard::{
    CallArguments, EffectCondition, EffectInput, EffectPhase, EffectSubject, Guard,
};

type Uses = BTreeMap<Fact, Activation>;

#[derive(Default)]
pub(super) struct Conditions {
    full: Uses,
    prefix: Uses,
    cleanup: Uses,
}

impl Conditions {
    fn phase(&self, phase: EffectPhase) -> &Uses {
        match phase {
            EffectPhase::Full => &self.full,
            EffectPhase::Prefix => &self.prefix,
            EffectPhase::Cleanup => &self.cleanup,
        }
    }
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

    fn import(
        conditions: &[EffectCondition],
        key: &EffectSubject,
        phase: EffectPhase,
    ) -> Option<Self> {
        let mut out = Self::never();
        let mut found = false;
        for c in conditions
            .iter()
            .filter(|c| &c.subject == key && c.phase == phase)
        {
            found = true;
            let input = c.input.as_ref().map(|item| Input {
                captured: None,
                parameter: item.parameter,
                projection: item.projection.clone(),
                until: item.until.clone(),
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
        Activation::import(&summary.effect_conditions, &key, EffectPhase::Full)
    }

    pub(super) fn condition_range(&mut self, start: usize, site: Span, uses: &Activation) {
        for (index, rule) in self.rules.iter().enumerate().skip(start) {
            if rule.conclusion.guarded() {
                self.effect_origins.insert(index, (site, uses.clone()));
            }
        }
    }

    /// A residual row may include any requested operation, but still
    /// requires an actual invocation. Retain that condition on an exported
    /// function value even when the row is instantiated in another unit.
    fn row_upper(
        &self,
        known: &Conditions,
        owner: Span,
        signature: &Callable,
        phase: EffectPhase,
    ) -> Guard {
        let mut active = Guard::never();
        if !signature.open_effects
            && signature.effect_vars.is_empty()
            && signature.effect_infers.is_empty()
        {
            return active;
        }
        if !signature.effect_infers.is_empty()
            || self
                .definition(owner)
                .is_some_and(|id| self.function_syntax(id).is_none_or(|f| f.body.is_none()))
            || !self
                .program
                .proofs
                .execution
                .parameters
                .contains_key(&owner)
        {
            return Guard::default();
        }
        for (fact, uses) in known.phase(phase).iter().filter(|(f, _)| f.owner == owner) {
            if matches!(
                fact.obligation,
                Obligation::OpenEffect
                    | Obligation::DirectOpenEffect
                    | Obligation::EffectVar(_)
                    | Obligation::DirectEffectVar(_)
            ) {
                active.join(&uses.upper());
            }
        }
        active
    }

    fn source_effect(
        &self,
        known: &Conditions,
        span: Span,
        conclusion: &Fact,
        phase: EffectPhase,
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
        let mut guard = self.row_upper(known, owner, signature, phase);
        if let Some(id) = id
            && let Some(export) = self.imports.functions.get(&id)
        {
            for (index, declared) in signature.effects.iter().enumerate() {
                if !self.program.effect_may_instantiate_as(declared, label) {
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
                    let active = if phase == EffectPhase::Full {
                        self.imported_condition(owner, key)
                    } else {
                        let info = self.imports.behaviors.get(&id)?;
                        info.suspension.as_ref()?;
                        Activation::import(&info.effect_conditions, &key, phase)
                            .unwrap_or_else(Activation::never)
                    };
                    guard.join(&active.upper());
                }
            }
            return Some((owner, guard));
        }
        if let Some(id) = id
            && self.function_syntax(id).is_none_or(|f| f.body.is_none())
        {
            return None;
        }
        let mut include = |obligation| {
            if let Some(uses) = known.phase(phase).get(&Fact { owner, obligation }) {
                guard.join(&uses.upper());
            }
        };
        for declared in &signature.effects {
            if !self.program.effect_may_instantiate_as(declared, label) {
                continue;
            }
            include(Obligation::Effect(declared.clone()));
            include(Obligation::DirectEffect(declared.clone()));
            for op in self.effect_operations(declared) {
                if operation.is_none_or(|id| id == op.id) {
                    include(Obligation::Operation(op));
                }
            }
        }
        Some((owner, guard))
    }

    fn export_returned_effects(&self, analysis: &mut crate::Analysis, known: &Conditions) {
        self.effect_plan
            .returned(self.program, |owner, key, target, when| {
                let results = analysis
                    .returned_effects
                    .entry((owner, key.clone()))
                    .or_default();
                let emit = |effects: &mut Vec<crate::behavior::ReturnedEffect>,
                            label,
                            operation,
                            active: &Guard| {
                    let guard = when.and(active);
                    if !guard.impossible() {
                        let when =
                            guard.export(self.program.proofs.execution.parameters.get(&owner));
                        effects.push(crate::behavior::ReturnedEffect {
                            effect: label,
                            input: None,
                            on_invoke: false,
                            operation,
                            when,
                        });
                    }
                };
                match target {
                    ActionTarget::Body(body, phase, _) => {
                        if phase == EffectPhase::Full && self.effect_plan.tracks(body) {
                            return;
                        }
                        let signature = if let Some(id) = self.definition(body) {
                            self.program.callables.get(&id).map(|c| c.as_ref())
                        } else if let Ty::Callable(c) = self.ty(body).base_ty() {
                            Some(c.as_ref())
                        } else {
                            None
                        };
                        let Some(signature) = signature else {
                            emit(results, None, None, &Guard::default());
                            return;
                        };
                        let row = self
                            .row_upper(known, body, signature, phase)
                            .as_value(self.program.proofs.execution.parameters.get(&body));
                        emit(results, None, None, &row);
                        for label in &signature.effects {
                            let ops = self.effect_operations(label);
                            let mut add = |obligation, op| {
                                let fact = Fact {
                                    owner: body,
                                    obligation,
                                };
                                let active = self
                                    .source_effect(known, body, &fact, phase)
                                    .map(|(source, guard)| {
                                        guard.as_value(
                                            self.program.proofs.execution.parameters.get(&source),
                                        )
                                    })
                                    .unwrap_or_default();
                                emit(results, Some(label.clone()), op, &active);
                            };
                            if ops.is_empty() {
                                add(Obligation::Effect(label.clone()), None);
                            }
                            for op in ops {
                                let name = self.program.hir.definition(op.id).name.value.clone();
                                add(Obligation::Operation(op), Some(name));
                            }
                        }
                    }
                    ActionTarget::Stored(input, on_invoke) => {
                        results.push(crate::behavior::ReturnedEffect {
                            effect: None,
                            operation: None,
                            input: Some(input),
                            on_invoke,
                            when: when.export(self.program.proofs.execution.parameters.get(&owner)),
                        });
                    }
                    ActionTarget::Effect(label, op) => {
                        emit(results, Some(label), op, &Guard::default());
                    }
                    ActionTarget::Opaque | ActionTarget::Parameter(_) => {
                        emit(results, None, None, &Guard::default());
                    }
                }
            });
    }

    fn activate_actions(
        &self,
        actions: Vec<(ActionTarget, Guard)>,
        site: Span,
        conclusion: &Fact,
        known: &Conditions,
    ) -> Activation {
        let mut result = Activation::never();
        for (action, mut guard) in actions {
            let mut input = None;
            match action {
                ActionTarget::Parameter(source) => input = Some(source),
                ActionTarget::Body(span, phase, args) => {
                    if let Some((body, required)) =
                        self.source_effect(known, span, conclusion, phase)
                    {
                        guard = guard.and(
                            &required
                                .as_value(self.program.proofs.execution.parameters.get(&body))
                                .invoke(&args, site),
                        );
                    }
                }
                ActionTarget::Effect(effect, op) => {
                    if let Some((requested, id)) = conclusion.effect()
                        && (!self.program.effect_may_instantiate_as(&effect, requested)
                            || matches!((op,id),(Some(name),Some(def)) if name!=self.program.hir.definition(def).name.value))
                    {
                        continue;
                    }
                }
                ActionTarget::Opaque | ActionTarget::Stored(..) => {}
            }
            result.add(input, guard);
        }
        result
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
            if let Some(input) = source {
                let args = input.arguments.apply(self.program, params, site);
                if let Some(captured) = input.captured {
                    let mut slot = Input {
                        arguments: args,
                        ..input.clone()
                    };
                    if let Some(&position) = flow
                        .parameters
                        .get(&conclusion.owner)
                        .and_then(|ps| ps.get(&captured))
                    {
                        slot.captured = None;
                        slot.parameter = position;
                    }
                    out.add(Some(slot), when);
                    continue;
                }
                if let Some(actions) = self.effect_plan.argument(
                    self.program,
                    conclusion.owner,
                    site,
                    owner,
                    input,
                    &args,
                ) {
                    let active = self.activate_actions(actions, site, conclusion, known);
                    out.join(&Activation::single(None, when).and(&active));
                    continue;
                }
                if input.projection == Projection::Call(None)
                    && let Some(&Some(actual)) = flow.callbacks.get(&(site, input.parameter))
                {
                    if let Some(def) = self.definition(actual)
                        && let Some(&parameter) = flow
                            .parameters
                            .get(&conclusion.owner)
                            .and_then(|params| params.get(&def))
                    {
                        forwarded = Some(Input {
                            parameter,
                            arguments: args,
                            ..input.clone()
                        });
                    } else if let Some((body, required)) =
                        self.source_effect(known, actual, conclusion, EffectPhase::Full)
                    {
                        let exercised = required
                            .as_value(flow.parameters.get(&body))
                            .invoke(&args, site);
                        when = when.and(&exercised);
                    }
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
                    captured: None,
                    parameter,
                    projection: Projection::Call(None),
                    until: None,
                    arguments: CallArguments::at(self.program, *at),
                })
            });
            let entry = Guard::at(self.program, *at);
            let current = if rule.premises.is_empty()
                && !matches!(rule.conclusion.obligation, Obligation::Invoke(_))
                && let Some(actions) =
                    self.effect_plan
                        .invocation(self.program, rule.conclusion.owner, *at)
            {
                self.activate_actions(actions, *at, &rule.conclusion, known)
                    .and(&Activation::single(None, entry))
            } else {
                Activation::single(input, entry)
            };
            current.and(&self.instantiate_activation(import, None, *at, &rule.conclusion, known))
        } else {
            Activation::default()
        };
        for premise in rule.premises.iter().filter(|fact| fact.guarded()) {
            let Some(required) = known.full.get(premise) else {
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
    fn share_effect_inputs(
        program: &TypedProgram,
        plan: &mut crate::behavior::EffectPlan,
        known: &Uses,
    ) {
        let mut updated = false;
        for (fact, uses) in known {
            let (label, operation) = match &fact.obligation {
                Obligation::Effect(e) | Obligation::DirectEffect(e) => (Some(e.as_str()), None),
                Obligation::Operation(op) => (
                    Some(op.effect.as_str()),
                    Some(program.hir.definition(op.id).name.value.as_str()),
                ),
                Obligation::OpenEffect
                | Obligation::DirectOpenEffect
                | Obligation::EffectVar(_)
                | Obligation::DirectEffectVar(_) => (None, None),
                _ => continue,
            };
            for (input, when) in &uses.0 {
                updated |= plan.add_event(fact.owner, label, operation, input.as_ref(), when);
            }
        }
        if updated {
            plan.propagate_values(program);
        }
    }

    pub(super) fn solve_effect_conditions(&mut self, analysis: &mut crate::Analysis) -> Conditions {
        let mut known = Conditions::default();
        let selected: Vec<_> = self
            .rules
            .iter()
            .enumerate()
            .filter(|(_, rule)| rule.conclusion.guarded())
            .collect();
        let suspended: BTreeSet<_> = selected
            .iter()
            .filter_map(|&(index, rule)| {
                let (site, _) = self.effect_origins.get(&index)?;
                self.effect_plan
                    .suspended(rule.conclusion.owner, *site)
                    .then_some(index)
            })
            .collect();
        loop {
            let mut changed = false;
            for &(index, rule) in &selected {
                if suspended.contains(&index) {
                    continue;
                }
                let candidate = self.edge_condition(index, rule, &known);
                if !candidate.impossible() {
                    let add = |map: &mut Uses| {
                        map.entry(rule.conclusion.clone())
                            .or_insert_with(Activation::never)
                            .join(&candidate)
                    };
                    changed |= add(&mut known.full);
                    let (prefix, cleanup) = self.effect_plan.phases(
                        rule.conclusion.owner,
                        self.effect_origins.get(&index).map(|v| v.0),
                    );
                    if prefix {
                        changed |= add(&mut known.prefix);
                    }
                    if cleanup {
                        changed |= add(&mut known.cleanup);
                    }
                }
            }
            if !changed {
                break;
            }
            Self::share_effect_inputs(self.program, &mut self.effect_plan, &known.full);
        }
        self.export_returned_effects(analysis, &known);
        let mut inactive = BTreeSet::new();
        for &(idx, rule) in &selected {
            let live = self.edge_condition(idx, rule, &known);
            // Invoke is also a premise for writes, storage and access.
            // Keep that rule, but publish impossible effect activations.
            if matches!(rule.conclusion.obligation, Obligation::Invoke(_)) {
                known
                    .full
                    .entry(rule.conclusion.clone())
                    .or_insert_with(Activation::never);
            } else if suspended.contains(&idx) || live.impossible() {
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
        for (&span, modes) in &self.closure_modes {
            if let Ty::Callable(signature) = self.ty(span).base_ty() {
                let guards = self.published_conditions(span, signature, &modes.formals, &known);
                if !guards.is_empty() {
                    analysis.effect_conditions.insert(span, guards);
                }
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
        owner: Span,
        signature: &Callable,
        formals: &[Option<Span>],
        guards: &Conditions,
    ) -> Vec<EffectCondition> {
        [EffectPhase::Full, EffectPhase::Prefix, EffectPhase::Cleanup]
            .into_iter()
            .flat_map(|p| self.publish_phase(owner, signature, formals, guards.phase(p), p))
            .collect()
    }

    fn publish_phase(
        &self,
        owner: Span,
        signature: &Callable,
        formals: &[Option<Span>],
        guards: &Uses,
        phase: EffectPhase,
    ) -> Vec<EffectCondition> {
        let mut published = BTreeMap::new();
        for (fact, guard) in guards.iter().filter(|(fact, _)| fact.owner == owner) {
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
                Obligation::Invoke(param) => formals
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
        let params = self.program.proofs.execution.parameters.get(&owner);
        let mut conditions = Vec::new();
        for (subject, activation) in published {
            if activation.impossible() {
                conditions.push(EffectCondition {
                    phase,
                    subject,
                    input: None,
                    when: Guard::never().export(params),
                });
                continue;
            }
            for (source, guard) in activation.0 {
                let input = source
                    .filter(|i| i.captured.is_none())
                    .map(|use_| EffectInput {
                        parameter: use_.parameter,
                        projection: use_.projection,
                        until: use_.until,
                        arguments: use_.arguments.export(params),
                    });
                let when = guard.export(params);
                if phase != EffectPhase::Full
                    || input.is_some()
                    || !when.is_empty()
                    || matches!(subject, EffectSubject::DirectRow(_))
                {
                    conditions.push(EffectCondition {
                        phase,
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

    /// Check declarations, including closures that are stored without
    /// ever being invoked. Only reachable rows can contribute an effect.
    pub(super) fn check_effect_contracts(
        &mut self,
        analysis: &mut crate::Analysis,
        known: &Conditions,
        facts: &BTreeSet<Fact>,
    ) {
        let mut events = BTreeMap::<Span, BTreeSet<&str>>::new();
        let mut rows = BTreeMap::<Span, Vec<(&Fact, &Activation)>>::new();
        for fact in facts {
            match &fact.obligation {
                Obligation::Operation(_) | Obligation::Effect(_) | Obligation::DirectEffect(_) => {
                    if let Some((label, _)) = fact.effect() {
                        events.entry(fact.owner).or_default().insert(label);
                    }
                }
                Obligation::EffectVar(_)
                | Obligation::DirectEffectVar(_)
                | Obligation::OpenEffect
                | Obligation::DirectOpenEffect => {
                    if let Some(active) = known.full.get(fact) {
                        rows.entry(fact.owner).or_default().push((fact, active));
                    }
                }
                _ => {}
            }
        }
        let mut errors = Vec::new();
        let mut check = |owner: Span, signature: &Callable, kind: &str| {
            let rows = rows.get(&owner).map_or(&[][..], Vec::as_slice);
            let possible = |label: Option<&str>| {
                let control_only = label.is_some_and(|effect| {
                    let ops = self.effect_operations(effect);
                    !ops.is_empty()
                        && ops
                            .iter()
                            .all(|op| self.program.hir.is_ctl_operation(op.id))
                });
                rows.iter().any(|(fact, uses)| {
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
                            && let Some(ty) = match input.captured {
                                Some(def) => self.program.bindings.get(&def),
                                None => signature.parameters.get(input.parameter).map(|p| &p.ty),
                            }
                            && let Some(denied) = input.projection.bound(self.program, ty, excludes)
                        {
                            return !denied;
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
            if possible(Some("io")) {
                analysis.inferred_io.insert(owner);
            }
            for effect in events.get(&owner).into_iter().flatten() {
                if signature.forbid_all_effects
                    || signature.forbid_effects.iter().any(|denied| {
                        self.program.effect_covers(denied, effect)
                            || self.program.effect_covers(effect, denied)
                    })
                {
                    errors.push((
                        owner,
                        format!("{kind} forbids `@{effect}` via `@no(...)` but exercises it"),
                    ));
                }
            }
            let denied = signature
                .forbid_effects
                .iter()
                .map(|e| (e.as_str(), Some(e.as_str())))
                .chain(signature.forbid_all_effects.then_some(("all", None)));
            for (label, query) in denied {
                if possible(query) {
                    errors.push((owner,format!("invoked effect row does not establish `@no({label})` required by the enclosing {kind}")));
                }
            }
        };
        for fun in &self.functions {
            check(fun.owner, &fun.declared, "function");
        }
        for &span in self.closure_modes.keys() {
            if let Ty::Callable(call) = self.ty(span).base_ty() {
                check(span, call, "closure");
            }
        }
        for (span, message) in errors {
            self.error(Code::E0628, span, message);
        }
    }
}
