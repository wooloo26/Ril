//! Effect rows are sets sorted by their fully qualified labels. Mounting a
//! package changes those labels and can permute the slots of a single row.
//! Rebase each row as a unit, before instantiation and callback substitution.

use std::collections::BTreeMap;

use lang_ty::{Callable, Ty, TypedProgram};
use serde::{Deserialize, Serialize};

use crate::{
    EffectSubject, EffectUse, Summary,
    behavior::{BehaviorCondition, BehaviorInput, BehaviorSummary, HandlerUse, Suspension},
};

#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
pub(super) struct EffectSlots {
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    own: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    installed: Vec<String>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    callbacks: BTreeMap<usize, Vec<String>>,
}

impl EffectSlots {
    pub(super) fn is_empty(&self) -> bool {
        self.own.is_empty() && self.installed.is_empty() && self.callbacks.is_empty()
    }
    pub(super) fn new(program: &TypedProgram, signature: &Callable) -> Self {
        let labels = |row: &Vec<String>| {
            if row.len() > 1 {
                row.clone()
            } else {
                Vec::new()
            }
        };
        let mut callbacks = BTreeMap::new();
        for (position, parameter) in signature.parameters.iter().enumerate() {
            let call = match parameter.ty.base_ty() {
                Ty::Callable(call) => call.as_ref(),
                ty => match program.extract_ctl_callable(ty) {
                    Some(call) => call,
                    None => continue,
                },
            };
            if call.effects.len() > 1 {
                callbacks.insert(position, call.effects.clone());
            }
        }
        Self {
            own: labels(&signature.effects),
            installed: labels(&signature.with_effects),
            callbacks,
        }
    }
}

struct Mount<'a> {
    from: &'a str,
    to: &'a str,
}

impl Mount<'_> {
    fn label(&self, label: &mut String) {
        if !label.contains(self.from) {
            return;
        }
        // Qualified names also occur in type arguments. A string-valued
        // argument can contain the same bytes and must stay unchanged.
        let mut output = String::new();
        let mut quoted = false;
        let mut escaped = false;
        let mut boundary = true;
        let mut rest = label.as_str();
        while let Some(ch) = rest.chars().next() {
            if !quoted
                && boundary
                && let Some(suffix) = rest.strip_prefix(self.from)
            {
                output.push_str(self.to);
                rest = suffix;
                boundary = false;
                continue;
            }
            if escaped {
                escaped = false;
            } else if quoted && ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                quoted = !quoted;
            }
            boundary = !ch.is_alphanumeric() && !matches!(ch, '_' | '/' | '.');
            output.push(ch);
            let (_, remaining) = rest.split_at(ch.len_utf8());
            rest = remaining;
        }
        *label = output;
    }

    fn indices(&self, row: &mut [String]) -> Vec<usize> {
        for label in row.iter_mut() {
            self.label(label);
        }
        let mut slots: Vec<_> = row.iter().enumerate().collect();
        slots.sort_by_key(|(_, name)| *name);
        let mut ordered: Vec<_> = (0..row.len()).collect();
        for (new, (old, _)) in slots.into_iter().enumerate() {
            if let Some(index) = ordered.get_mut(old) {
                *index = new;
            }
        }
        row.sort();
        ordered
    }
}

struct Positions {
    own: Vec<usize>,
    installed: Vec<usize>,
    callbacks: BTreeMap<usize, Vec<usize>>,
}

fn relocate(index: &mut usize, positions: &[usize]) {
    if let Some(&new) = positions.get(*index) {
        *index = new;
    }
}

impl Positions {
    fn usage(&self, mount: &Mount<'_>, term: &mut EffectUse) {
        relocate(&mut term.declaration, &self.own);
        mount.label(&mut term.effect);
        if let Some(op) = &mut term.operation {
            mount.label(op);
        }
    }

    fn summary(&self, mount: &Mount<'_>, summary: &mut Summary) {
        for label in &mut summary.effects {
            mount.label(label);
        }
        for term in &mut summary.effect_uses {
            self.usage(mount, term);
        }
        summary.effects.sort();
        summary.effect_uses.sort();
    }

    fn callback(&self, parameter: usize, op: &mut Suspension) {
        if let Some(order) = self.callbacks.get(&parameter) {
            relocate(&mut op.effect, order);
        }
    }

    fn handlers(&self, handlers: &mut [HandlerUse]) {
        for handler in handlers {
            self.callback(handler.parameter, &mut handler.operation);
        }
    }

    fn dependencies(&self, direct: &mut [BehaviorCondition], inputs: &mut [BehaviorInput]) {
        for event in direct {
            self.handlers(&mut event.via_handlers);
        }
        for input in inputs {
            self.handlers(&mut input.via_handlers);
            for op in input.until.iter_mut().chain(input.handled.iter_mut()) {
                self.callback(input.parameter, op);
            }
        }
    }

    fn behavior(&self, mount: &Mount<'_>, behavior: &mut BehaviorSummary) {
        for condition in &mut behavior.effect_conditions {
            if let EffectSubject::Effect(index, _) = &mut condition.subject {
                relocate(index, &self.own);
            }
            if let Some(input) = &mut condition.input
                && let Some(op) = &mut input.until
            {
                self.callback(input.parameter, op);
            }
        }
        for term in &mut behavior.defer_effects {
            self.usage(mount, term);
        }
        self.dependencies(
            &mut behavior.direct_behaviors,
            &mut behavior.behavior_inputs,
        );
        for item in behavior.returned_behavior.iter_mut().flatten() {
            self.dependencies(&mut item.behaviors, &mut item.inputs);
            for effect in &mut item.effects {
                if let Some(label) = &mut effect.effect {
                    mount.label(label);
                }
            }
        }
        if let Some(info) = &mut behavior.suspension {
            relocate(&mut info.until.effect, &self.own);
            for phase in std::iter::once(&mut info.prefix).chain(info.cleanup.iter_mut()) {
                self.dependencies(&mut phase.behaviors, &mut phase.inputs);
            }
        }
        if !self.installed.is_empty() {
            for (mut key, value) in std::mem::take(&mut behavior.installed_ops) {
                if let Some((index, name)) = key.split_once('/')
                    && let Ok(mut i) = index.parse::<usize>()
                {
                    relocate(&mut i, &self.installed);
                    key = format!("{i}/{name}");
                }
                behavior.installed_ops.insert(key, value);
            }
        }
    }
}

impl super::Export {
    pub fn mount_effects(
        &mut self,
        behavior: Option<&mut BehaviorSummary>,
        module: &str,
        logical: &str,
    ) {
        let (Some((source, _)), Some((destination, _))) =
            (module.split_once('/'), logical.split_once('/'))
        else {
            return;
        };
        if source == destination {
            return;
        }
        let mount = Mount {
            from: &format!("{source}/"),
            to: &format!("{destination}/"),
        };
        let positions = Positions {
            own: mount.indices(&mut self.effect_slots.own),
            installed: mount.indices(&mut self.effect_slots.installed),
            callbacks: self
                .effect_slots
                .callbacks
                .iter_mut()
                .map(|(&i, labels)| (i, mount.indices(labels)))
                .collect(),
        };
        positions.summary(&mount, &mut self.summary);
        self.domain.map_summaries(|s| positions.summary(&mount, s));
        if let Some(behavior) = behavior {
            positions.behavior(&mount, behavior);
        }
    }
}
