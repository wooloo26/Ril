//! Behavior sources carried in a value. Selecting an action and selecting a
//! field are independent: unwinding a continuation never evaluates its body.

use super::*;
use crate::guard::{Condition, Guard};

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct BehaviorCondition {
    pub kind: BKind,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub cleanup_only: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub via_handlers: Vec<HandlerUse>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub when: Condition,
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Serialize, Deserialize)]
pub struct BehaviorInput {
    /// An empty set still records an invocation. Even a fully constrained
    /// callback can participate in the caller's recursive call graph.
    pub kinds: Vec<BKind>,
    /// This slot is supplied when the returned callable runs.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub on_invoke: bool,
    pub parameter: usize,
    pub projection: Projection,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub arguments: Option<lang_ty::execution::Arguments<lang_ty::solver::ProofAtom>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub required: Option<BKind>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub handled: Vec<Suspension>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub in_defer: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub cleanup_only: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub via_handlers: Vec<HandlerUse>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub until: Option<Suspension>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub when: Condition,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ReturnedEffect {
    /// When present, only invoking this parameter can exercise the row.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub input: Option<crate::EffectInput>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub on_invoke: bool,
    /// A missing label and input denote the upper bound of an opaque action.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub effect: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub operation: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub when: Condition,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ReturnedBehavior {
    pub projection: Projection,
    /// Exported implementation of a returned function with a further
    /// callable result. Reuse its result summary at that later call.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub callee: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub effects: Vec<ReturnedEffect>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub behaviors: Vec<BehaviorCondition>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub inputs: Vec<BehaviorInput>,
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct Input {
    pub parameter: usize,
    pub projection: Projection,
    pub arguments: Option<crate::guard::CallArguments>,
    pub required: Option<BKind>,
    pub handled: Vec<Suspension>,
    pub until: Option<Suspension>,
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum Origin {
    Unknown,
    Target(Owner),
    Effect(String, Option<String>),
    Known(BFact),
    Input(Owner, Input),
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct Source {
    /// None tracks invocation itself. Its presence never implies any
    /// behavior until the call graph establishes a recursive cycle.
    pub kind: Option<BKind>,
    pub origin: Origin,
    pub in_defer: bool,
    /// Recovery is suspended during cleanup, including across wrappers.
    pub cleanup_only: bool,
    pub via_handlers: BTreeSet<(Owner, HandlerUse)>,
}

impl Source {
    /// The same event under strictly fewer handler requirements already
    /// covers paths through further resumption of these handlers.
    fn subsumes(&self, other: &Self) -> bool {
        self.via_handlers.len() < other.via_handlers.len()
            && self.kind == other.kind
            && self.origin == other.origin
            && self.in_defer == other.in_defer
            && self.cleanup_only == other.cleanup_only
            && self.via_handlers.is_subset(&other.via_handlers)
    }

    pub(super) fn opaque() -> Self {
        Self {
            kind: None,
            origin: Origin::Unknown,
            in_defer: false,
            cleanup_only: false,
            via_handlers: BTreeSet::new(),
        }
    }

    pub(super) fn target(owner: Owner) -> Self {
        Self {
            kind: None,
            origin: Origin::Target(owner),
            in_defer: false,
            cleanup_only: false,
            via_handlers: BTreeSet::new(),
        }
    }

    pub(super) fn direct(fact: BFact) -> Self {
        Self {
            kind: Some(fact.kind),
            origin: Origin::Known(fact),
            in_defer: false,
            cleanup_only: false,
            via_handlers: BTreeSet::new(),
        }
    }
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct Sources(pub BTreeMap<Source, Guard>);

impl Sources {
    pub(super) fn insert(&mut self, source: Source, when: Guard) -> bool {
        if when.impossible() {
            return false;
        }
        if !source.via_handlers.is_empty()
            && self
                .0
                .iter()
                .any(|(known, guard)| known.subsumes(&source) && guard.covers(&when))
        {
            return false;
        }
        let mut joined = when;
        if let Some(old) = self.0.get(&source) {
            let mut updated = old.clone();
            if !updated.join(&joined) {
                return false;
            }
            joined = updated;
        }
        self.0
            .retain(|key, guard| !source.subsumes(key) || !joined.covers(guard));
        self.0.insert(source, joined);
        true
    }

    pub(super) fn possible(origin: Origin, cleanup: bool) -> Self {
        let mut value = Self::default();
        for kind in BKind::ALL.into_iter().map(Some).chain([None]) {
            if !cleanup || kind.is_none_or(BKind::in_cleanup) {
                value.insert(
                    Source {
                        kind,
                        origin: origin.clone(),
                        in_defer: false,
                        cleanup_only: false,
                        via_handlers: BTreeSet::new(),
                    },
                    Guard::default(),
                );
            }
        }
        value
    }

    pub(super) fn merge(&mut self, other: &Self) {
        for (src, when) in &other.0 {
            self.insert(src.clone(), when.clone());
        }
    }

    pub(super) fn guarded(&mut self, guard: &Guard) {
        if !guard.unconditional() {
            self.0.retain(|_, when| {
                *when = when.and(guard);
                !when.impossible()
            });
        }
    }

    pub(super) fn map_inputs(&mut self, mut change: impl FnMut(&mut Input)) {
        for (mut source, guard) in std::mem::take(&mut self.0) {
            if let Origin::Input(_, slot) = &mut source.origin {
                change(slot);
            }
            self.insert(source, guard);
        }
    }

    pub(super) fn until(&mut self, stop: &Suspension) {
        self.map_inputs(|slot| slot.until = Some(stop.clone()));
    }

    /// Export only stable argument positions. A captured input still unknown
    /// at this boundary becomes a conservative direct contribution.
    pub(super) fn export(
        &self,
        program: &TypedProgram,
        owner: Owner,
    ) -> (Vec<BehaviorCondition>, Vec<BehaviorInput>) {
        let mut behaviors = BTreeMap::new();
        let mut inputs = BTreeMap::<BehaviorInput, BTreeSet<BKind>>::new();
        let params = parameters(program, owner);
        for (source, guard) in &self.0 {
            let via_handlers = source
                .via_handlers
                .iter()
                .filter(|(o, _)| *o == owner)
                .map(|(_, h)| h.clone())
                .collect::<Vec<_>>();
            if let Origin::Input(origin, input) = &source.origin
                && (*origin == owner || *origin == Owner::Invocation)
            {
                let kinds = inputs
                    .entry(BehaviorInput {
                        kinds: Vec::new(),
                        on_invoke: *origin == Owner::Invocation,
                        parameter: input.parameter,
                        projection: input.projection.clone(),
                        arguments: input.arguments.as_ref().map(|args| args.export(params)),
                        required: input.required,
                        handled: input.handled.clone(),
                        until: input.until.clone(),
                        in_defer: source.in_defer,
                        cleanup_only: source.cleanup_only,
                        via_handlers,
                        when: guard.export(params),
                    })
                    .or_default();
                kinds.extend(source.kind);
            } else if let Some(kind) = source.kind {
                behaviors
                    .entry((kind, source.cleanup_only, via_handlers))
                    .or_insert_with(Guard::never)
                    .join(guard);
            }
        }
        (
            behaviors
                .into_iter()
                .map(
                    |((kind, cleanup_only, via_handlers), guard)| BehaviorCondition {
                        kind,
                        cleanup_only,
                        via_handlers,
                        when: guard.export(params),
                    },
                )
                .collect(),
            inputs
                .into_iter()
                .map(|(mut input, kinds)| {
                    input.kinds = kinds.into_iter().collect();
                    input
                })
                .collect(),
        )
    }

    pub(super) fn import_inputs(&mut self, owner: Owner, inputs: &[BehaviorInput]) {
        for input in inputs {
            let mut source = Source {
                kind: None,
                origin: Origin::Input(
                    if input.on_invoke {
                        Owner::Invocation
                    } else {
                        owner
                    },
                    Input {
                        parameter: input.parameter,
                        projection: input.projection.clone(),
                        arguments: input
                            .arguments
                            .as_ref()
                            .map(crate::guard::CallArguments::import),
                        required: input.required,
                        handled: input.handled.clone(),
                        until: input.until.clone(),
                    },
                ),
                in_defer: input.in_defer,
                cleanup_only: input.cleanup_only,
                via_handlers: input
                    .via_handlers
                    .iter()
                    .cloned()
                    .map(|h| (owner, h))
                    .collect(),
            };
            let when = Guard::import(&input.when);
            for &kind in &input.kinds {
                source.kind = Some(kind);
                self.insert(source.clone(), when.clone());
            }
            if !input.cleanup_only && input.required.is_none() {
                source.kind = None;
                source.cleanup_only = false;
                if let Origin::Input(_, slot) = &mut source.origin {
                    slot.required = None;
                }
                self.insert(source, when);
            }
        }
    }
}

impl Projection {
    pub(super) fn is_cleanup(&self) -> bool {
        matches!(self, Self::Cleanup(_) | Self::CleanupResult(..))
    }

    pub(super) fn is_result(&self) -> bool {
        matches!(self, Self::ResumeResult(..) | Self::CleanupResult(..))
    }

    pub(super) fn base(&self) -> &Option<Payload> {
        match self {
            Self::Call(base)
            | Self::Cleanup(base)
            | Self::ResumeResult(base, _)
            | Self::CleanupResult(base, _) => base,
        }
    }

    pub(super) fn result(&self) -> &Option<Payload> {
        match self {
            Self::Call(_) | Self::Cleanup(_) => &None,
            Self::ResumeResult(_, output) | Self::CleanupResult(_, output) => output,
        }
    }

    pub(super) fn with_base(&self, key: Option<Payload>) -> Self {
        match self {
            Self::Call(_) => Self::Call(key),
            Self::Cleanup(_) => Self::Cleanup(key),
            Self::ResumeResult(_, res) => Self::ResumeResult(key, res.clone()),
            Self::CleanupResult(_, res) => Self::CleanupResult(key, res.clone()),
        }
    }

    fn select(&mut self, key: &Payload, after: bool) {
        let selected = match self {
            Self::Call(base) | Self::Cleanup(base) => base,
            Self::ResumeResult(base, out) | Self::CleanupResult(base, out) => {
                if after {
                    out
                } else {
                    base
                }
            }
        };
        selected.get_or_insert_with(|| key.clone());
    }

    pub(super) fn successor(&self) -> Self {
        if self.is_cleanup() {
            Self::CleanupResult(None, self.base().clone())
        } else {
            Self::ResumeResult(None, self.base().clone())
        }
    }
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct Value(pub BTreeMap<Projection, Sources>);

impl Value {
    pub(super) fn single(sources: Sources) -> Self {
        Self(BTreeMap::from([(Projection::Call(None), sources)]))
    }

    pub(super) fn unknown() -> Self {
        Self(
            Projection::ALL
                .into_iter()
                .map(|key| {
                    let sources = Sources::possible(Origin::Unknown, key.is_cleanup());
                    (key, sources)
                })
                .collect(),
        )
    }

    pub(super) fn merge(&mut self, other: &Self) {
        for (key, sources) in &other.0 {
            self.0.entry(key.clone()).or_default().merge(sources);
        }
    }

    pub(super) fn guarded(mut self, guard: &Guard) -> Self {
        for sources in self.0.values_mut() {
            sources.guarded(guard);
        }
        self
    }

    pub(super) fn field(&mut self, key: Payload, value: Self) {
        for (projection, sources) in value.0 {
            self.0
                .entry(projection.with_base(Some(key.clone())))
                .or_default()
                .merge(&sources);
        }
    }

    pub(super) fn flattened(self) -> Self {
        let mut out = Self::default();
        for (key, sources) in self.0 {
            out.0
                .entry(key.with_base(None))
                .or_default()
                .merge(&sources);
        }
        out
    }

    pub(super) fn action(&self, cleanup: bool) -> Sources {
        let mut result = Sources::default();
        for (key, sources) in &self.0 {
            if !key.is_result() && key.is_cleanup() == cleanup {
                result.merge(sources);
            }
        }
        result
    }

    pub(super) fn project(&self, key: &Payload) -> Self {
        let mut result = Self::default();
        for (projection, sources) in &self.0 {
            if projection.base().as_ref().is_some_and(|k| k != key) {
                continue;
            }
            let mut selected = sources.clone();
            if projection.base().is_none() {
                selected.map_inputs(|input| {
                    let after = input.projection.is_result() && !projection.is_result();
                    input.projection.select(key, after);
                });
            }
            result
                .0
                .entry(projection.with_base(None))
                .or_default()
                .merge(&selected);
        }
        result
    }

    /// Subsequent steps share a finite approximation to a recursive result.
    pub(super) fn resumed(&self) -> Self {
        let mut out = Self::default();
        for (key, sources) in &self.0 {
            if key.is_result() {
                let item = key.result().clone();
                let dest = if key.is_cleanup() {
                    Projection::Cleanup(item)
                } else {
                    Projection::Call(item)
                };
                out.0.entry(dest.successor()).or_default().merge(sources);
                out.0.entry(dest).or_default().merge(sources);
            }
        }
        out
    }

    pub(super) fn grow(&mut self, other: &Self) -> bool {
        if self == other {
            return false;
        }
        let old = self.clone();
        self.merge(other);
        *self != old
    }
}
