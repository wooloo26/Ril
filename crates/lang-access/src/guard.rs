//! Conditions shared by implicit behaviors and effect obligations.
//! A guard is necessary for the event. Only a contradiction discharges it.
//! Alternative paths are disjoined. At a repeated substitution, widen
//! changing bounds instead of generating an unbounded chain of offsets.

use std::{collections::BTreeSet, sync::Arc};

use lang_source::span::Span;
use lang_ty::{
    TypedProgram,
    execution::{Argument, Arguments, Parameters, Predicate, Quantity},
    solver::{Atom, Dbm, ProofAtom, ProofPlace, ProofPred},
};

/// A disjunction of conjunctions on stable argument positions. An omitted
/// condition does not restrict execution.
pub type Condition = Vec<Vec<ProofPred<ProofAtom>>>;

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct Guard(Option<Arc<Alternatives>>);

#[derive(Clone, Debug, Default, Eq, PartialEq)]
struct Alternatives {
    paths: Vec<Vec<Predicate>>,
    substitutions: BTreeSet<Span>,
}

impl Alternatives {
    fn add(&mut self, mut tests: Vec<Predicate>) {
        tests.retain(|p| !matches!(p, Predicate::True));
        if tests.contains(&Predicate::False) {
            return;
        }
        tests.sort();
        tests.dedup();
        if self
            .paths
            .iter()
            .any(|prev| prev.iter().all(|p| tests.contains(p)))
        {
            return;
        }
        if tests.len() > 1 {
            let mut solver = Dbm::new();
            for pred in &tests {
                solver.assume(pred);
                if solver.unsat {
                    return;
                }
            }
        }
        self.paths
            .retain(|prev| !tests.iter().all(|p| prev.contains(p)));
        self.paths.push(tests);
    }

    fn finish(mut self) -> Guard {
        if self.paths.iter().any(Vec::is_empty) {
            return Guard::default();
        }
        self.paths.sort();
        Guard(Some(Arc::new(self)))
    }
}

impl Guard {
    pub(crate) fn at(program: &TypedProgram, span: Span) -> Self {
        let Some(facts) = program
            .proofs
            .execution
            .sites
            .get(&span)
            .filter(|p| !p.is_empty())
        else {
            return Self::default();
        };
        if facts.contains(&Predicate::False) {
            return Self::never();
        }
        Alternatives {
            paths: vec![facts.clone()],
            substitutions: BTreeSet::new(),
        }
        .finish()
    }

    pub(crate) fn never() -> Self {
        Alternatives::default().finish()
    }

    pub(crate) fn impossible(&self) -> bool {
        self.0.as_ref().is_some_and(|g| g.paths.is_empty())
    }

    pub(crate) fn unconditional(&self) -> bool {
        self.0.is_none()
    }

    /// Sufficient syntactic implication test for redundant path elimination.
    /// Every alternative in other has to entail an alternative here.
    pub(crate) fn covers(&self, other: &Self) -> bool {
        let Some(left) = &self.0 else { return true };
        let Some(right) = &other.0 else { return false };
        right.paths.iter().all(|path| {
            left.paths
                .iter()
                .any(|required| required.iter().all(|pred| path.contains(pred)))
        })
    }

    pub(crate) fn and(&self, other: &Self) -> Self {
        let Some(a) = &self.0 else {
            return other.clone();
        };
        let Some(b) = &other.0 else {
            return self.clone();
        };
        if self == other {
            return self.clone();
        }
        let mut result = Alternatives {
            paths: Vec::new(),
            substitutions: a.substitutions.union(&b.substitutions).copied().collect(),
        };
        for left in &a.paths {
            for right in &b.paths {
                result.add(left.iter().chain(right).cloned().collect());
            }
        }
        result.finish()
    }

    pub(crate) fn join(&mut self, other: &Self) -> bool {
        if self.unconditional() || other.impossible() || self == other {
            return false;
        }
        if self.impossible() || other.unconditional() {
            *self = other.clone();
            return true;
        }
        let (Some(a), Some(b)) = (&self.0, &other.0) else {
            return false;
        };
        let mut result = a.as_ref().clone();
        result.substitutions.extend(&b.substitutions);
        for tests in &b.paths {
            result.add(tests.clone());
        }
        let result = result.finish();
        if result == *self {
            return false;
        }
        *self = result;
        true
    }

    pub(crate) fn export(&self, formals: Option<&Parameters>) -> Condition {
        let Some(guard) = &self.0 else {
            return Vec::new();
        };
        if self.impossible() {
            return vec![vec![ProofPred::False]];
        }
        let mut terms = Vec::new();
        for path in &guard.paths {
            let clause: Vec<_> = path
                .iter()
                .filter_map(|pred| pred.map_atoms(&mut |atom| export_atom(atom, formals)))
                .collect();
            if clause.is_empty() {
                return Vec::new();
            }
            terms.push(clause);
        }
        terms.sort();
        terms.dedup();
        terms
    }

    pub(crate) fn import(condition: &Condition) -> Self {
        if condition.is_empty() {
            return Self::default();
        }
        let mut result = Alternatives::default();
        for clause in condition {
            result.add(
                clause
                    .iter()
                    .filter_map(|term| term.map_atoms(&mut |a| Some(Atom::Proof(a.clone()))))
                    .collect(),
            );
        }
        result.finish()
    }

    /// Instantiate only the callee's formal inputs. Captures still denote
    /// the enclosing callable until its own invocation is reached.
    pub(crate) fn apply(
        &self,
        program: &TypedProgram,
        formals: Option<&Parameters>,
        site: Span,
    ) -> Self {
        self.substitute(
            Actuals {
                formals,
                arguments: program.proofs.execution.arguments.get(&site),
                entry: true,
            },
            site,
        )
    }

    /// A stored callable has two sets of parameters. An entry place
    /// references the enclosing call, and a current place references the
    /// invocation of the result. Neither set may bind the other one's slots.
    pub(crate) fn as_value(&self, formals: Option<&Parameters>) -> Self {
        let Some(guard) = &self.0 else {
            return self.clone();
        };
        let mut out = Alternatives {
            paths: Vec::new(),
            substitutions: guard.substitutions.clone(),
        };
        for path in &guard.paths {
            out.add(
                path.iter()
                    .filter_map(|pred| pred.map_atoms(&mut |atom| Some(value_atom(atom, formals))))
                    .collect(),
            );
        }
        out.finish()
    }

    pub(crate) fn invoke(&self, args: &CallArguments, site: Span) -> Self {
        self.substitute(
            Actuals {
                formals: None,
                arguments: Some(&args.data),
                entry: false,
            },
            site,
        )
    }

    fn substitute(&self, actuals: Actuals<'_>, site: Span) -> Self {
        let Some(guard) = &self.0 else {
            return self.clone();
        };
        let mut result = Alternatives {
            paths: Vec::new(),
            substitutions: guard.substitutions.clone(),
        };
        for clause in &guard.paths {
            let tests = clause
                .iter()
                .filter_map(|pred| {
                    let substitution = actuals.predicate(pred)?;
                    // A recursive call can both shift offsets and grow
                    // field paths. Widen any changing term on a repeated edge.
                    if pred != &substitution
                        && !matches!(substitution, Predicate::True | Predicate::False)
                    {
                        if guard.substitutions.contains(&site) {
                            return None;
                        }
                        result.substitutions.insert(site);
                    }
                    Some(substitution)
                })
                .collect();
            result.add(tests);
        }
        result.finish()
    }
}

fn export_atom(atom: &Atom, formals: Option<&Parameters>) -> Option<ProofAtom> {
    let (p, len) = match atom {
        Atom::Val(p) => (p, false),
        Atom::Len(p) => (p, true),
        Atom::Proof(p) => return Some(p.clone()),
        _ => return None,
    };
    let place = ProofPlace {
        param_idx: *formals?.get(&p.root)?,
        path: p.path.clone(),
        is_entry: true,
    };
    Some(if len {
        ProofAtom::Len(place)
    } else {
        ProofAtom::Val(place)
    })
}

fn value_atom(atom: &Atom, formals: Option<&Parameters>) -> Atom {
    match export_atom(atom, formals) {
        Some(ProofAtom::Val(mut p)) => {
            p.is_entry = false;
            Atom::Proof(ProofAtom::Val(p))
        }
        Some(ProofAtom::Len(mut p)) => {
            p.is_entry = false;
            Atom::Proof(ProofAtom::Len(p))
        }
        _ => atom.clone(),
    }
}

struct Actuals<'a> {
    entry: bool,
    formals: Option<&'a Parameters>,
    arguments: Option<&'a Arguments>,
}

enum Source<'a> {
    Capture(Atom),
    Actual(&'a Argument, bool),
}

impl Actuals<'_> {
    fn source(&self, atom: &Atom) -> Option<Source<'_>> {
        let (index, path, len) = match atom {
            Atom::Proof(ProofAtom::Val(p) | ProofAtom::Len(p)) if self.entry != p.is_entry => {
                return Some(Source::Capture(atom.clone()));
            }
            Atom::Proof(ProofAtom::Val(p) | ProofAtom::Len(p)) => (
                p.param_idx,
                &p.path,
                matches!(atom, Atom::Proof(ProofAtom::Len(_))),
            ),
            Atom::Val(p) | Atom::Len(p) => {
                let Some(&index) = self.formals.and_then(|m| m.get(&p.root)) else {
                    return Some(Source::Capture(atom.clone()));
                };
                (index, &p.path, matches!(atom, Atom::Len(_)))
            }
            _ => return None,
        };
        let mut arg = self.arguments?.get(&index)?;
        for (idx, key) in path.iter().enumerate() {
            if let Some((_, field)) = arg.fields.iter().find(|(field, _)| field == key) {
                arg = field;
            } else if let Some(Atom::Val(origin)) = &arg.origin {
                let mut p = origin.clone();
                p.path.extend_from_slice(path.get(idx..)?);
                return Some(Source::Capture(if len {
                    Atom::Len(p)
                } else {
                    Atom::Val(p)
                }));
            } else {
                return None;
            }
        }
        Some(Source::Actual(arg, len))
    }

    fn quantity(&self, atom: Option<&Atom>) -> Option<Quantity> {
        let Some(atom) = atom else {
            return Some(Quantity {
                lower: Some(0),
                upper: Some(0),
                relative: None,
            });
        };
        Some(match self.source(atom)? {
            Source::Capture(atom) => Quantity {
                relative: Some((atom, 0)),
                ..Quantity::default()
            },
            Source::Actual(a, true) => a.length.clone(),
            Source::Actual(a, false) => a.value.clone(),
        })
    }

    fn predicate(&self, pred: &Predicate) -> Option<Predicate> {
        // A missing input or failed checked arithmetic weakens the entire
        // relation. It must never become a constant or a proof of absence.
        let truth = |b| if b { Predicate::True } else { Predicate::False };
        match pred {
            Predicate::DiffLe { lhs, rhs, bound } => {
                let left = self.quantity(lhs.as_ref())?;
                let right = self.quantity(rhs.as_ref())?;
                if let (Some(lo), Some(hi)) = (left.lower, right.upper)
                    && lo.checked_sub(hi).is_some_and(|delta| delta > *bound)
                {
                    return Some(Predicate::False);
                }
                if let (Some(hi), Some(lo)) = (left.upper, right.lower)
                    && hi.checked_sub(lo).is_some_and(|delta| delta <= *bound)
                {
                    return Some(Predicate::True);
                }
                let (lhs, l) = expression(left)?;
                let (rhs, r) = expression(right)?;
                Some(Predicate::diff_le(
                    lhs,
                    rhs,
                    bound.checked_sub(l)?.checked_add(r)?,
                ))
            }
            Predicate::DiffNe { lhs, rhs, offset } => {
                let (lhs, l) = expression(self.quantity(lhs.as_ref())?)?;
                let (rhs, r) = expression(self.quantity(rhs.as_ref())?)?;
                Some(Predicate::diff_ne(
                    lhs,
                    rhs,
                    offset.checked_sub(l)?.checked_add(r)?,
                ))
            }
            Predicate::Bool { atom, negated } => match self.source(atom)? {
                Source::Capture(atom) => Some(Predicate::Bool {
                    atom,
                    negated: *negated,
                }),
                Source::Actual(a, false) => {
                    if let Some(value) = a.truth {
                        Some(truth(value != *negated))
                    } else if let Some(test) = &a.test {
                        if *negated {
                            test.try_negate()
                        } else {
                            Some(test.clone())
                        }
                    } else {
                        Some(Predicate::Bool {
                            atom: a.origin.clone()?,
                            negated: *negated,
                        })
                    }
                }
                _ => None,
            },
            Predicate::IsTag {
                target,
                tag,
                negated,
            } => match self.source(target)? {
                Source::Capture(target) => Some(Predicate::IsTag {
                    target,
                    tag: *tag,
                    negated: *negated,
                }),
                Source::Actual(a, false) => {
                    if let Some(value) = a.tag {
                        Some(truth((value == *tag) != *negated))
                    } else {
                        Some(Predicate::IsTag {
                            target: a.origin.clone()?,
                            tag: *tag,
                            negated: *negated,
                        })
                    }
                }
                _ => None,
            },
            Predicate::False | Predicate::True => Some(pred.clone()),
            _ => None,
        }
    }
}

/// The argument list supplied *to* an input callback. Its stable
/// variables are re-expressed at each forwarding boundary. Forget a
/// changing argument on recursion, retaining invariant arguments.
#[derive(Clone, Debug, Default, Eq, PartialEq, Ord, PartialOrd)]
pub(crate) struct CallArguments {
    pub(crate) data: Arc<Arguments>,
    changes: BTreeSet<Span>,
}

impl CallArguments {
    pub(crate) fn at(program: &TypedProgram, site: Span) -> Self {
        let data = program
            .proofs
            .execution
            .arguments
            .get(&site)
            .into_iter()
            .flatten()
            .filter(|(_, v)| !v.is_empty())
            .map(|(&index, v)| (index, v.clone()))
            .collect();
        Self {
            data: Arc::new(data),
            changes: BTreeSet::new(),
        }
    }

    pub(crate) fn export(&self, params: Option<&Parameters>) -> Arguments<ProofAtom> {
        self.data
            .iter()
            .filter_map(|(&i, a)| {
                let value = a.map_atoms(&mut |atom| export_atom(atom, params));
                (!value.is_empty()).then_some((i, value))
            })
            .collect()
    }

    pub(crate) fn import(args: &Arguments<ProofAtom>) -> Self {
        let data = args
            .iter()
            .map(|(&i, a)| (i, a.map_atoms(&mut |atom| Some(Atom::Proof(atom.clone())))))
            .collect();
        Self {
            data: Arc::new(data),
            changes: BTreeSet::new(),
        }
    }

    pub(crate) fn apply(
        &self,
        program: &TypedProgram,
        formals: Option<&Parameters>,
        site: Span,
    ) -> Self {
        self.substitute(
            Actuals {
                formals,
                arguments: program.proofs.execution.arguments.get(&site),
                entry: true,
            },
            site,
        )
    }

    pub(crate) fn as_value(&self, formals: Option<&Parameters>) -> Self {
        if self.data.is_empty() {
            return self.clone();
        }
        let data = self
            .data
            .iter()
            .map(|(&i, arg)| (i, arg.map_atoms(&mut |a| Some(value_atom(a, formals)))))
            .collect();
        Self {
            data: Arc::new(data),
            changes: self.changes.clone(),
        }
    }

    pub(crate) fn invoke(&self, args: &Self, site: Span) -> Self {
        self.substitute(
            Actuals {
                formals: None,
                arguments: Some(&args.data),
                entry: false,
            },
            site,
        )
    }

    fn substitute(&self, actuals: Actuals<'_>, site: Span) -> Self {
        if self.data.is_empty() {
            return self.clone();
        }
        let mut changes = self.changes.clone();
        let data = self
            .data
            .iter()
            .filter_map(|(&i, arg)| {
                let forwarded = actuals.forward(arg);
                if *arg != forwarded {
                    if self.changes.contains(&site) {
                        return None;
                    }
                    changes.insert(site);
                }
                (!forwarded.is_empty()).then_some((i, forwarded))
            })
            .collect();
        Self {
            data: Arc::new(data),
            changes,
        }
    }
}

impl Actuals<'_> {
    fn forward(&self, arg: &Argument) -> Argument {
        let mut next = Argument {
            value: self.forward_quantity(&arg.value),
            length: self.forward_quantity(&arg.length),
            tag: arg.tag,
            truth: arg.truth,
            origin: None,
            test: arg.test.as_ref().and_then(|test| self.predicate(test)),
            fields: arg
                .fields
                .iter()
                .map(|(key, v)| (*key, self.forward(v)))
                .collect(),
        };
        match arg.origin.as_ref().and_then(|a| self.source(a)) {
            Some(Source::Capture(atom)) => next.origin = Some(atom),
            Some(Source::Actual(value, false)) => {
                next.origin.clone_from(&value.origin);
                next.tag = next.tag.or(value.tag);
                next.truth = next.truth.or(value.truth);
                if next.test.is_none() {
                    next.test.clone_from(&value.test);
                }
                if next.fields.is_empty() {
                    next.fields.clone_from(&value.fields);
                }
            }
            _ => {}
        }
        next
    }

    fn forward_quantity(&self, quantity: &Quantity) -> Quantity {
        let Some((atom, offset)) = &quantity.relative else {
            return quantity.clone();
        };
        let mut next = Quantity {
            lower: quantity.lower,
            upper: quantity.upper,
            relative: None,
        };
        if let Some(actual) = self.quantity(Some(atom)) {
            next.relative = actual
                .relative
                .and_then(|(a, c)| Some((a, c.checked_add(*offset)?)));
            if let Some(v) = actual.lower.and_then(|n| n.checked_add(*offset)) {
                next.lower = Some(next.lower.map_or(v, |l| l.max(v)));
            }
            if let Some(v) = actual.upper.and_then(|n| n.checked_add(*offset)) {
                next.upper = Some(next.upper.map_or(v, |h| h.min(v)));
            }
        }
        next
    }
}

fn expression(quantity: Quantity) -> Option<(Option<Atom>, i128)> {
    if let Some(n) = quantity.exact() {
        return Some((None, n));
    }
    let (atom, offset) = quantity.relative?;
    Some((Some(atom), offset))
}

/// Stable subjects of guarded effect uses. Only declaration positions and
/// operation names cross an interface boundary.
#[derive(
    Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize,
)]
#[serde(rename_all = "snake_case")]
pub enum EffectSubject {
    Effect(usize, Option<String>),
    Row(usize),
    DirectRow(usize),
    Invoke(usize),
}

#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct EffectInput {
    pub parameter: usize,
    pub projection: crate::behavior::Projection,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub until: Option<crate::behavior::Suspension>,
    pub arguments: Arguments<ProofAtom>,
}

#[derive(
    Clone,
    Copy,
    Debug,
    Default,
    Eq,
    PartialEq,
    Ord,
    PartialOrd,
    serde::Serialize,
    serde::Deserialize,
)]
#[serde(rename_all = "snake_case")]
pub enum EffectPhase {
    #[default]
    Full,
    Prefix,
    Cleanup,
}

impl EffectPhase {
    fn is_full(&self) -> bool {
        *self == Self::Full
    }
}

#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct EffectCondition {
    #[serde(default, skip_serializing_if = "EffectPhase::is_full")]
    pub phase: EffectPhase,
    pub subject: EffectSubject,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub input: Option<EffectInput>,
    pub when: Condition,
}
