//! Conditions shared by implicit behaviors and effect obligations.
//! A guard is necessary for the event. Only a contradiction discharges it.
//! Alternative paths are disjoined. At a repeated substitution, widen
//! changing bounds instead of generating an unbounded chain of offsets.

use std::{collections::BTreeSet, sync::Arc};

use lang_source::span::Span;
use lang_ty::{
    TypedProgram,
    execution::{Argument, Parameters, Predicate, Quantity},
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
    shifts: BTreeSet<Span>,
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
            shifts: BTreeSet::new(),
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
            shifts: a.shifts.union(&b.shifts).copied().collect(),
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
        result.shifts.extend(&b.shifts);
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
                .filter_map(|pred| {
                    pred.map_atoms(&mut |atom| {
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
                    })
                })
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
        let Some(guard) = &self.0 else {
            return self.clone();
        };
        let actuals = Actuals {
            program,
            formals,
            site,
        };
        let mut result = Alternatives {
            paths: Vec::new(),
            shifts: guard.shifts.clone(),
        };
        for clause in &guard.paths {
            let tests = clause
                .iter()
                .filter_map(|pred| {
                    let substitution = actuals.predicate(pred)?;
                    let shifted = match (pred, &substitution) {
                        (
                            Predicate::DiffLe { bound: a, .. },
                            Predicate::DiffLe { bound: b, .. },
                        )
                        | (
                            Predicate::DiffNe { offset: a, .. },
                            Predicate::DiffNe { offset: b, .. },
                        ) => a != b,
                        _ => false,
                    };
                    if shifted {
                        if guard.shifts.contains(&site) {
                            return None;
                        }
                        result.shifts.insert(site);
                    }
                    Some(substitution)
                })
                .collect();
            result.add(tests);
        }
        result.finish()
    }
}

struct Actuals<'a> {
    program: &'a TypedProgram,
    formals: Option<&'a Parameters>,
    site: Span,
}

enum Source<'a> {
    Capture,
    Actual(&'a Argument, bool),
}

impl Actuals<'_> {
    fn source(&self, atom: &Atom) -> Option<Source<'_>> {
        let (index, len) = match atom {
            Atom::Proof(ProofAtom::Val(p) | ProofAtom::Len(p)) if p.path.is_empty() => {
                (p.param_idx, matches!(atom, Atom::Proof(ProofAtom::Len(_))))
            }
            Atom::Val(p) | Atom::Len(p) => {
                let Some(&index) = self.formals.and_then(|m| m.get(&p.root)) else {
                    return Some(Source::Capture);
                };
                if !p.path.is_empty() {
                    return None;
                }
                (index, matches!(atom, Atom::Len(_)))
            }
            _ => return None,
        };
        let arg = self
            .program
            .proofs
            .execution
            .arguments
            .get(&(self.site, index))?;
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
            Source::Capture => Quantity {
                relative: Some((atom.clone(), 0)),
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
                Source::Capture => Some(pred.clone()),
                Source::Actual(a, false) => {
                    if let Some(value) = a.truth {
                        Some(truth(value != *negated))
                    } else {
                        Some(Predicate::Bool {
                            atom: Atom::Val(a.origin.clone()?),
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
                Source::Capture => Some(pred.clone()),
                Source::Actual(a, false) => {
                    if let Some(value) = a.tag {
                        Some(truth((value == *tag) != *negated))
                    } else {
                        Some(Predicate::IsTag {
                            target: Atom::Val(a.origin.clone()?),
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

#[derive(Clone, Debug, Eq, Hash, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct EffectCondition {
    pub subject: EffectSubject,
    pub when: Condition,
}
