use std::{
    collections::{HashMap, HashSet},
    sync::Arc,
};

use lang_source::symbol::Symbol;

use crate::{
    ForallFact, RootId,
    euf::EufTable,
    float_domain::FloatFacts,
    pred::{Atom, ProofPred},
    simplex::DualSimplex,
    tnum::Tnum,
};

use super::Dbm;

/// Zero-overhead `Option<Box<DbmTrail<R>>>` slot that resets to `None` when a `Dbm` is cloned.
#[derive(Debug)]
pub(crate) struct TrailSlot<R>(Option<Box<DbmTrail<R>>>);

impl<R> Default for TrailSlot<R> {
    fn default() -> Self {
        Self(None)
    }
}

impl<R> Clone for TrailSlot<R> {
    fn clone(&self) -> Self {
        // Cloned DBMs are independent snapshots and never inherit an active undo trail.
        Self(None)
    }
}

impl<R> TrailSlot<R> {
    #[inline]
    pub(crate) fn is_active(&self) -> bool {
        self.0.is_some()
    }
}

#[derive(Debug)]
pub(crate) struct DbmTrail<R> {
    entries: Vec<UndoEntry<R>>,
    marks: Vec<ScopeMark>,
}

#[derive(Debug)]
struct ScopeMark {
    entries_len: usize,
    atoms_len: usize,
    lin_le_len: usize,
    foralls_len: usize,
    unsat: bool,
    next_temp: u32,
    simplex_cache: Option<Arc<DualSimplex>>,
    pot_saved: bool,
    clauses_saved: bool,
    euf_saved: bool,
    floats_saved: bool,
    foralls_saved: bool,
    full_saved: bool,
}

#[derive(Debug)]
pub(crate) enum UndoEntry<R> {
    EdgeAdded {
        u: usize,
        v: usize,
    },
    EdgeTightened {
        u: usize,
        v: usize,
        old_c: i128,
    },
    Pot(Vec<i128>),
    NonEqualInserted((usize, usize, i128)),
    NonEqualRemoved((usize, usize, i128)),
    SumLeInserted((usize, usize, usize, i128)),
    DiffEqInserted((usize, usize, usize, i128)),
    ContainsInserted((Atom<R>, Atom<R>)),
    NotContainsInserted((Atom<R>, Atom<R>)),
    BoolFact(Atom<R>, Option<bool>),
    TagEq(Atom<R>, Option<Symbol>),
    TagNeInserted((Atom<R>, Symbol)),
    MulLeInserted((Vec<usize>, usize)),
    ProdEq(Atom<R>, Option<(Atom<R>, Atom<R>)>),
    Tnum(Atom<R>, Option<Tnum>),
    Clauses(Vec<Vec<ProofPred<Atom<R>>>>),
    Euf(EufTable<R>),
    Floats {
        facts: HashMap<Atom<R>, FloatFacts>,
        rel: HashSet<(Atom<R>, Atom<R>, bool)>,
    },
    Foralls(Vec<ForallFact<R>>),
    FullSnapshot(Box<DbmSnapshot<R>>),
}

#[derive(Debug)]
pub(crate) struct DbmSnapshot<R> {
    atoms: Vec<Atom<R>>,
    index: HashMap<Atom<R>, usize>,
    out_edges: Vec<Vec<(usize, i128)>>,
    in_edges: Vec<Vec<(usize, i128)>>,
    pot: Vec<i128>,
    non_equal: HashSet<(usize, usize, i128)>,
    sum_le: HashSet<(usize, usize, usize, i128)>,
    diff_eq: HashSet<(usize, usize, usize, i128)>,
    contains: HashSet<(Atom<R>, Atom<R>)>,
    not_contains: HashSet<(Atom<R>, Atom<R>)>,
    bool_facts: HashMap<Atom<R>, bool>,
    tag_eq: HashMap<Atom<R>, Symbol>,
    tag_ne: HashSet<(Atom<R>, Symbol)>,
    lin_le: Vec<(Vec<(usize, i128)>, i128)>,
    euf: EufTable<R>,
    mul_le: HashSet<(Vec<usize>, usize)>,
    prod_eq: HashMap<Atom<R>, (Atom<R>, Atom<R>)>,
    float_facts: HashMap<Atom<R>, FloatFacts>,
    float_rel: HashSet<(Atom<R>, Atom<R>, bool)>,
    tnum: HashMap<Atom<R>, Tnum>,
    foralls: Vec<ForallFact<R>>,
    clauses: Vec<Vec<ProofPred<Atom<R>>>>,
}

impl<R: RootId> Dbm<R> {
    /// Runs `f` with speculative mutations on `self`, then rolls back every mutation
    /// in LIFO order before returning `f`'s result. Supports arbitrary nesting.
    pub fn scope<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        self.push_scope();
        let out = f(self);
        self.pop_scope();
        out
    }

    pub(crate) fn push_scope(&mut self) {
        let trail = self.trail.0.get_or_insert_with(|| {
            Box::new(DbmTrail {
                entries: Vec::new(),
                marks: Vec::new(),
            })
        });
        let entries_len = trail.entries.len();
        trail.marks.push(ScopeMark {
            entries_len,
            atoms_len: self.atoms.len(),
            lin_le_len: self.lin_le.len(),
            foralls_len: self.foralls.len(),
            unsat: self.unsat,
            next_temp: self.next_temp,
            simplex_cache: self.simplex_cache.clone(),
            pot_saved: false,
            clauses_saved: false,
            euf_saved: false,
            floats_saved: false,
            foralls_saved: false,
            full_saved: false,
        });
    }

    pub(crate) fn pop_scope(&mut self) {
        let Some(mut trail) = self.trail.0.take() else {
            return;
        };
        let Some(mark) = trail.marks.pop() else {
            return;
        };
        while trail.entries.len() > mark.entries_len {
            let Some(entry) = trail.entries.pop() else {
                break;
            };
            match entry {
                UndoEntry::EdgeAdded { u, v } => {
                    if let Some(outs) = self.out_edges.get_mut(u)
                        && let Some(pos) = outs.iter().rposition(|&(dst, _)| dst == v)
                    {
                        outs.swap_remove(pos);
                    }
                    if let Some(ins) = self.in_edges.get_mut(v)
                        && let Some(pos) = ins.iter().rposition(|&(src, _)| src == u)
                    {
                        ins.swap_remove(pos);
                    }
                }
                UndoEntry::EdgeTightened { u, v, old_c } => {
                    if let Some(outs) = self.out_edges.get_mut(u)
                        && let Some(slot) = outs.iter_mut().find(|(dst, _)| *dst == v)
                    {
                        slot.1 = old_c;
                    }
                    if let Some(ins) = self.in_edges.get_mut(v)
                        && let Some(slot) = ins.iter_mut().find(|(src, _)| *src == u)
                    {
                        slot.1 = old_c;
                    }
                }
                UndoEntry::Pot(prev) => self.pot = prev,
                UndoEntry::NonEqualInserted(item) => {
                    self.non_equal.remove(&item);
                }
                UndoEntry::NonEqualRemoved(item) => {
                    self.non_equal.insert(item);
                }
                UndoEntry::SumLeInserted(item) => {
                    self.sum_le.remove(&item);
                }
                UndoEntry::DiffEqInserted(item) => {
                    self.diff_eq.remove(&item);
                }
                UndoEntry::ContainsInserted(item) => {
                    self.contains.remove(&item);
                }
                UndoEntry::NotContainsInserted(item) => {
                    self.not_contains.remove(&item);
                }
                UndoEntry::BoolFact(k, prev) => match prev {
                    Some(v) => {
                        self.bool_facts.insert(k, v);
                    }
                    None => {
                        self.bool_facts.remove(&k);
                    }
                },
                UndoEntry::TagEq(k, prev) => match prev {
                    Some(v) => {
                        self.tag_eq.insert(k, v);
                    }
                    None => {
                        self.tag_eq.remove(&k);
                    }
                },
                UndoEntry::TagNeInserted(item) => {
                    self.tag_ne.remove(&item);
                }
                UndoEntry::MulLeInserted(item) => {
                    self.mul_le.remove(&item);
                }
                UndoEntry::ProdEq(k, prev) => match prev {
                    Some(v) => {
                        self.prod_eq.insert(k, v);
                    }
                    None => {
                        self.prod_eq.remove(&k);
                    }
                },
                UndoEntry::Tnum(k, prev) => match prev {
                    Some(v) => {
                        self.tnum.insert(k, v);
                    }
                    None => {
                        self.tnum.remove(&k);
                    }
                },
                UndoEntry::Clauses(prev) => self.clauses = prev,
                UndoEntry::Euf(prev) => self.euf = prev,
                UndoEntry::Floats { facts, rel } => {
                    self.float_facts = facts;
                    self.float_rel = rel;
                }
                UndoEntry::Foralls(prev) => self.foralls = prev,
                UndoEntry::FullSnapshot(snap) => {
                    let s = *snap;
                    self.atoms = s.atoms;
                    self.index = s.index;
                    self.out_edges = s.out_edges;
                    self.in_edges = s.in_edges;
                    self.pot = s.pot;
                    self.non_equal = s.non_equal;
                    self.sum_le = s.sum_le;
                    self.diff_eq = s.diff_eq;
                    self.contains = s.contains;
                    self.not_contains = s.not_contains;
                    self.bool_facts = s.bool_facts;
                    self.tag_eq = s.tag_eq;
                    self.tag_ne = s.tag_ne;
                    self.lin_le = s.lin_le;
                    self.euf = s.euf;
                    self.mul_le = s.mul_le;
                    self.prod_eq = s.prod_eq;
                    self.float_facts = s.float_facts;
                    self.float_rel = s.float_rel;
                    self.tnum = s.tnum;
                    self.foralls = s.foralls;
                    self.clauses = s.clauses;
                }
            }
        }
        while self.atoms.len() > mark.atoms_len {
            if let Some(atom) = self.atoms.pop() {
                self.index.remove(&atom);
            }
        }
        self.out_edges.truncate(mark.atoms_len);
        self.in_edges.truncate(mark.atoms_len);
        self.pot.truncate(mark.atoms_len);
        self.lin_le.truncate(mark.lin_le_len);
        self.foralls.truncate(mark.foralls_len);
        self.unsat = mark.unsat;
        self.next_temp = mark.next_temp;
        self.simplex_cache = mark.simplex_cache;
        if !trail.marks.is_empty() {
            self.trail.0 = Some(trail);
        }
    }

    #[inline]
    pub(crate) fn log_undo(&mut self, entry: impl FnOnce() -> UndoEntry<R>) {
        if let Some(trail) = self.trail.0.as_mut()
            && trail.marks.last().is_some_and(|m| !m.full_saved)
        {
            trail.entries.push(entry());
        }
    }

    #[inline]
    pub(crate) fn record_pot_before_mut(&mut self) {
        if let Some(trail) = self.trail.0.as_mut()
            && let Some(mark) = trail.marks.last_mut()
            && !mark.full_saved
            && !mark.pot_saved
        {
            mark.pot_saved = true;
            trail.entries.push(UndoEntry::Pot(self.pot.clone()));
        }
    }

    #[inline]
    pub(crate) fn record_clauses_before_mut(&mut self) {
        if let Some(trail) = self.trail.0.as_mut()
            && let Some(mark) = trail.marks.last_mut()
            && !mark.full_saved
            && !mark.clauses_saved
        {
            mark.clauses_saved = true;
            trail.entries.push(UndoEntry::Clauses(self.clauses.clone()));
        }
    }

    #[inline]
    pub(crate) fn record_euf_before_mut(&mut self) {
        if let Some(trail) = self.trail.0.as_mut()
            && let Some(mark) = trail.marks.last_mut()
            && !mark.full_saved
            && !mark.euf_saved
        {
            mark.euf_saved = true;
            trail.entries.push(UndoEntry::Euf(self.euf.clone()));
        }
    }

    #[inline]
    pub(crate) fn record_floats_before_mut(&mut self) {
        if let Some(trail) = self.trail.0.as_mut()
            && let Some(mark) = trail.marks.last_mut()
            && !mark.full_saved
            && !mark.floats_saved
        {
            mark.floats_saved = true;
            trail.entries.push(UndoEntry::Floats {
                facts: self.float_facts.clone(),
                rel: self.float_rel.clone(),
            });
        }
    }

    #[inline]
    pub(crate) fn record_foralls_before_mut(&mut self) {
        if let Some(trail) = self.trail.0.as_mut()
            && let Some(mark) = trail.marks.last_mut()
            && !mark.full_saved
            && !mark.foralls_saved
        {
            mark.foralls_saved = true;
            trail.entries.push(UndoEntry::Foralls(self.foralls.clone()));
        }
    }

    #[inline]
    pub(crate) fn record_full_snapshot(&mut self) {
        if let Some(trail) = self.trail.0.as_mut()
            && let Some(mark) = trail.marks.last_mut()
            && !mark.full_saved
        {
            mark.full_saved = true;
            trail
                .entries
                .push(UndoEntry::FullSnapshot(Box::new(DbmSnapshot {
                    atoms: self.atoms.clone(),
                    index: self.index.clone(),
                    out_edges: self.out_edges.clone(),
                    in_edges: self.in_edges.clone(),
                    pot: self.pot.clone(),
                    non_equal: self.non_equal.clone(),
                    sum_le: self.sum_le.clone(),
                    diff_eq: self.diff_eq.clone(),
                    contains: self.contains.clone(),
                    not_contains: self.not_contains.clone(),
                    bool_facts: self.bool_facts.clone(),
                    tag_eq: self.tag_eq.clone(),
                    tag_ne: self.tag_ne.clone(),
                    lin_le: self.lin_le.clone(),
                    euf: self.euf.clone(),
                    mul_le: self.mul_le.clone(),
                    prod_eq: self.prod_eq.clone(),
                    float_facts: self.float_facts.clone(),
                    float_rel: self.float_rel.clone(),
                    tnum: self.tnum.clone(),
                    foralls: self.foralls.clone(),
                    clauses: self.clauses.clone(),
                })));
        }
    }
}
