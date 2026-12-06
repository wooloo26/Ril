use std::collections::{BTreeSet, HashSet};

use lang_hir::DefinitionId;
use lang_source::span::Span;
use lang_syntax::syntax;

use super::Ty;

#[derive(Clone)]
pub(super) struct RecurRangeSlot {
    pub(super) inclusive: bool,
    pub(super) single_cursor: bool,
    pub(super) lo_def: Option<DefinitionId>,
    pub(super) lo_name: Option<String>,
    pub(super) hi_def: Option<DefinitionId>,
    pub(super) hi_name: Option<String>,
    pub(super) init_lo: super::dbm::Atom,
    pub(super) init_hi: super::dbm::Atom,
}

#[derive(Clone)]
pub(super) struct RecurSlot {
    pub(super) is_range: Option<RecurRangeSlot>,
    pub(super) ty: Ty,
    pub(super) simple_def: Option<DefinitionId>,
    pub(super) simple_name: Option<String>,
    pub(super) acyclic_structural: bool,
}

#[derive(Clone)]
pub(super) struct RecurFrame {
    pub(super) slots: Vec<RecurSlot>,
    pub(super) invariants: Vec<syntax::WhereProof>,
    pub(super) loop_span: Span,
    pub(super) varying_outer: HashSet<DefinitionId>,
    pub(super) all_state_defs: Vec<DefinitionId>,
    pub(super) tracked_containers: Vec<(DefinitionId, super::dbm::Atom)>,
    pub(super) entry_defer_depth: usize,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(super) enum SctRel {
    None,
    Le,
    Lt,
}

impl SctRel {
    pub(super) fn compose(self, other: Self) -> Self {
        match (self, other) {
            (Self::None, _) | (_, Self::None) => Self::None,
            (Self::Lt, _) | (_, Self::Lt) => Self::Lt,
            (Self::Le, Self::Le) => Self::Le,
        }
    }

    pub(super) fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Lt, _) | (_, Self::Lt) => Self::Lt,
            (Self::Le, _) | (_, Self::Le) => Self::Le,
            (Self::None, Self::None) => Self::None,
        }
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(super) struct SctMatrix {
    pub(super) dim: usize,
    pub(super) cells: Vec<SctRel>,
}

impl SctMatrix {
    pub(super) fn new(dim: usize) -> Self {
        Self {
            dim,
            cells: vec![SctRel::None; dim * dim],
        }
    }

    pub(super) fn get(&self, row: usize, col: usize) -> SctRel {
        self.cells
            .get(row * self.dim + col)
            .copied()
            .unwrap_or(SctRel::None)
    }

    pub(super) fn set(&mut self, row: usize, col: usize, rel: SctRel) {
        if let Some(cell) = self.cells.get_mut(row * self.dim + col) {
            *cell = cell.join(rel);
        }
    }

    pub(super) fn mul(&self, other: &Self) -> Self {
        let n = self.dim;
        let mut out = Self::new(n);
        for i in 0..n {
            for k in 0..n {
                let mut acc = SctRel::None;
                for j in 0..n {
                    acc = acc.join(self.get(i, j).compose(other.get(j, k)));
                }
                out.set(i, k, acc);
            }
        }
        out
    }

    pub(super) fn has_strict_diagonal(&self) -> bool {
        (0..self.dim).any(|i| self.get(i, i) == SctRel::Lt)
    }
}

#[derive(Clone, Default)]
pub(super) struct RecurTerminationTrack {
    pub(super) jump_count: usize,
    pub(super) invalid_jump: bool,
    pub(super) matrices: Vec<SctMatrix>,
}

impl RecurTerminationTrack {
    /// Lee-Jones-Ben-Amram Size-Change Termination (SCT):
    /// Close the set of jump matrices under matrix multiplication and verify that
    /// every idempotent matrix `M` (`M * M == M`) has a strict decrease on its diagonal.
    pub(super) fn is_terminating(&self) -> bool {
        if self.invalid_jump {
            return false;
        }
        if self.jump_count == 0 {
            return true;
        }
        let Some(first) = self.matrices.first() else {
            return false;
        };
        if first.dim == 0 {
            return false;
        }
        let mut closure: BTreeSet<SctMatrix> = self.matrices.iter().cloned().collect();
        let mut worklist: Vec<SctMatrix> = closure.iter().cloned().collect();
        let base: Vec<SctMatrix> = worklist.clone();
        const MAX_CLOSURE: usize = 256;
        while let Some(cur) = worklist.pop() {
            for b in &base {
                let prod = cur.mul(b);
                if closure.insert(prod.clone()) {
                    if closure.len() > MAX_CLOSURE {
                        return false;
                    }
                    worklist.push(prod);
                }
            }
        }
        closure
            .iter()
            .all(|m| m.mul(m) != *m || m.has_strict_diagonal())
    }
}
