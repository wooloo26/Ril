use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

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
    pub(super) init_lo: super::solver::Atom,
    pub(super) init_hi: super::solver::Atom,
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
pub(super) struct ForFoldState {
    pub(super) ty: Ty,
    pub(super) simple_def: Option<DefinitionId>,
}

#[derive(Clone)]
pub(super) enum LoopFrameKind {
    For {
        state: Option<ForFoldState>,
        range_cursor_def: Option<DefinitionId>,
        break_expected: Option<Ty>,
        has_exit: bool,
    },
    Loop {
        break_expected: Option<Ty>,
    },
}

#[derive(Default)]
pub(super) struct LoopBreakTrack {
    pub(super) breaks: Vec<(Ty, Span, super::solver::Dbm)>,
    pub(super) continue_count: usize,
}

#[derive(Clone)]
pub(super) struct RecurFrame {
    pub(super) kind: LoopFrameKind,
    pub(super) slots: Vec<RecurSlot>,
    pub(super) invariants: Vec<syntax::WhereProof>,
    pub(super) rank_measures: Vec<(Vec<syntax::ExprId>, Span)>,
    pub(super) loop_span: Span,
    pub(super) varying_outer: HashSet<DefinitionId>,
    pub(super) all_state_defs: Vec<DefinitionId>,
    pub(super) tracked_containers: Vec<(DefinitionId, super::solver::Atom)>,
    pub(super) tracked_int_places: Vec<(super::solver::Place, super::solver::Atom)>,
    pub(super) diff_pairs: Vec<(usize, usize)>,
    pub(super) entry_defer_depth: usize,
    pub(super) is_fn_tail: bool,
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

#[derive(Clone)]
pub(super) enum NonAdvancingHint {
    StalledCursor { arg_span: Span, cursor_name: String },
    IdentityJump { jump_span: Span },
}

#[derive(Clone)]
pub(super) struct RecurTerminationTrack {
    pub(super) jump_count: usize,
    pub(super) invalid_jump: bool,
    pub(super) has_rank: bool,
    pub(super) rank_all_ok: bool,
    pub(super) matrices: Vec<SctMatrix>,
    pub(super) hints: Vec<NonAdvancingHint>,
}

impl Default for RecurTerminationTrack {
    fn default() -> Self {
        Self {
            jump_count: 0,
            invalid_jump: false,
            has_rank: false,
            rank_all_ok: true,
            matrices: Vec::new(),
            hints: Vec::new(),
        }
    }
}

impl RecurTerminationTrack {
    /// Pure SCT matrix-closure termination check (ignoring any explicit `where recur(...)` rank).
    pub(super) fn is_sct_terminating(&self) -> bool {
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

    /// Lee-Jones-Ben-Amram Size-Change Termination (SCT) + explicit `where recur(...)` check:
    /// Close the set of jump matrices under matrix multiplication and verify that
    /// every idempotent matrix `M` (`M * M == M`) has a strict decrease on its diagonal.
    pub(super) fn is_terminating(&self) -> bool {
        if self.invalid_jump {
            return false;
        }
        if self.jump_count == 0 {
            return true;
        }
        if self.has_rank && self.rank_all_ok {
            return true;
        }
        self.is_sct_terminating()
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(super) struct RectSctMatrix {
    pub(super) rows: usize,
    pub(super) cols: usize,
    pub(super) cells: Vec<SctRel>,
}

impl RectSctMatrix {
    pub(super) fn new(rows: usize, cols: usize) -> Self {
        Self {
            rows,
            cols,
            cells: vec![SctRel::None; rows * cols],
        }
    }

    pub(super) fn get(&self, row: usize, col: usize) -> SctRel {
        if row >= self.rows || col >= self.cols {
            return SctRel::None;
        }
        self.cells
            .get(row * self.cols + col)
            .copied()
            .unwrap_or(SctRel::None)
    }

    pub(super) fn set(&mut self, row: usize, col: usize, rel: SctRel) {
        if row < self.rows
            && col < self.cols
            && let Some(cell) = self.cells.get_mut(row * self.cols + col)
        {
            *cell = cell.join(rel);
        }
    }

    pub(super) fn mul(&self, other: &Self) -> Self {
        debug_assert_eq!(self.cols, other.rows);
        let mut out = Self::new(self.rows, other.cols);
        let shared = self.cols.min(other.rows);
        for i in 0..self.rows {
            for k in 0..other.cols {
                let mut acc = SctRel::None;
                for j in 0..shared {
                    acc = acc.join(self.get(i, j).compose(other.get(j, k)));
                }
                out.set(i, k, acc);
            }
        }
        out
    }

    pub(super) fn has_strict_diagonal(&self) -> bool {
        self.rows == self.cols && (0..self.rows).any(|i| self.get(i, i) == SctRel::Lt)
    }
}

#[derive(Clone, Debug)]
pub(super) struct FnSctParam {
    pub(super) def: DefinitionId,
    pub(super) is_int: bool,
    pub(super) is_len: bool,
    pub(super) acyclic_structural: bool,
}

#[derive(Clone, Debug)]
pub(super) struct FnSctEdge {
    pub(super) caller: DefinitionId,
    pub(super) callee: DefinitionId,
    pub(super) mat: RectSctMatrix,
    pub(super) rank_rel: SctRel,
}

/// Multi-node Lee-Jones-Ben-Amram Size-Change Termination over direct/mutual recursion SCCs,
/// augmented with explicit `where recur(...)` lexicographic decrease proofs.
pub(super) fn solve_fn_sct(
    edges: &[FnSctEdge],
    fn_has_rank: &HashSet<DefinitionId>,
    fn_rank_invalid: &HashSet<DefinitionId>,
) -> HashSet<DefinitionId> {
    let mut adj: BTreeMap<DefinitionId, BTreeSet<DefinitionId>> = BTreeMap::new();
    let mut nodes: BTreeSet<DefinitionId> = BTreeSet::new();
    for e in edges {
        nodes.insert(e.caller);
        nodes.insert(e.callee);
        adj.entry(e.caller).or_default().insert(e.callee);
    }

    // Tarjan SCC decomposition.
    struct Tarjan<'a> {
        adj: &'a BTreeMap<DefinitionId, BTreeSet<DefinitionId>>,
        next_index: usize,
        index: HashMap<DefinitionId, usize>,
        low: HashMap<DefinitionId, usize>,
        stack: Vec<DefinitionId>,
        on_stack: HashSet<DefinitionId>,
        sccs: Vec<Vec<DefinitionId>>,
    }
    impl Tarjan<'_> {
        fn visit(&mut self, v: DefinitionId) {
            let idx = self.next_index;
            self.next_index += 1;
            self.index.insert(v, idx);
            self.low.insert(v, idx);
            self.stack.push(v);
            self.on_stack.insert(v);
            if let Some(nbrs) = self.adj.get(&v) {
                for &w in nbrs {
                    if !self.index.contains_key(&w) {
                        self.visit(w);
                        if let Some(&lw) = self.low.get(&w)
                            && let Some(lv) = self.low.get_mut(&v)
                        {
                            *lv = (*lv).min(lw);
                        }
                    } else if self.on_stack.contains(&w)
                        && let Some(&iw) = self.index.get(&w)
                        && let Some(lv) = self.low.get_mut(&v)
                    {
                        *lv = (*lv).min(iw);
                    }
                }
            }
            if self.low.get(&v) == self.index.get(&v) {
                let mut scc = Vec::new();
                while let Some(w) = self.stack.pop() {
                    self.on_stack.remove(&w);
                    scc.push(w);
                    if w == v {
                        break;
                    }
                }
                self.sccs.push(scc);
            }
        }
    }
    let mut tarjan = Tarjan {
        adj: &adj,
        next_index: 0,
        index: HashMap::new(),
        low: HashMap::new(),
        stack: Vec::new(),
        on_stack: HashSet::new(),
        sccs: Vec::new(),
    };
    for &node in &nodes {
        if !tarjan.index.contains_key(&node) {
            tarjan.visit(node);
        }
    }

    let mut proved = HashSet::new();
    const MAX_CLOSURE: usize = 256;
    for scc in tarjan.sccs {
        let scc_set: HashSet<DefinitionId> = scc.iter().copied().collect();
        let internal: Vec<&FnSctEdge> = edges
            .iter()
            .filter(|e| scc_set.contains(&e.caller) && scc_set.contains(&e.callee))
            .collect();
        if internal.is_empty() {
            continue;
        }
        // Fast path: every function in the SCC has a valid explicit `where recur(...)` and
        // every closed cycle in the SCC strictly decreases the lexicographic measure (`SctRel::Lt`).
        let all_rank_ok = scc
            .iter()
            .all(|f| fn_has_rank.contains(f) && !fn_rank_invalid.contains(f))
            && {
                let mut rank_closure: BTreeSet<(DefinitionId, DefinitionId, SctRel)> = internal
                    .iter()
                    .map(|e| (e.caller, e.callee, e.rank_rel))
                    .collect();
                let mut rwork: Vec<(DefinitionId, DefinitionId, SctRel)> =
                    rank_closure.iter().copied().collect();
                let rbase = rwork.clone();
                let mut r_overflow = false;
                while let Some((a, b, r1)) = rwork.pop() {
                    for &(b2, c, r2) in &rbase {
                        if b == b2 {
                            let item = (a, c, r1.compose(r2));
                            if rank_closure.insert(item) {
                                if rank_closure.len() > MAX_CLOSURE {
                                    r_overflow = true;
                                    break;
                                }
                                rwork.push(item);
                            }
                        }
                    }
                    if r_overflow {
                        break;
                    }
                }
                !r_overflow
                    && rank_closure
                        .iter()
                        .all(|&(a, b, r)| a != b || r == SctRel::Lt)
            };
        if all_rank_ok {
            proved.extend(scc);
            continue;
        }
        // Multi-node SCT closure over `(src, dst, matrix)`.
        let mut closure: BTreeSet<(DefinitionId, DefinitionId, RectSctMatrix)> = internal
            .iter()
            .map(|e| (e.caller, e.callee, e.mat.clone()))
            .collect();
        let mut worklist: Vec<(DefinitionId, DefinitionId, RectSctMatrix)> =
            closure.iter().cloned().collect();
        let base = worklist.clone();
        let mut overflow = false;
        while let Some((a, b, m1)) = worklist.pop() {
            for (b2, c, m2) in &base {
                if b == *b2 {
                    let prod = m1.mul(m2);
                    let item = (a, *c, prod);
                    if closure.insert(item.clone()) {
                        if closure.len() > MAX_CLOSURE {
                            overflow = true;
                            break;
                        }
                        worklist.push(item);
                    }
                }
            }
            if overflow {
                break;
            }
        }
        if overflow {
            continue;
        }
        let sct_ok = closure.iter().all(|(a, b, m)| {
            if a != b {
                return true;
            }
            m.mul(m) != *m || m.has_strict_diagonal()
        });
        if sct_ok {
            proved.extend(scc);
        }
    }
    proved
}
