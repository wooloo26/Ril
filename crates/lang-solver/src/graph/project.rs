use std::collections::{HashMap, HashSet};

use crate::{RootId, pred::Atom, simplex::canonicalize_lin_le};

use super::Dbm;

impl<R: RootId> Dbm<R> {
    /// Existential projection: forgets all constraints on `atom` while preserving all
    /// transitive relations among remaining atoms via sparse Fourier-Motzkin elimination.
    pub fn forget(&mut self, atom: &Atom<R>) {
        if self.unsat || *atom == Atom::Zero {
            return;
        }
        self.record_full_snapshot();
        // Always filter non-matrix facts BEFORE `atom_idx` early return (Map/Set/str/bool places are not in `atoms`).
        self.contains
            .retain(|(c, k)| !Self::same_container_atom(c, atom) && k != atom);
        self.not_contains
            .retain(|(c, k)| !Self::same_container_atom(c, atom) && k != atom);
        self.bool_facts.remove(atom);
        self.tag_eq.remove(atom);
        self.tag_ne.retain(|(t, _)| t != atom);
        self.euf
            .forget_matching(|a| a == atom || Self::same_container_atom(a, atom));
        self.prod_eq
            .retain(|k, (a, b)| k != atom && a != atom && b != atom);
        self.float_facts.remove(atom);
        self.float_rel
            .retain(|(lo, hi, _)| lo != atom && hi != atom);
        self.tnum.remove(atom);
        self.foralls.retain(|f| {
            let ca = Atom::Val(f.container.clone());
            ca != *atom
                && !Self::same_container_atom(&ca, atom)
                && f.lo != *atom
                && f.hi != *atom
                && !f.pred.any_atom(&mut |a| {
                    !matches!(a, Atom::QuantElem | Atom::QuantIdx)
                        && (a == atom || Self::same_container_atom(a, atom))
                })
        });
        self.clauses.retain(|cl| {
            !cl.iter()
                .any(|p| p.any_atom(&mut |a| a == atom || Self::same_container_atom(a, atom)))
        });
        let Some(idx) = self.atom_idx(atom) else {
            return;
        };
        self.eliminate_vertex(idx);
        self.non_equal.retain(|&(u, v, _)| u != idx && v != idx);
        self.sum_le
            .retain(|&(a, b, c, _)| a != idx && b != idx && c != idx);
        self.diff_eq
            .retain(|&(t, hi, lo, _)| t != idx && hi != idx && lo != idx);
        self.lin_le
            .retain(|(terms, _)| !terms.iter().any(|&(v, _)| v == idx));
        self.simplex_cache = None;
        self.mul_le
            .retain(|(fs, r)| *r != idx && !fs.contains(&idx));
        if matches!(atom, Atom::Len(_)) {
            self.add_le_idx(0, idx, 0);
            self.add_le_idx(idx, 0, (1i128 << 62) - 1);
        }
    }

    /// Remove atoms matching `pred` completely from the graph (shrinking N after FM elimination).
    pub fn project_out<F>(&mut self, mut pred: F)
    where
        F: FnMut(&Atom<R>) -> bool,
    {
        if self.unsat {
            return;
        }
        self.record_full_snapshot();
        self.contains.retain(|(c, k)| !pred(c) && !pred(k));
        self.not_contains.retain(|(c, k)| !pred(c) && !pred(k));
        self.bool_facts.retain(|a, _| !pred(a));
        self.tag_eq.retain(|a, _| !pred(a));
        self.tag_ne.retain(|(a, _)| !pred(a));
        self.euf.forget_matching(&mut pred);
        let mut remove_indices = Vec::new();
        let mut keep = Vec::new();
        for (i, atom) in self.atoms.iter().enumerate() {
            if i == 0 || !pred(atom) {
                keep.push(i);
            } else {
                remove_indices.push(i);
            }
        }
        // Before eliminating removed vertices, record exact substitutions `removed == kept + delta`
        // so `lin_le`, `mul_le`, and `prod_eq` referencing temporary atoms (like `a.rows * b.cols`) survive.
        let mut exact_subst: HashMap<usize, (usize, i128)> = HashMap::new();
        let mut exact_eq_atom: HashMap<Atom<R>, Atom<R>> = HashMap::new();
        if !remove_indices.is_empty()
            && (!self.lin_le.is_empty()
                || !self.mul_le.is_empty()
                || !self.prod_eq.is_empty()
                || !self.sum_le.is_empty()
                || !self.diff_eq.is_empty())
        {
            for &ridx in &remove_indices {
                let in_lin = self
                    .lin_le
                    .iter()
                    .any(|(terms, _)| terms.iter().any(|&(v, _)| v == ridx));
                let in_mul = self
                    .mul_le
                    .iter()
                    .any(|(fs, r)| *r == ridx || fs.contains(&ridx));
                let in_prod = self.atoms.get(ridx).is_some_and(|at| {
                    self.prod_eq
                        .iter()
                        .any(|(k, (a, b))| k == at || a == at || b == at)
                });
                let in_sum = self
                    .sum_le
                    .iter()
                    .any(|&(a, b, c, _)| a == ridx || b == ridx || c == ridx);
                let in_diff = self
                    .diff_eq
                    .iter()
                    .any(|&(t, hi, lo, _)| t == ridx || hi == ridx || lo == ridx);
                if in_lin || in_mul || in_prod || in_sum || in_diff {
                    let mut best_any: Option<(usize, i128)> = None;
                    let mut best_zero: Option<usize> = None;
                    for &kidx in &keep {
                        if let Some(delta) = self.exact_diff(ridx, kidx) {
                            if best_any.is_none() {
                                best_any = Some((kidx, delta));
                            }
                            if delta == 0 && kidx != 0 {
                                best_zero = Some(kidx);
                                break;
                            }
                        }
                    }
                    if let Some(kidx) = best_zero {
                        exact_subst.insert(ridx, (kidx, 0));
                        if let (Some(ra), Some(ka)) = (self.atoms.get(ridx), self.atoms.get(kidx)) {
                            exact_eq_atom.insert(ra.clone(), ka.clone());
                        }
                    } else if let Some((kidx, delta)) = best_any {
                        exact_subst.insert(ridx, (kidx, delta));
                    }
                }
            }
        }
        if !exact_eq_atom.is_empty() && !self.prod_eq.is_empty() {
            let old_prod = std::mem::take(&mut self.prod_eq);
            for (k, (a, b)) in old_prod {
                let nk = exact_eq_atom.get(&k).cloned().unwrap_or(k);
                let na = exact_eq_atom.get(&a).cloned().unwrap_or(a);
                let nb = exact_eq_atom.get(&b).cloned().unwrap_or(b);
                if nk != na && nk != nb && !pred(&nk) && !pred(&na) && !pred(&nb) {
                    self.prod_eq.insert(nk, (na, nb));
                }
            }
        } else {
            self.prod_eq
                .retain(|k, (a, b)| !pred(k) && !pred(a) && !pred(b));
        }
        self.float_facts.retain(|a, _| !pred(a));
        self.float_rel.retain(|(a, b, _)| !pred(a) && !pred(b));
        self.tnum.retain(|a, _| !pred(a));
        self.foralls.retain(|f| {
            !pred(&Atom::Val(f.container.clone()))
                && !pred(&f.lo)
                && !pred(&f.hi)
                && !f
                    .pred
                    .any_atom(&mut |a| !matches!(a, Atom::QuantElem | Atom::QuantIdx) && pred(a))
        });
        self.clauses
            .retain(|c| !c.iter().any(|p| p.any_atom(&mut pred)));
        if remove_indices.is_empty() {
            return;
        }
        for idx in remove_indices {
            self.eliminate_vertex(idx);
        }
        let old_n = self.n();
        let new_n = keep.len();
        let mut remap = vec![None; old_n];
        let mut new_atoms = Vec::with_capacity(new_n);
        let mut new_index = HashMap::with_capacity(new_n);
        let mut new_pot = Vec::with_capacity(new_n);
        for (new_i, &old_i) in keep.iter().enumerate() {
            if let Some(slot) = remap.get_mut(old_i) {
                *slot = Some(new_i);
            }
            if let Some(atom) = self.atoms.get(old_i).cloned() {
                new_index.insert(atom.clone(), new_i);
                new_atoms.push(atom);
            }
            new_pot.push(self.pot.get(old_i).copied().unwrap_or(0));
        }
        let mut new_out = vec![Vec::new(); new_n];
        let mut new_in = vec![Vec::new(); new_n];
        for (ni, &oi) in keep.iter().enumerate() {
            if let Some(edges) = self.out_edges.get(oi) {
                for &(oj, w) in edges {
                    if let Some(Some(nj)) = remap.get(oj).copied() {
                        if let Some(dst) = new_out.get_mut(ni) {
                            dst.push((nj, w));
                        }
                        if let Some(dst) = new_in.get_mut(nj) {
                            dst.push((ni, w));
                        }
                    }
                }
            }
        }
        let mut new_ne = HashSet::new();
        for &(ou, ov, k) in &self.non_equal {
            if let (Some(Some(nu)), Some(Some(nv))) = (remap.get(ou), remap.get(ov))
                && let Some(c) = Self::canonical_ne(*nu, *nv, k)
            {
                new_ne.insert(c);
            }
        }
        let remap_exact = |ov: usize| -> Option<usize> {
            if let Some(Some(nv)) = remap.get(ov).copied() {
                Some(nv)
            } else if let Some(&(kold, 0)) = exact_subst.get(&ov) {
                remap.get(kold).copied().flatten()
            } else {
                None
            }
        };
        let mut new_sum_le = HashSet::new();
        for &(oa, ob, oc, k) in &self.sum_le {
            if let (Some(na), Some(nb), Some(nc)) =
                (remap_exact(oa), remap_exact(ob), remap_exact(oc))
            {
                let (x, y) = if na <= nb { (na, nb) } else { (nb, na) };
                new_sum_le.insert((x, y, nc, k));
            }
        }
        let mut new_diff_eq = HashSet::new();
        for &(ot, ohi, olo, bonus) in &self.diff_eq {
            if let (Some(nt), Some(nhi), Some(nlo)) =
                (remap_exact(ot), remap_exact(ohi), remap_exact(olo))
            {
                new_diff_eq.insert((nt, nhi, nlo, bonus));
            }
        }
        let mut new_lin_le = Vec::new();
        for (terms, rhs) in &self.lin_le {
            let mut remapped = Vec::with_capacity(terms.len());
            let mut adj_rhs = *rhs;
            let mut ok = true;
            for &(ov, c) in terms {
                if let Some(Some(nv)) = remap.get(ov).copied() {
                    if nv != 0 {
                        remapped.push((nv, c));
                    }
                } else if let Some(&(kold, delta)) = exact_subst.get(&ov)
                    && let Some(Some(nv)) = remap.get(kold).copied()
                    && let Some(shift) = c.checked_mul(delta)
                    && let Some(next_rhs) = adj_rhs.checked_sub(shift)
                {
                    adj_rhs = next_rhs;
                    if nv != 0 {
                        remapped.push((nv, c));
                    }
                } else {
                    ok = false;
                    break;
                }
            }
            if ok && !remapped.is_empty() {
                let (canon, crhs) = canonicalize_lin_le(remapped, adj_rhs);
                if !canon.is_empty() && !new_lin_le.contains(&(canon.clone(), crhs)) {
                    new_lin_le.push((canon, crhs));
                }
            }
        }
        let mut new_mul_le = HashSet::new();
        for (of, or) in &self.mul_le {
            if let Some(nr) = remap_exact(*or) {
                let mut nf = Vec::with_capacity(of.len());
                let mut ok = true;
                for &oi in of {
                    if let Some(ni) = remap_exact(oi) {
                        nf.push(ni);
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    nf.sort_unstable();
                    new_mul_le.insert((nf, nr));
                }
            }
        }
        self.atoms = new_atoms;
        self.index = new_index;
        self.out_edges = new_out;
        self.in_edges = new_in;
        self.pot = new_pot;
        self.non_equal = new_ne;
        self.sum_le = new_sum_le;
        self.diff_eq = new_diff_eq;
        self.lin_le = new_lin_le;
        self.simplex_cache = None;
        self.mul_le = new_mul_le;
    }

    pub fn fresh_call_snap(&mut self) -> Atom<R> {
        let id = self.next_temp;
        self.next_temp = self.next_temp.wrapping_add(1);
        Atom::CallSnap(id)
    }

    pub fn forget_temps(&mut self) {
        self.project_out(|a| matches!(a, Atom::Temp(_)));
    }

    /// Replaces occurrences of `from` with `to` inside stored clauses (used when moving a constrained temp into a place).
    pub fn substitute_clauses_atom(&mut self, from: &Atom<R>, to: &Atom<R>) {
        if self.clauses.is_empty() || from == to {
            return;
        }
        self.record_clauses_before_mut();
        for clause in &mut self.clauses {
            for pred in clause.iter_mut() {
                if let Some(mapped) = pred.map_atoms(&mut |a| {
                    if a == from {
                        Some(to.clone())
                    } else {
                        Some(a.clone())
                    }
                }) {
                    *pred = mapped;
                }
            }
        }
    }

    pub fn forget_matching<F>(&mut self, mut pred: F)
    where
        F: FnMut(&Atom<R>) -> bool,
    {
        if self.unsat {
            return;
        }
        self.record_full_snapshot();
        self.contains.retain(|(c, k)| !pred(c) && !pred(k));
        self.not_contains.retain(|(c, k)| !pred(c) && !pred(k));
        self.bool_facts.retain(|a, _| !pred(a));
        self.tag_eq.retain(|a, _| !pred(a));
        self.tag_ne.retain(|(a, _)| !pred(a));
        self.euf.forget_matching(&mut pred);
        self.prod_eq
            .retain(|k, (a, b)| !pred(k) && !pred(a) && !pred(b));
        self.float_facts.retain(|a, _| !pred(a));
        self.float_rel.retain(|(a, b, _)| !pred(a) && !pred(b));
        self.tnum.retain(|a, _| !pred(a));
        self.foralls.retain(|f| {
            !pred(&Atom::Val(f.container.clone()))
                && !pred(&f.lo)
                && !pred(&f.hi)
                && !f
                    .pred
                    .any_atom(&mut |a| !matches!(a, Atom::QuantElem | Atom::QuantIdx) && pred(a))
        });
        self.clauses
            .retain(|c| !c.iter().any(|p| p.any_atom(&mut pred)));
        let targets: Vec<Atom<R>> = self
            .atoms
            .iter()
            .skip(1)
            .filter(|a| pred(a))
            .cloned()
            .collect();
        for atom in targets {
            self.forget(&atom);
        }
    }

    /// Atomic update `target := rhs(pre_state)`:
    /// constrains a fresh `Temp` against the pre-update DBM, projects out `target` (preserving
    /// exact linear/product substitutions onto surviving aliases), then copies `Temp -> target`.
    pub fn assign_via_temp<F>(&mut self, target: Atom<R>, build: F)
    where
        F: FnOnce(&mut Dbm<R>, &Atom<R>),
    {
        if self.unsat || target == Atom::Zero {
            return;
        }
        let temp = self.fresh_temp();
        if self.ensure_atom(temp.clone()).is_none() {
            self.forget(&target);
            return;
        }
        build(self, &temp);
        self.project_out(|a| {
            *a == target || Self::same_container_atom(a, &target) || Self::same_len_atom(a, &target)
        });
        self.add_eq(target, temp.clone(), 0);
        self.project_out(|a| *a == temp);
    }
}
