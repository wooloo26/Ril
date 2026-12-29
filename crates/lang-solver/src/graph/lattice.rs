use std::collections::{HashMap, HashSet};

use crate::{
    MAX_CLAUSES, RootId,
    euf::EufTable,
    float_domain::FloatFacts,
    pred::{Atom, FloatConstraint, ProofPred},
};

use super::Dbm;

impl<R: RootId> Dbm<R> {
    /// Exact branch merge using Johnson's algorithm over common atoms.
    pub fn join(a: &Dbm<R>, b: &Dbm<R>) -> Dbm<R> {
        if a.unsat {
            return b.clone();
        }
        if b.unsat {
            return a.clone();
        }
        let mut out = Dbm::new();
        out.next_temp = a.next_temp.max(b.next_temp);
        let mut common: Vec<(Atom<R>, usize, usize)> = vec![(Atom::Zero, 0, 0)];
        for (ai, atom) in a.atoms.iter().enumerate().skip(1) {
            if let Some(&bi) = b.index.get(atom) {
                common.push((atom.clone(), ai, bi));
            }
        }
        let n = common.len();
        out.atoms = common.iter().map(|(at, _, _)| at.clone()).collect();
        out.index = out
            .atoms
            .iter()
            .enumerate()
            .map(|(i, at)| (at.clone(), i))
            .collect();
        out.out_edges = vec![Vec::new(); n];
        out.in_edges = vec![Vec::new(); n];
        // Valid potentials for the join: `a`'s potentials satisfy every `max(dist_a, dist_b)` edge!
        out.pot = common
            .iter()
            .map(|&(_, ai, _)| a.pot.get(ai).copied().unwrap_or(0))
            .collect();
        // Compute all-pairs shortest distances on `a` and `b` over common vertices via Johnson's step.
        let mut joined_dists: Vec<Vec<Option<i128>>> = vec![vec![None; n]; n];
        for (i, &(_, ai, bi)) in common.iter().enumerate() {
            let da = a.all_dists_from(ai);
            let db = b.all_dists_from(bi);
            if let Some(row) = joined_dists.get_mut(i) {
                for (j, &(_, aj, bj)) in common.iter().enumerate() {
                    if i == j {
                        if let Some(cell) = row.get_mut(j) {
                            *cell = Some(0);
                        }
                    } else if let (Some(x), Some(y)) =
                        (da.get(aj).copied().flatten(), db.get(bj).copied().flatten())
                        && let Some(cell) = row.get_mut(j)
                    {
                        *cell = Some(x.max(y));
                    }
                }
            }
        }
        // Exact SCC-aware transitive reduction: collapse 0-cycles into star trees around
        // each equivalence class's minimum representative, then reduce edges between reps.
        let mut rep: Vec<usize> = (0..n).collect();
        for i in 0..n {
            for j in 0..i {
                if let (Some(ij), Some(ji)) = (
                    joined_dists
                        .get(i)
                        .and_then(|r| r.get(j))
                        .copied()
                        .flatten(),
                    joined_dists
                        .get(j)
                        .and_then(|r| r.get(i))
                        .copied()
                        .flatten(),
                ) && ij.checked_add(ji) == Some(0)
                {
                    if let Some(slot) = rep.get_mut(i) {
                        *slot = j;
                    }
                    break;
                }
            }
        }
        // Star edges within each 0-cycle class: `i <-> rep[i]`.
        for i in 0..n {
            let r = rep.get(i).copied().unwrap_or(i);
            if r != i {
                if let Some(ir) = joined_dists
                    .get(i)
                    .and_then(|row| row.get(r))
                    .copied()
                    .flatten()
                {
                    out.upsert_edge(i, r, ir);
                }
                if let Some(ri) = joined_dists
                    .get(r)
                    .and_then(|row| row.get(i))
                    .copied()
                    .flatten()
                {
                    out.upsert_edge(r, i, ri);
                }
            }
        }
        // Transitive reduction strictly among distinct class representatives (DAG: no 0-cycles!).
        let reps: Vec<usize> = (0..n).filter(|&i| rep.get(i).copied() == Some(i)).collect();
        for &i in &reps {
            for &j in &reps {
                if i == j {
                    continue;
                }
                let Some(w) = joined_dists
                    .get(i)
                    .and_then(|r| r.get(j))
                    .copied()
                    .flatten()
                else {
                    continue;
                };
                let mut redundant = false;
                for &k in &reps {
                    if k == i || k == j {
                        continue;
                    }
                    if let (Some(ik), Some(kj)) = (
                        joined_dists
                            .get(i)
                            .and_then(|r| r.get(k))
                            .copied()
                            .flatten(),
                        joined_dists
                            .get(k)
                            .and_then(|r| r.get(j))
                            .copied()
                            .flatten(),
                    ) && ik.checked_add(kj).is_some_and(|sum| sum <= w)
                    {
                        redundant = true;
                        break;
                    }
                }
                if !redundant {
                    out.upsert_edge(i, j, w);
                }
            }
        }
        // Retain disequalities entailed by BOTH branches.
        let mut candidates: HashSet<(usize, usize, i128)> = HashSet::new();
        for &(au, av, k) in &a.non_equal {
            if let (Some(at_u), Some(at_v)) = (a.atoms.get(au), a.atoms.get(av))
                && let (Some(&ou), Some(&ov)) = (out.index.get(at_u), out.index.get(at_v))
                && let Some(c) = Self::canonical_ne(ou, ov, k)
            {
                candidates.insert(c);
            }
        }
        for &(bu, bv, k) in &b.non_equal {
            if let (Some(at_u), Some(at_v)) = (b.atoms.get(bu), b.atoms.get(bv))
                && let (Some(&ou), Some(&ov)) = (out.index.get(at_u), out.index.get(at_v))
                && let Some(c) = Self::canonical_ne(ou, ov, k)
            {
                candidates.insert(c);
            }
        }
        for i in 1..n {
            candidates.insert((0, i, 0));
        }
        for (ou, ov, k) in candidates {
            if let (Some(at_u), Some(at_v)) = (out.atoms.get(ou), out.atoms.get(ov))
                && a.entails_ne(at_u, at_v, k)
                && b.entails_ne(at_u, at_v, k)
                && !out.entails_ne(at_u, at_v, k)
            {
                out.non_equal.insert((ou, ov, k));
            }
        }
        // Symmetric joins across auxiliary theories: check both `a -> b` and `b -> a`.
        for (src, other) in [(a, b), (b, a)] {
            for &(su, sv, sw, k) in &src.sum_le {
                if let (Some(at_u), Some(at_v), Some(at_w)) =
                    (src.atoms.get(su), src.atoms.get(sv), src.atoms.get(sw))
                    && let (Some(&ou), Some(&ov), Some(&ow)) = (
                        out.index.get(at_u),
                        out.index.get(at_v),
                        out.index.get(at_w),
                    )
                    && other.has_sum_le(at_u, at_v, at_w, k)
                {
                    let (x, y) = if ou <= ov { (ou, ov) } else { (ov, ou) };
                    out.sum_le.insert((x, y, ow, k));
                }
            }
            for &(st, shi, slo, bonus) in &src.diff_eq {
                if let (Some(at_t), Some(at_hi), Some(at_lo)) =
                    (src.atoms.get(st), src.atoms.get(shi), src.atoms.get(slo))
                    && let (Some(&ot), Some(&ohi), Some(&olo)) = (
                        out.index.get(at_t),
                        out.index.get(at_hi),
                        out.index.get(at_lo),
                    )
                    && other.has_diff_eq(at_t, at_hi, at_lo, bonus)
                {
                    out.diff_eq.insert((ot, ohi, olo, bonus));
                }
            }
        }
        for (c, k) in &a.contains {
            if b.entails_contains(c, k) {
                out.contains.insert((c.clone(), k.clone()));
            }
        }
        for (c, k) in &b.contains {
            if a.entails_contains(c, k) {
                out.contains.insert((c.clone(), k.clone()));
            }
        }
        for (c, k) in &a.not_contains {
            if b.entails_not_contains(c, k) {
                out.not_contains.insert((c.clone(), k.clone()));
            }
        }
        for (c, k) in &b.not_contains {
            if a.entails_not_contains(c, k) {
                out.not_contains.insert((c.clone(), k.clone()));
            }
        }
        for (place, &val) in &a.bool_facts {
            if b.bool_facts.get(place) == Some(&val) {
                out.bool_facts.insert(place.clone(), val);
            }
        }
        for (target, &tag) in &a.tag_eq {
            if b.entails_is_tag(target, tag) {
                out.tag_eq.insert(target.clone(), tag);
            }
        }
        for (target, tag) in &a.tag_ne {
            if b.entails_not_tag(target, *tag) {
                out.tag_ne.insert((target.clone(), *tag));
            }
        }
        for (target, tag) in &b.tag_ne {
            if a.entails_not_tag(target, *tag) {
                out.tag_ne.insert((target.clone(), *tag));
            }
        }
        // Symmetric `lin_le` join with RHS widening (`L <= c1` ∧ `L <= c2` => `L <= max(c1, c2)`).
        let mut push_joined_lin_le = |canon: Vec<(usize, i128)>, crhs: i128| {
            if let Some(existing) = out.lin_le.iter_mut().find(|(t, _)| *t == canon) {
                if crhs < existing.1 {
                    existing.1 = crhs;
                }
            } else if out.lin_le.len() < 128 {
                out.lin_le.push((canon, crhs));
            }
        };
        let mut b_lin_map: HashMap<Vec<(usize, i128)>, i128> = HashMap::new();
        for (terms, rhs) in &b.lin_le {
            let mut mapped_out = Vec::with_capacity(terms.len());
            let mut all_present = true;
            for &(bu, c) in terms {
                if let Some(at) = b.atoms.get(bu)
                    && let Some(&ou) = out.index.get(at)
                {
                    mapped_out.push((ou, c));
                } else {
                    all_present = false;
                    break;
                }
            }
            if all_present
                && !mapped_out.is_empty()
                && let Some((canon, crhs)) =
                    crate::simplex::try_canonicalize_lin_le(mapped_out, *rhs)
            {
                b_lin_map
                    .entry(canon)
                    .and_modify(|e| *e = (*e).min(crhs))
                    .or_insert(crhs);
            }
        }
        for (src, other) in [(a, b), (b, a)] {
            for (terms, rhs) in &src.lin_le {
                let mut mapped_out = Vec::with_capacity(terms.len());
                let mut mapped_atoms = Vec::with_capacity(terms.len());
                let mut all_present = true;
                for &(su, c) in terms {
                    if let Some(at) = src.atoms.get(su)
                        && let Some(&ou) = out.index.get(at)
                    {
                        mapped_out.push((ou, c));
                        mapped_atoms.push((at.clone(), c));
                    } else {
                        all_present = false;
                        break;
                    }
                }
                if all_present
                    && !mapped_out.is_empty()
                    && let Some((canon, crhs)) =
                        crate::simplex::try_canonicalize_lin_le(mapped_out, *rhs)
                {
                    if let Some(pred) = ProofPred::try_lin_le(mapped_atoms, *rhs)
                        && other.entails(&pred)
                    {
                        push_joined_lin_le(canon, crhs);
                    } else if std::ptr::eq(src, a)
                        && let Some(&b_rhs) = b_lin_map.get(&canon)
                    {
                        push_joined_lin_le(canon, crhs.max(b_rhs));
                    }
                }
            }
        }
        out.euf = EufTable::join(&a.euf, &b.euf);
        for (src, other) in [(a, b), (b, a)] {
            for (sf, sw) in &src.mul_le {
                let mut at_f = Vec::with_capacity(sf.len());
                let mut out_f = Vec::with_capacity(sf.len());
                let mut ok = true;
                for &si in sf {
                    if let Some(at) = src.atoms.get(si)
                        && let Some(&oi) = out.index.get(at)
                    {
                        at_f.push(at.clone());
                        out_f.push(oi);
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok
                    && let Some(at_w) = src.atoms.get(*sw)
                    && let Some(&ow) = out.index.get(at_w)
                    && other.entails_mul_le_n(&at_f, at_w)
                {
                    out_f.sort_unstable();
                    out.mul_le.insert((out_f, ow));
                }
            }
        }
        for (at, fa) in &a.float_facts {
            if let Some(fb) = b.float_facts.get(at) {
                let joined = FloatFacts::join(fa, fb);
                if joined != FloatFacts::default() {
                    out.float_facts.insert(at.clone(), joined);
                }
            }
        }
        for at in a.tnum.keys().chain(b.tnum.keys()) {
            if out.tnum.contains_key(at) {
                continue;
            }
            let ta = a.tnum_of(at);
            let tb = b.tnum_of(at);
            let joined = ta.join(tb);
            if !joined.is_top() {
                out.tnum.insert(at.clone(), joined);
            }
        }
        for (src, other) in [(a, b), (b, a)] {
            for &(ref lo, ref hi, strict) in &src.float_rel {
                let c = if strict {
                    FloatConstraint::Lt
                } else {
                    FloatConstraint::Le
                };
                if other.entails_float_bound(lo, c, Some(hi), false) {
                    out.float_rel.insert((lo.clone(), hi.clone(), strict));
                } else if strict
                    && other.entails_float_bound(lo, FloatConstraint::Le, Some(hi), false)
                {
                    out.float_rel.insert((lo.clone(), hi.clone(), false));
                }
            }
        }
        for clause in &a.clauses {
            if out.clauses.len() >= MAX_CLAUSES {
                break;
            }
            if (b.clauses.contains(clause) || clause.iter().any(|d| b.entails_direct(d)))
                && !out.clauses.contains(clause)
            {
                out.clauses.push(clause.clone());
            }
        }
        for clause in &b.clauses {
            if out.clauses.len() >= MAX_CLAUSES {
                break;
            }
            if (a.clauses.contains(clause) || clause.iter().any(|d| a.entails_direct(d)))
                && !out.clauses.contains(clause)
            {
                out.clauses.push(clause.clone());
            }
        }
        for (k, v) in &a.prod_eq {
            if b.prod_eq.get(k) == Some(v) {
                out.prod_eq.insert(k.clone(), v.clone());
            }
        }
        for fa in &a.foralls {
            if b.entails_forall(&fa.container, &fa.lo, &fa.hi, &fa.pred) {
                out.add_forall(
                    fa.container.clone(),
                    fa.lo.clone(),
                    fa.hi.clone(),
                    fa.pred.clone(),
                );
            }
        }
        for fb in &b.foralls {
            if a.entails_forall(&fb.container, &fb.lo, &fb.hi, &fb.pred) {
                out.add_forall(
                    fb.container.clone(),
                    fb.lo.clone(),
                    fb.hi.clone(),
                    fb.pred.clone(),
                );
            }
        }
        out
    }

    /// Returns a canonical bottom (`unsat = true`) DBM state.
    pub fn unsat_state() -> Self {
        let mut d = Self::new();
        d.unsat = true;
        d
    }

    /// Checks whether `sub ⊑ sup` (i.e. `sub` entails every constraint recorded in `sup`).
    /// Used as the mandatory post-fixpoint soundness check (`W ⊒ S0 && W ⊒ F(W)`) after loop widening.
    pub fn subsumes(sup: &Dbm<R>, sub: &Dbm<R>) -> bool {
        if sub.unsat {
            return true;
        }
        if sup.unsat {
            return false;
        }
        for (u, edges) in sup.out_edges.iter().enumerate() {
            let Some(at_u) = sup.atoms.get(u) else {
                continue;
            };
            for &(v, c) in edges {
                let Some(at_v) = sup.atoms.get(v) else {
                    continue;
                };
                if !sub.entails_le(at_u, at_v, c) {
                    return false;
                }
            }
        }
        for &(u, v, k) in &sup.non_equal {
            let (Some(at_u), Some(at_v)) = (sup.atoms.get(u), sup.atoms.get(v)) else {
                continue;
            };
            if !sub.entails_ne(at_u, at_v, k) {
                return false;
            }
        }
        for &(a, b, c, k) in &sup.sum_le {
            let (Some(aa), Some(ab), Some(ac)) =
                (sup.atoms.get(a), sup.atoms.get(b), sup.atoms.get(c))
            else {
                continue;
            };
            if !sub.has_sum_le(aa, ab, ac, k) {
                return false;
            }
        }
        for &(t, hi, lo, bonus) in &sup.diff_eq {
            let (Some(at_t), Some(at_hi), Some(at_lo)) =
                (sup.atoms.get(t), sup.atoms.get(hi), sup.atoms.get(lo))
            else {
                continue;
            };
            if !sub.entails_diff_eq(at_t, at_hi, at_lo, bonus) {
                return false;
            }
        }
        for (terms, rhs) in &sup.lin_le {
            let mut atom_terms = Vec::with_capacity(terms.len());
            for &(v, c) in terms {
                if let Some(at) = sup.atoms.get(v) {
                    atom_terms.push((at.clone(), c));
                }
            }
            if let Some(pred) = ProofPred::try_lin_le(atom_terms, *rhs)
                && !sub.entails(&pred)
            {
                return false;
            }
        }
        for (c, k) in &sup.contains {
            if !sub.entails_contains(c, k) {
                return false;
            }
        }
        for (c, k) in &sup.not_contains {
            if !sub.entails_not_contains(c, k) {
                return false;
            }
        }
        for (at, &val) in &sup.bool_facts {
            if !sub.entails_bool_atom(at, val) {
                return false;
            }
        }
        for (at, &tag) in &sup.tag_eq {
            if !sub.entails_is_tag(at, tag) {
                return false;
            }
        }
        for (at, tag) in &sup.tag_ne {
            if !sub.entails_not_tag(at, *tag) {
                return false;
            }
        }
        for (pf, pr) in &sup.mul_le {
            let mut at_f = Vec::with_capacity(pf.len());
            let mut ok = true;
            for &pi in pf {
                if let Some(at) = sup.atoms.get(pi) {
                    at_f.push(at.clone());
                } else {
                    ok = false;
                    break;
                }
            }
            if !ok {
                continue;
            }
            let Some(ar) = sup.atoms.get(*pr) else {
                continue;
            };
            if !sub.entails_mul_le_n(&at_f, ar) {
                return false;
            }
        }
        for (k, v) in &sup.prod_eq {
            if sub.prod_eq.get(k) != Some(v) {
                return false;
            }
        }
        for (at, f) in &sup.float_facts {
            let sf = sub.float_facts_of(at);
            if f.non_nan && !sf.is_non_nan_known() {
                return false;
            }
            if f.finite && !sf.is_finite_known() {
                return false;
            }
            if f.non_zero && !sf.non_zero {
                return false;
            }
            if let Some((l, inc)) = f.lo {
                let c = if inc {
                    FloatConstraint::Ge
                } else {
                    FloatConstraint::Gt
                };
                if !sub.entails_float_bound(
                    at,
                    c,
                    Some(&Atom::KeyConst(crate::KeyConst::F64(l.to_bits()))),
                    false,
                ) {
                    return false;
                }
            }
            if let Some((h, inc)) = f.hi {
                let c = if inc {
                    FloatConstraint::Le
                } else {
                    FloatConstraint::Lt
                };
                if !sub.entails_float_bound(
                    at,
                    c,
                    Some(&Atom::KeyConst(crate::KeyConst::F64(h.to_bits()))),
                    false,
                ) {
                    return false;
                }
            }
        }
        for (lo, hi, strict) in &sup.float_rel {
            let c = if *strict {
                FloatConstraint::Lt
            } else {
                FloatConstraint::Le
            };
            if !sub.entails_float_bound(lo, c, Some(hi), false) {
                return false;
            }
        }
        for (at, &t) in &sup.tnum {
            if !t.subsumes(&sub.tnum_of(at)) {
                return false;
            }
        }
        for clause in &sup.clauses {
            if !sub.clauses.contains(clause) && !clause.iter().any(|d| sub.entails_direct(d)) {
                return false;
            }
        }
        for f in &sup.foralls {
            if !sub.entails_forall(&f.container, &f.lo, &f.hi, &f.pred) {
                return false;
            }
        }
        for (a, b) in sup.euf.atom_eq_pairs() {
            if !sub.euf.entails_eq(&a, &b) && !sub.atom_same_key(&a, &b) {
                return false;
            }
        }
        true
    }

    /// Standard Cousot–Cousot DBM widening (`prev ∇ next`, where `prev ⊑ next`):
    /// retains stabilized bounds/relations and widens unbounded drifts to `+∞`.
    /// Callers MUST verify `Dbm::subsumes(&w, &s0) && Dbm::subsumes(&w, &f(w))`.
    pub fn widen(prev: &Dbm<R>, next: &Dbm<R>) -> Dbm<R> {
        Self::widen_impl(prev, next, &[])
    }

    /// Widening with explicit sorted integer thresholds for drifting constant bounds.
    /// Soundness is enforced by the caller's post-fixpoint `subsumes` check + shrinking retries.
    pub fn widen_with_thresholds(prev: &Dbm<R>, next: &Dbm<R>, thresholds: &[i128]) -> Dbm<R> {
        Self::widen_impl(prev, next, thresholds)
    }

    fn widen_impl(prev: &Dbm<R>, next: &Dbm<R>, thresholds: &[i128]) -> Dbm<R> {
        if prev.unsat {
            return next.clone();
        }
        if next.unsat {
            return prev.clone();
        }
        let mut out = Dbm::new();
        out.next_temp = prev.next_temp.max(next.next_temp);
        let mut common: Vec<(Atom<R>, usize, usize)> = vec![(Atom::Zero, 0, 0)];
        for (pi, atom) in prev.atoms.iter().enumerate().skip(1) {
            if matches!(atom, Atom::Temp(_)) {
                continue;
            }
            if let Some(&ni) = next.index.get(atom) {
                common.push((atom.clone(), pi, ni));
            }
        }
        let n = common.len();
        out.atoms = common.iter().map(|(at, _, _)| at.clone()).collect();
        out.index = out
            .atoms
            .iter()
            .enumerate()
            .map(|(i, at)| (at.clone(), i))
            .collect();
        out.out_edges = vec![Vec::new(); n];
        out.in_edges = vec![Vec::new(); n];
        out.pot = common
            .iter()
            .map(|&(_, pi, _)| prev.pot.get(pi).copied().unwrap_or(0))
            .collect();

        // Keep only stabilized shortest-path bounds (`d_next <= d_prev`).
        let mut kept: Vec<Vec<Option<i128>>> = vec![vec![None; n]; n];
        for (i, &(_, pi, ni)) in common.iter().enumerate() {
            let dp = prev.all_dists_from(pi);
            let dn = next.all_dists_from(ni);
            if let Some(row) = kept.get_mut(i) {
                for (j, &(_, pj, nj)) in common.iter().enumerate() {
                    if i == j {
                        if let Some(cell) = row.get_mut(j) {
                            *cell = Some(0);
                        }
                    } else if let (Some(xp), Some(xn)) =
                        (dp.get(pj).copied().flatten(), dn.get(nj).copied().flatten())
                        && let Some(cell) = row.get_mut(j)
                    {
                        if xn <= xp {
                            *cell = Some(xp);
                        } else if !thresholds.is_empty()
                            && (i == 0 || j == 0)
                            && let Some(&t) = thresholds.iter().find(|&&t| xn <= t)
                        {
                            *cell = Some(t);
                        }
                    }
                }
            }
        }
        // Collapse 0-cycles and add non-redundant edges (preserving valid potentials from `prev`).
        let mut rep: Vec<usize> = (0..n).collect();
        for i in 0..n {
            for j in 0..i {
                if let (Some(ij), Some(ji)) = (
                    kept.get(i).and_then(|r| r.get(j)).copied().flatten(),
                    kept.get(j).and_then(|r| r.get(i)).copied().flatten(),
                ) && ij.checked_add(ji) == Some(0)
                {
                    if let Some(slot) = rep.get_mut(i) {
                        *slot = j;
                    }
                    break;
                }
            }
        }
        for i in 0..n {
            let r = rep.get(i).copied().unwrap_or(i);
            if r != i {
                if let Some(ir) = kept.get(i).and_then(|row| row.get(r)).copied().flatten() {
                    out.upsert_edge(i, r, ir);
                }
                if let Some(ri) = kept.get(r).and_then(|row| row.get(i)).copied().flatten() {
                    out.upsert_edge(r, i, ri);
                }
            }
        }
        let reps: Vec<usize> = (0..n).filter(|&i| rep.get(i).copied() == Some(i)).collect();
        for &i in &reps {
            for &j in &reps {
                if i == j {
                    continue;
                }
                let Some(w) = kept.get(i).and_then(|r| r.get(j)).copied().flatten() else {
                    continue;
                };
                let mut redundant = false;
                for &k in &reps {
                    if k == i || k == j {
                        continue;
                    }
                    if let (Some(ik), Some(kj)) = (
                        kept.get(i).and_then(|r| r.get(k)).copied().flatten(),
                        kept.get(k).and_then(|r| r.get(j)).copied().flatten(),
                    ) && ik.checked_add(kj).is_some_and(|sum| sum <= w)
                    {
                        redundant = true;
                        break;
                    }
                }
                if !redundant {
                    out.upsert_edge(i, j, w);
                }
            }
        }
        for &(pu, pv, k) in &prev.non_equal {
            if let (Some(at_u), Some(at_v)) = (prev.atoms.get(pu), prev.atoms.get(pv))
                && let (Some(&ou), Some(&ov)) = (out.index.get(at_u), out.index.get(at_v))
                && next.entails_ne(at_u, at_v, k)
                && !out.entails_ne(at_u, at_v, k)
                && let Some(c) = Self::canonical_ne(ou, ov, k)
            {
                out.non_equal.insert(c);
            }
        }
        for &(pa, pb, pc, k) in &prev.sum_le {
            if let (Some(aa), Some(ab), Some(ac)) =
                (prev.atoms.get(pa), prev.atoms.get(pb), prev.atoms.get(pc))
                && let (Some(&oa), Some(&ob), Some(&oc)) =
                    (out.index.get(aa), out.index.get(ab), out.index.get(ac))
                && next.has_sum_le(aa, ab, ac, k)
            {
                let (x, y) = if oa <= ob { (oa, ob) } else { (ob, oa) };
                out.sum_le.insert((x, y, oc, k));
            }
        }
        for &(pt, phi, plo, bonus) in &prev.diff_eq {
            if let (Some(at_t), Some(at_hi), Some(at_lo)) =
                (prev.atoms.get(pt), prev.atoms.get(phi), prev.atoms.get(plo))
                && let (Some(&ot), Some(&ohi), Some(&olo)) = (
                    out.index.get(at_t),
                    out.index.get(at_hi),
                    out.index.get(at_lo),
                )
                && next.entails_diff_eq(at_t, at_hi, at_lo, bonus)
            {
                out.diff_eq.insert((ot, ohi, olo, bonus));
            }
        }
        for (c, k) in &prev.contains {
            if next.entails_contains(c, k) {
                out.contains.insert((c.clone(), k.clone()));
            }
        }
        for (c, k) in &prev.not_contains {
            if next.entails_not_contains(c, k) {
                out.not_contains.insert((c.clone(), k.clone()));
            }
        }
        for (at, &val) in &prev.bool_facts {
            if next.entails_bool_atom(at, val) {
                out.bool_facts.insert(at.clone(), val);
            }
        }
        for (at, &tag) in &prev.tag_eq {
            if next.entails_is_tag(at, tag) {
                out.tag_eq.insert(at.clone(), tag);
            }
        }
        for (at, tag) in &prev.tag_ne {
            if next.entails_not_tag(at, *tag) {
                out.tag_ne.insert((at.clone(), *tag));
            }
        }
        for (pf, pr) in &prev.mul_le {
            let mut at_f = Vec::with_capacity(pf.len());
            let mut out_f = Vec::with_capacity(pf.len());
            let mut ok = true;
            for &pi in pf {
                if let Some(at) = prev.atoms.get(pi)
                    && let Some(&oi) = out.index.get(at)
                {
                    at_f.push(at.clone());
                    out_f.push(oi);
                } else {
                    ok = false;
                    break;
                }
            }
            if ok
                && let Some(ar) = prev.atoms.get(*pr)
                && let Some(&or) = out.index.get(ar)
                && next.entails_mul_le_n(&at_f, ar)
            {
                out_f.sort_unstable();
                out.mul_le.insert((out_f, or));
            }
        }
        for (k, v) in &prev.prod_eq {
            if next.prod_eq.get(k) == Some(v) {
                out.prod_eq.insert(k.clone(), v.clone());
            }
        }
        for (at, fp) in &prev.float_facts {
            if let Some(fnx) = next.float_facts.get(at)
                && fp == fnx
                && *fp != FloatFacts::default()
            {
                out.float_facts.insert(at.clone(), fp.clone());
            }
        }
        for (lo, hi, strict) in &prev.float_rel {
            let c = if *strict {
                FloatConstraint::Lt
            } else {
                FloatConstraint::Le
            };
            if next.entails_float_bound(lo, c, Some(hi), false) {
                out.float_rel.insert((lo.clone(), hi.clone(), *strict));
            }
        }
        for (at, &tp) in &prev.tnum {
            if next.tnum.get(at) == Some(&tp) && !tp.is_top() {
                out.tnum.insert(at.clone(), tp);
            }
        }
        for (terms, rhs) in &prev.lin_le {
            let mut atom_terms = Vec::with_capacity(terms.len());
            let mut out_terms = Vec::with_capacity(terms.len());
            let mut ok = true;
            for &(pi, coeff) in terms {
                if let Some(at) = prev.atoms.get(pi)
                    && let Some(&oi) = out.index.get(at)
                {
                    atom_terms.push((at.clone(), coeff));
                    out_terms.push((oi, coeff));
                } else {
                    ok = false;
                    break;
                }
            }
            if ok
                && let Some(pred) = ProofPred::try_lin_le(atom_terms, *rhs)
                && next.entails(&pred)
            {
                let (canon, crhs) = crate::simplex::canonicalize_lin_le(out_terms, *rhs);
                if !canon.is_empty()
                    && out.lin_le.len() < 128
                    && !out.lin_le.contains(&(canon.clone(), crhs))
                {
                    out.lin_le.push((canon, crhs));
                }
            }
        }
        out.euf = EufTable::join(&prev.euf, &next.euf);
        for f in &prev.foralls {
            if next.entails_forall(&f.container, &f.lo, &f.hi, &f.pred) {
                out.add_forall(
                    f.container.clone(),
                    f.lo.clone(),
                    f.hi.clone(),
                    f.pred.clone(),
                );
            }
        }
        out
    }

    /// Drops from `candidate` every constraint not entailed by `step_out` (shrinking retry step).
    pub fn drop_unentailed(candidate: &Dbm<R>, step_out: &Dbm<R>) -> Dbm<R> {
        if step_out.unsat {
            return candidate.clone();
        }
        Self::widen_impl(candidate, &Self::join(candidate, step_out), &[])
    }

    /// Conjoins verified facts from `other` (e.g. a post-fixpoint-checked widened loop invariant)
    /// into `self`. Since both `self` and `other` over-approximate the same reachable states,
    /// their meet is strictly stronger while remaining sound.
    pub fn meet_verified_from(&mut self, other: &Dbm<R>) {
        if self.unsat || other.unsat {
            return;
        }
        for (u, edges) in other.out_edges.iter().enumerate() {
            let Some(at_u) = other.atoms.get(u) else {
                continue;
            };
            for &(v, c) in edges {
                let Some(at_v) = other.atoms.get(v) else {
                    continue;
                };
                self.add_le(at_u.clone(), at_v.clone(), c);
                if self.unsat {
                    return;
                }
            }
        }
        for &(u, v, k) in &other.non_equal {
            if let (Some(at_u), Some(at_v)) = (other.atoms.get(u), other.atoms.get(v)) {
                self.add_ne(at_u.clone(), at_v.clone(), k);
                if self.unsat {
                    return;
                }
            }
        }
        for &(a, b, c, k) in &other.sum_le {
            if let (Some(aa), Some(ab), Some(ac)) =
                (other.atoms.get(a), other.atoms.get(b), other.atoms.get(c))
            {
                self.add_sum_le(aa.clone(), ab.clone(), ac.clone(), k);
                if self.unsat {
                    return;
                }
            }
        }
        for &(t, hi, lo, bonus) in &other.diff_eq {
            if let (Some(at_t), Some(at_hi), Some(at_lo)) =
                (other.atoms.get(t), other.atoms.get(hi), other.atoms.get(lo))
            {
                self.add_diff_eq(at_t.clone(), at_hi.clone(), at_lo.clone(), bonus);
                if self.unsat {
                    return;
                }
            }
        }
        for (terms, rhs) in &other.lin_le {
            let mut atom_terms = Vec::with_capacity(terms.len());
            let mut ok = true;
            for &(v, coeff) in terms {
                if let Some(at) = other.atoms.get(v) {
                    atom_terms.push((at.clone(), coeff));
                } else {
                    ok = false;
                    break;
                }
            }
            if ok && !atom_terms.is_empty() {
                self.add_lin_le(&atom_terms, *rhs);
                if self.unsat {
                    return;
                }
            }
        }
        for (pf, pr) in &other.mul_le {
            let mut at_f = Vec::with_capacity(pf.len());
            let mut ok = true;
            for &pi in pf {
                if let Some(at) = other.atoms.get(pi) {
                    at_f.push(at.clone());
                } else {
                    ok = false;
                    break;
                }
            }
            if ok && let Some(ar) = other.atoms.get(*pr) {
                self.add_mul_le_n(&at_f, ar.clone());
            }
        }
        for (k, (a, b)) in &other.prod_eq {
            self.prod_eq
                .entry(k.clone())
                .or_insert_with(|| (a.clone(), b.clone()));
        }
        for (c, k) in &other.contains {
            self.add_contains(c.clone(), k.clone());
            if self.unsat {
                return;
            }
        }
        for (c, k) in &other.not_contains {
            self.add_not_contains(c.clone(), k.clone());
            if self.unsat {
                return;
            }
        }
        for (at, &val) in &other.bool_facts {
            self.add_bool_atom(at.clone(), val);
            if self.unsat {
                return;
            }
        }
        for (at, &tag) in &other.tag_eq {
            self.add_is_tag(at.clone(), tag);
            if self.unsat {
                return;
            }
        }
        for (at, tag) in &other.tag_ne {
            self.add_not_tag(at.clone(), *tag);
            if self.unsat {
                return;
            }
        }
        for (at, f) in &other.float_facts {
            if *f != FloatFacts::default() {
                self.add_float_facts(at.clone(), f.clone());
                if self.unsat {
                    return;
                }
            }
        }
        for (lo, hi, strict) in &other.float_rel {
            let c = if *strict {
                FloatConstraint::Lt
            } else {
                FloatConstraint::Le
            };
            self.add_float_bound(lo.clone(), c, Some(hi), false);
            if self.unsat {
                return;
            }
        }
        for (at, &t) in &other.tnum {
            if !t.is_top() {
                self.add_tnum(at.clone(), t);
                if self.unsat {
                    return;
                }
            }
        }
        for (a, b) in other.euf.atom_eq_pairs() {
            self.record_euf_before_mut();
            let discovered = self.euf.add_eq(a, b);
            if !discovered.is_empty() {
                self.mirror_euf_equalities(discovered);
                if self.unsat {
                    return;
                }
            }
        }
        for clause in &other.clauses {
            if clause.len() >= 2 && self.clauses.len() < MAX_CLAUSES {
                self.assume(&ProofPred::or(clause.clone()));
                if self.unsat {
                    return;
                }
            }
        }
        for f in &other.foralls {
            self.add_forall(
                f.container.clone(),
                f.lo.clone(),
                f.hi.clone(),
                f.pred.clone(),
            );
        }
    }
}
