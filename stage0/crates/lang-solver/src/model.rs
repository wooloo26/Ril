use crate::{
    MAX_DBM_ATOMS, RootId,
    graph::Dbm,
    pred::{Atom, ProofPred},
};

impl<R: RootId> Dbm<R> {
    /// Returns true if the solver reached its internal atom capacity cap.
    pub fn at_atom_budget(&self) -> bool {
        self.atoms.len() >= MAX_DBM_ATOMS
    }

    fn is_visible_atom(a: &Atom<R>) -> bool {
        matches!(
            a,
            Atom::Val(_) | Atom::Len(_) | Atom::EntryVal(_) | Atom::EntryLen(_)
        )
    }

    /// Collects user-visible atoms appearing in `pred`, resolving synthetic atoms
    /// (`Atom::Temp`, `Atom::LoopBound`, `Atom::IterLen`, `Atom::IterVal`) 1 hop across
    /// DBM difference edges, `diff_eq`, `sum_le`, and `lin_le` (skipping `Atom::Zero`).
    /// When `expand_visible_neighbors` is true, also pulls up to a small cap of tightly
    /// coupled visible 1-hop neighbors so `known here:` explains relational chains.
    fn collect_visible_atoms(
        &self,
        pred: &ProofPred<Atom<R>>,
        out: &mut Vec<Atom<R>>,
        expand_visible_neighbors: bool,
    ) {
        const MAX_ATOMS: usize = 8;
        let mut raw_atoms: Vec<Atom<R>> = Vec::new();
        pred.any_atom(&mut |a| {
            if !raw_atoms.contains(a) {
                raw_atoms.push(a.clone());
            }
            false
        });
        let push_visible = |out: &mut Vec<Atom<R>>, a: &Atom<R>| {
            if Self::is_visible_atom(a) && out.len() < MAX_ATOMS && !out.contains(a) {
                out.push(a.clone());
            }
        };
        for a in &raw_atoms {
            push_visible(out, a);
        }
        // Resolve synthetic atoms (e.g. `Atom::Temp` created for `xs[i + 1]`) 1 hop to visible atoms.
        for a in &raw_atoms {
            if Self::is_visible_atom(a) || matches!(a, Atom::Zero | Atom::KeyConst(_)) {
                continue;
            }
            let Some(&u) = self.index.get(a) else {
                continue;
            };
            if u == 0 {
                continue;
            }
            for &(v, _) in self.out_edges.get(u).into_iter().flatten() {
                if v != 0
                    && let Some(atom) = self.atoms.get(v)
                {
                    push_visible(out, atom);
                }
            }
            for &(v, _) in self.in_edges.get(u).into_iter().flatten() {
                if v != 0
                    && let Some(atom) = self.atoms.get(v)
                {
                    push_visible(out, atom);
                }
            }
            for &(target, hi, lo, _) in &self.diff_eq {
                if target == u || hi == u || lo == u {
                    for idx in [target, hi, lo] {
                        if idx != 0
                            && let Some(atom) = self.atoms.get(idx)
                        {
                            push_visible(out, atom);
                        }
                    }
                }
            }
            for &(sa, sb, sc, _) in &self.sum_le {
                if sa == u || sb == u || sc == u {
                    for idx in [sa, sb, sc] {
                        if idx != 0
                            && let Some(atom) = self.atoms.get(idx)
                        {
                            push_visible(out, atom);
                        }
                    }
                }
            }
            for (terms, _) in &self.lin_le {
                if terms.iter().any(|&(idx, _)| idx == u) {
                    for &(idx, _) in terms {
                        if idx != 0
                            && let Some(atom) = self.atoms.get(idx)
                        {
                            push_visible(out, atom);
                        }
                    }
                }
            }
        }
        if expand_visible_neighbors && out.len() < MAX_ATOMS {
            let seeds: Vec<Atom<R>> = out.clone();
            for a in &seeds {
                if out.len() >= MAX_ATOMS {
                    break;
                }
                let Some(&u) = self.index.get(a) else {
                    continue;
                };
                if u == 0 {
                    continue;
                }
                for &(v, c) in self.out_edges.get(u).into_iter().flatten() {
                    if v != 0
                        && c.abs() <= 4
                        && let Some(atom) = self.atoms.get(v)
                    {
                        push_visible(out, atom);
                    }
                }
                for &(v, c) in self.in_edges.get(u).into_iter().flatten() {
                    if v != 0
                        && c.abs() <= 4
                        && let Some(atom) = self.atoms.get(v)
                    {
                        push_visible(out, atom);
                    }
                }
            }
        }
        out.sort_by_key(|a| match a {
            Atom::Len(_) | Atom::EntryLen(_) => 0u8,
            _ => 1u8,
        });
    }

    /// Returns user-visible atoms referenced directly or 1 hop through synthetic atoms in `goal`.
    pub fn goal_visible_atoms(&self, goal: &ProofPred<Atom<R>>) -> Vec<Atom<R>> {
        let mut atoms = Vec::new();
        self.collect_visible_atoms(goal, &mut atoms, false);
        atoms
    }

    /// Slow-path zero-seeking counterexample extraction for a failed proof obligation `goal`.
    /// Returns a minimal human-readable integer assignment satisfying `self ∧ ¬goal`.
    pub fn extract_counterexample(
        &self,
        goal: &ProofPred<Atom<R>>,
    ) -> Option<Vec<(Atom<R>, i128)>> {
        if self.unsat {
            return None;
        }
        // Pick the first failed conjunct so the negation is a clean atomic/conjunctive constraint.
        let failed = match goal {
            ProofPred::And(items) => items.iter().find(|p| !self.entails(p)).unwrap_or(goal),
            other => other,
        };
        let neg = failed.try_negate()?;
        let mut model_dbm = self.clone();
        match &neg {
            ProofPred::Or(alts) => {
                // Pick the first satisfiable disjunct of `¬goal`.
                let mut found = None;
                for alt in alts {
                    let mut cand = self.clone();
                    cand.assume(alt);
                    if !cand.unsat {
                        found = Some(cand);
                        break;
                    }
                }
                model_dbm = found?;
            }
            _ => {
                model_dbm.assume(&neg);
                if model_dbm.unsat {
                    return None;
                }
            }
        }
        let mut atoms = Vec::new();
        self.collect_visible_atoms(failed, &mut atoms, false);
        if atoms.is_empty() {
            return None;
        }
        let mut assigned = Vec::with_capacity(atoms.len());
        for atom in atoms {
            model_dbm.ensure_atom(atom.clone());
            let lo = model_dbm
                .lb(&atom)
                .or_else(|| matches!(atom, Atom::Len(_) | Atom::EntryLen(_)).then_some(0));
            let hi = model_dbm.ub(&atom);
            // Zero-seeking preference: pick integer in `[lo, hi]` closest to 0 (preferring non-negative ties).
            let seed = match (lo, hi) {
                (Some(l), Some(h)) if l <= h => {
                    if l <= 0 && 0 <= h {
                        0
                    } else if l > 0 {
                        l
                    } else {
                        h
                    }
                }
                (Some(l), None) => l.max(0),
                (None, Some(h)) => h.min(0),
                _ => 0,
            };
            let mut chosen = None;
            // Probe small offsets around `seed` to avoid single-point `non_equal` holes.
            for step in 0..8i128 {
                let candidates = if step == 0 {
                    [Some(seed), None]
                } else {
                    [seed.checked_add(step), seed.checked_sub(step)]
                };
                for cand in candidates.into_iter().flatten() {
                    if lo.is_some_and(|l| cand < l) || hi.is_some_and(|h| cand > h) {
                        continue;
                    }
                    let mut probe = model_dbm.clone();
                    probe.add_eq(atom.clone(), Atom::Zero, cand);
                    let layer2_unsat = !probe.unsat
                        && (!probe.lin_le.is_empty()
                            || !probe.sum_le.is_empty()
                            || !probe.diff_eq.is_empty())
                        && probe.check_simplex_unsat(&[]);
                    if !probe.unsat && !layer2_unsat {
                        model_dbm = probe;
                        chosen = Some(cand);
                        break;
                    }
                }
                if chosen.is_some() {
                    break;
                }
            }
            if let Some(val) = chosen {
                assigned.push((atom, val));
            }
        }
        (!assigned.is_empty()).then_some(assigned)
    }

    /// Formats a minimal 1-hop context slice of known bounds for the atoms mentioned in `goal`.
    pub fn relevant_facts<F>(&self, goal: &ProofPred<Atom<R>>, fmt_atom: F) -> Vec<String>
    where
        F: Fn(&Atom<R>) -> Option<String>,
    {
        let mut atoms = Vec::new();
        self.collect_visible_atoms(goal, &mut atoms, true);
        self.format_facts_for_atoms(&atoms, fmt_atom, 10, false)
    }

    /// Formats known DBM unary and pairwise bounds for an explicit list of user-visible seed atoms
    /// (used by interactive `...` hole probes). Skips bare trivial `len(x) >= 0` facts unless
    /// paired with a tighter upper bound or relational fact.
    pub fn facts_for_atoms<F>(
        &self,
        seed_atoms: &[Atom<R>],
        fmt_atom: F,
        max_facts: usize,
    ) -> Vec<String>
    where
        F: Fn(&Atom<R>) -> Option<String>,
    {
        let mut atoms: Vec<Atom<R>> = Vec::new();
        for a in seed_atoms {
            if Self::is_visible_atom(a) && !atoms.contains(a) && atoms.len() < 12 {
                atoms.push(a.clone());
            }
        }
        self.format_facts_for_atoms(&atoms, fmt_atom, max_facts, true)
    }

    fn format_facts_for_atoms<F>(
        &self,
        atoms: &[Atom<R>],
        fmt_atom: F,
        max_facts: usize,
        skip_trivial_len_nonneg: bool,
    ) -> Vec<String>
    where
        F: Fn(&Atom<R>) -> Option<String>,
    {
        let mut facts = Vec::new();
        for atom in atoms {
            if facts.len() >= max_facts {
                break;
            }
            let Some(name) = fmt_atom(atom) else {
                continue;
            };
            let lo = self.lb(atom);
            let hi = self.ub(atom);
            let hi = hi.filter(|&h| {
                !(skip_trivial_len_nonneg
                    && matches!(atom, Atom::Len(_) | Atom::EntryLen(_))
                    && h >= (1_i128 << 62) - 1)
            });
            match (lo, hi) {
                (Some(l), Some(h)) if l == h => facts.push(format!("{name} == {l}")),
                (Some(l), Some(h)) => facts.push(format!("{l} <= {name} <= {h}")),
                (Some(l), None) => {
                    if !(skip_trivial_len_nonneg
                        && l == 0
                        && matches!(atom, Atom::Len(_) | Atom::EntryLen(_)))
                    {
                        facts.push(format!("{name} >= {l}"));
                    }
                }
                (None, Some(h)) => facts.push(format!("{name} <= {h}")),
                (None, None) => {}
            }
            if facts.len() < max_facts
                && lo.is_none_or(|l| l <= 0)
                && hi.is_none_or(|h| h >= 0)
                && let Some(&u) = self.index.get(atom)
                && u > 0
                && self.non_equal.contains(&(0, u, 0))
            {
                facts.push(format!("{name} != 0"));
            }
        }
        for i in 0..atoms.len() {
            if facts.len() >= max_facts {
                break;
            }
            for j in (i + 1)..atoms.len() {
                if facts.len() >= max_facts {
                    break;
                }
                let (Some(a), Some(b)) = (atoms.get(i), atoms.get(j)) else {
                    continue;
                };
                let (Some(na), Some(nb)) = (fmt_atom(a), fmt_atom(b)) else {
                    continue;
                };
                let ab = self.diff_ub(a, b);
                let ba = self.diff_ub(b, a);
                if let (Some(k), Some(neg_k)) = (ab, ba)
                    && k.checked_neg() == Some(neg_k)
                    && k.abs() <= 16
                {
                    if k == 0 {
                        facts.push(format!("{na} == {nb}"));
                    } else if k > 0 {
                        facts.push(format!("{na} == {nb} + {k}"));
                    } else {
                        facts.push(format!("{nb} == {na} + {}", -k));
                    }
                    continue;
                }
                let mut emitted_rel = false;
                if let Some(k) = ab {
                    if k == -1 {
                        facts.push(format!("{na} < {nb}"));
                        emitted_rel = true;
                    } else if k == 0 {
                        facts.push(format!("{na} <= {nb}"));
                        emitted_rel = true;
                    } else if (1..=8).contains(&k) {
                        facts.push(format!("{na} <= {nb} + {k}"));
                        emitted_rel = true;
                    } else if (-8..=-2).contains(&k) {
                        facts.push(format!("{na} + {} <= {nb}", -k));
                        emitted_rel = true;
                    }
                }
                if !emitted_rel && let Some(k) = ba {
                    if k == -1 {
                        facts.push(format!("{nb} < {na}"));
                        emitted_rel = true;
                    } else if k == 0 {
                        facts.push(format!("{nb} <= {na}"));
                        emitted_rel = true;
                    } else if (1..=8).contains(&k) {
                        facts.push(format!("{nb} <= {na} + {k}"));
                        emitted_rel = true;
                    } else if (-8..=-2).contains(&k) {
                        facts.push(format!("{nb} + {} <= {na}", -k));
                        emitted_rel = true;
                    }
                }
                if !emitted_rel
                    && facts.len() < max_facts
                    && let (Some(&ua), Some(&ub)) = (self.index.get(a), self.index.get(b))
                {
                    let pair = if ua < ub { (ua, ub, 0) } else { (ub, ua, 0) };
                    if self.non_equal.contains(&pair) {
                        facts.push(format!("{na} != {nb}"));
                    }
                }
            }
        }
        facts
    }

    /// Copies all constraints on `src` onto `dst` (equivalence `dst == src`), then projects out `src` if temporary.
    pub fn copy_atom_eq(&mut self, dst: Atom<R>, src: Atom<R>) {
        if dst != src {
            self.add_eq(dst, src, 0);
        }
    }
}
