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

    /// Collects all user-visible atoms appearing in `pred`, lengths first then values.
    fn collect_pred_atoms(pred: &ProofPred<Atom<R>>, out: &mut Vec<Atom<R>>) {
        let mut push_unique = |a: &Atom<R>| {
            if matches!(
                a,
                Atom::Val(_) | Atom::Len(_) | Atom::EntryVal(_) | Atom::EntryLen(_)
            ) && !out.contains(a)
            {
                out.push(a.clone());
            }
        };
        pred.any_atom(&mut |a| {
            push_unique(a);
            false
        });
        out.sort_by_key(|a| match a {
            Atom::Len(_) | Atom::EntryLen(_) => 0u8,
            _ => 1u8,
        });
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
        Self::collect_pred_atoms(failed, &mut atoms);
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
        Self::collect_pred_atoms(goal, &mut atoms);
        let mut facts = Vec::new();
        for atom in &atoms {
            let Some(name) = fmt_atom(atom) else {
                continue;
            };
            let lo = self.lb(atom);
            let hi = self.ub(atom);
            match (lo, hi) {
                (Some(l), Some(h)) if l == h => facts.push(format!("{name} == {l}")),
                (Some(l), Some(h)) => facts.push(format!("{l} <= {name} <= {h}")),
                (Some(l), None) => facts.push(format!("{name} >= {l}")),
                (None, Some(h)) => facts.push(format!("{name} <= {h}")),
                (None, None) => {}
            }
        }
        for i in 0..atoms.len() {
            for j in (i + 1)..atoms.len() {
                let (Some(a), Some(b)) = (atoms.get(i), atoms.get(j)) else {
                    continue;
                };
                let (Some(na), Some(nb)) = (fmt_atom(a), fmt_atom(b)) else {
                    continue;
                };
                let ab = self.diff_ub(a, b);
                let ba = self.diff_ub(b, a);
                if ab == Some(0) && ba == Some(0) {
                    facts.push(format!("{na} == {nb}"));
                } else if ab == Some(-1) {
                    facts.push(format!("{na} < {nb}"));
                } else if ab == Some(0) {
                    facts.push(format!("{na} <= {nb}"));
                } else if ba == Some(-1) {
                    facts.push(format!("{nb} < {na}"));
                } else if ba == Some(0) {
                    facts.push(format!("{nb} <= {na}"));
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
