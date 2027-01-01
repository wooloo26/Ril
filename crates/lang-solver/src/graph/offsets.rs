//! Exact integer offsets from one atom to many others.

use super::{Dbm, RootId, reduced_weight};

impl<R: RootId> Dbm<R> {
    /// Equivalent to querying `exact_diff(source, other)` for every atom.
    /// In a feasible graph all reduced weights are nonnegative. Two opposite
    /// distances add to zero exactly when both paths use only tight edges.
    /// The original distance is then the difference of the two potentials.
    pub(crate) fn exact_offsets_from(&self, source: usize) -> impl Fn(usize) -> Option<i128> + '_ {
        let mut reachable = vec![0u8; self.n()];
        let mut pending = Vec::new();
        // First mark tight descendants, then follow incoming tight edges
        // within that set. Only vertices reached both ways have exact offsets.
        for (reverse, edges) in [(false, &self.out_edges), (true, &self.in_edges)] {
            let previous = u8::from(reverse);
            let Some(start) = reachable.get_mut(source) else {
                break;
            };
            *start = previous + 1;
            pending.push(source);
            while let Some(current) = pending.pop() {
                let (Some(outgoing), Some(&here)) = (edges.get(current), self.pot.get(current))
                else {
                    continue;
                };
                for &(next, bound) in outgoing {
                    let (Some(mark), Some(&there)) = (reachable.get_mut(next), self.pot.get(next))
                    else {
                        continue;
                    };
                    let (from, to) = if reverse {
                        (there, here)
                    } else {
                        (here, there)
                    };
                    if *mark == previous && reduced_weight(from, to, bound) == Some(0) {
                        *mark = previous + 1;
                        pending.push(next);
                    }
                }
            }
        }
        move |other| {
            if reachable.get(other) != Some(&2) {
                return None;
            }
            let offset = self.pot.get(source)?.checked_sub(*self.pot.get(other)?)?;
            // Both signed distances must be representable, as in exact_diff.
            offset.checked_neg()?;
            Some(offset)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::Dbm;
    use crate::{Atom, Tnum};

    fn graph(count: u32) -> Dbm<u32> {
        let mut graph = Dbm::new();
        for index in 1..count {
            assert_eq!(graph.ensure_atom(Atom::Temp(index)), Some(index as usize));
        }
        graph
    }

    fn compare(graph: &Dbm<u32>) {
        for source in 0..graph.n() {
            let offsets = graph.exact_offsets_from(source);
            for other in 0..graph.n() {
                assert_eq!(
                    offsets(other),
                    graph.exact_diff(source, other),
                    "source={source}, other={other}, potentials={:?}, edges={:?}",
                    graph.pot,
                    graph.out_edges
                );
            }
        }
    }

    #[test]
    fn generated_negative_and_positive_edges_match_pairwise_queries() {
        let mut state = 19u32;
        let mut random = || {
            state = state.wrapping_mul(1664525).wrapping_add(1013904223);
            state >> 8
        };
        for _ in 0..100 {
            let mut graph = graph(12);
            // Edges are consistent with a hidden assignment. Include both
            // exact cycles and slack edges between independent components.
            let values: Vec<i128> = (0..graph.n())
                .map(|_| i128::from(random() % 101) - 50)
                .collect();
            for (from, left) in values.iter().enumerate() {
                for (to, right) in values.iter().enumerate() {
                    if random() % 4 == 0 {
                        let slack = i128::from(random() % 5).saturating_sub(2).max(0);
                        graph.add_le_idx(from, to, left - right + slack);
                    }
                }
            }
            assert!(!graph.unsat);
            compare(&graph);
        }
    }

    #[test]
    fn overflow_and_unrepresentable_reverse_offsets_give_no_fact() {
        let mut graph = graph(5);
        let potentials = [0, i128::MIN + 1, -1, i128::MAX, 1];
        graph.pot = potentials.to_vec();
        for (index, &value) in potentials.iter().enumerate().skip(1) {
            graph.upsert_edge(index, 0, value);
            graph.upsert_edge(0, index, -value);
        }
        graph.upsert_edge(2, 3, 1);
        compare(&graph);
        assert_eq!(graph.exact_offsets_from(1)(4), None);
        assert_eq!(graph.exact_offsets_from(1)(3), None);
        assert_eq!(graph.exact_offsets_from(3)(0), Some(i128::MAX));
    }

    #[test]
    fn negative_cycle_and_unreachable_atoms_match_pairwise_queries() {
        let mut graph = graph(5);
        graph.add_le_idx(1, 2, -5);
        graph.add_le_idx(2, 3, 1);
        compare(&graph);
        graph.add_le_idx(3, 1, 2);
        assert!(graph.unsat);
        compare(&graph);
    }

    #[test]
    fn known_bits_follow_exact_offsets_but_ignore_one_way_bounds() {
        let mut graph = graph(6);
        let even = Tnum::any().shl(1);
        graph.add_tnum(Atom::Temp(1), even);
        graph.add_tnum(Atom::Temp(5), even);
        graph.add_le_idx(2, 1, -1);
        graph.add_le_idx(1, 3, -2);
        graph.add_le_idx(3, 2, 3);
        graph.add_le_idx(4, 2, 0);
        assert!(!graph.unsat);
        compare(&graph);
        assert!(graph.tnum_of(&Atom::Temp(2)).is_odd());
        assert!(graph.tnum_of(&Atom::Temp(3)).is_even());
        assert!(!graph.tnum_of(&Atom::Temp(4)).is_odd());
    }
}
