use crate::pred::ProofPred;

/// Linear expression used when lowering Type-Function bodies and runtime guards.
#[derive(Clone, Debug)]
pub enum LinExpr<A> {
    Const(i128),
    Pos { atom: A, offset: i128 },
    Neg { atom: A, offset: i128 },
    Diff { pos: A, neg: A, offset: i128 },
    General { terms: Vec<(A, i128)>, offset: i128 },
}

#[allow(clippy::should_implement_trait)]
impl<A: Clone + Ord> LinExpr<A> {
    fn into_terms(self) -> (Vec<(A, i128)>, i128) {
        match self {
            Self::Const(c) => (Vec::new(), c),
            Self::Pos { atom, offset } => (vec![(atom, 1)], offset),
            Self::Neg { atom, offset } => (vec![(atom, -1)], offset),
            Self::Diff { pos, neg, offset } => (vec![(pos, 1), (neg, -1)], offset),
            Self::General { terms, offset } => (terms, offset),
        }
    }

    fn from_terms(mut terms: Vec<(A, i128)>, offset: i128) -> Option<Self> {
        terms.sort_by(|(a, _), (b, _)| a.cmp(b));
        let mut merged: Vec<(A, i128)> = Vec::with_capacity(terms.len());
        for (a, c) in terms {
            if c == 0 {
                continue;
            }
            if let Some(last) = merged.last_mut()
                && last.0 == a
            {
                last.1 = last.1.checked_add(c)?;
                if last.1 == 0 {
                    merged.pop();
                }
            } else {
                merged.push((a, c));
            }
        }
        Some(match merged.as_slice() {
            [] => Self::Const(offset),
            [(a, 1)] => Self::Pos {
                atom: a.clone(),
                offset,
            },
            [(a, -1)] => Self::Neg {
                atom: a.clone(),
                offset,
            },
            [(a, 1), (b, -1)] => Self::Diff {
                pos: a.clone(),
                neg: b.clone(),
                offset,
            },
            [(a, -1), (b, 1)] => Self::Diff {
                pos: b.clone(),
                neg: a.clone(),
                offset,
            },
            _ => Self::General {
                terms: merged,
                offset,
            },
        })
    }

    pub fn scale(self, factor: i128) -> Option<Self> {
        if factor == 0 {
            return Some(Self::Const(0));
        }
        if factor == 1 {
            return Some(self);
        }
        if factor == -1 {
            return self.neg();
        }
        let (terms, offset) = self.into_terms();
        let new_offset = offset.checked_mul(factor)?;
        let mut scaled = Vec::with_capacity(terms.len());
        for (a, c) in terms {
            scaled.push((a, c.checked_mul(factor)?));
        }
        Self::from_terms(scaled, new_offset)
    }

    pub fn add(self, other: Self) -> Option<Self> {
        use LinExpr::*;
        match (self, other) {
            (Const(a), Const(b)) => Some(Const(a.checked_add(b)?)),
            (Pos { atom, offset }, Const(c)) | (Const(c), Pos { atom, offset }) => Some(Pos {
                atom,
                offset: offset.checked_add(c)?,
            }),
            (Neg { atom, offset }, Const(c)) | (Const(c), Neg { atom, offset }) => Some(Neg {
                atom,
                offset: offset.checked_add(c)?,
            }),
            (Diff { pos, neg, offset }, Const(c)) | (Const(c), Diff { pos, neg, offset }) => {
                Some(Diff {
                    pos,
                    neg,
                    offset: offset.checked_add(c)?,
                })
            }
            (
                Pos {
                    atom: a,
                    offset: oa,
                },
                Neg {
                    atom: b,
                    offset: ob,
                },
            )
            | (
                Neg {
                    atom: b,
                    offset: ob,
                },
                Pos {
                    atom: a,
                    offset: oa,
                },
            ) => {
                let offset = oa.checked_add(ob)?;
                if a == b {
                    Some(Const(offset))
                } else {
                    Some(Diff {
                        pos: a,
                        neg: b,
                        offset,
                    })
                }
            }
            (lhs, rhs) => {
                let (mut t1, o1) = lhs.into_terms();
                let (t2, o2) = rhs.into_terms();
                t1.extend(t2);
                Self::from_terms(t1, o1.checked_add(o2)?)
            }
        }
    }

    pub fn neg(self) -> Option<Self> {
        use LinExpr::*;
        match self {
            Const(c) => Some(Const(c.checked_neg()?)),
            Pos { atom, offset } => Some(Neg {
                atom,
                offset: offset.checked_neg()?,
            }),
            Neg { atom, offset } => Some(Pos {
                atom,
                offset: offset.checked_neg()?,
            }),
            Diff { pos, neg, offset } => Some(Diff {
                pos: neg,
                neg: pos,
                offset: offset.checked_neg()?,
            }),
            General { terms, offset } => {
                let mut neg_terms = Vec::with_capacity(terms.len());
                for (a, c) in terms {
                    neg_terms.push((a, c.checked_neg()?));
                }
                Some(General {
                    terms: neg_terms,
                    offset: offset.checked_neg()?,
                })
            }
        }
    }

    pub fn sub(self, other: Self) -> Option<Self> {
        self.add(other.neg()?)
    }

    /// Lower `lhs op rhs` into an NNF `ProofPred<A>`.
    pub fn compare(op: &str, lhs: Self, rhs: Self) -> Option<ProofPred<A>> {
        // Fast path: preserve exact `DiffEq3` (`target == hi - lo + bonus`) for slice-length conservation.
        if matches!(op, "==" | "!=") {
            let negated = op == "!=";
            match (&lhs, &rhs) {
                (
                    LinExpr::Pos {
                        atom: target,
                        offset: ot,
                    },
                    LinExpr::Diff {
                        pos: hi,
                        neg: lo,
                        offset: od,
                    },
                )
                | (
                    LinExpr::Diff {
                        pos: hi,
                        neg: lo,
                        offset: od,
                    },
                    LinExpr::Pos {
                        atom: target,
                        offset: ot,
                    },
                ) => {
                    return Some(ProofPred::DiffEq3 {
                        target: target.clone(),
                        hi: hi.clone(),
                        lo: lo.clone(),
                        bonus: od.checked_sub(*ot)?,
                        negated,
                    });
                }
                (
                    LinExpr::Neg {
                        atom: target,
                        offset: ot,
                    },
                    LinExpr::Diff {
                        pos: hi,
                        neg: lo,
                        offset: od,
                    },
                )
                | (
                    LinExpr::Diff {
                        pos: hi,
                        neg: lo,
                        offset: od,
                    },
                    LinExpr::Neg {
                        atom: target,
                        offset: ot,
                    },
                ) => {
                    return Some(ProofPred::DiffEq3 {
                        target: target.clone(),
                        hi: lo.clone(),
                        lo: hi.clone(),
                        bonus: ot.checked_sub(*od)?,
                        negated,
                    });
                }
                _ => {}
            }
        }
        let delta = lhs.sub(rhs)?;
        // `delta op 0`
        let (a, b, offset) = match delta {
            LinExpr::Const(k) => {
                let holds = match op {
                    "==" => k == 0,
                    "!=" => k != 0,
                    "<" => k < 0,
                    "<=" => k <= 0,
                    ">" => k > 0,
                    ">=" => k >= 0,
                    _ => return None,
                };
                return Some(if holds {
                    ProofPred::True
                } else {
                    ProofPred::False
                });
            }
            LinExpr::Pos { atom, offset } => (Some(atom), None, offset),
            LinExpr::Neg { atom, offset } => (None, Some(atom), offset),
            LinExpr::Diff { pos, neg, offset } => (Some(pos), Some(neg), offset),
            LinExpr::General { terms, offset } => {
                let rhs_c = offset.checked_neg()?;
                let mut neg_terms = Vec::with_capacity(terms.len());
                for (atom, c) in &terms {
                    neg_terms.push((atom.clone(), c.checked_neg()?));
                }
                return Some(match op {
                    "<=" => ProofPred::lin_le(terms, rhs_c),
                    "<" => ProofPred::lin_le(terms, rhs_c.checked_sub(1)?),
                    ">=" => ProofPred::lin_le(neg_terms, offset),
                    ">" => ProofPred::lin_le(neg_terms, offset.checked_sub(1)?),
                    "==" => ProofPred::and(vec![
                        ProofPred::lin_le(terms, rhs_c),
                        ProofPred::lin_le(neg_terms, offset),
                    ]),
                    "!=" => ProofPred::or(vec![
                        ProofPred::lin_le(terms, rhs_c.checked_sub(1)?),
                        ProofPred::lin_le(neg_terms, offset.checked_sub(1)?),
                    ]),
                    _ => return None,
                });
            }
        };
        // We have `(a - b) + offset op 0`, i.e., `a - b op -offset`.
        let rhs_c = offset.checked_neg()?;
        Some(match op {
            "<=" => ProofPred::diff_le(a, b, rhs_c),
            "<" => ProofPred::diff_le(a, b, rhs_c.checked_sub(1)?),
            ">=" => ProofPred::diff_le(b, a, offset),
            ">" => ProofPred::diff_le(b, a, offset.checked_sub(1)?),
            "==" => ProofPred::diff_eq(a, b, rhs_c),
            "!=" => ProofPred::diff_ne(a, b, rhs_c),
            _ => return None,
        })
    }
}
