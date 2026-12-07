//! Layer 2 Lazy Dual Simplex solver for general Linear Integer Arithmetic (LIA).
//!
//! Invoked lazily when constraints contain `> 2` variables or non-unit coefficients
//! (e.g., `2 * i + 1 < len(xs)`, `a + b <= c`, `lo + hi == 2 * mid`).
//! Uses exact `SmallRat(i128)` arithmetic with deterministic pivot fuel budgets
//! (`MAX_SIMPLEX_PIVOTS = 512`) and zero external dependencies.

const MAX_SIMPLEX_PIVOTS: usize = 512;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct SmallRat {
    num: i128,
    den: i128,
}

impl SmallRat {
    const ZERO: Self = Self { num: 0, den: 1 };
    const ONE: Self = Self { num: 1, den: 1 };

    fn from_int(n: i128) -> Self {
        Self { num: n, den: 1 }
    }

    fn new(mut num: i128, mut den: i128) -> Option<Self> {
        if den == 0 {
            return None;
        }
        if den < 0 {
            num = num.checked_neg()?;
            den = den.checked_neg()?;
        }
        if num == 0 {
            return Some(Self::ZERO);
        }
        let g = gcd_u128(num.unsigned_abs(), den.unsigned_abs()) as i128;
        Some(Self {
            num: num / g,
            den: den / g,
        })
    }

    fn is_zero(self) -> bool {
        self.num == 0
    }

    fn is_pos(self) -> bool {
        self.num > 0
    }

    fn is_neg(self) -> bool {
        self.num < 0
    }

    fn add(self, other: Self) -> Option<Self> {
        if self.is_zero() {
            return Some(other);
        }
        if other.is_zero() {
            return Some(self);
        }
        let g = gcd_u128(self.den.unsigned_abs(), other.den.unsigned_abs()) as i128;
        let a = self.num.checked_mul(other.den / g)?;
        let b = other.num.checked_mul(self.den / g)?;
        let num = a.checked_add(b)?;
        let den = (self.den / g).checked_mul(other.den)?;
        Self::new(num, den)
    }

    fn sub(self, other: Self) -> Option<Self> {
        self.add(Self {
            num: other.num.checked_neg()?,
            den: other.den,
        })
    }

    fn mul(self, other: Self) -> Option<Self> {
        if self.is_zero() || other.is_zero() {
            return Some(Self::ZERO);
        }
        let g1 = gcd_u128(self.num.unsigned_abs(), other.den.unsigned_abs()) as i128;
        let g2 = gcd_u128(other.num.unsigned_abs(), self.den.unsigned_abs()) as i128;
        let num = (self.num / g1).checked_mul(other.num / g2)?;
        let den = (self.den / g2).checked_mul(other.den / g1)?;
        Self::new(num, den)
    }

    fn div(self, other: Self) -> Option<Self> {
        if other.is_zero() {
            return None;
        }
        self.mul(Self::new(other.den, other.num)?)
    }

    fn neg(self) -> Option<Self> {
        Some(Self {
            num: self.num.checked_neg()?,
            den: self.den,
        })
    }

    fn cmp_rat(self, other: Self) -> Option<std::cmp::Ordering> {
        let diff = self.sub(other)?;
        Some(diff.num.cmp(&0))
    }
}

pub fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a.max(1)
}

/// Canonicalize a linear inequality `Σ c_i * x_i <= rhs` over integers:
/// merge duplicate atoms, drop zeros, divide by `g = gcd(|c_i|)`, and tighten `rhs = floor(rhs / g)`.
/// Returns `None` if summing duplicate coefficients overflows `i128`.
pub fn try_canonicalize_lin_le<A: Clone + Ord>(
    mut terms: Vec<(A, i128)>,
    rhs: i128,
) -> Option<(Vec<(A, i128)>, i128)> {
    terms.sort_by(|(a, _), (b, _)| a.cmp(b));
    let mut merged: Vec<(A, i128)> = Vec::with_capacity(terms.len());
    for (atom, coeff) in terms {
        if coeff == 0 {
            continue;
        }
        if let Some(last) = merged.last_mut()
            && last.0 == atom
        {
            let sum = last.1.checked_add(coeff)?;
            last.1 = sum;
            if last.1 == 0 {
                merged.pop();
            }
        } else {
            merged.push((atom, coeff));
        }
    }
    if merged.is_empty() {
        return Some((merged, rhs));
    }
    let mut g = 0u128;
    for (_, c) in &merged {
        let abs_c = c.unsigned_abs();
        g = if g == 0 { abs_c } else { gcd_u128(g, abs_c) };
    }
    if g > 1
        && let Ok(gi) = i128::try_from(g)
    {
        for (_, c) in &mut merged {
            *c /= gi;
        }
        let tight_rhs = rhs.div_euclid(gi);
        return Some((merged, tight_rhs));
    }
    Some((merged, rhs))
}

/// Canonicalize a linear inequality; preserves existing signature for callers that
/// know terms cannot overflow.
pub fn canonicalize_lin_le<A: Clone + Ord>(
    terms: Vec<(A, i128)>,
    rhs: i128,
) -> (Vec<(A, i128)>, i128) {
    try_canonicalize_lin_le(terms, rhs).unwrap_or_else(|| (Vec::new(), 0))
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SatResult {
    Sat,
    Unsat,
    Unknown,
}

/// Dutertre-de Moura Dual Simplex tableau for linear feasibility.
pub struct DualSimplex {
    /// Total variables (original variables `0..orig_vars`, slack variables `orig_vars..num_vars`).
    num_vars: usize,
    /// For each row `r`, `basic_var[r]` is the basic variable of row `r`, and
    /// `rows[r]` holds `(var, coeff)` representing `x_basic = Σ coeff * x_nonbasic`.
    basic_var: Vec<usize>,
    rows: Vec<Vec<(usize, SmallRat)>>,
    /// Lower and upper bounds on each variable `0..num_vars`.
    lower: Vec<Option<SmallRat>>,
    upper: Vec<Option<SmallRat>>,
    /// Current rational assignment `val[v]` for each variable `0..num_vars`.
    val: Vec<SmallRat>,
    /// True if a variable is currently basic.
    is_basic: Vec<bool>,
    unsat: bool,
    corrupted: bool,
}

impl DualSimplex {
    pub fn new(num_orig_vars: usize) -> Self {
        Self {
            num_vars: num_orig_vars,
            basic_var: Vec::new(),
            rows: Vec::new(),
            lower: vec![None; num_orig_vars],
            upper: vec![None; num_orig_vars],
            val: vec![SmallRat::ZERO; num_orig_vars],
            is_basic: vec![false; num_orig_vars],
            unsat: false,
            corrupted: false,
        }
    }

    pub fn set_lower(&mut self, var: usize, bound: i128) {
        if self.unsat || self.corrupted || var >= self.num_vars {
            return;
        }
        let b = SmallRat::from_int(bound);
        if let Some(u) = self.upper.get(var).copied().flatten() {
            match b.cmp_rat(u) {
                Some(std::cmp::Ordering::Greater) => {
                    self.unsat = true;
                    return;
                }
                None => {
                    self.corrupted = true;
                    return;
                }
                _ => {}
            }
        }
        let should_tighten = match self.lower.get(var).copied().flatten() {
            None => true,
            Some(cur) => match b.cmp_rat(cur) {
                Some(std::cmp::Ordering::Greater) => true,
                None => {
                    self.corrupted = true;
                    return;
                }
                _ => false,
            },
        };
        if should_tighten {
            if let Some(slot) = self.lower.get_mut(var) {
                *slot = Some(b);
            }
            if !self.is_basic.get(var).copied().unwrap_or(false)
                && let Some(&v) = self.val.get(var)
            {
                match v.cmp_rat(b) {
                    Some(std::cmp::Ordering::Less) => self.update_nonbasic(var, b),
                    None => self.corrupted = true,
                    _ => {}
                }
            }
        }
    }

    pub fn set_upper(&mut self, var: usize, bound: i128) {
        if self.unsat || self.corrupted || var >= self.num_vars {
            return;
        }
        let b = SmallRat::from_int(bound);
        if let Some(l) = self.lower.get(var).copied().flatten() {
            match b.cmp_rat(l) {
                Some(std::cmp::Ordering::Less) => {
                    self.unsat = true;
                    return;
                }
                None => {
                    self.corrupted = true;
                    return;
                }
                _ => {}
            }
        }
        let should_tighten = match self.upper.get(var).copied().flatten() {
            None => true,
            Some(cur) => match b.cmp_rat(cur) {
                Some(std::cmp::Ordering::Less) => true,
                None => {
                    self.corrupted = true;
                    return;
                }
                _ => false,
            },
        };
        if should_tighten {
            if let Some(slot) = self.upper.get_mut(var) {
                *slot = Some(b);
            }
            if !self.is_basic.get(var).copied().unwrap_or(false)
                && let Some(&v) = self.val.get(var)
            {
                match v.cmp_rat(b) {
                    Some(std::cmp::Ordering::Greater) => self.update_nonbasic(var, b),
                    None => self.corrupted = true,
                    _ => {}
                }
            }
        }
    }

    /// Adds linear constraint `Σ c_i * x_i <= rhs` by introducing a slack variable `s = Σ c_i * x_i`
    /// with `s <= rhs`.
    pub fn add_le(&mut self, terms: &[(usize, i128)], rhs: i128) {
        if self.unsat || self.corrupted {
            return;
        }
        if terms.is_empty() {
            if 0 > rhs {
                self.unsat = true;
            }
            return;
        }
        if let &[(v, c)] = terms {
            if c > 0 {
                self.set_upper(v, rhs.div_euclid(c));
            } else if c < 0 {
                // `c * v <= rhs` with `c < 0` => `v >= ceil(rhs / c) = -floor(-rhs / -c)`.
                if let (Some(neg_c), Some(neg_rhs)) = (c.checked_neg(), rhs.checked_neg())
                    && let Some(lo) = neg_rhs.div_euclid(neg_c).checked_neg()
                {
                    self.set_lower(v, lo);
                }
            }
            return;
        }
        // Express `s = Σ c_i * x_i` purely in terms of current non-basic variables.
        let mut expr: Vec<(usize, SmallRat)> = Vec::new();
        for &(var, coeff) in terms {
            if var >= self.num_vars || coeff == 0 {
                continue;
            }
            let c = SmallRat::from_int(coeff);
            if self.is_basic.get(var).copied().unwrap_or(false) {
                if let Some(r_idx) = self.basic_var.iter().position(|&b| b == var)
                    && let Some(row) = self.rows.get(r_idx).cloned()
                {
                    for (nb, rc) in row {
                        let Some(prod) = c.mul(rc) else {
                            return;
                        };
                        if !add_term(&mut expr, nb, prod) {
                            return;
                        }
                    }
                }
            } else if !add_term(&mut expr, var, c) {
                return;
            }
        }
        let mut slack_val = SmallRat::ZERO;
        for &(nb, rc) in &expr {
            let Some(&v) = self.val.get(nb) else {
                return;
            };
            let Some(prod) = rc.mul(v) else {
                return;
            };
            let Some(sum) = slack_val.add(prod) else {
                return;
            };
            slack_val = sum;
        }
        let slack = self.num_vars;
        self.num_vars += 1;
        self.basic_var.push(slack);
        self.rows.push(expr);
        self.lower.push(None);
        self.upper.push(Some(SmallRat::from_int(rhs)));
        self.val.push(slack_val);
        self.is_basic.push(true);
    }

    fn update_nonbasic(&mut self, nb: usize, new_val: SmallRat) {
        let Some(&old_val) = self.val.get(nb) else {
            self.corrupted = true;
            return;
        };
        let Some(delta) = new_val.sub(old_val) else {
            self.corrupted = true;
            return;
        };
        let mut staged: Vec<(usize, SmallRat)> = Vec::new();
        for (r_idx, row) in self.rows.iter().enumerate() {
            if let Some(&(_, coeff)) = row.iter().find(|&&(v, _)| v == nb) {
                let Some(&bvar) = self.basic_var.get(r_idx) else {
                    self.corrupted = true;
                    return;
                };
                let Some(prod) = coeff.mul(delta) else {
                    self.corrupted = true;
                    return;
                };
                let Some(&cur) = self.val.get(bvar) else {
                    self.corrupted = true;
                    return;
                };
                let Some(nv) = cur.add(prod) else {
                    self.corrupted = true;
                    return;
                };
                staged.push((bvar, nv));
            }
        }
        if let Some(slot) = self.val.get_mut(nb) {
            *slot = new_val;
        }
        for (bvar, nv) in staged {
            if let Some(slot) = self.val.get_mut(bvar) {
                *slot = nv;
            }
        }
    }

    fn pivot(&mut self, row_idx: usize, entering: usize, target_val: SmallRat) -> bool {
        let Some(&leaving) = self.basic_var.get(row_idx) else {
            return false;
        };
        let Some(row) = self.rows.get(row_idx).cloned() else {
            return false;
        };
        let Some(&(_, a_ij)) = row.iter().find(|&&(v, _)| v == entering) else {
            return false;
        };
        if a_ij.is_zero() {
            return false;
        }
        // Solve `leaving = a_ij * entering + Σ a_ik * x_k` for `entering`:
        // `entering = (1/a_ij) * leaving - Σ (a_ik / a_ij) * x_k`.
        let Some(inv) = SmallRat::ONE.div(a_ij) else {
            return false;
        };
        let mut new_row: Vec<(usize, SmallRat)> = Vec::with_capacity(row.len());
        new_row.push((leaving, inv));
        for (v, c) in row {
            if v == entering {
                continue;
            }
            let Some(nc) = c.div(a_ij).and_then(SmallRat::neg) else {
                return false;
            };
            if !nc.is_zero() {
                new_row.push((v, nc));
            }
        }
        let Some(&old_leaving) = self.val.get(leaving) else {
            return false;
        };
        let Some(delta_leaving) = target_val.sub(old_leaving) else {
            return false;
        };
        let Some(delta_entering) = delta_leaving.div(a_ij) else {
            return false;
        };
        let Some(&old_entering) = self.val.get(entering) else {
            return false;
        };
        let Some(new_entering_val) = old_entering.add(delta_entering) else {
            return false;
        };
        // Stage ALL row & value updates before mutating `self` so overflow never corrupts the tableau.
        let mut staged_rows: Vec<(usize, Vec<(usize, SmallRat)>)> = Vec::new();
        let mut staged_vals: Vec<(usize, SmallRat)> = Vec::new();
        for (r, other_row) in self.rows.iter().enumerate() {
            if r == row_idx {
                continue;
            }
            let Some(pos) = other_row.iter().position(|&(v, _)| v == entering) else {
                continue;
            };
            let mut updated_row = other_row.clone();
            let (_, coeff) = updated_row.swap_remove(pos);
            let Some(&bvar) = self.basic_var.get(r) else {
                return false;
            };
            let Some(prod) = coeff.mul(delta_entering) else {
                return false;
            };
            let Some(&cur_bval) = self.val.get(bvar) else {
                return false;
            };
            let Some(nv) = cur_bval.add(prod) else {
                return false;
            };
            staged_vals.push((bvar, nv));
            for &(nv_var, nc) in &new_row {
                let Some(term_prod) = coeff.mul(nc) else {
                    return false;
                };
                if !add_term(&mut updated_row, nv_var, term_prod) {
                    return false;
                }
            }
            staged_rows.push((r, updated_row));
        }
        // Commit atomically.
        if let Some(slot) = self.val.get_mut(leaving) {
            *slot = target_val;
        }
        if let Some(slot) = self.val.get_mut(entering) {
            *slot = new_entering_val;
        }
        for (bvar, nv) in staged_vals {
            if let Some(slot) = self.val.get_mut(bvar) {
                *slot = nv;
            }
        }
        for (r, updated_row) in staged_rows {
            if let Some(slot) = self.rows.get_mut(r) {
                *slot = updated_row;
            }
        }
        if let Some(slot) = self.rows.get_mut(row_idx) {
            *slot = new_row;
        }
        if let Some(slot) = self.basic_var.get_mut(row_idx) {
            *slot = entering;
        }
        if let Some(slot) = self.is_basic.get_mut(leaving) {
            *slot = false;
        }
        if let Some(slot) = self.is_basic.get_mut(entering) {
            *slot = true;
        }
        true
    }

    pub fn check_sat(&mut self) -> SatResult {
        if self.corrupted {
            return SatResult::Unknown;
        }
        if self.unsat {
            return SatResult::Unsat;
        }
        for _ in 0..MAX_SIMPLEX_PIVOTS {
            // Bland's rule: find smallest-index basic variable violating its bounds.
            let mut violated: Option<(usize, usize, SmallRat, bool)> = None;
            for (r_idx, &bvar) in self.basic_var.iter().enumerate() {
                let Some(&v) = self.val.get(bvar) else {
                    return SatResult::Unknown;
                };
                if let Some(lo) = self.lower.get(bvar).copied().flatten() {
                    match v.cmp_rat(lo) {
                        Some(std::cmp::Ordering::Less) => {
                            if violated.is_none_or(|(_, bv, _, _)| bvar < bv) {
                                violated = Some((r_idx, bvar, lo, true));
                            }
                            continue;
                        }
                        None => return SatResult::Unknown,
                        _ => {}
                    }
                }
                if let Some(hi) = self.upper.get(bvar).copied().flatten() {
                    match v.cmp_rat(hi) {
                        Some(std::cmp::Ordering::Greater)
                            if violated.is_none_or(|(_, bv, _, _)| bvar < bv) =>
                        {
                            violated = Some((r_idx, bvar, hi, false));
                        }
                        None => return SatResult::Unknown,
                        _ => {}
                    }
                }
            }
            let Some((row_idx, _bvar, target, need_increase)) = violated else {
                return SatResult::Sat;
            };
            // Find smallest-index entering non-basic variable that can move basic var toward target.
            let mut entering: Option<usize> = None;
            if let Some(row) = self.rows.get(row_idx) {
                for &(nb, coeff) in row {
                    let Some(&nb_val) = self.val.get(nb) else {
                        return SatResult::Unknown;
                    };
                    let can_inc_nb = match self.upper.get(nb).copied().flatten() {
                        None => true,
                        Some(u) => match nb_val.cmp_rat(u) {
                            Some(ord) => ord == std::cmp::Ordering::Less,
                            None => return SatResult::Unknown,
                        },
                    };
                    let can_dec_nb = match self.lower.get(nb).copied().flatten() {
                        None => true,
                        Some(l) => match nb_val.cmp_rat(l) {
                            Some(ord) => ord == std::cmp::Ordering::Greater,
                            None => return SatResult::Unknown,
                        },
                    };
                    let suitable = if need_increase {
                        (coeff.is_pos() && can_inc_nb) || (coeff.is_neg() && can_dec_nb)
                    } else {
                        (coeff.is_neg() && can_inc_nb) || (coeff.is_pos() && can_dec_nb)
                    };
                    if suitable && entering.is_none_or(|cur| nb < cur) {
                        entering = Some(nb);
                    }
                }
            }
            let Some(ent) = entering else {
                self.unsat = true;
                return SatResult::Unsat;
            };
            if !self.pivot(row_idx, ent, target) {
                return SatResult::Unknown;
            }
        }
        SatResult::Unknown
    }
}

fn add_term(row: &mut Vec<(usize, SmallRat)>, var: usize, coeff: SmallRat) -> bool {
    if coeff.is_zero() {
        return true;
    }
    if let Some(pos) = row.iter().position(|&(v, _)| v == var) {
        if let Some((_, slot)) = row.get_mut(pos) {
            let Some(sum) = slot.add(coeff) else {
                return false;
            };
            if sum.is_zero() {
                row.swap_remove(pos);
            } else {
                *slot = sum;
            }
        }
    } else {
        row.push((var, coeff));
    }
    true
}
