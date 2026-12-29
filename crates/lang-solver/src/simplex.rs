//! Layer 2 Lazy Dual Simplex solver for general Linear Integer Arithmetic (LIA).
//!
//! Invoked lazily when constraints contain `> 2` variables or non-unit coefficients
//! (e.g., `2 * i + 1 < len(xs)`, `a + b <= c`, `lo + hi == 2 * mid`).
//! Uses exact `SmallRat(i128)` arithmetic with deterministic pivot fuel budgets
//! (`MAX_SIMPLEX_PIVOTS = 512`) and zero external dependencies.

const MAX_SIMPLEX_PIVOTS: usize = 512;
const MAX_GOMORY_CUTS: usize = 8;
const MAX_GOMORY_SCALE: i128 = 1_000_000_000;
const MAX_BB_NODES: usize = 32;
const MAX_BB_DEPTH: usize = 8;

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
        let sd = self.den / g;
        let od = other.den / g;
        if let (Some(a), Some(b), Some(den)) = (
            self.num.checked_mul(od),
            other.num.checked_mul(sd),
            sd.checked_mul(other.den),
        ) && let Some(num) = a.checked_add(b)
        {
            return Self::new(num, den);
        }
        // Wide u256 fallback so U64-magnitude coefficients (~1.84e19) do not falsely
        // bail out when their reduced rational result still fits in i128.
        let (a_neg, a_hi, a_lo) = mul_i128_wide(self.num, od);
        let (b_neg, b_hi, b_lo) = mul_i128_wide(other.num, sd);
        let (n_neg, n_hi, n_lo) = add_signed_u256(a_neg, a_hi, a_lo, b_neg, b_hi, b_lo)?;
        let (_, d_hi, d_lo) = mul_i128_wide(sd, other.den);
        reduce_wide_rat(n_neg, n_hi, n_lo, d_hi, d_lo)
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
        let sn = self.num / g1;
        let on = other.num / g2;
        let sd = self.den / g2;
        let od = other.den / g1;
        if let (Some(num), Some(den)) = (sn.checked_mul(on), sd.checked_mul(od)) {
            return Self::new(num, den);
        }
        let (n_neg, n_hi, n_lo) = mul_i128_wide(sn, on);
        let (_, d_hi, d_lo) = mul_i128_wide(sd, od);
        reduce_wide_rat(n_neg, n_hi, n_lo, d_hi, d_lo)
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

    #[inline]
    fn is_int(self) -> bool {
        self.den == 1
    }

    #[inline]
    fn floor_int(self) -> i128 {
        self.num.div_euclid(self.den)
    }

    #[inline]
    fn ceil_int(self) -> Option<i128> {
        if self.den == 1 {
            Some(self.num)
        } else {
            self.floor_int().checked_add(1)
        }
    }

    #[inline]
    fn frac_part(self) -> Option<Self> {
        let r = self.num.rem_euclid(self.den);
        Self::new(r, self.den)
    }
}

fn lcm_i128(a: i128, b: i128) -> Option<i128> {
    if a <= 0 || b <= 0 {
        return None;
    }
    let g = gcd_u128(a as u128, b as u128) as i128;
    (a / g).checked_mul(b)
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

#[derive(Clone, Copy, Debug)]
enum BoundTrailEntry {
    Lower(usize, Option<SmallRat>),
    Upper(usize, Option<SmallRat>),
}

/// Dutertre-de Moura Dual Simplex tableau for linear feasibility and bounded true LIA.
#[derive(Clone, Debug)]
pub struct DualSimplex {
    /// Original (problem) integer variables `0..orig_vars`.
    orig_vars: usize,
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
    /// Trail of tightened bounds for incremental `push()` / `pop()` in B&B and NO probes.
    bound_trail: Vec<BoundTrailEntry>,
    trail_marks: Vec<(usize, bool, bool)>,
    unsat: bool,
    corrupted: bool,
}

impl DualSimplex {
    pub fn new(num_orig_vars: usize) -> Self {
        Self {
            orig_vars: num_orig_vars,
            num_vars: num_orig_vars,
            basic_var: Vec::new(),
            rows: Vec::new(),
            lower: vec![None; num_orig_vars],
            upper: vec![None; num_orig_vars],
            val: vec![SmallRat::ZERO; num_orig_vars],
            is_basic: vec![false; num_orig_vars],
            bound_trail: Vec::new(),
            trail_marks: Vec::new(),
            unsat: false,
            corrupted: false,
        }
    }

    pub fn push(&mut self) {
        self.trail_marks
            .push((self.bound_trail.len(), self.unsat, self.corrupted));
    }

    pub fn pop(&mut self) {
        let Some((mark, saved_unsat, saved_corrupted)) = self.trail_marks.pop() else {
            return;
        };
        while self.bound_trail.len() > mark {
            if let Some(entry) = self.bound_trail.pop() {
                match entry {
                    BoundTrailEntry::Lower(v, old) => {
                        if let Some(slot) = self.lower.get_mut(v) {
                            *slot = old;
                        }
                    }
                    BoundTrailEntry::Upper(v, old) => {
                        if let Some(slot) = self.upper.get_mut(v) {
                            *slot = old;
                        }
                    }
                }
            }
        }
        self.unsat = saved_unsat;
        self.corrupted = saved_corrupted;
    }

    pub fn num_orig_vars(&self) -> usize {
        self.orig_vars
    }

    pub fn lower_int(&self, var: usize) -> Option<i128> {
        self.lower
            .get(var)
            .copied()
            .flatten()
            .and_then(SmallRat::ceil_int)
    }

    pub fn upper_int(&self, var: usize) -> Option<i128> {
        self.upper
            .get(var)
            .copied()
            .flatten()
            .map(SmallRat::floor_int)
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
            if !self.trail_marks.is_empty() {
                let prev = self.lower.get(var).copied().flatten();
                self.bound_trail.push(BoundTrailEntry::Lower(var, prev));
            }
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
            if !self.trail_marks.is_empty() {
                let prev = self.upper.get(var).copied().flatten();
                self.bound_trail.push(BoundTrailEntry::Upper(var, prev));
            }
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
                // `c * v <= rhs` with `c < 0` (`d = -c > 0`) => `d * v >= -rhs`
                // => `v >= ceil(-rhs / d) = -floor(rhs / d)`.
                if let Some(neg_c) = c.checked_neg()
                    && let Some(lo) = rhs.div_euclid(neg_c).checked_neg()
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
        let mut pivots = 0usize;
        self.check_sat_with_fuel(&mut pivots)
    }

    fn check_sat_with_fuel(&mut self, pivots: &mut usize) -> SatResult {
        if self.corrupted {
            return SatResult::Unknown;
        }
        if self.unsat {
            return SatResult::Unsat;
        }
        while *pivots < MAX_SIMPLEX_PIVOTS {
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
            *pivots += 1;
            if !self.pivot(row_idx, ent, target) {
                return SatResult::Unknown;
            }
        }
        SatResult::Unknown
    }

    /// Bounded LP-relaxation-only feasibility check (no Gomory cuts, no branch-and-bound).
    /// Returns `SatResult::Unsat` only when the rational relaxation is provably infeasible.
    pub fn check_sat_lp_capped(&mut self, max_pivots: usize) -> SatResult {
        let mut pivots = MAX_SIMPLEX_PIVOTS.saturating_sub(max_pivots);
        self.check_sat_with_fuel(&mut pivots)
    }

    /// True Linear Integer Arithmetic (LIA) feasibility check:
    /// 1. Solve root LP relaxation.
    /// 2. Apply up to `MAX_GOMORY_CUTS` root-only pure fractional Gomory cuts (guarded so
    ///    every participating non-basic variable sits at an exact integer bound, with `D <= 10^9`).
    /// 3. If still fractional, run bounded Branch-and-Bound (`MAX_BB_NODES = 32`, `MAX_BB_DEPTH = 8`)
    ///    sharing `MAX_SIMPLEX_PIVOTS = 512` fuel. Overflow or fuel exhaustion returns `Unknown`.
    pub fn solve_lia(&mut self) -> SatResult {
        let mut pivots = 0usize;
        match self.check_sat_with_fuel(&mut pivots) {
            SatResult::Sat => {}
            other => return other,
        }
        // Root-only pure fractional Gomory cuts (only when no push-frame is active).
        if self.trail_marks.is_empty() {
            for _ in 0..MAX_GOMORY_CUTS {
                if self.first_fractional_orig_var().is_none() {
                    return SatResult::Sat;
                }
                if !self.try_add_root_gomory_cut() {
                    break;
                }
                match self.check_sat_with_fuel(&mut pivots) {
                    SatResult::Sat => {}
                    other => return other,
                }
            }
        }
        let mut nodes = 0usize;
        self.bb_solve(0, &mut nodes, &mut pivots)
    }

    fn first_fractional_orig_var(&self) -> Option<usize> {
        for v in 0..self.orig_vars {
            if let Some(&val) = self.val.get(v)
                && !val.is_int()
            {
                return Some(v);
            }
        }
        None
    }

    fn try_add_root_gomory_cut(&mut self) -> bool {
        let mut candidate: Option<(Vec<(usize, i128)>, i128)> = None;
        for (r_idx, &bvar) in self.basic_var.iter().enumerate() {
            if bvar >= self.orig_vars {
                continue;
            }
            let Some(&v_i) = self.val.get(bvar) else {
                continue;
            };
            if v_i.is_int() {
                continue;
            }
            let Some(f0) = v_i.frac_part() else {
                continue;
            };
            if f0.is_zero() {
                continue;
            }
            let Some(row) = self.rows.get(r_idx) else {
                continue;
            };
            let mut scale = f0.den;
            if scale > MAX_GOMORY_SCALE {
                continue;
            }
            // Soundness guard: every non-basic in row `r_idx` must sit at an exact integer bound.
            let mut nb_specs: Vec<(usize, SmallRat, bool, i128)> = Vec::with_capacity(row.len());
            let mut all_ok = true;
            for &(nb, a_ij) in row {
                if a_ij.is_zero() {
                    continue;
                }
                let Some(&nb_val) = self.val.get(nb) else {
                    all_ok = false;
                    break;
                };
                if !nb_val.is_int() {
                    all_ok = false;
                    break;
                }
                let at_lo = self
                    .lower
                    .get(nb)
                    .copied()
                    .flatten()
                    .is_some_and(|l| l.is_int() && l == nb_val);
                let at_hi = self
                    .upper
                    .get(nb)
                    .copied()
                    .flatten()
                    .is_some_and(|u| u.is_int() && u == nb_val);
                let (is_lower, bound_int, c_j) = if at_lo {
                    let Some(neg_a) = a_ij.neg() else {
                        all_ok = false;
                        break;
                    };
                    (true, nb_val.num, neg_a)
                } else if at_hi {
                    (false, nb_val.num, a_ij)
                } else {
                    all_ok = false;
                    break;
                };
                let Some(f_j) = c_j.frac_part() else {
                    all_ok = false;
                    break;
                };
                if !f_j.is_zero() {
                    let Some(next_scale) = lcm_i128(scale, f_j.den) else {
                        all_ok = false;
                        break;
                    };
                    if next_scale > MAX_GOMORY_SCALE {
                        all_ok = false;
                        break;
                    }
                    scale = next_scale;
                    nb_specs.push((nb, f_j, is_lower, bound_int));
                }
            }
            if !all_ok {
                continue;
            }
            let Some(r0) = (scale / f0.den).checked_mul(f0.num) else {
                continue;
            };
            let Some(mut rhs) = r0.checked_neg() else {
                continue;
            };
            let mut cut_terms: Vec<(usize, i128)> = Vec::with_capacity(nb_specs.len());
            let mut build_ok = true;
            for (nb, f_j, is_lower, bound_int) in nb_specs {
                let Some(k_j) = (scale / f_j.den).checked_mul(f_j.num) else {
                    build_ok = false;
                    break;
                };
                let Some(shift) = k_j.checked_mul(bound_int) else {
                    build_ok = false;
                    break;
                };
                if is_lower {
                    let Some(neg_k) = k_j.checked_neg() else {
                        build_ok = false;
                        break;
                    };
                    let Some(next_rhs) = rhs.checked_sub(shift) else {
                        build_ok = false;
                        break;
                    };
                    rhs = next_rhs;
                    cut_terms.push((nb, neg_k));
                } else {
                    let Some(next_rhs) = rhs.checked_add(shift) else {
                        build_ok = false;
                        break;
                    };
                    rhs = next_rhs;
                    cut_terms.push((nb, k_j));
                }
            }
            if build_ok && let Some((canon, crhs)) = try_canonicalize_lin_le(cut_terms, rhs) {
                candidate = Some((canon, crhs));
                break;
            }
        }
        if let Some((canon, crhs)) = candidate {
            self.add_le(&canon, crhs);
            true
        } else {
            false
        }
    }

    fn bb_solve(&mut self, depth: usize, nodes: &mut usize, pivots: &mut usize) -> SatResult {
        if self.corrupted {
            return SatResult::Unknown;
        }
        let Some(v) = self.first_fractional_orig_var() else {
            return SatResult::Sat;
        };
        if depth >= MAX_BB_DEPTH || *nodes >= MAX_BB_NODES || *pivots >= MAX_SIMPLEX_PIVOTS {
            return SatResult::Unknown;
        }
        let Some(&cur_val) = self.val.get(v) else {
            return SatResult::Unknown;
        };
        let fl = cur_val.floor_int();
        let Some(ce) = fl.checked_add(1) else {
            return SatResult::Unknown;
        };
        *nodes += 1;

        // Branch 1: `v <= floor(cur_val)`.
        self.push();
        self.set_upper(v, fl);
        let r1 = match self.check_sat_with_fuel(pivots) {
            SatResult::Sat => self.bb_solve(depth + 1, nodes, pivots),
            other => other,
        };
        self.pop();
        if r1 == SatResult::Sat {
            return SatResult::Sat;
        }

        // Branch 2: `v >= ceil(cur_val)`.
        self.push();
        self.set_lower(v, ce);
        let r2 = match self.check_sat_with_fuel(pivots) {
            SatResult::Sat => self.bb_solve(depth + 1, nodes, pivots),
            other => other,
        };
        self.pop();
        if r2 == SatResult::Sat {
            return SatResult::Sat;
        }

        if r1 == SatResult::Unsat && r2 == SatResult::Unsat {
            SatResult::Unsat
        } else {
            SatResult::Unknown
        }
    }

    /// Single O(nnz) row-interval bound tightening pass: deduces tighter integer bounds
    /// on original variables `v < orig_vars` from both basic original rows and slack rows.
    pub fn tighten_bounds_pass(&mut self) -> Vec<(usize, Option<i128>, Option<i128>)> {
        let mut derived = Vec::new();
        if self.unsat || self.corrupted {
            return derived;
        }
        let mut updates: Vec<(usize, Option<i128>, Option<i128>)> = Vec::new();
        for (r_idx, &bvar) in self.basic_var.iter().enumerate() {
            let Some(row) = self.rows.get(r_idx) else {
                continue;
            };
            if bvar < self.orig_vars {
                let mut sum_lo: Option<SmallRat> = Some(SmallRat::ZERO);
                let mut sum_hi: Option<SmallRat> = Some(SmallRat::ZERO);
                for &(nb, coeff) in row {
                    let nb_lo = self.lower.get(nb).copied().flatten();
                    let nb_hi = self.upper.get(nb).copied().flatten();
                    if coeff.is_pos() {
                        sum_lo = sum_lo.and_then(|s| nb_lo.and_then(|b| coeff.mul(b)?.add(s)));
                        sum_hi = sum_hi.and_then(|s| nb_hi.and_then(|b| coeff.mul(b)?.add(s)));
                    } else if coeff.is_neg() {
                        sum_lo = sum_lo.and_then(|s| nb_hi.and_then(|b| coeff.mul(b)?.add(s)));
                        sum_hi = sum_hi.and_then(|s| nb_lo.and_then(|b| coeff.mul(b)?.add(s)));
                    }
                }
                let new_lo = sum_lo.and_then(SmallRat::ceil_int);
                let new_hi = sum_hi.map(SmallRat::floor_int);
                let old_lo = self.lower_int(bvar);
                let old_hi = self.upper_int(bvar);
                let tightened_lo = new_lo.filter(|&l| old_lo.is_none_or(|o| l > o));
                let tightened_hi = new_hi.filter(|&h| old_hi.is_none_or(|o| h < o));
                if tightened_lo.is_some() || tightened_hi.is_some() {
                    updates.push((bvar, tightened_lo, tightened_hi));
                }
            }
            // Constraint propagation on bounded slack/basic rows:
            // `x_bvar = Σ a_j * x_j` => `a_k * x_k = x_bvar - Σ_{j != k} a_j * x_j`.
            let b_lo = self.lower.get(bvar).copied().flatten();
            let b_hi = self.upper.get(bvar).copied().flatten();
            if row.len() <= 12 && (b_lo.is_some() || b_hi.is_some()) {
                for &(k, ak) in row {
                    if k >= self.orig_vars || ak.is_zero() {
                        continue;
                    }
                    let mut rhs_lo = b_lo;
                    let mut rhs_hi = b_hi;
                    for &(nb, coeff) in row {
                        if nb == k {
                            continue;
                        }
                        let Some(neg_c) = coeff.neg() else {
                            rhs_lo = None;
                            rhs_hi = None;
                            break;
                        };
                        let nb_lo = self.lower.get(nb).copied().flatten();
                        let nb_hi = self.upper.get(nb).copied().flatten();
                        if neg_c.is_pos() {
                            rhs_lo = rhs_lo.and_then(|s| nb_lo.and_then(|b| neg_c.mul(b)?.add(s)));
                            rhs_hi = rhs_hi.and_then(|s| nb_hi.and_then(|b| neg_c.mul(b)?.add(s)));
                        } else if neg_c.is_neg() {
                            rhs_lo = rhs_lo.and_then(|s| nb_hi.and_then(|b| neg_c.mul(b)?.add(s)));
                            rhs_hi = rhs_hi.and_then(|s| nb_lo.and_then(|b| neg_c.mul(b)?.add(s)));
                        }
                    }
                    let (new_lo, new_hi) = if ak.is_pos() {
                        (
                            rhs_lo.and_then(|r| r.div(ak)).and_then(SmallRat::ceil_int),
                            rhs_hi.and_then(|r| r.div(ak)).map(SmallRat::floor_int),
                        )
                    } else {
                        (
                            rhs_hi.and_then(|r| r.div(ak)).and_then(SmallRat::ceil_int),
                            rhs_lo.and_then(|r| r.div(ak)).map(SmallRat::floor_int),
                        )
                    };
                    let old_lo = self.lower_int(k);
                    let old_hi = self.upper_int(k);
                    let tightened_lo = new_lo.filter(|&l| old_lo.is_none_or(|o| l > o));
                    let tightened_hi = new_hi.filter(|&h| old_hi.is_none_or(|o| h < o));
                    if tightened_lo.is_some() || tightened_hi.is_some() {
                        updates.push((k, tightened_lo, tightened_hi));
                    }
                }
            }
        }
        for (var, lo, hi) in updates {
            let eff_lo = lo.filter(|&l| self.lower_int(var).is_none_or(|o| l > o));
            let eff_hi = hi.filter(|&h| self.upper_int(var).is_none_or(|o| h < o));
            if eff_lo.is_none() && eff_hi.is_none() {
                continue;
            }
            if let Some(l) = eff_lo {
                self.set_lower(var, l);
            }
            if let Some(h) = eff_hi {
                self.set_upper(var, h);
            }
            derived.push((var, eff_lo, eff_hi));
        }
        derived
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

fn mul_u128_wide(a: u128, b: u128) -> (u128, u128) {
    let a_lo = a as u64 as u128;
    let a_hi = a >> 64;
    let b_lo = b as u64 as u128;
    let b_hi = b >> 64;

    let ll = a_lo * b_lo;
    let lh = a_lo * b_hi;
    let hl = a_hi * b_lo;
    let hh = a_hi * b_hi;

    let (mid1, c1) = lh.overflowing_add(hl);
    let (lo, c2) = ll.overflowing_add(mid1 << 64);
    let hi = hh + (mid1 >> 64) + ((c1 as u128) << 64) + (c2 as u128);
    (hi, lo)
}

fn mul_i128_wide(a: i128, b: i128) -> (bool, u128, u128) {
    let neg = (a < 0) ^ (b < 0);
    let (hi, lo) = mul_u128_wide(a.unsigned_abs(), b.unsigned_abs());
    (neg && (hi != 0 || lo != 0), hi, lo)
}

fn add_signed_u256(
    a_neg: bool,
    a_hi: u128,
    a_lo: u128,
    b_neg: bool,
    b_hi: u128,
    b_lo: u128,
) -> Option<(bool, u128, u128)> {
    if a_neg == b_neg {
        let (lo, c1) = a_lo.overflowing_add(b_lo);
        let (hi1, c2) = a_hi.overflowing_add(b_hi);
        let (hi, c3) = hi1.overflowing_add(c1 as u128);
        if c2 || c3 {
            return None;
        }
        Some((a_neg && (hi != 0 || lo != 0), hi, lo))
    } else if (a_hi, a_lo) >= (b_hi, b_lo) {
        let (lo, borrow) = a_lo.overflowing_sub(b_lo);
        let hi = a_hi - b_hi - (borrow as u128);
        Some((a_neg && (hi != 0 || lo != 0), hi, lo))
    } else {
        let (lo, borrow) = b_lo.overflowing_sub(a_lo);
        let hi = b_hi - a_hi - (borrow as u128);
        Some((b_neg && (hi != 0 || lo != 0), hi, lo))
    }
}

fn u256_shr1(hi: u128, lo: u128) -> (u128, u128) {
    (hi >> 1, (lo >> 1) | (hi << 127))
}

fn u256_sub(a_hi: u128, a_lo: u128, b_hi: u128, b_lo: u128) -> (u128, u128) {
    let (lo, borrow) = a_lo.overflowing_sub(b_lo);
    (a_hi - b_hi - (borrow as u128), lo)
}

fn gcd_u256(mut a: (u128, u128), mut b: (u128, u128)) -> (u128, u128) {
    if a == (0, 0) {
        return b;
    }
    if b == (0, 0) {
        return a;
    }
    let mut shift = 0u32;
    while ((a.1 | b.1) & 1) == 0 {
        a = u256_shr1(a.0, a.1);
        b = u256_shr1(b.0, b.1);
        shift += 1;
    }
    while (a.1 & 1) == 0 {
        a = u256_shr1(a.0, a.1);
    }
    while b != (0, 0) {
        while (b.1 & 1) == 0 {
            b = u256_shr1(b.0, b.1);
        }
        if a > b {
            std::mem::swap(&mut a, &mut b);
        }
        b = u256_sub(b.0, b.1, a.0, a.1);
    }
    if shift == 0 {
        a
    } else if shift >= 128 {
        (a.1 << (shift - 128), 0)
    } else {
        ((a.0 << shift) | (a.1 >> (128 - shift)), a.1 << shift)
    }
}

fn u256_div_exact(num: (u128, u128), den: (u128, u128)) -> Option<u128> {
    if den == (0, 0) {
        return None;
    }
    if num.0 == 0 && den.0 == 0 {
        return Some(num.1 / den.1);
    }
    // Binary long division producing a u128 quotient (returns None if quotient >= 2^128).
    let mut rem = (0u128, 0u128);
    let mut q_hi = 0u128;
    let mut q_lo = 0u128;
    for bit in (0..256).rev() {
        let top = if bit >= 128 {
            (num.0 >> (bit - 128)) & 1
        } else {
            (num.1 >> bit) & 1
        };
        rem = ((rem.0 << 1) | (rem.1 >> 127), (rem.1 << 1) | top);
        if rem >= den {
            rem = u256_sub(rem.0, rem.1, den.0, den.1);
            if bit >= 128 {
                q_hi |= 1u128 << (bit - 128);
            } else {
                q_lo |= 1u128 << bit;
            }
        }
    }
    if q_hi != 0 {
        return None;
    }
    Some(q_lo)
}

fn reduce_wide_rat(
    n_neg: bool,
    n_hi: u128,
    n_lo: u128,
    d_hi: u128,
    d_lo: u128,
) -> Option<SmallRat> {
    if d_hi == 0 && d_lo == 0 {
        return None;
    }
    if n_hi == 0 && n_lo == 0 {
        return Some(SmallRat::ZERO);
    }
    let g = gcd_u256((n_hi, n_lo), (d_hi, d_lo));
    let n_abs = u256_div_exact((n_hi, n_lo), g)?;
    let d_abs = u256_div_exact((d_hi, d_lo), g)?;
    let den = i128::try_from(d_abs).ok()?;
    let num = if n_neg {
        if n_abs == (i128::MAX as u128) + 1 {
            i128::MIN
        } else {
            -i128::try_from(n_abs).ok()?
        }
    } else {
        i128::try_from(n_abs).ok()?
    };
    Some(SmallRat { num, den })
}
