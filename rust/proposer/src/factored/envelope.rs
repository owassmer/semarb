//! Outer approximation of same-law log growth on its executable lattice.
//!
//! For a law satisfying E[A] >= b the adversary dual is max t + b·y,
//! t + A(w)·y <= log(W(x,w) / W(hold,w)), y >= 0. Optimize x and
//! y together. A tangent in one witnessed world relaxes that constraint;
//! its price in the LP dual is mass on that world. Secants and the kernel's
//! separation oracle certify a lower bound on *all* worlds. No component
//! mask, product of scopes, or coordinate-wise choice of a hostile law.

use super::{
    check_deadline, current_deadline, current_interrupt, evaluate, hold_point, invalid, poorest,
    seed, with_deadline, with_interrupt, worker_threads, FactoredProblem, WorstCase,
};
use crate::qmath::{q_div, q_dot, q_lt, verdict_to_result, ProposerError};
use crate::sparse_portfolio::{GrowingMaster, SparseSolution};
use exact::{
    factored::{
        check_domain, check_factored_affine, check_factored_upper, same_law_lower, secants,
        wealth_range, FactoredDomain, FactoredDual, FactoredPoint,
    },
    logarithm::log_interval,
    num::{PosMag, PosQ, Q},
    opt::Opt,
    sparse::{check_sparse_primal, SparseCoefficient, SparseMatrix},
};

mod branches;
pub use branches::Branches;
mod chain;
mod components;
mod direction;
mod eliminate;
mod funding;
mod separate;
mod support;
pub use support::infeasible_components;
mod surplus;
pub use surplus::strict_entries;
#[cfg(test)]
mod tests;

type Result<T> = std::result::Result<T, ProposerError>;

#[derive(Clone)]
pub struct Allocation {
    pub units: Vec<Q>,
    pub worst: WorstCase,
    /// Both bounds are in log units relative to the same incumbent.
    pub gain: Q,
    /// Upper bound over every executable alternative, not just the chosen one.
    pub upper: Q,
    pub prices: Vec<Q>,
    pub rounds: usize,
    pub generated: usize,
}

struct Node {
    lower: Vec<Q>,
    upper: Vec<Q>,
}

// A row is a bound on the common normalization minus its free offset.
// Retain only nonzero coefficients (with flow pre-negated for master insertion)
// so growing-cut master rebuilds never allocate, negate, or dot zero entries.
struct Cut {
    world: FactoredPoint,
    activity_nz: Vec<(usize, Q)>,
    neg_flow_nz: Vec<(usize, Q)>,
    height: Q,
}

fn dot_neg_flow(neg_flow_nz: &[(usize, Q)], x: &[Q]) -> Q {
    let mut sum = Q::zero();
    for (j, neg_a) in neg_flow_nz {
        if let Some(xj) = x.get(*j) {
            if !xj.is_zero() {
                sum = sum.sub(&neg_a.mul(xj));
            }
        }
    }
    sum
}

// The least common denominator grows only when a new factor is needed.
// PosQ reduces d / current, whose numerator is d / gcd(d, current).
fn common_unit<'a>(values: impl Iterator<Item = &'a Q>) -> Q {
    let mut unit = PosMag::one();
    for value in values {
        if let Q::Of { size, .. } = value {
            let d = size.denom();
            if *d != unit && *d != PosMag::one() && !unit.as_mag().div_rem(d).rem.is_zero() {
                unit = unit.mul(PosQ::of(d.clone(), unit.clone()).numer());
            }
        }
    }
    PosQ::whole(unit).to_q()
}

/// Held wealth and continuation cancel pointwise. Retain every cash
/// change and every predicate with a nonzero dual price.
fn difference_domain(d: &FactoredDomain, delta: &[Q], y: &[Q]) -> Result<FactoredDomain> {
    use exact::factored::FactoredScope;
    let mut scopes = Vec::new();
    let mut joint_scope = vec![false; d.scopes.len()];
    let mut indices = vec![None; d.scopes.len()];
    for atom in &d.atoms {
        if !y[atom.row].is_zero() {
            for test in &atom.tests {
                joint_scope[test.scope] = true;
            }
        }
    }
    for (s, scope) in d.scopes.iter().enumerate() {
        let terms: Vec<_> = scope
            .terms
            .iter()
            .filter(|term| !y[term.row].is_zero())
            .cloned()
            .collect();
        if !joint_scope[s]
            && terms.is_empty()
            && scope.legs.iter().all(|l| delta[l.column].is_zero())
        {
            continue;
        }
        indices[s] = Some(scopes.len());
        scopes.push(FactoredScope {
            worlds: scope.worlds,
            base: vec![Q::zero(); scope.worlds],
            continuation: vec![Q::zero(); scope.worlds],
            legs: scope.legs.clone(),
            terms,
        });
    }
    let mut atoms: Vec<_> = d
        .atoms
        .iter()
        .filter(|atom| !y[atom.row].is_zero())
        .cloned()
        .collect();
    for atom in &mut atoms {
        for test in &mut atom.tests {
            test.scope =
                indices[test.scope].ok_or_else(|| invalid("missing joint cash predicate"))?;
        }
    }
    Ok(FactoredDomain {
        free_wealth: Q::zero(),
        columns: d.columns,
        bounds: d.bounds.clone(),
        scopes,
        atoms,
    })
}

/// Floor E_P[W(x) - W(h)] for the *same* P and world. Held wealth
/// and continuation cancel pointwise. Prices from the log problem
/// propose a nonnegative dual in wealth units. The exact minimum on the
/// resulting cash flows checks it even if the proposal is suboptimal.
pub fn cash_difference_floor(
    d: &FactoredDomain,
    units: &[Q],
    hold: &[Q],
    checked: &WorstCase,
) -> Result<Q> {
    use exact::factored::secant_minimum;
    verdict_to_result(check_domain(d, units))?;
    if hold.len() != d.columns || checked.dual.rows.len() != d.bounds.len() {
        return Err(invalid("cash comparison dimensions"));
    }
    let delta: Vec<_> = units.iter().zip(hold).map(|(x, h)| x.sub(h)).collect();
    // Scale by a single positive integer throughout. Clear the factors
    // separately so even the first price × wealth products are integral.
    let price_unit = common_unit(checked.dual.rows.iter());
    let wealth_unit = common_unit([&checked.lower.wealth_min, &checked.lower.wealth_max].into_iter());
    let low = checked.lower.wealth_min.mul(&wealth_unit);
    let high = checked.lower.wealth_max.mul(&wealth_unit);
    let mut y = Vec::with_capacity(d.bounds.len());
    #[cfg(test)]
    let mut original = Vec::new();
    for (price, bound) in checked.dual.rows.iter().zip(&d.bounds) {
        if price.is_negative() {
            return Err(invalid("negative evidence price"));
        }
        let scale = if bound.is_negative() { &low } else { &high };
        if scale.is_negative() {
            return Err(invalid("negative wealth scale"));
        }
        #[cfg(test)]
        original.push(price.mul(if bound.is_negative() {
            &checked.lower.wealth_min
        } else {
            &checked.lower.wealth_max
        }));
        y.push(price.mul(&price_unit).mul(scale));
    }
    let change = difference_domain(d, &delta, &y)?;
    // Clear every active coefficient, including joint predicates and
    // credits, plus the separate quantity factor on the cash legs.
    let cash = change.scopes.iter().flat_map(|scope| &scope.legs)
        .filter(|leg| !delta[leg.column].is_zero()).flat_map(|leg| &leg.cash);
    let terms = change.scopes.iter().flat_map(|scope| &scope.terms).map(|term| &term.coefficient);
    let predicates = change.atoms.iter().map(|atom| &atom.coefficient);
    let bounds = d.bounds.iter().zip(&y).filter(|(_, price)| !price.is_zero()).map(|(b, _)| b);
    let flows = common_unit(cash.chain(terms).chain(predicates).chain(bounds))
        .mul(&common_unit(delta.iter()));
    for price in &mut y {
        *price = price.mul(&flows);
    }
    let slope = price_unit.mul(&wealth_unit).mul(&flows);
    let credit = q_dot(&y, &d.bounds)?;
    let scaled = secant_minimum(&change, &credit, &slope, &delta, &y);
    let floor = q_div(&scaled, &slope)?;
    #[cfg(test)]
    {
        let raw = q_dot(&original, &d.bounds)?;
        assert!(floor == secant_minimum(&change, &raw, &Q::one(), &delta, &original));
    }
    Ok(floor)
}

fn cash(domain: &FactoredDomain, p: &FactoredPoint) -> Vec<Q> {
    let mut flow = vec![Q::zero(); domain.columns];
    for (s, scope) in domain.scopes.iter().enumerate() {
        for (i, leg) in scope.legs.iter().enumerate() {
            if p.fills[s][i] {
                flow[leg.column] = flow[leg.column].add(&leg.cash[p.worlds[s]]);
            }
        }
    }
    flow
}

fn tangent(
    d: &FactoredDomain,
    world: FactoredPoint,
    at: &Q,
    terms: u64,
    hold: &[Q],
) -> Result<Cut> {
    // A tangent at *any* positive anchor bounds log globally. Round only that
    // anchor, not the portfolio or payment. Feeding the previous LP vertex's
    // denominator back as a coefficient compounds its bit length every round.
    let grid_bits = u32::try_from(terms)
        .map_err(|_| invalid("tangent precision"))?
        .checked_mul(2)
        .ok_or_else(|| invalid("tangent precision overflow"))?;
    let grid = super::two_to(grid_bits);
    let mut scale = grid;
    let anchor = loop {
        let v = crate::qmath::q_floor_on_grid(at, &scale);
        if v.is_positive() {
            break v;
        }
        if !at.is_positive() {
            return Err(invalid("nonpositive tangent"));
        }
        scale = scale.mul(&scale);
    };
    let at = &anchor;
    let (base, _, activity) = evaluate(d, &vec![Q::zero(); d.columns], &world)?;
    let held = evaluate(d, hold, &world)?.0;
    let Opt::Some { value: baseline } = log_interval(&held, terms) else {
        return Err(invalid("nonpositive incumbent"));
    };
    let Opt::Some { value } = log_interval(at, terms) else {
        return Err(invalid("nonpositive tangent"));
    };
    // Outward 1-limb dyadic rounding for the outer upper-bound LP cut:
    // In `Rows::solve`, every cut enforces `t <= height - sum_j neg_flow_nz[j] * x_j - a · y`
    // with `x_j >= 0`. Rounding `height` UP (`ceil`) and `neg_flow_nz[j] = -(flow_j / at)` DOWN
    // (`floor`, equivalently rounding `+(flow_j / at)` UP) strictly preserves the global outer
    // upper bound while collapsing 40-limb `log_interval` Taylor denominators and arbitrary-prime
    // `1/at` denominators to a single power-of-two grid (`2^-B`, >= 2^-48), eliminating
    // multi-limb `Mag::div_rem` blowups in `Search::solve -> refine_gsw -> solve_face`.
    // classified(measured_machine): 28-bit dyadic outer tangent grid (~3.7e-9, 100,000x finer than tick grid) keeps LP coefficients 1-limb and halves Dixon solve_face dual bit width.
    const MIN_TANGENT_GRID_BITS: u32 = 28;
    let cut_grid = super::two_to(grid_bits.max(MIN_TANGENT_GRID_BITS));
    let ceil_grid = |v: &Q| crate::qmath::q_floor_on_grid(&v.neg(), &cut_grid).neg();
    let raw_height = value
        .upper
        .sub(&Q::one())
        .add(&q_div(&base, at)?)
        .sub(&baseline.lower);
    let height = ceil_grid(&raw_height);
    let neg_flow_nz: Vec<(usize, Q)> = cash(d, &world)
        .into_iter()
        .enumerate()
        .filter(|(_, v)| !v.is_zero())
        .map(|(j, v)| {
            let neg_slope = q_div(&v, at)?.neg();
            Ok((j, crate::qmath::q_floor_on_grid(&neg_slope, &cut_grid)))
        })
        .collect::<Result<_>>()?;
    let activity_nz: Vec<(usize, Q)> = activity
        .into_iter()
        .enumerate()
        .filter(|(_, v)| !v.is_zero())
        .collect();
    Ok(Cut {
        world,
        activity_nz,
        neg_flow_nz,
        height,
    })
}

#[derive(Default)]
struct Basis {
    shift: Option<Q>,
    master: GrowingMaster,
}

#[derive(Default)]
struct Rows {
    entries: Vec<SparseCoefficient>,
    rhs: Vec<Q>,
}

impl Rows {
    fn add(&mut self, row: usize, column: usize, value: Q) {
        if !value.is_zero() {
            self.entries.push(SparseCoefficient { row, column, value });
        }
    }

    fn push(&mut self, rhs: Q) -> usize {
        let i = self.rhs.len();
        self.rhs.push(rhs);
        i
    }

    // Nonnegative RHS is desirable for the native slack basis. Translate the
    // free normalization by the least intercept, then split into +/- columns.
    fn solve(
        mut self,
        d: &FactoredDomain,
        cuts: &[Cut],
        x0: Option<&[Q]>,
        basis: &mut Basis,
    ) -> Result<(SparseSolution, Q)> {
        let n = match x0 {
            Some(x) => x.len(),
            None => 0,
        };
        let t = n + d.bounds.len();
        let native = t + 2;
        let first = self.rhs.len();
        let has_nonzero_x = x0.is_some_and(|x| x.iter().any(|v| !v.is_zero()));
        let mut shift = Q::zero();
        for cut in cuts {
            let i = if let Some(x) = x0 {
                if has_nonzero_x {
                    self.push(cut.height.add(&dot_neg_flow(&cut.neg_flow_nz, x)))
                } else {
                    self.push(cut.height.clone())
                }
            } else {
                self.push(Q::zero())
            };
            shift = shift.min(&self.rhs[i]);
            for (j, neg_a) in &cut.neg_flow_nz {
                if *j < n {
                    self.entries.push(SparseCoefficient {
                        row: i,
                        column: *j,
                        value: neg_a.clone(),
                    });
                }
            }
            for (j, a) in &cut.activity_nz {
                self.entries.push(SparseCoefficient {
                    row: i,
                    column: n + *j,
                    value: a.clone(),
                });
            }
            self.entries.push(SparseCoefficient {
                row: i,
                column: t,
                value: Q::one(),
            });
            self.entries.push(SparseCoefficient {
                row: i,
                column: t + 1,
                value: Q::one().neg(),
            });
        }
        let shift = basis.shift.get_or_insert(shift).clone();
        for b in &mut self.rhs[first..] {
            *b = b.sub(&shift);
        }
        let mut cost = vec![Q::zero(); native];
        for (j, b) in d.bounds.iter().enumerate() {
            cost[n + j] = b.neg();
        }
        cost[t] = Q::one().neg();
        cost[t + 1] = Q::one();
        let solved = self.minimize(cost, &mut basis.master)?;
        let bound = shift.sub(&solved.objective);
        Ok((solved, bound))
    }

    fn standard(mut self, mut cost: Vec<Q>) -> (SparseMatrix, Vec<Q>, Vec<Q>) {
        let native = cost.len();
        let rows = self.rhs.len();
        for i in 0..rows {
            self.add(i, native + i, Q::one());
        }
        self.entries.sort_unstable_by_key(|e| (e.row, e.column));
        self.entries.dedup_by(|next, prior| {
            if next.row == prior.row && next.column == prior.column {
                prior.value = prior.value.add(&next.value);
                true
            } else {
                false
            }
        });
        self.entries.retain(|e| !e.value.is_zero());
        let matrix = SparseMatrix {
            rows,
            columns: native + rows,
            coefficients: self.entries,
        };
        cost.resize(matrix.columns, Q::zero());
        (matrix, self.rhs, cost)
    }

    fn minimize(self, cost: Vec<Q>, master: &mut GrowingMaster) -> Result<SparseSolution> {
        let native = cost.len();
        let (matrix, rhs, cost) = self.standard(cost);
        master.solve(&matrix, &rhs, &cost, native)
    }
}

/// Least joint reduced cost at one slope. A row appearing in several scopes
/// has the same price everywhere and its RHS is counted only once.
pub(super) fn price(
    d: &FactoredDomain,
    x: &[Q],
    y: &[Q],
    intercept: &Q,
    slope: &Q,
) -> Result<(Q, FactoredPoint)> {
    separate::least(d, x, y, intercept, slope, None)
}

fn absolute(
    d: &FactoredDomain,
    x: &[Q],
    mut dual: FactoredDual,
    support: Vec<FactoredPoint>,
    law: Vec<Q>,
) -> Result<WorstCase> {
    let (lower, normalization) = verdict_to_result(check_factored_affine(d, x, &dual))?;
    dual.normalization = normalization;
    let upper = verdict_to_result(check_factored_upper(d, x, &support, &law, dual.log_terms))?;
    if q_lt(&upper, &lower.lower) {
        return Err(invalid("inverted law interval"));
    }
    Ok(WorstCase {
        lower,
        upper,
        dual,
        support,
        law,
    })
}

/// Exhibit a feasible joint law under which no executable change can
/// improve on holding. In each scope fill new orders only where they
/// lose and existing orders only where keeping them wins. If these
/// worlds meet every evidence row, signing each leg establishes the
/// upper bound simultaneously for every size and every combination.
/// The common rotation is only a proposed witness, never an assumption
/// about statistical dependence. A failed witness goes to full search.
fn adverse_law(
    d: &FactoredDomain,
    hold: &[Q],
    upper: &[Q],
    terms: u64,
    range: (&Q, &Q),
) -> Result<Option<WorstCase>> {
    let Some(width) = d.scopes.iter().map(|s| s.worlds).max() else {
        return Ok(None);
    };
    let (low, high) = range;
    let end = if low == high {
        low.add(low)
    } else {
        high.clone()
    };
    let dual = FactoredDual {
        normalization: Q::zero(),
        rows: vec![Q::zero(); d.bounds.len()],
        breakpoints: vec![low.clone(), end],
        log_terms: terms,
    };
    if let Some(point) = eliminate::adverse_point(d, hold, upper) {
        let (_, _, rows) = evaluate(d, hold, &point)?;
        if rows.iter().zip(&d.bounds).all(|(a, b)| !q_lt(a, b)) {
            return absolute(d, hold, dual, vec![point], vec![Q::one()]).map(Some);
        }
    }
    let count = u64::try_from(width).map_err(|_| invalid("support width"))?;
    let mass = Q::from_u64(count);
    // Exact single-scope precheck: for rows not touched by any JointAtom, the total
    // activity across the uniform rotation `offset in 0..width` is determined solely
    // by each scope's own terms weighted by `repeats(width, scope.worlds, w)`.
    // Rejecting impossible rotations here avoids allocating `width` full FactoredPoints.
    let mut has_atom = vec![false; d.bounds.len()];
    for atom in &d.atoms {
        has_atom[atom.row] = true;
    }
    let mut single_activity = vec![Q::zero(); d.bounds.len()];
    for scope in &d.scopes {
        check_deadline()?;
        let worlds = scope.worlds;
        let full = width / worlds;
        let rem = width % worlds;
        for term in &scope.terms {
            if has_atom[term.row] {
                continue;
            }
            let w = term.world;
            let active = term.legs.iter().all(|&i| {
                let leg = &scope.legs[i];
                let j = leg.column;
                let cash = &leg.cash[w];
                (hold[j].is_zero() && cash.is_negative())
                    || (hold[j] == upper[j] && cash.is_positive())
            });
            if active {
                let reps = u64::try_from(full + usize::from(w < rem))
                    .map_err(|_| invalid("support width"))?;
                if reps != 0 {
                    single_activity[term.row] = single_activity[term.row]
                        .add(&Q::from_u64(reps).mul(&term.coefficient));
                }
            }
        }
    }
    if single_activity
        .iter()
        .zip(&d.bounds)
        .enumerate()
        .any(|(r, (a, b))| !has_atom[r] && q_lt(a, &mass.mul(b)))
    {
        return Ok(None);
    }
    let mut points = Vec::new();
    let mut activity = vec![Q::zero(); d.bounds.len()];
    for offset in 0..width {
        check_deadline()?;
        let mut point = seed(d);
        for (s, scope) in d.scopes.iter().enumerate() {
            let w = offset % scope.worlds;
            point.worlds[s] = w;
            for (i, leg) in scope.legs.iter().enumerate() {
                let j = leg.column;
                let cash = &leg.cash[w];
                let adverse = (hold[j].is_zero() && cash.is_negative())
                    || (hold[j] == upper[j] && cash.is_positive());
                point.fills[s][i] = adverse;
            }
        }
        let (_, _, rows) = evaluate(d, hold, &point)?;
        for (total, value) in activity.iter_mut().zip(rows) {
            *total = total.add(&value);
        }
        points.push(point);
    }
    // A profitable fill can be absent from this law. It is a genuine
    // zero-growth tie, resolved on the executable structural face below.
    if activity
        .iter()
        .zip(&d.bounds)
        .any(|(a, b)| q_lt(a, &mass.mul(b)))
    {
        return Ok(None);
    }
    let weights = vec![q_div(&Q::one(), &mass)?; points.len()];
    absolute(d, hold, dual, points, weights).map(Some)
}

/// A feasible common law supplies both the non-vacuity witness and the
/// tangent which bounds all portfolios, not just the proposed allocation.
#[derive(Clone)]
struct Support {
    points: Vec<FactoredPoint>,
    masses: Vec<Q>,
}

impl Support {
    fn from_master(cuts: &[Cut], lp: &SparseSolution) -> Self {
        let mut points = Vec::new();
        let mut masses = Vec::new();
        let offset = lp.dual.len() - cuts.len();
        for (cut, price) in cuts.iter().zip(&lp.dual[offset..]) {
            if price.is_negative() {
                points.push(cut.world.clone());
                masses.push(price.neg());
            }
        }
        Self { points, masses }
    }
}

// A timeout can interrupt pricing between two globally valid cuts.
// Keep only completed basis updates, every open sibling, and the
// best certified leaf. The entire mathematical input is checked again.
struct Frontier {
    branches: Branches,
    visiting: bool,
    root_upper: Option<Q>,
    best: Option<Allocation>,
    ceiling: Option<Q>,
    basis: Basis,
    pending: Option<(SparseSolution, Q)>,
}

impl Frontier {
    fn new(root: Node) -> Self {
        Self {
            branches: Branches::new(root), visiting: false, root_upper: None,
            best: None, ceiling: None, basis: Basis::default(), pending: None,
        }
    }
}

struct Paused {
    problem: FactoredProblem,
    hold: Vec<Q>,
    upper: Vec<Q>,
    tolerance: Q,
    terms: u64,
    goal: Goal,
    frontier: Frontier,
    cuts: Vec<Cut>,
    solvency: Vec<(Vec<Q>, Q)>,
    precision: u64,
    rounds: usize,
}


struct Search<'a> {
    problem: &'a FactoredProblem,
    hold: &'a [Q],
    cuts: Vec<Cut>,
    solvency: Vec<(Vec<Q>, Q)>,
    terms: u64,
    tolerance: &'a Q,
    rounds: usize,
}

impl Search<'_> {
    fn master(&self, node: &Node, basis: &mut Basis) -> Result<Option<(SparseSolution, Q)>> {
        let p = self.problem;
        let n = p.domain.columns;
        let mut rows = Rows {
            rhs: p.portfolio_b.copy_rows(),
            ..Rows::default()
        };
        let has_nonzero_lower = node.lower.iter().any(|v| !v.is_zero());
        for e in &p.portfolio_a.coefficients {
            if e.column < n {
                if e.value.is_negative() {
                    return Err(invalid("reservation row has negative resource use"));
                }
                if has_nonzero_lower && !node.lower[e.column].is_zero() {
                    rows.rhs[e.row] = rows.rhs[e.row].sub(&e.value.mul(&node.lower[e.column]));
                }
                rows.add(e.row, e.column, e.value.clone());
            }
        }
        for (j, (lo, hi)) in node.lower.iter().zip(&node.upper).enumerate() {
            let i = rows.push(if lo.is_zero() { hi.clone() } else { hi.sub(lo) });
            rows.add(i, j, Q::one());
        }
        for (loss, budget) in &self.solvency {
            let rhs = if has_nonzero_lower {
                budget.sub(&q_dot(loss, &node.lower)?)
            } else {
                budget.clone()
            };
            let i = rows.push(rhs);
            for (j, v) in loss.iter().enumerate() {
                rows.add(i, j, v.clone());
            }
        }
        if rows.rhs.iter().any(Q::is_negative) {
            return Ok(None);
        }
        Ok(Some(rows.solve(
            &p.domain,
            &self.cuts,
            Some(&node.lower),
            basis,
        )?))
    }

    /// For integral units, strictly positive wealth means at least one unit
    /// of the joint denominator of this world's cash coefficients and base.
    fn exclude_insolvency(&mut self, x: &[Q]) -> Result<()> {
        let d = &self.problem.domain;
        let p = poorest(d, x);
        let (base, _, _) = evaluate(d, &vec![Q::zero(); d.columns], &p)?;
        let loss: Vec<Q> = cash(d, &p).iter().map(Q::neg).collect();
        let mut den = PosMag::one();
        for v in loss.iter().chain([&base]) {
            if let Q::Of { size, .. } = v {
                den = den.mul(size.denom());
            }
        }
        self.solvency
            .push((loss, base.sub(&PosQ::unit_fraction(den).to_q())));
        Ok(())
    }
    /// Refine precisely the secant whose minimum still matters. If that world
    /// actually violates the master, return it as a new globally valid tangent.
    fn separate(
        &mut self,
        x: &[Q],
        lp: &SparseSolution,
        bound: &Q,
    ) -> Result<Option<(WorstCase, Q)>> {
        let d = &self.problem.domain;
        let n = d.columns;
        let y = &lp.primal[n..n + d.bounds.len()];
        let target = bound.sub(&q_dot(y, &d.bounds)?).sub(self.tolerance);
        let (low, high) = wealth_range(d, x);
        if !low.is_positive() {
            self.exclude_insolvency(x)?;
            return Ok(None);
        }
        let mut knots = if low == high {
            vec![low.clone(), low.add(&low)]
        } else {
            vec![low, high]
        };
        let mut segments = Vec::new();
        let mut dirty = vec![(knots[0].clone(), knots[1].clone())];
        loop {
            check_deadline()?;
            for (left, right) in dirty.drain(..) {
                let parts = verdict_to_result(secants(&[left.clone(), right.clone()], self.terms))?;
                let (a, b) = &parts[0];
                let (v, p) = separate::least(d, x, y, a, b, Some((self.hold, self.terms)))?;
                segments.push((v, p, left, right));
            }
            let i = segments
                .iter()
                .enumerate()
                .min_by(|(_, a), (_, b)| crate::qmath::q_cmp(&a.0, &b.0))
                .ok_or_else(|| invalid("empty secant partition"))?
                .0;
            let (value, point, left, right) = segments.swap_remove(i);
            if !q_lt(&value, &target) {
                knots.sort_by(crate::qmath::q_cmp);
                let dual = FactoredDual {
                    normalization: value,
                    rows: y.to_vec(),
                    breakpoints: knots,
                    log_terms: self.terms,
                };
                let gain = if x == self.hold {
                    Q::zero()
                } else {
                    verdict_to_result(same_law_lower(d, x, self.hold, &dual))?
                };
                let support = Support::from_master(&self.cuts, lp);
                if q_lt(bound, &gain) {
                    return Err(invalid("inverted relative portfolio bounds"));
                }
                return Ok(Some((
                    absolute(d, x, dual, support.points, support.masses)?,
                    gain,
                )));
            }
            let (wealth, _, rows) = evaluate(d, x, &point)?;
            let held = evaluate(d, self.hold, &point)?.0;
            let Opt::Some { value: baseline } = log_interval(&held, self.terms) else {
                return Err(invalid("nonpositive incumbent"));
            };
            let Opt::Some { value: log } = log_interval(&wealth, self.terms) else {
                return Err(invalid("invalid log"));
            };
            let normalization = bound.sub(&q_dot(y, &d.bounds)?);
            let halfway = normalization.sub(&q_div(self.tolerance, &Q::from_u64(2))?);
            if q_lt(
                &log.upper.sub(&baseline.lower).sub(&q_dot(&rows, y)?),
                &halfway,
            ) {
                let next = tangent(d, point, &wealth, self.terms, self.hold)?;
                // A rounded tangent has to cut off this vertex. Increase precision
                // if its excess is as large as the reduced-cost violation.
                if q_lt(
                    &next
                        .height
                        .add(&dot_neg_flow(&next.neg_flow_nz, x))
                        .sub(&q_dot(&rows, y)?),
                    &normalization,
                ) {
                    self.cuts.push(next);
                } else {
                    self.terms = self
                        .terms
                        .checked_mul(2)
                        .ok_or_else(|| invalid("log precision overflow"))?;
                }
                return Ok(None);
            }
            if !q_lt(&left, &wealth) || !q_lt(&wealth, &right) {
                // An enclosure, rather than a new world, is limiting the bound.
                self.terms = self
                    .terms
                    .checked_mul(2)
                    .ok_or_else(|| invalid("log precision overflow"))?;
                return Ok(None);
            }
            knots.push(wealth.clone());
            dirty.push((left, wealth.clone()));
            dirty.push((wealth, right));
        }
    }

    fn solve(&mut self, work: &mut Frontier, goal: Goal) -> Result<Allocation> {
        let Frontier { branches, visiting, root_upper, best, ceiling, basis, pending } = work;
        while *visiting || branches.advance() {
            *visiting = true;
            let node = &branches.node;
            loop {
                check_deadline()?;
                let (lp, bound) = if let Some(saved) = pending.take() {
                    saved
                } else {
                    // A deadline inside the master is a pivot boundary.
                    // The frontier keeps this node and identical cut prefix.
                    // Restarting from slacks can choose a different tied vertex.
                    let priced = self.master(node, basis)?;
                    self.rounds += 1;
                    let Some(answer) = priced else { break };
                    answer
                };
                if branches.pending() == 0 && root_upper.is_none() {
                    *root_upper = Some(bound.clone());
                }
                if best
                    .as_ref()
                    .is_some_and(|a| !q_lt(&a.gain.add(self.tolerance), &bound))
                {
                    if ceiling.is_none() {
                        if let Some(inc) = best.as_mut() {
                            if inc.rounds == 0 && inc.gain.is_zero() {
                                inc.prices = lp.dual[..self.problem.portfolio_b.len()]
                                    .iter()
                                    .map(Q::neg)
                                    .collect();
                            }
                        }
                    }
                    *ceiling = Some(match ceiling.take() {
                        Some(u) => u.max(&bound),
                        None => bound,
                    });
                    break;
                }
                let x: Vec<_> = node
                    .lower
                    .iter()
                    .zip(&lp.primal)
                    .map(|(a, b)| a.add(b))
                    .collect();
                if std::env::var_os("SEMARB_JOINT_PROFILE").is_some() {
                    let max = lp
                        .primal
                        .iter()
                        .map(|v| match v {
                            Q::Zero => 0,
                            Q::Of { size, .. } => size.denom().as_mag().limb_len(),
                        })
                        .max();
                    eprintln!(
                        "master: n={} round={} cuts={} terms={} pivots={} limbs={max:?} pending={}",
                        x.len(),
                        self.rounds,
                        self.cuts.len(),
                        self.terms,
                        lp.pivots,
                        branches.pending()
                    );
                }
                let before = self.solvency.len();
                let separated = match self.separate(&x, &lp, &bound) {
                    Ok(answer) => answer,
                    Err(reason) => {
                        *pending = Some((lp, bound));
                        return Err(reason);
                    }
                };
                let Some((worst, gain)) = separated else {
                    if self.solvency.len() != before {
                        *basis = Basis::default();
                    }
                    continue;
                };
                if let Some((j, lo)) = {
                    let mut pick: Option<(usize, Q, Q)> = None;
                    for (i, v) in x.iter().enumerate() {
                        let f = v.floored().floor.to_q();
                        if f == *v {
                            continue;
                        }
                        let frac = v.sub(&f);
                        let dist = frac.min(&Q::one().sub(&frac));
                        if pick
                            .as_ref()
                            .is_none_or(|(_, _, best_dist)| q_lt(best_dist, &dist))
                        {
                            pick = Some((i, f, dist));
                        }
                    }
                    pick.map(|(i, f, _)| (i, f))
                } {
                    // All executable alternatives are covered by exactly one child.
                    branches.push_lower(j, lo.add(&Q::one()));
                    branches.push_upper(j, lo);
                    break;
                }
                let p = self.problem;
                let primal = hold_point(p, &x)?;
                verdict_to_result(check_sparse_primal(&p.portfolio_a, &p.portfolio_b, &primal))?;
                *ceiling = Some(match ceiling.take() {
                    Some(u) => u.max(&bound),
                    None => bound.clone(),
                });
                // An integral leaf can have a looser certificate than the
                // incumbent even when its relaxation's upper bound is higher.
                if best.as_ref().is_some_and(|old| !q_lt(&old.gain, &gain)) {
                    break;
                }
                let prices = lp.dual[..p.portfolio_b.len()].iter().map(Q::neg).collect();
                let candidate = Allocation {
                    units: x,
                    worst,
                    gain,
                    upper: bound,
                    prices,
                    rounds: self.rounds,
                    generated: self.cuts.len(),
                };
                if goal == Goal::Publish && candidate.gain.is_positive() && branches.pending() != 0 {
                    return Ok(Allocation {
                        upper: root_upper.take().ok_or_else(|| invalid("missing root relaxation"))?,
                        ..candidate
                    });
                }
                *best = Some(candidate);
                break;
            }
            *visiting = false;
            *basis = Basis::default();
        }
        let mut result = best.take().ok_or_else(|| invalid("no solvent executable portfolio"))?;
        result.upper = ceiling.take().ok_or_else(|| invalid("empty portfolio search"))?;
        result.rounds = self.rounds;
        result.generated = self.cuts.len();
        Ok(result)
    }
}

/// The continuous primal suggests an executable point. Only the
/// checked LP objective bounds the face. Columns with nonpositive gradient
/// and strictly nonnegative portfolio coefficients are identically zero at
/// optimum (with nonnegative slack duals); projecting them out preserves the
/// exact primal, dual prices, and objective while collapsing wide books.
fn maximize(p: &FactoredProblem, gradient: &[Q], upper: &[Q]) -> Result<(Vec<Q>, Vec<Q>, Q)> {
    let d = &p.domain;
    let mut keep_col = vec![false; d.columns];
    for (j, g) in gradient.iter().enumerate() {
        if g.is_positive() {
            keep_col[j] = true;
        }
    }
    for e in &p.portfolio_a.coefficients {
        if e.column < d.columns && e.value.is_negative() {
            keep_col[e.column] = true;
        }
    }
    let cols = eliminate::Index::keep(&keep_col);
    let k = cols.old.len();
    if k == 0 && p.portfolio_b.iter().all(|b| !b.is_negative()) {
        return Ok((
            vec![Q::zero(); d.columns],
            vec![Q::zero(); p.portfolio_b.len()],
            Q::zero(),
        ));
    }
    let mut keep_row: Vec<bool> = p.portfolio_b.iter().map(Q::is_negative).collect();
    for e in &p.portfolio_a.coefficients {
        if e.column < d.columns && keep_col[e.column] {
            keep_row[e.row] = true;
        }
    }
    let rows = eliminate::Index::keep(&keep_row);
    let mut reduced = Rows {
        rhs: rows.old.iter().map(|&i| p.portfolio_b[i].clone()).collect(),
        ..Rows::default()
    };
    for e in &p.portfolio_a.coefficients {
        if e.column < d.columns && keep_col[e.column] {
            reduced.add(rows.new[e.row], cols.new[e.column], e.value.clone());
        }
    }
    for (i, &orig) in cols.old.iter().enumerate() {
        let row = reduced.push(upper[orig].clone());
        reduced.add(row, i, Q::one());
    }
    let cost: Vec<Q> = cols.old.iter().map(|&orig| gradient[orig].neg()).collect();
    let (matrix, b, cost) = reduced.standard(cost);
    let lp = match crate::sparse_portfolio::numerical::checked_face(&matrix, &b, &cost, k, false)? {
        Some(face) => face,
        None => {
            let frontier = funding::bounded(&matrix, &b, &cost)?;
            if std::env::var_os("SEMARB_JOINT_PROFILE").is_some() {
                eprintln!("tangent columns={k} rows={} frontier={}", matrix.rows, frontier.is_some());
            }
            match frontier {
                Some(face) => face,
                None => GrowingMaster::default().solve(&matrix, &b, &cost, k)?,
            }
        }
    };
    let mut proposal = vec![Q::zero(); d.columns];
    for (i, &orig) in cols.old.iter().enumerate() {
        proposal[orig] = lp.primal[i].floored().floor.to_q();
    }
    let mut prices = vec![Q::zero(); p.portfolio_b.len()];
    for (i, &orig) in rows.old.iter().enumerate() {
        prices[orig] = lp.dual[i].neg();
    }
    Ok((proposal, prices, lp.objective.neg()))
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Goal {
    /// Return at the requested primal-dual gap.
    CloseGap,
    /// Publish a checked executable improvement with the remaining upper bound.
    Publish,
}

/// Solve the fixed incumbent and the executable portfolio against the same family.
/// The shared cut pool carries both adverse laws and solvency exclusions across nodes.
pub fn allocate(
    problem: &FactoredProblem,
    hold: &[Q],
    upper: &[Q],
    tolerance: &Q,
    terms: u64,
    goal: Goal,
) -> Result<(WorstCase, Allocation)> {
    let d = &problem.domain;
    verdict_to_result(check_domain(d, hold))?;
    if upper.len() != d.columns
        || !tolerance.is_positive()
        || terms == 0
        || hold
            .iter()
            .zip(upper)
            .any(|(a, b)| q_lt(b, a) || a.floored().floor.to_q() != *a)
    {
        return Err(invalid("invalid integer portfolio or precision"));
    }
    let (incumbent, mut result) = optimize(problem, hold, upper, tolerance, terms, goal)?;
    if !result.gain.is_positive() {
        surplus::resolve(problem, hold, upper, &incumbent, &mut result)?;
    }
    Ok((incumbent, result))
}

fn optimize(
    problem: &FactoredProblem,
    hold: &[Q],
    upper: &[Q],
    tolerance: &Q,
    terms: u64,
    goal: Goal,
) -> Result<(WorstCase, Allocation)> {
    let d = &problem.domain;
    let (low, _) = wealth_range(d, hold);
    if !low.is_positive() {
        return Err(invalid("incumbent has nonpositive wealth"));
    }
    let held_primal = hold_point(problem, hold)?;
    verdict_to_result(check_sparse_primal(
        &problem.portfolio_a,
        &problem.portfolio_b,
        &held_primal,
    ))?;
    check_deadline()?;
    if let Some(result) = eliminate::reduce(problem, hold, upper, tolerance, terms, goal)? {
        return Ok(result);
    }
    components::solve_partitioned(problem, hold, upper, tolerance, terms, goal)
}

// The same residual problem can survive a change to projected markets.
// Its checked dual, joint scenarios and bound can then be lifted with
// today's extension. The caller still checks the restored full portfolio.
struct CertifiedMaster {
    problem: FactoredProblem,
    hold: Vec<Q>,
    upper: Vec<Q>,
    tolerance: Q,
    terms: u64,
    goal: Goal,
    answer: (WorstCase, Allocation),
}

// Refinement may run between successive publications, including while
// one of them is interrupted. Never let it evict publication state or
// substitute its answer (including round count) for a publication.
struct GoalState {
    paused: std::sync::Mutex<Option<Box<Paused>>>,
    certified: std::sync::Mutex<Option<std::sync::Arc<CertifiedMaster>>>,
}

impl GoalState {
    const fn new() -> Self {
        Self {
            paused: std::sync::Mutex::new(None),
            certified: std::sync::Mutex::new(None),
        }
    }
}

impl Goal {
    fn state(self) -> &'static GoalState {
        static PUBLICATION: GoalState = GoalState::new();
        static REFINEMENT: GoalState = GoalState::new();
        match self {
            Goal::Publish => &PUBLICATION,
            Goal::CloseGap => &REFINEMENT,
        }
    }
}

fn solve_master(
    problem: &FactoredProblem,
    hold: &[Q],
    upper: &[Q],
    tolerance: &Q,
    terms: u64,
    goal: Goal,
) -> Result<(WorstCase, Allocation)> {
    check_deadline()?;
    let previous = match goal.state().certified.try_lock() {
        Ok(saved) => saved.clone(),
        Err(_) => None,
    };
    let saved = previous.filter(|v| v.goal == goal && v.terms == terms && v.tolerance == *tolerance
        && v.hold == hold && v.upper == upper && v.problem.domain == problem.domain
        && v.problem.portfolio_a == problem.portfolio_a && v.problem.portfolio_b == problem.portfolio_b);
    if std::env::var_os("SEMARB_DESK_PROFILE").is_some() {
        eprintln!("master_certificate scopes={} reused={}", problem.domain.scopes.len(), saved.is_some());
    }
    if let Some(v) = saved {
        check_deadline()?;
        return Ok(v.answer.clone());
    }
    let answer = solve_fresh(problem, hold, upper, tolerance, terms, goal)?;
    let checked = std::sync::Arc::new(CertifiedMaster {
        problem: problem.clone(), hold: hold.to_vec(), upper: upper.to_vec(),
        tolerance: tolerance.clone(), terms, goal, answer: answer.clone(),
    });
    let _previous = match goal.state().certified.try_lock() {
        Ok(mut slot) => slot.replace(checked),
        Err(_) => None,
    };
    Ok(answer)
}

fn solve_component(
    problem: &FactoredProblem,
    hold: &[Q],
    upper: &[Q],
    tolerance: &Q,
    terms: u64,
    goal: Goal,
) -> Result<(WorstCase, Allocation)> {
    check_deadline()?;
    solve_fresh_mode(problem, hold, upper, tolerance, terms, goal, false)
}

fn solve_fresh(
    problem: &FactoredProblem,
    hold: &[Q],
    upper: &[Q],
    tolerance: &Q,
    terms: u64,
    goal: Goal,
) -> Result<(WorstCase, Allocation)> {
    solve_fresh_mode(problem, hold, upper, tolerance, terms, goal, true)
}

fn solve_fresh_mode(
    problem: &FactoredProblem,
    hold: &[Q],
    upper: &[Q],
    tolerance: &Q,
    terms: u64,
    goal: Goal,
    use_paused: bool,
) -> Result<(WorstCase, Allocation)> {
    solve_fresh_inner(problem, hold, upper, tolerance, terms, goal, use_paused, true)
}

/// Exact Jensen projection onto screened-active scopes when `hold` has constant wealth (`L == H`).
/// Every inactive component `C` has a feasible marginal law `mu_C` with `E_{mu_C}[cash_j] <= 0`
/// for all `j in C`, zero held risk, zero negative resource coefficients, and zero shared rows or
/// atoms with active scopes. By concavity of `log`, adding any `x_C >= 0` under `mu_act x mu_C`
/// can never increase `E[log W]`, so restricting `Search::solve` to active scopes and lifting the
/// exact kernel-verified result back onto the full domain is globally optimal.
#[allow(clippy::too_many_arguments)]
fn try_solve_screened_active(
    problem: &FactoredProblem,
    hold: &[Q],
    upper: &[Q],
    tolerance: &Q,
    terms: u64,
    goal: Goal,
    active: &[bool],
    parts: support::Screened,
) -> Result<Option<(WorstCase, Allocation)>> {
    let d = &problem.domain;
    if !active.iter().any(|&keep| !keep) || !active.iter().any(|&keep| keep) {
        return Ok(None);
    }
    let mut inactive_free = Q::zero();
    for (s, scope) in d.scopes.iter().enumerate() {
        if active[s] {
            continue;
        }
        if scope.base.iter().any(|b| *b != scope.base[0])
            || scope.continuation.iter().any(|q| !q.is_zero())
        {
            return Ok(None);
        }
        inactive_free = inactive_free.add(&scope.base[0]);
    }
    let scopes = eliminate::Index::keep(active);
    let mut col_mask = vec![false; d.columns];
    let mut row_mask = vec![false; d.bounds.len()];
    for &s in &scopes.old {
        for leg in &d.scopes[s].legs {
            col_mask[leg.column] = true;
        }
        for term in &d.scopes[s].terms {
            row_mask[term.row] = true;
        }
    }
    for atom in &d.atoms {
        if atom.tests.iter().any(|t| active[t.scope]) {
            row_mask[atom.row] = true;
        }
    }
    let mut res_mask = vec![false; problem.portfolio_b.len()];
    for e in &problem.portfolio_a.coefficients {
        if e.column < d.columns {
            if col_mask[e.column] {
                res_mask[e.row] = true;
            }
        } else if e.column != d.columns + e.row || e.value != Q::one() {
            return Ok(None);
        }
    }
    for (r, &kept) in res_mask.iter().enumerate() {
        if !kept && problem.portfolio_b[r].is_negative() {
            return Ok(None);
        }
    }
    let cols = eliminate::Index::keep(&col_mask);
    let laws = eliminate::Index::keep(&row_mask);
    let resources = eliminate::Index::keep(&res_mask);
    let n = cols.old.len();
    let count = resources.old.len();
    let mut local_scopes = scopes.select(&d.scopes);
    for scope in &mut local_scopes {
        for leg in &mut scope.legs {
            leg.column = cols.new[leg.column];
        }
        for term in &mut scope.terms {
            term.row = laws.new[term.row];
        }
    }
    let mut local_atoms: Vec<_> = d
        .atoms
        .iter()
        .filter(|a| row_mask[a.row])
        .cloned()
        .collect();
    for atom in &mut local_atoms {
        atom.row = laws.new[atom.row];
        for test in &mut atom.tests {
            if !active[test.scope] {
                return Ok(None);
            }
            test.scope = scopes.new[test.scope];
        }
    }
    let mut coefficients = Vec::new();
    for e in &problem.portfolio_a.coefficients {
        if !res_mask[e.row] {
            continue;
        }
        let row = resources.new[e.row];
        if e.column >= d.columns {
            coefficients.push(SparseCoefficient {
                row,
                column: n + row,
                value: Q::one(),
            });
        } else if col_mask[e.column] {
            coefficients.push(SparseCoefficient {
                row,
                column: cols.new[e.column],
                value: e.value.clone(),
            });
        }
    }
    let sub = FactoredProblem {
        domain: FactoredDomain {
            free_wealth: d.free_wealth.add(&inactive_free),
            columns: n,
            scopes: local_scopes,
            bounds: laws.select(&d.bounds),
            atoms: local_atoms,
        }
        .into(),
        portfolio_a: SparseMatrix {
            rows: count,
            columns: n + count,
            coefficients,
        }
        .into(),
        portfolio_b: resources
            .old
            .iter()
            .map(|&i| problem.portfolio_b[i].clone())
            .collect::<Vec<_>>()
            .into(),
    };
    let sub_hold = cols.select(hold);
    let sub_upper = cols.select(upper);
    let (_, mut local_alloc) =
        solve_fresh_inner(&sub, &sub_hold, &sub_upper, tolerance, terms, goal, false, false)?;
    let full_units = cols.restore(&local_alloc.units);
    let full_prices = resources.restore(&local_alloc.prices);
    let mut full_dual = local_alloc.worst.dual;
    full_dual.rows = laws.restore(&full_dual.rows);
    let full_law = support::restore(
        parts,
        scopes.old,
        Support {
            points: local_alloc.worst.support,
            masses: local_alloc.worst.law,
        },
    )?;
    let primal = hold_point(problem, &full_units)?;
    verdict_to_result(check_sparse_primal(
        &problem.portfolio_a,
        &problem.portfolio_b,
        &primal,
    ))?;
    let (low, high) = wealth_range(d, hold);
    let end = if low == high { low.add(&low) } else { high };
    let zero_dual = FactoredDual {
        normalization: Q::zero(),
        rows: vec![Q::zero(); d.bounds.len()],
        breakpoints: vec![low, end],
        log_terms: full_dual.log_terms,
    };
    let full_gain = if full_units == hold {
        Q::zero()
    } else {
        verdict_to_result(same_law_lower(d, &full_units, hold, &full_dual))?
    };
    let full_incumbent = absolute(
        d,
        hold,
        zero_dual,
        full_law.points.clone(),
        full_law.masses.clone(),
    )?;
    let full_worst = absolute(d, &full_units, full_dual, full_law.points, full_law.masses)?;
    local_alloc.units = full_units;
    local_alloc.prices = full_prices;
    local_alloc.gain = full_gain;
    local_alloc.worst = full_worst;
    Ok(Some((full_incumbent, local_alloc)))
}

#[allow(clippy::too_many_arguments)]
fn solve_fresh_inner(
    problem: &FactoredProblem,
    hold: &[Q],
    upper: &[Q],
    tolerance: &Q,
    terms: u64,
    goal: Goal,
    use_paused: bool,
    allow_screen_reduce: bool,
) -> Result<(WorstCase, Allocation)> {
    let d = &problem.domain;
    let (low, high) = wealth_range(d, hold);
    let paused = if use_paused {
        match goal.state().paused.try_lock() {
            Ok(mut slot) => slot.take(),
            Err(_) => None,
        }
    } else {
        None
    };
    let resume = paused.filter(|v| v.goal == goal && v.terms == terms && v.tolerance == *tolerance
        && v.hold == hold && v.upper == upper && v.problem.domain == problem.domain
        && v.problem.portfolio_a == problem.portfolio_a && v.problem.portfolio_b == problem.portfolio_b);
    let (mut search, mut frontier) = if let Some(saved) = resume {
        if std::env::var_os("SEMARB_DESK_PROFILE").is_some() {
            eprintln!("master_resume rounds={} cuts={} pending={}", saved.rounds, saved.cuts.len(), saved.frontier.branches.pending());
        }
        (Search {
            problem, hold, cuts: saved.cuts, solvency: saved.solvency, terms: saved.precision,
            tolerance, rounds: saved.rounds,
        }, saved.frontier)
    } else {
        let profile = std::env::var_os("SEMARB_DESK_PROFILE").is_some();
        let t0 = std::time::Instant::now();
        let adverse = match adverse_law(d, hold, upper, terms, (&low, &high)) {
            Ok(val) => val,
            Err(err) => {
                if profile {
                    eprintln!(
                        "master_stages outcome=err stage=adverse_law elapsed_s={:.3}",
                        t0.elapsed().as_secs_f64()
                    );
                }
                return Err(err);
            }
        };
        if let Some(worst) = adverse {
            if profile {
                eprintln!(
                    "master_stages outcome=adverse_law adverse_s={:.3}",
                    t0.elapsed().as_secs_f64()
                );
            }
            let result = Allocation {
                units: hold.to_vec(),
                gain: Q::zero(),
                upper: Q::zero(),
                prices: vec![Q::zero(); problem.portfolio_b.len()],
                rounds: 0,
                generated: worst.support.len(),
                worst: worst.clone(),
            };
            return Ok((worst, result));
        }
        let t_adverse = t0.elapsed().as_secs_f64();
        let mut cached_feasible: Option<Support> = None;
        let mut screened_active: Option<(Vec<bool>, support::Screened)> = None;
        let t_inc_start = std::time::Instant::now();
        // Run O(N) component-decomposed, persistently cached direction screening
        // FIRST on `Goal::Publish` (with `support::feasible` deferred lazily only
        // when a genuinely positive-growth direction is found), avoiding both an
        // uncached `support::feasible` pass on stationary cuts and the O(N^2) dense
        // `Chain::propose` allocation blowup across thousands of distinct probabilities.
        if goal == Goal::Publish && allow_screen_reduce {
            let inc = match direction::incumbent(
                problem,
                hold,
                upper,
                terms,
                &mut cached_feasible,
                &mut screened_active,
            ) {
                Ok(val) => val,
                Err(err) => {
                    if profile {
                        eprintln!(
                            "master_stages outcome=err stage=incumbent adverse_s={t_adverse:.3} incumbent_s={:.3}",
                            t_inc_start.elapsed().as_secs_f64()
                        );
                    }
                    return Err(err);
                }
            };
            if let Some(certified) = inc {
                if profile {
                    eprintln!(
                        "master_stages outcome=incumbent adverse_s={t_adverse:.3} incumbent_s={:.3}",
                        t_inc_start.elapsed().as_secs_f64()
                    );
                }
                return Ok(certified);
            }
            if low == high {
                if let Some((active, parts)) = screened_active.take() {
                    if let Some(certified) = try_solve_screened_active(
                        problem, hold, upper, tolerance, terms, goal, &active, parts,
                    )? {
                        if profile {
                            eprintln!(
                                "master_stages outcome=screened_search adverse_s={t_adverse:.3} total_s={:.3}",
                                t0.elapsed().as_secs_f64()
                            );
                        }
                        return Ok(certified);
                    }
                }
            }
        }
        let t_incumbent = t_inc_start.elapsed().as_secs_f64();
        let t_chain_start = std::time::Instant::now();
        if goal == Goal::CloseGap
            && low == high
            && d.scopes
                .iter()
                .all(|s| s.continuation.iter().all(Q::is_zero))
        {
            let proposed = match chain::Chain::propose(d) {
                Ok(val) => val,
                Err(err) => {
                    if profile {
                        eprintln!(
                            "master_stages outcome=err stage=chain adverse_s={t_adverse:.3} incumbent_s={t_incumbent:.3} chain_s={:.3}",
                            t_chain_start.elapsed().as_secs_f64()
                        );
                    }
                    return Err(err);
                }
            };
            if let Some(chain) = proposed {
                if let Some(certified) = chain.price_basis(problem, hold, upper, tolerance, terms)? {
                    if profile {
                        eprintln!(
                            "master_stages outcome=chain adverse_s={t_adverse:.3} incumbent_s={t_incumbent:.3} chain_s={:.3}",
                            t_chain_start.elapsed().as_secs_f64()
                        );
                    }
                    return Ok(certified);
                }
            }
        }
        let t_chain = t_chain_start.elapsed().as_secs_f64();
        let t_feas_start = std::time::Instant::now();
        let support = match cached_feasible {
            Some(saved) => saved,
            None => match support::feasible(d) {
                Ok(val) => val,
                Err(err) => {
                    if profile {
                        eprintln!(
                            "master_stages outcome=err stage=feasible adverse_s={t_adverse:.3} incumbent_s={t_incumbent:.3} chain_s={t_chain:.3} feasible_s={:.3}",
                            t_feas_start.elapsed().as_secs_f64()
                        );
                    }
                    return Err(err);
                }
            },
        };
        if profile {
            eprintln!(
                "master_stages outcome=search adverse_s={t_adverse:.3} incumbent_s={t_incumbent:.3} chain_s={t_chain:.3} feasible_s={:.3}",
                t_feas_start.elapsed().as_secs_f64()
            );
        }
        let end_hold = if low == high { low.add(&low) } else { high.clone() };
        let hold_dual = FactoredDual {
            normalization: Q::zero(),
            rows: vec![Q::zero(); d.bounds.len()],
            breakpoints: vec![low.clone(), end_hold],
            log_terms: terms,
        };
        let hold_worst = absolute(
            d,
            hold,
            hold_dual,
            support.points.clone(),
            support.masses.clone(),
        )?;
        let mut cuts = Vec::with_capacity(support.points.len());
        for point in support.points {
            let anchor = evaluate(d, hold, &point)?.0;
            cuts.push(tangent(d, point, &anchor, terms, hold)?);
        }
        let root = Node {
            lower: vec![Q::zero(); d.columns],
            upper: upper.iter().map(|v| v.floored().floor.to_q()).collect(),
        };
        let mut frontier = Frontier::new(root);
        // Seed `best` with the verified solvent `hold` incumbent (`gain = 0`) so branch-and-bound
        // immediately prunes every negative or sub-tolerance subtree (`bound <= tolerance`) in 1 LP
        // solve instead of exploring exponential fractional subtrees on small bankrolls.
        frontier.best = Some(Allocation {
            units: hold.to_vec(),
            gain: Q::zero(),
            upper: Q::zero(),
            prices: vec![Q::zero(); problem.portfolio_b.len()],
            rounds: 0,
            generated: cuts.len(),
            worst: hold_worst,
        });
        (Search {
            problem, hold, cuts, solvency: Vec::new(), terms, tolerance, rounds: 0,
        }, frontier)
    };
    let result = match search.solve(&mut frontier, goal) {
        Err(ProposerError::BudgetExceeded) => {
            if use_paused {
                let saved = Box::new(Paused {
                    problem: problem.clone(), hold: hold.to_vec(), upper: upper.to_vec(),
                    tolerance: tolerance.clone(), terms, goal, frontier, cuts: search.cuts,
                    solvency: search.solvency, precision: search.terms, rounds: search.rounds,
                });
                let _previous = match goal.state().paused.try_lock() {
                    Ok(mut slot) => slot.replace(saved),
                    Err(_) => None,
                };
            }
            return Err(ProposerError::BudgetExceeded);
        }
        result => result?,
    };
    let end = if low == high { low.add(&low) } else { high };
    let dual = FactoredDual {
        normalization: Q::zero(),
        rows: vec![Q::zero(); d.bounds.len()],
        breakpoints: vec![low, end],
        log_terms: search.terms,
    };
    let incumbent = absolute(
        d,
        hold,
        dual,
        result.worst.support.clone(),
        result.worst.law.clone(),
    )?;
    Ok((incumbent, result))
}
