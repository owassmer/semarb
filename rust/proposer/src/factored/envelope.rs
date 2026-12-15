//! Outer approximation of same-law log growth on its executable lattice.
//!
//! For a law satisfying E[A] >= b the adversary dual is max t + b·y,
//! t + A(w)·y <= log(W(x,w) / W(hold,w)), y >= 0. Optimize x and
//! y together. A tangent in one witnessed world relaxes that constraint;
//! its price in the LP dual is mass on that world. Secants and the kernel's
//! separation oracle certify a lower bound on *all* worlds. No component
//! mask, product of scopes, or coordinate-wise choice of a hostile law.

use super::{
    check_deadline, evaluate, hold_point, invalid, poorest, seed, FactoredProblem, WorstCase,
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

mod chain;
mod direction;
mod eliminate;
mod separate;
mod surplus;
pub use surplus::strict_entries;
#[cfg(test)]
mod tests;

type Result<T> = std::result::Result<T, ProposerError>;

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

#[derive(Clone)]
struct Node {
    lower: Vec<Q>,
    upper: Vec<Q>,
}

// A row is a bound on the common normalization minus its free offset.
struct Cut {
    world: FactoredPoint,
    activity: Vec<Q>,
    flow: Vec<Q>,
    height: Q,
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
    let grid = super::two_to(
        u32::try_from(terms)
            .map_err(|_| invalid("tangent precision"))?
            .checked_mul(2)
            .ok_or_else(|| invalid("tangent precision overflow"))?,
    );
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
    let height = value
        .upper
        .sub(&Q::one())
        .add(&q_div(&base, at)?)
        .sub(&baseline.lower);
    let flow = cash(d, &world)
        .iter()
        .map(|v| q_div(v, at))
        .collect::<Result<_>>()?;
    Ok(Cut {
        world,
        activity,
        flow,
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
        let mut shift = Q::zero();
        for cut in cuts {
            let i = if let Some(x) = x0 {
                self.push(cut.height.add(&q_dot(x, &cut.flow)?))
            } else {
                self.push(Q::zero())
            };
            shift = shift.min(&self.rhs[i]);
            for (j, a) in cut.flow.iter().take(n).enumerate() {
                self.add(i, j, a.neg());
            }
            for (j, a) in cut.activity.iter().enumerate() {
                self.add(i, n + j, a.clone());
            }
            self.add(i, t, Q::one());
            self.add(i, t + 1, Q::one().neg());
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

    fn minimize(mut self, mut cost: Vec<Q>, master: &mut GrowingMaster) -> Result<SparseSolution> {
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
        master.solve(&matrix, &self.rhs, &cost, native)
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
    let count = u64::try_from(points.len()).map_err(|_| invalid("support width"))?;
    let mass = Q::from_u64(count);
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

/// Minimize total row shortfall. Centering each column by its required
/// expectation moves b into the matrix. A row already satisfied at every
/// point in the current hull has optimal price zero; add it on violation.
/// Separation always runs on the original joint domain.
fn initial_support(
    d: &FactoredDomain,
    terms: u64,
    hold: &[Q],
    contact: FactoredPoint,
) -> Result<(Vec<Cut>, Support)> {
    let (held, _, activity) = evaluate(d, hold, &contact)?;
    let mut cuts = vec![tangent(d, contact.clone(), &held, terms, hold)?];
    if activity.iter().zip(&d.bounds).all(|(a, b)| !q_lt(a, b)) {
        return Ok((
            cuts,
            Support {
                points: vec![contact],
                masses: vec![Q::one()],
            },
        ));
    }
    let mut flat = d.clone();
    for s in &mut flat.scopes {
        s.continuation.fill(Q::zero());
    }
    let zero = vec![Q::zero(); d.columns];
    let mut active = Vec::new();
    let mut included = vec![false; d.bounds.len()];
    loop {
        check_deadline()?;
        let last = cuts.last().ok_or_else(|| invalid("empty phase one"))?;
        for (r, (a, b)) in last.activity.iter().zip(&d.bounds).enumerate() {
            if !included[r] && q_lt(a, b) {
                active.push(r);
                included[r] = true;
            }
        }
        let mut rows = Rows::default();
        let t = active.len();
        for j in 0..t {
            let i = rows.push(Q::one());
            rows.add(i, j, Q::one());
        }
        for cut in &cuts {
            let i = rows.push(Q::zero());
            for (j, &r) in active.iter().enumerate() {
                rows.add(i, j, cut.activity[r].sub(&d.bounds[r]));
            }
            rows.add(i, t, Q::one());
            rows.add(i, t + 1, Q::one().neg());
        }
        let mut cost = vec![Q::zero(); t];
        cost.extend([Q::one().neg(), Q::one()]);
        let lp = rows.minimize(cost, &mut GrowingMaster::default())?;
        let shortfall = lp.objective.neg();
        if std::env::var_os("SEMARB_JOINT_PROFILE").is_some() {
            eprintln!(
                "support: n={} active={t} rows={} pivots={} cuts={}",
                d.columns,
                d.bounds.len(),
                lp.pivots,
                cuts.len()
            );
        }
        if shortfall.is_zero() {
            let support = Support::from_master(&cuts, &lp);
            return Ok((cuts, support));
        }
        let mut y = vec![Q::zero(); d.bounds.len()];
        for (&r, price) in active.iter().zip(&lp.primal) {
            y[r] = price.clone();
        }
        let (least, mut p) = price(&flat, &zero, &y, &Q::zero(), &Q::zero())?;
        // At zero prices whole sets of simultaneous contacts tie. Retain
        // the initial contacts on every bit absent from the separating
        // objective. Otherwise a new settlement point gratuitously
        // violates all unrelated execution floors.
        for (s, scope) in d.scopes.iter().enumerate() {
            let mut priced = vec![false; scope.legs.len()];
            for term in &scope.terms {
                if term.world == p.worlds[s] && !y[term.row].is_zero() {
                    for &leg in &term.legs {
                        priced[leg] = true;
                    }
                }
            }
            for (i, bound) in priced.into_iter().enumerate() {
                if !bound {
                    p.fills[s][i] = contact.fills[s][i];
                }
            }
        }
        if !q_lt(&least.add(&q_dot(&y, &d.bounds)?), &shortfall) {
            return Err(invalid("no joint law satisfies the credal rows"));
        }
        let anchor = evaluate(d, hold, &p)?.0;
        cuts.push(tangent(d, p, &anchor, terms, hold)?);
    }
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
            rhs: p.portfolio_b.clone(),
            ..Rows::default()
        };
        for e in &p.portfolio_a.coefficients {
            if e.column < n {
                if e.value.is_negative() {
                    return Err(invalid("reservation row has negative resource use"));
                }
                rows.rhs[e.row] = rows.rhs[e.row].sub(&e.value.mul(&node.lower[e.column]));
                rows.add(e.row, e.column, e.value.clone());
            }
        }
        for (j, (lo, hi)) in node.lower.iter().zip(&node.upper).enumerate() {
            let i = rows.push(hi.sub(lo));
            rows.add(i, j, Q::one());
        }
        for (loss, budget) in &self.solvency {
            let i = rows.push(budget.sub(&q_dot(loss, &node.lower)?));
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
                        .add(&q_dot(&next.flow, x)?)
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

    fn solve(&mut self, root: Node) -> Result<Allocation> {
        let mut pending = vec![root];
        let mut best: Option<Allocation> = None;
        let mut ceiling: Option<Q> = None;
        while let Some(node) = pending.pop() {
            let mut basis = Basis::default();
            loop {
                check_deadline()?;
                self.rounds += 1;
                let Some((lp, bound)) = self.master(&node, &mut basis)? else {
                    break;
                };
                if best
                    .as_ref()
                    .is_some_and(|a| !q_lt(&a.gain.add(self.tolerance), &bound))
                {
                    ceiling = Some(match ceiling {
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
                        pending.len()
                    );
                }
                let before = self.solvency.len();
                let Some((worst, gain)) = self.separate(&x, &lp, &bound)? else {
                    if self.solvency.len() != before {
                        basis = Basis::default();
                    }
                    continue;
                };
                if let Some((j, lo)) = x.iter().enumerate().find_map(|(i, v)| {
                    let f = v.floored().floor.to_q();
                    (f != *v).then_some((i, f))
                }) {
                    // All executable alternatives are covered by exactly one child.
                    let mut above = node.clone();
                    above.lower[j] = lo.add(&Q::one());
                    pending.push(above);
                    let mut below = node.clone();
                    below.upper[j] = lo;
                    pending.push(below);
                    break;
                }
                let p = self.problem;
                let primal = hold_point(p, &x)?;
                verdict_to_result(check_sparse_primal(&p.portfolio_a, &p.portfolio_b, &primal))?;
                ceiling = Some(match ceiling {
                    Some(u) => u.max(&bound),
                    None => bound.clone(),
                });
                // An integral leaf can have a looser certificate than the
                // incumbent even when its relaxation's upper bound is higher.
                if best.as_ref().is_some_and(|old| !q_lt(&old.gain, &gain)) {
                    break;
                }
                let prices = lp.dual[..p.portfolio_b.len()].iter().map(Q::neg).collect();
                best = Some(Allocation {
                    units: x,
                    worst,
                    gain,
                    upper: bound,
                    prices,
                    rounds: self.rounds,
                    generated: self.cuts.len(),
                });
                break;
            }
        }
        let mut result = best.ok_or_else(|| invalid("no solvent executable portfolio"))?;
        result.upper = ceiling.ok_or_else(|| invalid("empty portfolio search"))?;
        result.rounds = self.rounds;
        result.generated = self.cuts.len();
        Ok(result)
    }
}

/// The continuous primal suggests an executable point. Only the
/// checked LP objective bounds the face.
fn maximize(p: &FactoredProblem, gradient: &[Q], upper: &[Q]) -> Result<(Vec<Q>, Vec<Q>, Q)> {
    let d = &p.domain;
    let mut matrix = p.portfolio_a.clone();
    let mut b = p.portfolio_b.clone();
    for (column, limit) in upper.iter().enumerate() {
        let row = b.len();
        b.push(limit.clone());
        matrix.coefficients.push(SparseCoefficient {
            row,
            column,
            value: Q::one(),
        });
        matrix.coefficients.push(SparseCoefficient {
            row,
            column: d.columns + row,
            value: Q::one(),
        });
    }
    matrix.rows = b.len();
    matrix.columns = d.columns + matrix.rows;
    let mut cost: Vec<Q> = gradient.iter().map(Q::neg).collect();
    cost.resize(matrix.columns, Q::zero());
    let lp = GrowingMaster::default().solve(&matrix, &b, &cost, d.columns)?;
    let proposal = lp.primal[..d.columns]
        .iter()
        .map(|q| q.floored().floor.to_q())
        .collect();
    let prices = lp.dual[..p.portfolio_b.len()].iter().map(Q::neg).collect();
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
    solve_master(problem, hold, upper, tolerance, terms, goal)
}

fn solve_master(
    problem: &FactoredProblem,
    hold: &[Q],
    upper: &[Q],
    tolerance: &Q,
    terms: u64,
    goal: Goal,
) -> Result<(WorstCase, Allocation)> {
    let d = &problem.domain;
    let (low, high) = wealth_range(d, hold);
    if let Some(worst) = adverse_law(d, hold, upper, terms, (&low, &high))? {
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
    if low == high
        && d.scopes
            .iter()
            .all(|s| s.continuation.iter().all(Q::is_zero))
    {
        if let Some(chain) = chain::Chain::propose(d) {
            if let Some(certified) = chain.price_basis(problem, hold, upper, tolerance, terms)? {
                return Ok(certified);
            }
        }
    }
    let (cuts, support) = initial_support(d, terms, hold, direction::contact(d))?;
    if goal == Goal::Publish {
        if let Some(certified) = direction::incumbent(problem, hold, upper, terms, &support)? {
            return Ok(certified);
        }
    }
    let mut search = Search {
        problem,
        hold,
        cuts,
        solvency: Vec::new(),
        terms,
        tolerance,
        rounds: 0,
    };
    let result = search.solve(Node {
        lower: vec![Q::zero(); d.columns],
        upper: upper.iter().map(|v| v.floored().floor.to_q()).collect(),
    })?;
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
