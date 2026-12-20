//! Continuous maximin cash over one ordered measurement. The caller binds
//! the common fixing, unit, full set of ordinary and exceptional completions,
//! per-cut route identities and cost bounds. Neither an assertion of common
//! settlement nor an order, grid, contingent execution or funding certificate.
//!
//! Compress each strip to two jumps. At each consecutive admissible cell i,
//! impose 0 ≤ floor ≤ v_i ≤ v_{i-1} + jump_i · x. Thus v_i never overstates
//! net payout. Conversely any portfolio covering the floor admits its exact
//! prefix sums as v_i. Zero is feasible by holding. Payout matrix storage is
//! linear in cells + strips, even for overlapping, nested or disjoint bands.
mod grid;
pub use grid::{solve_grid, verify_grid, GridCover, Node};

use crate::qmath::{q_cmp, verdict_to_result, ProposerError};
use crate::sparse_portfolio::solve_with_slack_basis;
use exact::liquidity::{check_shared_liquidity, ResourceCapacity, RouteCapacity, RouteUse};
use exact::num::Q;
use exact::payout::{End, Interval};
use exact::sparse::{check_sparse_lp, SparseCoefficient, SparseMatrix};
use std::collections::BTreeMap;

type Result<T> = std::result::Result<T, ProposerError>;
type Row = BTreeMap<usize, Q>;
fn invalid(s: &str) -> ProposerError {
    ProposerError::InvalidInput(s.to_owned())
}

#[derive(Clone, PartialEq, Eq)]
pub struct Strip {
    pub interval: Interval,
    pub payout: Q,
}
#[derive(Clone, PartialEq, Eq)]
pub struct Leg {
    /// Caller-bound native order level and independent route within the cut.
    pub id: u64,
    pub route_id: u64,
    /// Signed upfront cash per route unit, negative for an all-in debit.
    pub cash: Q,
    /// Additive per-unit payouts, zero outside the union of strips.
    pub strips: Vec<Strip>,
}
#[derive(Clone, PartialEq, Eq)]
pub struct Limit {
    pub terms: Vec<(u64, Q)>,
    pub bound: Q,
}
#[derive(Clone, PartialEq, Eq)]
pub struct Problem {
    /// Union of admissible intervals, including any isolated atoms.
    pub domain: Vec<Interval>,
    pub legs: Vec<Leg>,
    pub resources: Vec<ResourceCapacity>,
    pub routes: Vec<RouteCapacity>,
    pub reserved: Vec<RouteUse>,
    /// Additional linear constraints on leg quantities (not on LP slacks).
    pub limits: Vec<Limit>,
    /// One complete payout vector per joint exception. Cash is added once.
    pub exceptions: Vec<Vec<(u64, Q)>>,
}
#[derive(Clone, PartialEq, Eq)]
pub struct Cover {
    pub quantities: BTreeMap<u64, Q>,
    pub cells: Vec<(Interval, Q)>,
    pub exceptional: Vec<Q>,
    pub lower: Q,
    pub upper: Q,
    pub primal: Vec<Q>,
    pub dual: Vec<Q>,
}

fn add(row: &mut Row, j: usize, value: Q) {
    let v = row.entry(j).or_insert_with(Q::zero);
    *v = v.add(&value);
    if v.is_zero() {
        row.remove(&j);
    }
}

// Even indices denote open intervals, odd indices denote the actual
// boundaries. Strict and non-strict predicates never share a point by fiat.
fn span(knots: &[Q], band: &Interval) -> Result<(usize, usize)> {
    let at = |q: &Q| {
        knots
            .binary_search_by(|x| q_cmp(x, q))
            .map(|i| 2 * i + 1)
            .map_err(|_| invalid("missing endpoint"))
    };
    let lo = match &band.low {
        End::Unbounded => 0,
        End::Closed { value } => at(value)?,
        End::Open { value } => at(value)? + 1,
    };
    let hi = match &band.high {
        End::Unbounded => 2 * knots.len() + 1,
        End::Closed { value } => at(value)? + 1,
        End::Open { value } => at(value)?,
    };
    if lo >= hi {
        return Err(invalid("empty or inverted interval"));
    }
    Ok((lo, hi))
}

fn partition(p: &Problem) -> Result<(Vec<Q>, Vec<usize>, Vec<Interval>)> {
    let mut knots = vec![];
    for band in p.domain.iter().chain(
        p.legs
            .iter()
            .flat_map(|l| l.strips.iter().map(|s| &s.interval)),
    ) {
        for end in [&band.low, &band.high] {
            if let End::Closed { value } | End::Open { value } = end {
                knots.push(value.clone());
            }
        }
    }
    knots.sort_by(q_cmp);
    knots.dedup();
    let n = 2 * knots.len() + 1;
    let mut starts = vec![0usize; n + 1];
    let mut stops = vec![0usize; n + 1];
    for band in &p.domain {
        let (lo, hi) = span(&knots, band)?;
        starts[lo] += 1;
        stops[hi] += 1;
    }
    let mut rank = vec![0; n + 1];
    let mut active = 0;
    let mut cells = vec![];
    for i in 0..n {
        active += starts[i];
        active -= stops[i];
        if active != 0 {
            let j = i / 2;
            let band = if i % 2 == 1 {
                let end = End::Closed {
                    value: knots[j].clone(),
                };
                Interval {
                    low: end.clone(),
                    high: end,
                }
            } else {
                let low = if j == 0 {
                    End::Unbounded
                } else {
                    End::Open {
                        value: knots[j - 1].clone(),
                    }
                };
                let high = if j == knots.len() {
                    End::Unbounded
                } else {
                    End::Open {
                        value: knots[j].clone(),
                    }
                };
                Interval { low, high }
            };
            cells.push(band);
        }
        rank[i + 1] = cells.len();
    }
    if cells.is_empty() {
        return Err(ProposerError::EmptyWorldSet);
    }
    Ok((knots, rank, cells))
}

/// Materialize gross *per-unit* ordinary grades only for the selected
/// roster. No netting, fees, sizing or alias inversion; restriction to the
/// supplied domain and endpoint semantics are identical to the sparse LP.
pub fn payout_rows(p: &Problem) -> Result<Vec<(Interval, Vec<Q>)>> {
    if p.legs.is_empty() {
        return Err(invalid("empty roster"));
    }
    let (knots, rank, cells) = partition(p)?;
    let mut ids = std::collections::BTreeSet::new();
    let mut out: Vec<_> = cells
        .into_iter()
        .map(|cell| (cell, vec![Q::zero(); p.legs.len()]))
        .collect();
    for (j, leg) in p.legs.iter().enumerate() {
        if !ids.insert(leg.id) {
            return Err(invalid("duplicate leg id"));
        }
        for strip in &leg.strips {
            let (start, end) = span(&knots, &strip.interval)?;
            for (_, values) in &mut out[rank[start]..rank[end]] {
                values[j] = values[j].add(&strip.payout);
            }
        }
    }
    Ok(out)
}

struct Program {
    a: SparseMatrix,
    b: Vec<Q>,
    c: Vec<Q>,
    native: usize,
    legs: usize,
    base_rows: usize,
    cells: Vec<Interval>,
    jumps: Vec<Row>,
    distinct_cells: Vec<(usize, Row)>,
    exceptions: Vec<Row>,
}

impl Program {
    fn build(p: &Problem) -> Result<Self> {
        if p.legs.is_empty() {
            return Err(invalid("empty roster"));
        }
        let inventory = verdict_to_result(check_shared_liquidity(
            &p.resources,
            &p.routes,
            &p.reserved,
            &[],
        ))?;
        let (knots, rank, cells) = partition(p)?;
        let mut jumps = vec![Row::new(); cells.len()];
        let mut ids = BTreeMap::new();
        let mut rows = vec![];
        let mut b = vec![];
        let mut resources = BTreeMap::new();
        let mut routes = BTreeMap::new();
        for (r, used) in p.resources.iter().zip(inventory.resource_used) {
            resources.insert(r.id, rows.len());
            rows.push(Row::new());
            b.push(r.capacity.sub(&used));
        }
        for (r, used) in p.routes.iter().zip(inventory.route_used) {
            routes.insert(r.id, (rows.len(), r));
            rows.push(Row::new());
            b.push(r.capacity.sub(&used));
        }
        for (j, leg) in p.legs.iter().enumerate() {
            if ids.insert(leg.id, j).is_some() {
                return Err(invalid("duplicate leg id"));
            }
            let &(i, route) = routes
                .get(&leg.route_id)
                .ok_or_else(|| invalid("foreign native route"))?;
            add(&mut rows[i], j, Q::one());
            let resource = *resources
                .get(&route.resource_id)
                .ok_or_else(|| invalid("foreign resource"))?;
            add(&mut rows[resource], j, route.units.clone());
            add(&mut jumps[0], j, leg.cash.clone());
            for strip in &leg.strips {
                let (start, end) = span(&knots, &strip.interval)?;
                let (l, r) = (rank[start], rank[end]);
                if l < r {
                    add(&mut jumps[l], j, strip.payout.clone());
                    if r < cells.len() {
                        add(&mut jumps[r], j, strip.payout.neg());
                    }
                }
            }
        }
        let by_id = |terms: &[(u64, Q)]| -> Result<Row> {
            let mut row = Row::new();
            for (id, q) in terms {
                let j = *ids.get(id).ok_or_else(|| invalid("foreign leg id"))?;
                if row.insert(j, q.clone()).is_some() {
                    return Err(invalid("repeated term"));
                }
            }
            Ok(row)
        };
        for l in &p.limits {
            if l.bound.is_negative() {
                return Err(invalid("holding violates supplied limit"));
            }
            rows.push(by_id(&l.terms)?);
            b.push(l.bound.clone());
        }
        let base_rows = rows.len();
        let floor = p.legs.len();
        let native = floor + 1 + cells.len();
        // Deduplicate ordinary cells by their cumulative net payoff vector (`jumps[i]` is empty on
        // the vast majority of cells, e.g. 4,160 of 4,179 cells on an 8-book / 29-level scope).
        let hash_row = |row: &Row| -> u64 {
            use std::hash::{DefaultHasher, Hash, Hasher};
            let mut h = DefaultHasher::new();
            row.len().hash(&mut h);
            for (&j, q) in row {
                j.hash(&mut h);
                match q {
                    Q::Zero => false.hash(&mut h),
                    Q::Of { sign, size } => {
                        true.hash(&mut h);
                        matches!(sign, exact::num::Sign::Pos).hash(&mut h);
                        for mag in [size.numer().as_mag(), size.denom().as_mag()] {
                            mag.limb_len().hash(&mut h);
                            for k in 0..mag.limb_len() {
                                mag.limb_at(k).hash(&mut h);
                            }
                        }
                    }
                }
            }
            h.finish()
        };
        let mut distinct_cells: Vec<(usize, Row)> = Vec::new();
        let mut seen_nets: std::collections::HashMap<u64, Vec<usize>> =
            std::collections::HashMap::new();
        let mut running_net = Row::new();
        for (i, jump) in jumps.iter().enumerate() {
            if i == 0 || !jump.is_empty() {
                for (&j, v) in jump {
                    add(&mut running_net, j, v.clone());
                }
                let fp = hash_row(&running_net);
                let bucket = seen_nets.entry(fp).or_default();
                if !bucket.iter().any(|&idx| distinct_cells[idx].1 == running_net) {
                    bucket.push(distinct_cells.len());
                    distinct_cells.push((i, running_net.clone()));
                }
            }
            let mut row: Row = jump.iter().map(|(&j, v)| (j, v.neg())).collect();
            let value = floor + 1 + i;
            row.insert(value, Q::one());
            if i > 0 {
                row.insert(value - 1, Q::one().neg());
            }
            rows.push(row);
            b.push(Q::zero());
            rows.push(Row::from([(floor, Q::one()), (value, Q::one().neg())]));
            b.push(Q::zero());
        }
        let mut exceptions = vec![];
        for scenario in &p.exceptions {
            let mut net = by_id(scenario)?;
            if net.len() != p.legs.len() {
                return Err(invalid("incomplete joint payout"));
            }
            for (j, l) in p.legs.iter().enumerate() {
                add(&mut net, j, l.cash.clone());
            }
            let mut row: Row = net.iter().map(|(&j, v)| (j, v.neg())).collect();
            row.insert(floor, Q::one());
            rows.push(row);
            b.push(Q::zero());
            exceptions.push(net);
        }
        let columns = native + rows.len();
        let mut c = vec![Q::zero(); columns];
        c[floor] = Q::one().neg();
        let mut coefficients = vec![];
        for (row, values) in rows.into_iter().enumerate() {
            for (column, value) in values {
                if !value.is_zero() {
                    coefficients.push(SparseCoefficient { row, column, value });
                }
            }
            coefficients.push(SparseCoefficient {
                row,
                column: native + row,
                value: Q::one(),
            });
        }
        let a = SparseMatrix {
            rows: b.len(),
            columns,
            coefficients,
        };
        Ok(Self {
            a,
            b,
            c,
            native,
            legs: p.legs.len(),
            base_rows,
            cells,
            jumps,
            distinct_cells,
            exceptions,
        })
    }

    /// Exact 0-pivot weak-duality certificate whenever any ordinary cell OR exception has
    /// non-positive net cash on every leg: sets `x = 0` and lifts unit dual weight `u = 1`
    /// onto that cell/exception so `check_sparse_lp` certifies `upper = lower = 0` in O(cells).
    pub(crate) fn zero_certificate(&self, extra_rows: usize, scaled: bool) -> Option<(Vec<Q>, Vec<Q>)> {
        let full_native = self.native + usize::from(scaled);
        let full_rows = self.a.rows + extra_rows + usize::from(scaled);
        let full_cols = full_native + full_rows;
        let make_primal = || {
            let mut primal = vec![Q::zero(); full_cols];
            if scaled {
                // `lambda = 0` leaves all `Ax - b*lambda <= 0` rows tight with slack 0 and `lambda <= 1` slack 1.
                primal[full_cols - 1] = Q::one();
            } else {
                primal[full_native..(full_native + self.base_rows)]
                    .clone_from_slice(&self.b[..self.base_rows]);
            }
            primal
        };
        if let Some((ex_idx, _)) = self
            .exceptions
            .iter()
            .enumerate()
            .find(|(_, net)| net.values().all(|v| !v.is_positive()))
        {
            let ex_row = self.base_rows + 2 * self.cells.len() + ex_idx;
            let mut dual = vec![Q::zero(); full_rows];
            dual[ex_row] = Q::one().neg();
            return Some((make_primal(), dual));
        }
        if let Some(&(rep_cell, _)) = self
            .distinct_cells
            .iter()
            .find(|(_, net)| net.values().all(|v| !v.is_positive()))
        {
            let mut dual = vec![Q::zero(); full_rows];
            let floor_row = self.base_rows + 2 * rep_cell + 1;
            dual[floor_row] = Q::one().neg();
            for i in 0..=rep_cell {
                dual[self.base_rows + 2 * i] = Q::one().neg();
            }
            return Some((make_primal(), dual));
        }
        None
    }

    /// Solve the compact cell-deduplicated LP (no `cells.len()`-deep telescoping variable chain!)
    /// and lift `(primal, dual)` in O(cells) via exact prefix/suffix telescoping sums directly onto
    /// the full `Program` / `Relaxation` LP for independent `#![no_std]` `check_sparse_lp` certification.
    pub(crate) fn solve_lifted(
        &self,
        cuts: &[(usize, Q, bool)],
        scaled: bool,
    ) -> Result<(Vec<Q>, Vec<Q>, Q)> {
        let floor = self.legs;
        let scale_col = floor + 1;
        let red_native = floor + 1 + usize::from(scaled);
        let k_distinct = self.distinct_cells.len();
        let n_exc = self.exceptions.len();
        let red_rows = self.base_rows + k_distinct + n_exc + cuts.len() + usize::from(scaled);
        let red_cols = red_native + red_rows;
        let mut coeffs: Vec<SparseCoefficient> = Vec::new();
        let mut push = |row: usize, column: usize, value: Q| {
            if !value.is_zero() {
                coeffs.push(SparseCoefficient { row, column, value });
            }
        };
        // Copy base resource / route / limit rows `0..self.base_rows`.
        for e in &self.a.coefficients {
            if e.row >= self.base_rows {
                continue;
            }
            if e.column < self.legs {
                push(e.row, e.column, e.value.clone());
            } else if e.column >= self.native {
                if scaled {
                    push(e.row, scale_col, self.b[e.row].neg());
                }
                push(e.row, red_native + e.row, Q::one());
            }
        }
        for (k, (_, net)) in self.distinct_cells.iter().enumerate() {
            let row = self.base_rows + k;
            for (&j, v) in net {
                push(row, j, v.neg());
            }
            push(row, floor, Q::one());
            push(row, red_native + row, Q::one());
        }
        for (e_idx, net) in self.exceptions.iter().enumerate() {
            let row = self.base_rows + k_distinct + e_idx;
            for (&j, v) in net {
                push(row, j, v.neg());
            }
            push(row, floor, Q::one());
            push(row, red_native + row, Q::one());
        }
        let cuts_start = self.base_rows + k_distinct + n_exc;
        for (idx, (j, at, lower)) in cuts.iter().enumerate() {
            let row = cuts_start + idx;
            if *lower {
                push(row, *j, Q::one().neg());
                if scaled {
                    push(row, scale_col, at.clone());
                }
            } else {
                push(row, *j, Q::one());
                if scaled {
                    push(row, scale_col, at.neg());
                }
            }
            push(row, red_native + row, Q::one());
        }
        let mut red_rhs = vec![Q::zero(); red_rows];
        if scaled {
            let lam_row = red_rows - 1;
            push(lam_row, scale_col, Q::one());
            push(lam_row, red_native + lam_row, Q::one());
            red_rhs[lam_row] = Q::one();
        } else {
            red_rhs[..self.base_rows].clone_from_slice(&self.b[..self.base_rows]);
            for (idx, (_, at, lower)) in cuts.iter().enumerate() {
                red_rhs[cuts_start + idx] = if *lower { at.neg() } else { at.clone() };
            }
        }
        let mut red_cost = vec![Q::zero(); red_cols];
        red_cost[floor] = Q::one().neg();
        let red_matrix = SparseMatrix {
            rows: red_rows,
            columns: red_cols,
            coefficients: coeffs,
        };
        let sol = solve_with_slack_basis(&red_matrix, &red_rhs, &red_cost, red_native)?;

        // Lift primal and dual onto the full `Program` / `Relaxation` dimensions in O(cells).
        let n_cells = self.cells.len();
        let full_native = self.native + usize::from(scaled);
        let full_rows = self.a.rows + cuts.len() + usize::from(scaled);
        let full_cols = full_native + full_rows;
        let mut primal = vec![Q::zero(); full_cols];
        primal[..=floor].clone_from_slice(&sol.primal[..=floor]);
        if scaled {
            primal[self.native] = sol.primal[scale_col].clone();
        }
        let floor_val = &sol.primal[floor];
        let mut running = Q::zero();
        for (i, jump) in self.jumps.iter().enumerate() {
            for (&j, v) in jump {
                if !sol.primal[j].is_zero() {
                    running = running.add(&v.mul(&sol.primal[j]));
                }
            }
            primal[floor + 1 + i] = running.clone();
            // `chain_row(i)` slack is identically 0; `floor_row(i)` slack is `running - floor`.
            let floor_row = self.base_rows + 2 * i + 1;
            primal[full_native + floor_row] = running.sub(floor_val);
        }
        primal[full_native..(full_native + self.base_rows)]
            .clone_from_slice(&sol.primal[red_native..(red_native + self.base_rows)]);
        let full_exc_start = self.base_rows + 2 * n_cells;
        primal[(full_native + full_exc_start)..(full_native + full_exc_start + n_exc)]
            .clone_from_slice(
                &sol.primal[(red_native + self.base_rows + k_distinct)
                    ..(red_native + self.base_rows + k_distinct + n_exc)],
            );
        let full_cuts_start = self.a.rows;
        primal[(full_native + full_cuts_start)..(full_native + full_cuts_start + cuts.len())]
            .clone_from_slice(
                &sol.primal[(red_native + cuts_start)..(red_native + cuts_start + cuts.len())],
            );
        if scaled {
            primal[full_cols - 1] = sol.primal[red_cols - 1].clone();
        }

        let mut dual = vec![Q::zero(); full_rows];
        dual[..self.base_rows].clone_from_slice(&sol.dual[..self.base_rows]);
        let mut cell_weight = vec![Q::zero(); n_cells];
        for (k, &(rep_cell, _)) in self.distinct_cells.iter().enumerate() {
            if !sol.dual[self.base_rows + k].is_zero() {
                cell_weight[rep_cell] = sol.dual[self.base_rows + k].neg();
            }
        }
        let mut suffix = Q::zero();
        for i in (0..n_cells).rev() {
            let u = &cell_weight[i];
            if !u.is_zero() {
                suffix = suffix.add(u);
                dual[self.base_rows + 2 * i + 1] = u.neg();
            }
            if !suffix.is_zero() {
                dual[self.base_rows + 2 * i] = suffix.neg();
            }
        }
        dual[full_exc_start..(full_exc_start + n_exc)]
            .clone_from_slice(&sol.dual[(self.base_rows + k_distinct)..(self.base_rows + k_distinct + n_exc)]);
        dual[full_cuts_start..(full_cuts_start + cuts.len())]
            .clone_from_slice(&sol.dual[cuts_start..(cuts_start + cuts.len())]);
        if scaled {
            dual[full_rows - 1] = sol.dual[red_rows - 1].clone();
        }
        Ok((primal, dual, sol.objective))
    }

    fn witness(&self, p: &Problem, x: Vec<Q>, y: Vec<Q>) -> Result<Cover> {
        let check = verdict_to_result(check_sparse_lp(&self.a, &self.b, &self.c, &x, &y))?;
        if !check.gap.is_zero() {
            return Err(invalid("nonzero interval-cover LP gap"));
        }
        let lower = check.primal_objective.neg();
        let upper = check.dual_objective.neg();
        let (quantities, cells, exceptional) = self.settle(p, &x, &lower)?;
        Ok(Cover {
            quantities,
            cells,
            exceptional,
            lower,
            upper,
            primal: x,
            dual: y,
        })
    }

    fn settle(&self, p: &Problem, x: &[Q], lower: &Q) -> Result<Settlement> {
        let mut quantities = BTreeMap::new();
        let mut uses = vec![];
        for (j, leg) in p.legs.iter().enumerate() {
            quantities.insert(leg.id, x[j].clone());
            uses.push(RouteUse {
                route_id: leg.route_id,
                quantity: x[j].clone(),
            });
        }
        verdict_to_result(check_shared_liquidity(
            &p.resources,
            &p.routes,
            &p.reserved,
            &uses,
        ))?;
        let dot = |r: &Row| {
            r.iter()
                .fold(Q::zero(), |sum, (&j, a)| sum.add(&a.mul(&x[j])))
        };
        let mut value = Q::zero();
        let mut cells = Vec::new();
        for (cell, jump) in self.cells.iter().zip(&self.jumps) {
            value = value.add(&dot(jump));
            cells.push((cell.clone(), value.clone()));
        }
        let exceptional: Vec<_> = self.exceptions.iter().map(dot).collect();
        if cells
            .iter()
            .map(|(_, q)| q)
            .chain(&exceptional)
            .min_by(|x, y| q_cmp(x, y))
            != Some(lower)
        {
            return Err(invalid("cash sweep differs from checked objective"));
        }
        Ok((quantities, cells, exceptional))
    }
}

type Settlement = (BTreeMap<u64, Q>, Vec<(Interval, Q)>, Vec<Q>);

/// Solve the full supplied roster. No independent-marginal or fill claim.
pub fn solve(p: &Problem) -> Result<Cover> {
    let lp = Program::build(p)?;
    if let Some((primal, dual)) = lp.zero_certificate(0, false) {
        if let Ok(cover) = lp.witness(p, primal, dual) {
            return Ok(cover);
        }
    }
    let (primal, dual, _) = lp.solve_lifted(&[], false)?;
    lp.witness(p, primal, dual)
}
/// Rebuild the matrix from current economics and rebind every output field.
pub fn verify(p: &Problem, c: &Cover) -> Result<()> {
    let lp = Program::build(p)?;
    if lp.witness(p, c.primal.clone(), c.dual.clone())? != *c {
        return Err(invalid("cover receipt mismatch"));
    }
    Ok(())
}
