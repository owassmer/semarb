//! The portfolio of greatest worst-case expected log growth over the joint worlds of several
//! scopes, found by generating joint worlds and certified by `exact::factored`.
//!
//! The joint worlds are the product of the scopes' worlds and their legs' fill bits, so they are
//! never listed. Two problems are solved over the worlds generated so far:
//! - the master, `exact::sparse`'s joint growth problem with those worlds as its outcomes, whose
//!   search (`sparse_portfolio::propose_joint_portfolio`) proposes a portfolio;
//! - the adversary at that portfolio: the least expected value of the logarithm's secant minorant
//!   over the laws of the credal family on those worlds, an exact linear program.
//!
//! The adversary's duals are priced against every joint world one scope at a time
//! (`exact::factored::scope_minimum`, on every secant). A joint world whose reduced cost is
//! negative joins the generated worlds and the adversary is solved again. When none remains,
//! the duals are a lower certificate over every joint world (`check_factored_lower`), and the
//! adversary's law is checked to lie in the family (`check_factored_upper`). A proposed
//! portfolio that leaves some joint world with no wealth brings that world in as a hard-solvency
//! outcome of the master. When an adversary adds no world, the master has seen every world its
//! portfolio's worst case rests on, and the search ends. Every step is finite: there are finitely
//! many joint worlds.

mod bounds;
pub use bounds::Bounds;
pub mod envelope;

use exact::factored::{
    check_factored_lower, check_factored_upper, point_value, secants, wealth_range,
    CheckedFactored, FactoredDomain, FactoredDual, FactoredPoint,
};
use exact::growth_certificate::ProjectedCredalDomain;
use exact::num::{PosMag, PosQ, Q};
use exact::opt::Opt;
use exact::sparse::{SparseGrowthProblem, SparseMatrix};

use std::cell::{Cell, RefCell};
use std::sync::{
    atomic::{AtomicBool, Ordering},
    Arc,
};
use std::time::Instant;

use crate::qmath::{q_floor_on_grid, q_lt, verdict_to_result, ProposerError};
use crate::simplex::{solve_standard_form, verify_lp_solution, LpSolution, StandardFormLp};
use crate::sparse_portfolio::{propose_joint_portfolio, JointPortfolioProposal};

thread_local! {
    static SEARCH_DEADLINE: Cell<Option<Instant>> = const { Cell::new(None) };
    static SEARCH_INTERRUPT: RefCell<Option<Arc<AtomicBool>>> = const { RefCell::new(None) };
    static SEARCH_WAVE_DEADLINE: RefCell<Option<Arc<std::sync::OnceLock<Instant>>>> =
        const { RefCell::new(None) };
}

struct DeadlineGuard {
    previous: Option<Instant>,
}

impl Drop for DeadlineGuard {
    fn drop(&mut self) {
        SEARCH_DEADLINE.with(|slot| slot.set(self.previous));
    }
}

struct InterruptGuard {
    previous: Option<Arc<AtomicBool>>,
}

impl Drop for InterruptGuard {
    fn drop(&mut self) {
        SEARCH_INTERRUPT.with(|slot| *slot.borrow_mut() = self.previous.take());
    }
}

/// Run `f` under an optional hard wall-clock search deadline checked across simplex pivots,
/// cutting-plane iterations, and factored world-generation loops. Returns `ProposerError::BudgetExceeded`
/// as soon as `Instant::now() >= deadline`, leaving all solver semantics untouched when `None` or
/// before the deadline expires.
pub fn with_deadline<T>(deadline: Option<Instant>, f: impl FnOnce() -> T) -> T {
    let previous = SEARCH_DEADLINE.with(|slot| slot.replace(deadline));
    let _guard = DeadlineGuard { previous };
    f()
}

/// Run `f` under an optional cooperative interrupt flag checked alongside [`with_deadline`].
/// Setting the flag returns `ProposerError::BudgetExceeded` cleanly at the next check point.
pub fn with_interrupt<T>(interrupt: Option<Arc<AtomicBool>>, f: impl FnOnce() -> T) -> T {
    let previous = SEARCH_INTERRUPT.with(|slot| slot.replace(interrupt));
    let _guard = InterruptGuard { previous };
    f()
}

struct WaveDeadlineGuard {
    previous: Option<Arc<std::sync::OnceLock<Instant>>>,
}

impl Drop for WaveDeadlineGuard {
    fn drop(&mut self) {
        SEARCH_WAVE_DEADLINE.with(|slot| *slot.borrow_mut() = self.previous.take());
    }
}

/// Run `f` under an optional shared fast-wave cutoff populated once the first disjoint winner
/// closes on live `Goal::Publish`, so multi-second straggler components yield cleanly without
/// blocking fast winners or altering untimed deterministic replay.
pub(crate) fn with_wave_deadline<T>(
    deadline: Option<Arc<std::sync::OnceLock<Instant>>>,
    f: impl FnOnce() -> T,
) -> T {
    let previous = SEARCH_WAVE_DEADLINE.with(|slot| slot.replace(deadline));
    let _guard = WaveDeadlineGuard { previous };
    f()
}

/// Check the current thread's active wall-clock search deadline and cooperative interrupt flag.
pub(crate) fn check_deadline() -> Result<(), ProposerError> {
    if SEARCH_DEADLINE.with(|slot| slot.get().is_some_and(|d| Instant::now() >= d)) {
        return Err(ProposerError::BudgetExceeded);
    }
    if SEARCH_WAVE_DEADLINE.with(|slot| {
        slot.borrow()
            .as_ref()
            .and_then(|cell| cell.get())
            .is_some_and(|&d| Instant::now() >= d)
    }) {
        return Err(ProposerError::BudgetExceeded);
    }
    if SEARCH_INTERRUPT.with(|slot| {
        slot.borrow()
            .as_ref()
            .is_some_and(|flag| flag.load(Ordering::Relaxed))
    }) {
        return Err(ProposerError::BudgetExceeded);
    }
    Ok(())
}

/// Read the current thread's search deadline so scoped worker threads inherit the exact budget.
pub(crate) fn current_deadline() -> Option<Instant> {
    SEARCH_DEADLINE.with(Cell::get)
}

/// Read the current thread's cooperative interrupt flag so scoped worker threads inherit it.
pub(crate) fn current_interrupt() -> Option<Arc<AtomicBool>> {
    SEARCH_INTERRUPT.with(|slot| slot.borrow().clone())
}

/// Read the current thread's fast-wave cutoff so nested worker tasks inherit it cleanly.
pub(crate) fn current_wave_deadline() -> Option<Arc<std::sync::OnceLock<Instant>>> {
    SEARCH_WAVE_DEADLINE.with(|slot| slot.borrow().clone())
}

/// Available worker threads for deterministic parallel component and block solves.
pub(crate) fn worker_threads() -> usize {
    match std::thread::available_parallelism() {
        Ok(n) => n.get(),
        Err(_) => 1,
    }
}

fn invalid(message: &str) -> ProposerError {
    ProposerError::InvalidInput(message.to_owned())
}

/// A factored decision problem: the joint worlds and credal family, and the portfolio rows
/// (pool budgets, capacities, shared depth) over the domain's columns followed by one identity
/// slack per row, as `sparse_portfolio` takes them.
#[derive(Clone)]
pub struct FactoredProblem {
    pub domain: Arc<FactoredDomain>,
    pub portfolio_a: std::sync::Arc<SparseMatrix>,
    pub portfolio_b: Bounds,
}

/// The adversary's answer at one portfolio: a certified lower bound with its dual, and a law of
/// the family whose expected value encloses the least from above.
#[derive(Clone)]
pub struct WorstCase {
    pub lower: CheckedFactored,
    pub dual: FactoredDual,
    pub support: Vec<FactoredPoint>,
    pub law: Vec<Q>,
    pub upper: Q,
}

/// The portfolio the search ends on, its worst case, and the worlds generated for it.
#[derive(Clone)]
pub struct FactoredSolution {
    /// Quantities of the domain's columns (slacks excluded).
    pub candidate: Vec<Q>,
    pub worst: WorstCase,
    pub proposal: JointPortfolioProposal,
    pub generated: Vec<FactoredPoint>,
    pub rounds: usize,
}

fn two_to(power: u32) -> PosMag {
    let two = PosMag::from_u64(2).expect("two is positive");
    let mut value = PosMag::one();
    let mut k = 0u32;
    while k < power {
        value = value.mul(&two);
        k += 1;
    }
    value
}

/// Breakpoints on a dyadic grid from at most `low` to at least `high`, each step at most
/// `2^-refinement` of the breakpoint it leaves, so the secants through them stay within about
/// `2^(-2·refinement) / 8` of the logarithm, apart from its enclosure's width.
pub fn breakpoints(low: &Q, high: &Q, refinement: u32) -> Result<Vec<Q>, ProposerError> {
    if !low.is_positive() || q_lt(high, low) {
        return Err(invalid("breakpoints need 0 < low <= high"));
    }
    let step = Q::one().over(exact::num::Sign::Pos, &PosQ::whole(two_to(refinement)));
    // A grid fine enough that a step from the least breakpoint is at least one grid unit.
    let mut power = refinement;
    let floor = low.mul(&step);
    loop {
        let unit = Q::one().over(exact::num::Sign::Pos, &PosQ::whole(two_to(power)));
        if !q_lt(&floor, &unit.add(&unit)) {
            break;
        }
        power = power
            .checked_add(1)
            .ok_or_else(|| invalid("breakpoint grid overflow"))?;
    }
    let grid = two_to(power);
    let mut points = vec![q_floor_on_grid(low, &grid)];
    loop {
        let last = points.last().expect("a first breakpoint").clone();
        if !q_lt(&last, high) {
            break;
        }
        let next = last.add(&q_floor_on_grid(&last.mul(&step), &grid));
        points.push(next);
    }
    if points.len() == 1 {
        let only = points[0].clone();
        let unit = Q::one().over(exact::num::Sign::Pos, &PosQ::whole(grid));
        points.push(only.add(&unit));
    }
    Ok(points)
}

/// The joint world each scope's first world and no fills make.
fn seed(domain: &FactoredDomain) -> FactoredPoint {
    FactoredPoint {
        worlds: domain.scopes.iter().map(|_| 0).collect(),
        fills: domain
            .scopes
            .iter()
            .map(|s| vec![false; s.legs.len()])
            .collect(),
    }
}

/// The joint world of least wealth at `candidate`: each scope at its poorest world, every leg
/// that loses there filled.
fn poorest(domain: &FactoredDomain, candidate: &[Q]) -> FactoredPoint {
    let mut worlds = Vec::with_capacity(domain.scopes.len());
    let mut fills = Vec::with_capacity(domain.scopes.len());
    for scope in &domain.scopes {
        let mut best: Option<(Q, usize, Vec<bool>)> = None;
        for w in 0..scope.worlds {
            let mut wealth = scope.base[w].clone();
            let mut bits = Vec::with_capacity(scope.legs.len());
            for leg in &scope.legs {
                let amount = candidate[leg.column].mul(&leg.cash[w]);
                let loses = amount.is_negative();
                if loses {
                    wealth = wealth.add(&amount);
                }
                bits.push(loses);
            }
            if best.as_ref().is_none_or(|(b, _, _)| q_lt(&wealth, b)) {
                best = Some((wealth, w, bits));
            }
        }
        let (_, w, bits) = best.expect("a scope has a world");
        worlds.push(w);
        fills.push(bits);
    }
    FactoredPoint { worlds, fills }
}

fn evaluate(
    domain: &FactoredDomain,
    candidate: &[Q],
    point: &FactoredPoint,
) -> Result<(Q, Q, Vec<Q>), ProposerError> {
    match point_value(domain, candidate, point) {
        Opt::Some { value } => Ok(value),
        Opt::None => Err(invalid("a generated point does not fit the domain")),
    }
}

/// `min_k (a_k + b_k·W) + continuation` at one joint world.
fn minorant_value(pieces: &[(Q, Q)], wealth: &Q, continuation: &Q) -> Q {
    let mut least: Option<Q> = None;
    for (a, b) in pieces {
        let value = a.add(&b.mul(wealth));
        least = Some(match least {
            None => value,
            Some(l) => l.min(&value),
        });
    }
    least.expect("a secant").add(continuation)
}

/// The adversary's linear program on `support`: variables `P_j` then one surplus per credal row;
/// rows normalization then one per credal row; costs `values` on `P`.
fn adversary_lp(
    rows: &[Vec<Q>],
    bounds: &[Q],
    values: &[Q],
    artificial: bool,
) -> Result<StandardFormLp, ProposerError> {
    let n = values.len();
    let r = bounds.len();
    let width = n + r + if artificial { r } else { 0 };
    let mut a = Vec::with_capacity(r + 1);
    let mut normalization = vec![Q::zero(); width];
    for cell in normalization.iter_mut().take(n) {
        *cell = Q::one();
    }
    a.push(normalization);
    for i in 0..r {
        let mut row = vec![Q::zero(); width];
        for (j, activity) in rows.iter().enumerate() {
            row[j] = activity[i].clone();
        }
        row[n + i] = Q::one().neg();
        if artificial {
            row[n + r + i] = Q::one();
        }
        a.push(row);
    }
    let mut b = Vec::with_capacity(r + 1);
    b.push(Q::one());
    b.extend(bounds.iter().cloned());
    let mut c = vec![Q::zero(); width];
    if artificial {
        for cell in c.iter_mut().skip(n + r) {
            *cell = Q::one();
        }
    } else {
        for (cell, value) in c.iter_mut().zip(values) {
            *cell = value.clone();
        }
    }
    StandardFormLp::build(a, b, c)
}

fn solved(lp: &StandardFormLp) -> Result<(Vec<Q>, Vec<Q>, Q), ProposerError> {
    let solution = solve_standard_form(lp)?;
    verify_lp_solution(lp, &solution)?;
    match solution {
        LpSolution::Optimal {
            primal,
            dual,
            objective,
            ..
        } => Ok((primal, dual, objective)),
        LpSolution::Infeasible { .. } => Err(invalid("the adversary's program is infeasible")),
        LpSolution::Unbounded { .. } => Err(invalid("the adversary's program is unbounded")),
    }
}

/// Generate joint worlds until some law of the family lies on `support`. The phase-one program
/// minimizes the rows' shortfall; a joint world whose shortfall reduced cost is negative is
/// found one scope at a time on the slope-zero secant with no continuation.
fn make_feasible(
    domain: &FactoredDomain,
    candidate: &[Q],
    support: &mut Vec<FactoredPoint>,
) -> Result<(), ProposerError> {
    if domain.bounds.is_empty() {
        return Ok(());
    }
    let mut flat = domain.clone();
    for scope in &mut flat.scopes {
        for c in &mut scope.continuation {
            *c = Q::zero();
        }
    }
    loop {
        check_deadline()?;
        let rows = support
            .iter()
            .map(|p| evaluate(domain, candidate, p).map(|(_, _, rows)| rows))
            .collect::<Result<Vec<_>, _>>()?;
        let lp = adversary_lp(&rows, &domain.bounds, &vec![Q::zero(); support.len()], true)?;
        let (_, dual, objective) = solved(&lp)?;
        if objective.is_zero() {
            return Ok(());
        }
        let y0 = dual[0].clone();
        let duals = dual[1..].to_vec();
        let (total,point) = envelope::price(&flat,candidate,&duals,&Q::zero(),&Q::zero())?;
        if !q_lt(&total, &y0) || support.contains(&point) {
            return Err(invalid(
                "the credal family is empty: no law over the joint worlds meets every row",
            ));
        }
        support.push(point);
    }
}

/// The adversary at `candidate`: generate joint worlds from `seed_support` until the restricted
/// duals hold at every joint world, then certify. Returns the worst case and every generated
/// world (the seed's included).
pub fn worst_case(
    domain: &FactoredDomain,
    candidate: &[Q],
    seed_support: &[FactoredPoint],
    terms: u64,
    refinement: u32,
) -> Result<(WorstCase, Vec<FactoredPoint>), ProposerError> {
    let (low, high) = wealth_range(domain, candidate);
    if !low.is_positive() {
        return Err(invalid("some joint world leaves the candidate no wealth"));
    }
    let knots = breakpoints(&low, &high, refinement)?;
    let pieces = verdict_to_result(secants(&knots, terms))?;
    let mut support: Vec<FactoredPoint> = Vec::new();
    for p in seed_support {
        if !support.contains(p) {
            support.push(p.clone());
        }
    }
    if support.is_empty() {
        support.push(seed(domain));
    }
    make_feasible(domain, candidate, &mut support)?;
    loop {
        check_deadline()?;
        let mut rows = Vec::with_capacity(support.len());
        let mut values = Vec::with_capacity(support.len());
        for p in &support {
            let (wealth, continuation, activity) = evaluate(domain, candidate, p)?;
            values.push(minorant_value(&pieces, &wealth, &continuation));
            rows.push(activity);
        }
        let lp = adversary_lp(&rows, &domain.bounds, &values, false)?;
        let (primal, dual, _) = solved(&lp)?;
        let y0 = dual[0].clone();
        let duals = dual[1..].to_vec();
        // The most violated secant's least joint world, if any secant is violated.
        let mut violated: Option<(Q, FactoredPoint)> = None;
        for (a, b) in &pieces {
            let (total,point) = envelope::price(domain,candidate,&duals,a,b)?;
            let shortfall = y0.sub(&total);
            if shortfall.is_positive()
                && violated.as_ref().is_none_or(|(s, _)| q_lt(s, &shortfall))
            {
                violated = Some((shortfall, point));
            }
        }
        match violated {
            Some((_, point)) => {
                if support.contains(&point) {
                    return Err(invalid(
                        "a generated joint world was priced below the adversary's optimum",
                    ));
                }
                support.push(point);
            }
            None => {
                let dual = FactoredDual {
                    normalization: y0,
                    rows: duals,
                    breakpoints: knots,
                    log_terms: terms,
                };
                let lower = verdict_to_result(check_factored_lower(domain, candidate, &dual))?;
                let mut on = Vec::new();
                let mut law = Vec::new();
                for (j, p) in support.iter().enumerate() {
                    if primal[j].is_positive() {
                        on.push(p.clone());
                        law.push(primal[j].clone());
                    }
                }
                let upper =
                    verdict_to_result(check_factored_upper(domain, candidate, &on, &law, terms))?;
                return Ok((
                    WorstCase {
                        lower,
                        dual,
                        support: on,
                        law,
                        upper,
                    },
                    support,
                ));
            }
        }
    }
}

/// `exact::sparse`'s joint growth problem with `support` as its outcomes: each outcome's
/// wealth, every native column's cash at it, its continuation, and the credal family restricted
/// to laws on `support` (lifts: one mass per outcome, then one surplus per row).
pub fn master_problem(
    problem: &FactoredProblem,
    support: &[FactoredPoint],
) -> Result<SparseGrowthProblem, ProposerError> {
    let domain = &problem.domain;
    let columns = problem.portfolio_a.columns;
    if columns < domain.columns {
        return Err(invalid("portfolio rows leave out a column of the domain"));
    }
    let n = support.len();
    let r = domain.bounds.len();
    let zeros = vec![Q::zero(); domain.columns];
    let mut base_cash = Vec::with_capacity(n);
    let mut continuation = Vec::with_capacity(n);
    let mut cash_flow = Vec::with_capacity(n);
    let mut activity = Vec::with_capacity(n);
    for p in support {
        let (wealth, cont, rows) = evaluate(domain, &zeros, p)?;
        base_cash.push(wealth);
        continuation.push(cont);
        activity.push(rows);
        let mut flow = vec![Q::zero(); columns];
        for (s, scope) in domain.scopes.iter().enumerate() {
            let w = p.worlds[s];
            for (l, leg) in scope.legs.iter().enumerate() {
                if p.fills[s][l] {
                    flow[leg.column] = flow[leg.column].add(&leg.cash[w]);
                }
            }
        }
        cash_flow.push(flow);
    }
    let lifts = n + r;
    let mut a = Vec::with_capacity(r + 1);
    let mut normalization = vec![Q::zero(); lifts];
    for cell in normalization.iter_mut().take(n) {
        *cell = Q::one();
    }
    a.push(normalization);
    for i in 0..r {
        let mut row = vec![Q::zero(); lifts];
        for (j, rows) in activity.iter().enumerate() {
            row[j] = rows[i].clone();
        }
        row[n + i] = Q::one().neg();
        a.push(row);
    }
    let mut b = Vec::with_capacity(r + 1);
    b.push(Q::one());
    b.extend(domain.bounds.iter().cloned());
    let mut projection = Vec::with_capacity(n);
    for j in 0..n {
        let mut row = vec![Q::zero(); lifts];
        row[j] = Q::one();
        projection.push(row);
    }
    Ok(SparseGrowthProblem {
        portfolio_a: problem.portfolio_a.as_ref().clone(),
        portfolio_b: problem.portfolio_b.copy_rows(),
        credal: ProjectedCredalDomain { a, b, projection },
        bankroll: PosQ::one(),
        base_cash,
        fixed_cost: vec![Q::zero(); n],
        cash_flow,
        unit_cost: vec![vec![Q::zero(); columns]; n],
        continuation,
    })
}

/// The full portfolio of holding: each native column at `hold` (what is already working stays
/// working), and every row's slack at what that leaves of its bound.
pub fn hold_point(problem: &FactoredProblem, hold: &[Q]) -> Result<Vec<Q>, ProposerError> {
    let native = problem.domain.columns;
    if hold.len() != native || problem.portfolio_a.columns != native + problem.portfolio_a.rows {
        return Err(invalid("holding names every native column"));
    }
    let mut x = hold.to_vec();
    let mut used = vec![Q::zero(); problem.portfolio_a.rows];
    for e in &problem.portfolio_a.coefficients {
        if e.column < native {
            used[e.row] = used[e.row].add(&e.value.mul(&hold[e.column]));
        }
    }
    for (bound, use_) in problem.portfolio_b.iter().zip(&used) {
        let slack = bound.sub(use_);
        if slack.is_negative() {
            return Err(invalid("holding exceeds a portfolio row"));
        }
        x.push(slack);
    }
    Ok(x)
}

/// Search for the portfolio of greatest worst-case expected log growth, generating joint worlds
/// until the master has seen every world the proposal's worst case rests on.
pub fn solve(
    problem: &FactoredProblem,
    hold: &[Q],
    support: &[FactoredPoint],
    terms: u64,
    maximum_gap: &Q,
    refinement: u32,
) -> Result<FactoredSolution, ProposerError> {
    let domain = &problem.domain;
    let native = domain.columns;
    if problem.portfolio_a.columns != native + problem.portfolio_a.rows {
        return Err(invalid(
            "portfolio rows carry the domain's columns then one slack per row",
        ));
    }
    let hold = hold_point(problem, hold)?;
    let mut generated: Vec<FactoredPoint> = support.to_vec();
    if generated.is_empty() {
        generated.push(seed(domain));
    }
    make_feasible(domain, &hold[..native], &mut generated)?;
    let mut initial = hold.clone();
    let mut rounds = 0usize;
    loop {
        check_deadline()?;
        rounds = rounds
            .checked_add(1)
            .ok_or_else(|| invalid("search round overflow"))?;
        let master = master_problem(problem, &generated)?;
        let proposal = propose_joint_portfolio(&master, native, &initial, terms, maximum_gap)?;
        let candidate = proposal.primal[..native].to_vec();
        let (low, _) = wealth_range(domain, &candidate);
        if !low.is_positive() {
            let point = poorest(domain, &candidate);
            if generated.contains(&point) {
                return Err(invalid(
                    "the master proposed a portfolio insolvent at one of its own outcomes",
                ));
            }
            generated.push(point);
            initial = hold.clone();
            continue;
        }
        let before = generated.len();
        let (worst, all) = worst_case(domain, &candidate, &generated, terms, refinement)?;
        generated = all;
        if generated.len() == before {
            return Ok(FactoredSolution {
                candidate,
                worst,
                proposal,
                generated,
                rounds,
            });
        }
        initial = proposal.primal.clone();
    }
}
