//! Portfolio direction on the real funding polytope. Minimize over every
//! fill bit symbolically in each world. A free scope offset handles settlement
//! probability, and shared row prices join the scopes. Neither a joint price
//! nor an estimated contact removes a world from the final exact check.
use super::*;

/// Try whole executions for floor rows and leave guarded orders unfilled
/// where they have an upper contact bound. This is only the initial point
/// for finding an actual *joint* law, including settlement and credit rows.
pub(super) fn contact(d: &FactoredDomain) -> FactoredPoint {
    let mut point = seed(d);
    for (scope, fills) in d.scopes.iter().zip(&mut point.fills) {
        fills.fill(true);
        for term in &scope.terms {
            if let [leg] = term.legs.as_slice() {
                if term.coefficient.is_negative() {
                    fills[*leg] = false;
                }
            }
        }
    }
    point
}

/// Each event row is immediately followed by one row per execution bit.
/// Their negative dual prices give P(world) and P(world and fill). Without
/// portfolio variables the same matrix solves evidence feasibility.
pub(super) fn price_worlds(
    matrix: &mut Rows,
    cost: &mut Vec<Q>,
    d: &FactoredDomain,
    retire: Option<&[bool]>,
) -> Result<Vec<Vec<usize>>> {
    let n = cost.len();
    cost.extend(d.bounds.iter().map(Q::neg));
    let mut world_rows = Vec::new();
    for scope in &d.scopes {
        check_deadline()?;
        let offset = cost.len();
        cost.extend([Q::one().neg(), Q::one()]);
        let mut events = Vec::new();
        let mut terms = scope.terms.iter().peekable();
        for w in 0..scope.worlds {
            let event = matrix.push(Q::zero());
            events.push(event);
            matrix.add(event, offset, Q::one());
            matrix.add(event, offset + 1, Q::one().neg());
            let mut fills = Vec::new();
            for leg in &scope.legs {
                let slack = cost.len();
                cost.push(Q::zero());
                matrix.add(event, slack, Q::one());
                let row = matrix.push(Q::zero());
                fills.push(row);
                matrix.add(row, slack, Q::one().neg());
                if let Some(retire) = retire {
                    let flow = if retire[leg.column] {
                        leg.cash[w].clone()
                    } else {
                        leg.cash[w].neg()
                    };
                    matrix.add(row, leg.column, flow);
                }
            }
            while let Some(t) = terms.next_if(|t| t.world == w) {
                let price = n + t.row;
                match t.legs.as_slice() {
                    [] => matrix.add(event, price, t.coefficient.clone()),
                    [leg] => matrix.add(fills[*leg], price, t.coefficient.clone()),
                    legs if t.coefficient.is_positive() => {
                        // A conjunction can pay at most its least frequent leg.
                        let bound = matrix.push(Q::zero());
                        matrix.add(bound, price, t.coefficient.clone());
                        for &leg in legs {
                            let share = cost.len();
                            cost.push(Q::zero());
                            matrix.add(bound, share, Q::one().neg());
                            matrix.add(fills[leg], share, Q::one());
                        }
                    }
                    legs => {
                        // -a * all <= v * (n - 1 - sum filled) for 0 <= v <= a.
                        // v = 0 covers the region with no forced overlap.
                        let bound = matrix.push(Q::zero());
                        let overlap = cost.len();
                        cost.push(Q::zero());
                        matrix.add(bound, price, t.coefficient.clone());
                        matrix.add(bound, overlap, Q::one());
                        for (i, &leg) in legs.iter().enumerate() {
                            if i != 0 {
                                matrix.add(event, overlap, Q::one());
                            }
                            matrix.add(fills[leg], overlap, Q::one().neg());
                        }
                    }
                }
            }
        }
        world_rows.push(events);
    }
    // For each positive joint term distribute its price over its necessary
    // predicates. For a negative term use 1[all] >= 1 - sum 1[failure].
    // The latter has its constant charged once, even for many predicates.
    for atom in &d.atoms {
        let price = n + atom.row;
        if atom.coefficient.is_positive() {
            let balance = matrix.push(Q::zero());
            matrix.add(balance, price, atom.coefficient.clone());
            for test in &atom.tests {
                let shadow = cost.len();
                cost.push(Q::zero());
                matrix.add(balance, shadow, Q::one().neg());
                for &world in &test.worlds {
                    matrix.add(world_rows[test.scope][world], shadow, Q::one());
                }
            }
        } else {
            cost[price] = cost[price].add(&atom.coefficient);
            for test in &atom.tests {
                for (world, &row) in world_rows[test.scope].iter().enumerate() {
                    if test.worlds.binary_search(&world).is_err() {
                        matrix.add(row, price, atom.coefficient.neg());
                    }
                }
            }
        }
    }
    Ok(world_rows)
}

struct Direction {
    units: Vec<Q>,
    multipliers: Vec<Q>,
    marginal: Q,
}

/// Dualize the joint adversary at the incumbent. For a world w and a
/// fill i, r_i >= sum A_ri(w) y_r - cash_i(w) dx and r_i >= 0.
/// Then t_s + sum r_i + sum A_r(w)y_r <= 0 works for every fill subset.
/// Product rows use joint lower and upper probability bounds. The kernel
/// rechecks the proposed prices on the original products.
pub(super) fn incumbent(
    p: &FactoredProblem,
    hold: &[Q],
    upper: &[Q],
    terms: u64,
    cached_feasible: &mut Option<Support>,
    screened_out: &mut Option<(Vec<bool>, support::Screened)>,
) -> Result<Option<(WorstCase, Allocation)>> {
    let d = &p.domain;
    let (active, parts) = match support::screen(p, hold, upper)? {
        support::Reduction::Stationary(witness) => {
            return stationary(p, hold, upper, terms, witness);
        }
        support::Reduction::Active(mask, parts) => (mask, parts),
    };
    *screened_out = Some((active.clone(), parts.clone()));
    let scopes = eliminate::Index::keep(&active);
    let mut columns = vec![false; d.columns];
    let mut rows = vec![false; d.bounds.len()];
    for &s in &scopes.old {
        for leg in &d.scopes[s].legs {
            columns[leg.column] = true;
        }
        for term in &d.scopes[s].terms {
            rows[term.row] = true;
        }
    }
    for atom in &d.atoms {
        if atom.tests.iter().any(|t| active[t.scope]) {
            rows[atom.row] = true;
        }
    }
    let at = hold_point(p, hold)?;
    let mut resources = vec![false; p.portfolio_b.len()];
    for e in &p.portfolio_a.coefficients {
        if e.column < d.columns && columns[e.column] {
            resources[e.row] = true;
        }
    }
    let resources = eliminate::Index::keep(&resources);
    let cols = eliminate::Index::keep(&columns);
    let laws = eliminate::Index::keep(&rows);
    let n = cols.old.len();
    let mut local = FactoredDomain {
        columns: n,
        scopes: scopes.select(&d.scopes),
        bounds: laws.select(&d.bounds),
        atoms: d.atoms.iter().filter(|a| rows[a.row]).cloned().collect(),
        free_wealth: d.free_wealth.clone(),
    };
    for scope in &mut local.scopes {
        for leg in &mut scope.legs {
            leg.column = cols.new[leg.column];
        }
        for term in &mut scope.terms {
            term.row = laws.new[term.row];
        }
    }
    for atom in &mut local.atoms {
        atom.row = laws.new[atom.row];
        for test in &mut atom.tests {
            test.scope = scopes.new[test.scope];
        }
    }
    let mut matrix = Rows {
        rhs: resources.select(&at[d.columns..]),
        ..Rows::default()
    };
    let retire: Vec<_> = cols.old.iter()
        .map(|&j| hold[j].is_positive() && hold[j] == upper[j])
        .collect();
    for e in &p.portfolio_a.coefficients {
        if e.column < d.columns && columns[e.column] {
            let j = cols.new[e.column];
            matrix.add(resources.new[e.row], j,
                if retire[j] { e.value.neg() } else { e.value.clone() });
        }
    }
    if std::env::var_os("SEMARB_JOINT_PROFILE").is_some() {
        eprintln!("direction funding: {n} of {} columns, {} rows", d.columns, matrix.rhs.len());
    }
    let mut cost = vec![Q::zero(); n];
    for (j, &original) in cols.old.iter().enumerate() {
        let cap = if retire[j] {
            hold[original].clone()
        } else {
            upper[original].sub(&hold[original])
        };
        let i = matrix.push(cap);
        matrix.add(i, j, Q::one());
    }
    let events = price_worlds(&mut matrix, &mut cost, &local, Some(&retire))?;
    let native = cost.len();
    let (matrix, rhs, cost) = matrix.standard(cost);
    let Some(solution) = funding::solve(&matrix, &rhs, &cost, native, resources.old.len())? else {
        if std::env::var_os("SEMARB_DESK_PROFILE").is_some() {
            eprintln!("direction_incumbent columns={n} solution=none");
        }
        let Some(witness) = support::residual(
            parts, scopes.old, local, &cols.select(hold), &cols.select(upper),
        )? else {
            return Ok(None);
        };
        return stationary(p, hold, upper, terms, witness);
    };
    if std::env::var_os("SEMARB_JOINT_PROFILE").is_some()
        || std::env::var_os("SEMARB_DESK_PROFILE").is_some()
    {
        eprintln!(
            "direction: {} columns, {} total local and master pivots, favorable={}",
            n,
            solution.pivots,
            solution.objective.is_negative()
        );
    }
    if !solution.objective.is_negative() {
        let projected = support::fill_orientations(&local)
            .map(|ends| {
                let law = support::reconstruct(&local, &events, &solution.dual, &ends)?;
                support::restore(parts.clone(), scopes.old.clone(), law)
            })
            .transpose()?;
        // Dual prices already encode a candidate least-favorable law.
        // Wealth-dependent derivatives must still be priced over the
        // *whole* funding polytope. A nonzero bound proves no verdict.
        // Joint predicate bounds in the pricing LP are relaxations.
        // Accept their common-uniform coupling only if every original
        // row holds, including predicates spanning multiple scopes.
        if let Some(law) = projected.filter(|law| {
            local.atoms.is_empty() || matches!(
                check_factored_upper(d, hold, &law.points, &law.masses, terms),
                exact::certificate::Verdict::Established { .. }
            )
        }) {
            if let Some(checked) = stationary(p, hold, upper, terms, law)? {
                return Ok(Some(checked));
            }
        }
        let Some(witness) = support::residual(
            parts, scopes.old, local, &cols.select(hold), &cols.select(upper),
        )? else {
            return Ok(None);
        };
        return stationary(p, hold, upper, terms, witness);
    }
    let mut units = hold.to_vec();
    let half = q_div(&Q::one(), &Q::from_u64(2))?;
    for (i, &j) in cols.old.iter().enumerate() {
        let count = solution.primal[i].add(&half).floored().floor.to_q();
        units[j] = if retire[i] {
            hold[j].sub(&count).max(&Q::zero())
        } else {
            hold[j].add(&count).min(&upper[j].floored().floor.to_q())
        };
    }
    if units == hold {
        // When continuous LP finds a strictly positive sub-0.5-lot direction, test 1 lot on the
        // strongest fractional column with integer headroom before falling into `Search::solve`.
        let mut best_frac: Option<(usize, usize, Q)> = None;
        for (i, &j) in cols.old.iter().enumerate() {
            let val = &solution.primal[i];
            if !val.is_positive() {
                continue;
            }
            let can_step = if retire[i] {
                !q_lt(&hold[j], &Q::one())
            } else {
                !q_lt(&upper[j].floored().floor.to_q(), &hold[j].add(&Q::one()))
            };
            if can_step && best_frac.as_ref().is_none_or(|(_, _, prev)| q_lt(prev, val)) {
                best_frac = Some((i, j, val.clone()));
            }
        }
        if let Some((i, j, _)) = best_frac {
            units[j] = if retire[i] {
                hold[j].sub(&Q::one())
            } else {
                hold[j].add(&Q::one())
            };
        }
    }
    if units == hold {
        let any_integer_step = cols.old.iter().enumerate().any(|(i, &j)| {
            if retire[i] {
                !q_lt(&hold[j], &Q::one())
            } else {
                !q_lt(&upper[j].floored().floor.to_q(), &hold[j].add(&Q::one()))
            }
        });
        let law = match cached_feasible {
            Some(saved) => saved,
            None => cached_feasible.insert(support::feasible(d)?),
        };
        if !any_integer_step {
            let floored_upper: Vec<Q> = upper.iter().map(|v| v.floored().floor.to_q()).collect();
            if let Some(checked) = stationary(p, hold, &floored_upper, terms, law.clone())? {
                return Ok(Some(checked));
            }
            if let Ok(local_law) = support::feasible(&local) {
                let combined = support::restore(parts, scopes.old, local_law)?;
                if let Some(checked) = stationary(p, hold, &floored_upper, terms, combined)? {
                    return Ok(Some(checked));
                }
            }
        }
        if std::env::var_os("SEMARB_DESK_PROFILE").is_some() {
            eprintln!(
                "direction_zero_step columns={n} any_integer_step={any_integer_step} primal_zero={}",
                solution.primal[..n].iter().all(Q::is_zero)
            );
        }
        return Ok(None);
    }
    let law = match cached_feasible {
        Some(saved) => saved,
        None => cached_feasible.insert(support::feasible(d)?),
    };
    certify(
        p,
        hold,
        upper,
        terms,
        law,
        Direction {
            units,
            multipliers: laws.restore(&solution.primal[n..n + local.bounds.len()]),
            marginal: solution.objective.neg(),
        },
    )
}

fn upper_tangent(
    p: &FactoredProblem,
    hold: &[Q],
    upper: &[Q],
    law: &Support,
) -> Result<(Vec<Q>, Q)> {
    let d = &p.domain;
    let mut slope = vec![Q::zero(); d.columns];
    // The common-uniform coupling repeats each local outcome across
    // other scopes' breakpoints. Sum mass / held wealth once, then
    // charge each leg once per run of identical local cash flow.
    if law.points.len() != law.masses.len() {
        return Err(invalid("tangent support length"));
    }
    // The price denominator depends only on held cash flows (`base` or nonzero `hold` legs).
    // Evaluating only those sparse held scopes avoids cloning the full domain and skips
    // per-point `q_div` whenever held wealth is constant across the support (e.g. pure cash).
    let mut held_scopes: Vec<(usize, Vec<usize>)> = Vec::new();
    for (s, scope) in d.scopes.iter().enumerate() {
        let held_legs: Vec<usize> = scope
            .legs
            .iter()
            .enumerate()
            .filter_map(|(i, leg)| (!hold[leg.column].is_zero()).then_some(i))
            .collect();
        if !held_legs.is_empty() || scope.base.iter().any(|b| !b.is_zero()) {
            held_scopes.push((s, held_legs));
        }
    }
    let mut divisor = None;
    let mut prefix = Vec::with_capacity(law.points.len() + 1);
    prefix.push(Q::zero());
    if held_scopes.is_empty() {
        if !d.free_wealth.is_positive() {
            return Err(invalid("nonpositive tangent wealth"));
        }
        divisor = Some(d.free_wealth.clone());
        for mass in &law.masses {
            let next = prefix[prefix.len() - 1].add(mass);
            prefix.push(next);
        }
    } else {
        let mut wealths: Vec<Q> = Vec::with_capacity(law.points.len());
        let mut all_same = true;
        for point in &law.points {
            check_deadline()?;
            if point.worlds.len() != d.scopes.len() || point.fills.len() != d.scopes.len() {
                return Err(invalid("tangent point dimension mismatch"));
            }
            let mut w = d.free_wealth.clone();
            for &(s, ref legs) in &held_scopes {
                let scope = &d.scopes[s];
                let world = point.worlds[s];
                if world >= scope.worlds || point.fills[s].len() != scope.legs.len() {
                    return Err(invalid("tangent point index out of bounds"));
                }
                if !scope.base[world].is_zero() {
                    w = w.add(&scope.base[world]);
                }
                for &i in legs {
                    if point.fills[s][i] {
                        let leg = &scope.legs[i];
                        if !leg.cash[world].is_zero() {
                            w = w.add(&hold[leg.column].mul(&leg.cash[world]));
                        }
                    }
                }
            }
            if !w.is_positive() {
                return Err(invalid("nonpositive tangent wealth"));
            }
            if let Some(first) = wealths.first() {
                if *first != w {
                    all_same = false;
                }
            }
            wealths.push(w);
        }
        if all_same {
            if let Some(first) = wealths.into_iter().next() {
                divisor = Some(first);
                for mass in &law.masses {
                    let next = prefix[prefix.len() - 1].add(mass);
                    prefix.push(next);
                }
            }
        } else {
            for (i, (mass, wealth)) in law.masses.iter().zip(&wealths).enumerate() {
                check_deadline()?;
                prefix.push(prefix[i].add(&q_div(mass, wealth)?));
            }
        }
    }
    for (s, scope) in d.scopes.iter().enumerate() {
        check_deadline()?;
        for (i, leg) in scope.legs.iter().enumerate() {
            if leg.cash.iter().all(Q::is_zero) {
                continue;
            }
            let mut start = 0;
            while start < law.points.len() {
                let point = &law.points[start];
                let world = point.worlds[s];
                let filled = point.fills[s][i];
                let mut end = start + 1;
                while end < law.points.len()
                    && law.points[end].fills[s][i] == filled
                    && (!filled || law.points[end].worlds[s] == world)
                {
                    end += 1;
                }
                if filled && !leg.cash[world].is_zero() {
                    let weight = prefix[end].sub(&prefix[start]);
                    let g = &mut slope[leg.column];
                    *g = if weight == Q::one() {
                        g.add(&leg.cash[world])
                    } else {
                        g.add(&leg.cash[world].mul(&weight))
                    };
                }
                start = end;
            }
        }
    }
    if slope.iter().zip(hold).zip(upper).all(|((g, h), u)| {
        (!g.is_positive() || h == u) && (!g.is_negative() || h.is_zero())
    }) {
        return Ok((vec![Q::zero(); p.portfolio_b.len()], Q::zero()));
    }
    let (_, mut prices, ceiling) = maximize(p, &slope, upper)?;
    let mut bound = ceiling.sub(&q_dot(&slope, hold)?);
    if let Some(wealth) = divisor {
        for price in &mut prices {
            if !price.is_zero() {
                *price = q_div(price, &wealth)?;
            }
        }
        bound = q_div(&bound, &wealth)?;
    }
    Ok((prices, bound))
}

fn baseline(d: &FactoredDomain, hold: &[Q], terms: u64, law: Support) -> Result<WorstCase> {
    let (low, high) = wealth_range(d, hold);
    let end = if low == high { low.add(&low) } else { high };
    let dual = FactoredDual {
        normalization: Q::zero(),
        rows: vec![Q::zero(); d.bounds.len()],
        breakpoints: vec![low, end],
        log_terms: terms,
    };
    absolute(d, hold, dual, law.points, law.masses)
}

fn stationary(
    p: &FactoredProblem,
    hold: &[Q],
    upper: &[Q],
    terms: u64,
    law: Support,
) -> Result<Option<(WorstCase, Allocation)>> {
    let (prices, bound) = upper_tangent(p, hold, upper, &law)?;
    if !bound.is_zero() {
        return Ok(None);
    }
    let held = baseline(&p.domain, hold, terms, law)?;
    let allocation = Allocation {
        units: hold.to_vec(),
        gain: Q::zero(),
        upper: bound,
        prices,
        rounds: 1,
        generated: held.support.len(),
        worst: held.clone(),
    };
    Ok(Some((held, allocation)))
}

/// Support of one proposed direction, not a reduction of the feasible set.
/// Halving a direction cannot introduce new positions or dual prices. A
/// zero-priced row vanishes from the Lagrangian, but every fill bit of a
/// priced product stays, even on columns with zero proposed quantity.
struct Trial {
    domain: FactoredDomain,
    columns: eliminate::Index,
    rows: eliminate::Index,
}

impl Trial {
    fn project(d: &FactoredDomain, hold: &[Q], change: &Direction) -> Result<Option<Self>> {
        let mut columns: Vec<_> = hold.iter().zip(&change.units)
            .map(|(h, x)| !h.is_zero() || !x.is_zero()).collect();
        if columns.iter().all(|&used| used) {
            return Ok(None);
        }
        let priced: Vec<_> = change.multipliers.iter().map(|y| !y.is_zero()).collect();
        let rows = eliminate::Index::keep(&priced);
        for scope in &d.scopes {
            check_deadline()?;
            for term in &scope.terms {
                if priced[term.row] {
                    for &leg in &term.legs {
                        columns[scope.legs[leg].column] = true;
                    }
                }
            }
        }
        let columns = eliminate::Index::keep(&columns);
        let mut scopes = Vec::with_capacity(d.scopes.len());
        for scope in &d.scopes {
            check_deadline()?;
            scopes.push(eliminate::restrict(scope, &columns, &rows).0);
        }
        let mut atoms: Vec<_> = d.atoms.iter().filter(|a| priced[a.row]).cloned().collect();
        // A scope contributes exactly zero only when it has no held risk,
        // surviving fill or priced term and no surviving joint predicate.
        let mut keep: Vec<_> = scopes.iter().map(|scope| {
            !scope.legs.is_empty() || !scope.terms.is_empty()
                || scope.base.iter().any(|v| !v.is_zero())
                || scope.continuation.iter().any(|v| !v.is_zero())
        }).collect();
        for atom in &atoms {
            for test in &atom.tests {
                keep[test.scope] = true;
            }
        }
        let index = eliminate::Index::keep(&keep);
        for atom in &mut atoms {
            atom.row = rows.new[atom.row];
            for test in &mut atom.tests {
                test.scope = index.new[test.scope];
            }
        }
        let scopes = scopes.into_iter().zip(keep)
            .filter_map(|(scope, retained)| retained.then_some(scope)).collect();
        let domain = FactoredDomain {
            columns: columns.old.len(),
            scopes,
            atoms,
            bounds: rows.select(&d.bounds),
            free_wealth: d.free_wealth.clone(),
        };
        Ok(Some(Self { domain, columns, rows }))
    }
}

// Prices on a marginal tied to one order track its actual discrete
// movement. Joint predicates and rows coupling different columns retain
// the common scale. All prices are proposals for exact separation.
fn marginal_columns(domain: &FactoredDomain) -> Vec<Option<usize>> {
    let mut owner = vec![None; domain.bounds.len()];
    let mut coupled = vec![false; domain.bounds.len()];
    for atom in &domain.atoms {
        coupled[atom.row] = true;
    }
    for scope in &domain.scopes {
        for term in &scope.terms {
            for &bit in &term.legs {
                let column = scope.legs[bit].column;
                if *owner[term.row].get_or_insert(column) != column {
                    coupled[term.row] = true;
                }
            }
        }
    }
    for (slot, shared) in owner.iter_mut().zip(coupled) {
        if shared {
            *slot = None;
        }
    }
    owner
}

// Repeated comparisons may reach the same projected trial while a
// previous attempt is still certifying it. Resume completed local rejections
// only. A positive trial always goes through the live full-domain checks.
struct TrialProofs {
    domain: FactoredDomain,
    held: Vec<Q>,
    units: Vec<Q>,
    multipliers: Vec<Q>,
    marginal: Q,
    terms: u64,
    checkpoint: std::sync::Mutex<Option<Checkpoint>>,
}

#[derive(Clone)]
struct Checkpoint {
    index: usize,
    scale: Q,
    units: Vec<Q>,
    prices: Vec<Q>,
    rounded: bool,
    candidate: usize,
    knots: Option<Vec<Q>>,
}

static TRIALS: std::sync::Mutex<Option<std::sync::Arc<TrialProofs>>> = std::sync::Mutex::new(None);

impl TrialProofs {
    fn get(domain: &FactoredDomain, held: &[Q], units: &[Q], multipliers: &[Q], marginal: &Q, terms: u64)
        -> std::sync::Arc<Self>
    {
        let previous = match TRIALS.try_lock() {
            Ok(slot) => slot.clone(),
            Err(_) => None,
        };
        if let Some(saved) = previous.filter(|old| old.terms == terms && old.units == units
            && old.marginal == *marginal && old.held == held && old.multipliers == multipliers
            && old.domain == *domain) {
            return saved;
        }
        let result = std::sync::Arc::new(Self {
            domain: domain.clone(), held: held.to_vec(), units: units.to_vec(),
            multipliers: multipliers.to_vec(), marginal: marginal.clone(), terms, checkpoint: Default::default(),
        });
        let _previous = match TRIALS.try_lock() {
            Ok(mut slot) => slot.replace(result.clone()),
            Err(_) => None,
        };
        result
    }
}

// Only pure, non-interruptible exact checks run on helpers. Keep
// deadline-aware search on its own thread. Callers consume the results
// in proof order, regardless of which check completed first.
pub(super) fn independent<A: Send, B: Send, C: Send, D: Send>(
    columns: usize,
    a: impl FnOnce() -> A + Send,
    b: impl FnOnce() -> B + Send,
    c: impl FnOnce() -> C + Send,
    d: impl FnOnce() -> D + Send,
) -> (A, B, C, D) {
    // classified(measured_machine): amortize dispatch on large portfolios.
    let large = columns >= 256;
    // classified(measured_machine): three independent checks plus the caller.
    if !large || worker_threads() < 4 {
        return (a(), b(), c(), d());
    }
    let Ok(_permit) = crate::sparse_portfolio::numerical::PROOF_DISPATCH.try_lock() else {
        return (a(), b(), c(), d());
    };
    let dl = current_deadline();
    let intr = current_interrupt();
    let wave = crate::factored::current_wave_deadline();
    let mut first = None;
    let mut second = None;
    let mut third = None;
    let mut last = None;
    crate::parallel::pool().scope(|scope| {
        let first_slot = &mut first;
        let second_slot = &mut second;
        let third_slot = &mut third;
        let intr_a = intr.clone();
        let wave_a = wave.clone();
        scope.spawn(move |_| {
            *first_slot = Some(with_deadline(dl, || {
                with_interrupt(intr_a, || {
                    crate::factored::with_wave_deadline(wave_a, a)
                })
            }));
        });
        let intr_b = intr.clone();
        let wave_b = wave.clone();
        scope.spawn(move |_| {
            *second_slot = Some(with_deadline(dl, || {
                with_interrupt(intr_b, || {
                    crate::factored::with_wave_deadline(wave_b, b)
                })
            }));
        });
        let intr_c = intr.clone();
        let wave_c = wave.clone();
        scope.spawn(move |_| {
            *third_slot = Some(with_deadline(dl, || {
                with_interrupt(intr_c, || {
                    crate::factored::with_wave_deadline(wave_c, c)
                })
            }));
        });
        last = Some(with_deadline(dl, || {
            with_interrupt(intr, || crate::factored::with_wave_deadline(wave, d))
        }));
    });
    (
        first.expect("first portfolio check"),
        second.expect("second portfolio check"),
        third.expect("third portfolio check"),
        last.expect("fourth portfolio check"),
    )
}

/// A single world can rule out an entire family of refinements at these
/// fixed prices. For positive wealth X and H, log(X/H) <= (X-H)/H, and for any
/// mesh or endpoint floor the certified value cannot exceed `log(X/H) + y.(b-A)`
/// at that world. Thus either `X - H + H y.(b-A) <= 0` or exact
/// `log_interval(X/H, terms).upper + y.(b-A) <= 0` precludes a positive
/// certified dual for *any* mesh. This says nothing about other prices, sizes
/// or portfolios.
///
/// Seek a witness at each endpoint marginal. Ignoring cross-scope atoms
/// here can only miss a witness. Re-evaluate both portfolios and every
/// joint row at the proposed point before pruning.
fn blocking_witness(
    domain: &FactoredDomain,
    units: &[Q],
    held: &[Q],
    prices: &[Q],
    endpoint: &Q,
    high: bool,
    terms: u64,
) -> Result<Option<FactoredPoint>> {
    let slope = q_div(&Q::one(), endpoint)?;
    let delta: Vec<_> = units.iter().zip(held).map(|(u, h)| u.sub(h)).collect();
    let mut point = FactoredPoint {
        worlds: Vec::with_capacity(domain.scopes.len()),
        fills: Vec::with_capacity(domain.scopes.len()),
    };
    for scope in &domain.scopes {
        check_deadline()?;
        // The proposal must not enumerate joint fill assignments. Leave
        // product terms to point_value on the original domain below.
        let mut unary;
        let pricing = if scope.terms.iter().any(|t| t.legs.len() > 1) {
            unary = scope.clone();
            unary.terms.retain(|t| t.legs.len() <= 1);
            &unary
        } else {
            scope
        };
        let mut best = None;
        for w in 0..scope.worlds {
            check_deadline()?;
            let local = exact::factored::at_world(pricing, w, &slope, &delta, prices);
            let cost = local.value.sub(&scope.base[w].mul(&slope)).sub(&scope.continuation[w]);
            let tie = if high { scope.base[w].neg() } else { scope.base[w].clone() };
            if best.as_ref().is_none_or(|(old, prior, _, _)| {
                q_lt(&cost, old) || (cost == *old && q_lt(&tie, prior))
            }) {
                best = Some((cost, tie, w, local.fills));
            }
        }
        let (_, _, world, fills) = best.ok_or_else(|| invalid("empty direction scope"))?;
        point.worlds.push(world);
        point.fills.push(fills);
    }
    let (x, _, activity) = evaluate(domain, units, &point)?;
    let (h, _, _) = evaluate(domain, held, &point)?;
    let credit = q_dot(prices, &domain.bounds)?.sub(&q_dot(prices, &activity)?);
    if !x.is_positive() || !x.sub(&h).add(&h.mul(&credit)).is_positive() {
        return Ok(Some(point));
    }
    if h.is_positive() {
        let ratio = q_div(&x, &h)?;
        if let Opt::Some { value } = log_interval(&ratio, terms) {
            if !value.upper.add(&credit).is_positive() {
                return Ok(Some(point));
            }
        }
    }
    Ok(None)
}

#[cfg(test)]
fn blocks_refinement(
    domain: &FactoredDomain,
    units: &[Q],
    held: &[Q],
    prices: &[Q],
    endpoint: &Q,
    high: bool,
    terms: u64,
) -> Result<bool> {
    Ok(blocking_witness(domain, units, held, prices, endpoint, high, terms)?.is_some())
}

fn scope_row_owners(domain: &FactoredDomain) -> Vec<Option<usize>> {
    let mut owners: Vec<Option<usize>> = vec![None; domain.bounds.len()];
    let mut shared: Vec<bool> = vec![false; domain.bounds.len()];
    for atom in &domain.atoms {
        shared[atom.row] = true;
    }
    for (s, scope) in domain.scopes.iter().enumerate() {
        for term in &scope.terms {
            if shared[term.row] {
                continue;
            }
            match owners[term.row] {
                None => owners[term.row] = Some(s),
                Some(prev) if prev == s => {}
                Some(_) => {
                    owners[term.row] = None;
                    shared[term.row] = true;
                }
            }
        }
    }
    for (owner, is_shared) in owners.iter_mut().zip(shared) {
        if is_shared {
            *owner = None;
        }
    }
    owners
}

/// Net reduced-cost contribution of `scope` on `witness` under nonnegative credal prices `prices`
/// and curvature slope `1 / endpoint`:
///   `cash_s(witness) / endpoint + sum_{r owned by s} prices[r] * b[r] - sum_{active terms t} prices[t.row] * t.coeff`.
/// Genuine winning trades have `net > 0` even on the adversary's worst-case blocking witness;
/// Fréchet-poisoned or negative-edge scopes have `net <= 0`.
#[allow(clippy::too_many_arguments)]
fn scope_net_witness_score(
    domain: &FactoredDomain,
    s: usize,
    units: &[Q],
    held: &[Q],
    witness: &FactoredPoint,
    prices: &[Q],
    endpoint: &Q,
    owned_rows: &[Vec<usize>],
) -> Result<Q> {
    let scope = &domain.scopes[s];
    let w = witness.worlds[s];
    let mut net_cash = Q::zero();
    for (l, leg) in scope.legs.iter().enumerate() {
        let j = leg.column;
        if units[j] != held[j] && witness.fills[s][l] {
            let dx = units[j].sub(&held[j]);
            net_cash = net_cash.add(&dx.mul(&leg.cash[w]));
        }
    }
    let mut score = if net_cash.is_zero() {
        Q::zero()
    } else {
        q_div(&net_cash, endpoint)?
    };
    for &r in &owned_rows[s] {
        if !prices[r].is_zero() && !domain.bounds[r].is_zero() {
            score = score.add(&prices[r].mul(&domain.bounds[r]));
        }
    }
    for term in &scope.terms {
        if term.world == w
            && !prices[term.row].is_zero()
            && term.legs.iter().all(|&l| witness.fills[s][l])
        {
            score = score.sub(&prices[term.row].mul(&term.coefficient));
        }
    }
    Ok(score)
}

/// Remove Fréchet-poisoned / negative-net scopes in one batch (or binary-halve an over-sized
/// Kelly scope set by edge-per-risk-dollar), preserving winning multi-leg intra-scope hedges.
fn prune_blocking_scope_or_leg(
    domain: &FactoredDomain,
    units: &mut [Q],
    held: &[Q],
    witness: &FactoredPoint,
    dual_hint: Option<(&[Q], &Q)>,
    lin_prices: &[Q],
    owned_rows: &[Vec<usize>],
) -> Result<bool> {
    let mut changed_scopes: Vec<usize> = Vec::new();
    for (s, scope) in domain.scopes.iter().enumerate() {
        if scope.legs.iter().any(|leg| units[leg.column] != held[leg.column]) {
            changed_scopes.push(s);
        }
    }
    if changed_scopes.len() > 1 {
        let mut scored: Vec<(usize, Q)> = Vec::with_capacity(changed_scopes.len());
        match dual_hint {
            Some((prices, endpoint)) => {
                for &s in &changed_scopes {
                    let net = scope_net_witness_score(
                        domain, s, units, held, witness, prices, endpoint, owned_rows,
                    )?;
                    scored.push((s, net));
                }
            }
            None => {
                let one = Q::one();
                for &s in &changed_scopes {
                    let lin_net = scope_net_witness_score(
                        domain, s, units, held, witness, lin_prices, &one, owned_rows,
                    )?;
                    // Measure worst-case single-scope cash downside to rank winners by edge per
                    // unit capital risk when binary-pruning an over-sized Kelly bundle.
                    let mut downside = Q::zero();
                    for leg in &domain.scopes[s].legs {
                        let j = leg.column;
                        if units[j] == held[j] {
                            continue;
                        }
                        let dx = units[j].sub(&held[j]);
                        let mut worst_leg = Q::zero();
                        for c in &leg.cash {
                            let flow = dx.mul(c);
                            if q_lt(&flow, &worst_leg) {
                                worst_leg = flow;
                            }
                        }
                        if worst_leg.is_negative() {
                            downside = downside.add(&worst_leg.neg());
                        }
                    }
                    let rank = if lin_net.is_positive() && downside.is_positive() {
                        q_div(&lin_net, &downside)?
                    } else {
                        lin_net
                    };
                    scored.push((s, rank));
                }
            }
        }
        let has_pos = scored.iter().any(|(_, v)| v.is_positive());
        let has_non_pos = scored.iter().any(|(_, v)| !v.is_positive());
        let to_drop: Vec<usize> = if has_pos && has_non_pos {
            scored
                .iter()
                .filter(|(_, v)| !v.is_positive())
                .map(|&(s, _)| s)
                .collect()
        } else {
            scored.sort_by(|a, b| crate::qmath::q_cmp(&a.1, &b.1).then(a.0.cmp(&b.0)));
            // classified(measured_machine): single-scope pruning on <= 6 scopes preserves every winner while binary halving keeps larger bundles O(log n).
            const SINGLE_STEP_PRUNE_LIMIT: usize = 6;
            let drop_count = if scored.len() <= SINGLE_STEP_PRUNE_LIMIT {
                1
            } else {
                // classified(wire_fact): binary scope halving drops ceil(n/2) lowest-ranked scopes per step so O(log n) steps reach the largest Kelly-certifiable subset.
                scored.len().div_ceil(2)
            };
            scored.iter().take(drop_count).map(|&(s, _)| s).collect()
        };
        for s_drop in to_drop {
            for leg in &domain.scopes[s_drop].legs {
                units[leg.column] = held[leg.column].clone();
            }
        }
        return Ok(true);
    }
    if changed_scopes.len() == 1 {
        let s = changed_scopes[0];
        let scope = &domain.scopes[s];
        let w = witness.worlds[s];
        let mut changed_cols: Vec<usize> = scope
            .legs
            .iter()
            .map(|leg| leg.column)
            .filter(|&j| units[j] != held[j])
            .collect();
        changed_cols.sort_unstable();
        changed_cols.dedup();
        if changed_cols.len() > 1 {
            // Identify single-column owned rows inside `scope` so each leg receives credit for
            // its own credal rows rather than ranking strictly by raw cash flow.
            let mut col_row_owner: std::collections::HashMap<usize, Option<usize>> =
                std::collections::HashMap::new();
            for &r in &owned_rows[s] {
                col_row_owner.insert(r, None);
            }
            for term in &scope.terms {
                let Some(slot) = col_row_owner.get_mut(&term.row) else {
                    continue;
                };
                if term.legs.is_empty() {
                    *slot = Some(usize::MAX);
                    continue;
                }
                let first_col = scope.legs[term.legs[0]].column;
                let same_col = term
                    .legs
                    .iter()
                    .all(|&l| scope.legs[l].column == first_col);
                if !same_col {
                    *slot = Some(usize::MAX);
                } else {
                    match *slot {
                        None => *slot = Some(first_col),
                        Some(prev) if prev == first_col => {}
                        Some(_) => *slot = Some(usize::MAX),
                    }
                }
            }
            let mut owned_by_col: std::collections::HashMap<usize, Vec<usize>> =
                std::collections::HashMap::new();
            for (r, owner) in col_row_owner {
                if let Some(col) = owner {
                    if col != usize::MAX {
                        owned_by_col.entry(col).or_default().push(r);
                    }
                }
            }
            let one = Q::one();
            let (prices, endpoint) = match dual_hint {
                Some((p, ep)) => (p, ep),
                None => (lin_prices, &one),
            };
            let mut scored: Vec<(usize, Q)> = Vec::with_capacity(changed_cols.len());
            for &j in &changed_cols {
                let dx = units[j].sub(&held[j]);
                let mut net_cash = Q::zero();
                for (l, leg) in scope.legs.iter().enumerate() {
                    if leg.column == j && witness.fills[s][l] {
                        net_cash = net_cash.add(&dx.mul(&leg.cash[w]));
                    }
                }
                let mut score = if net_cash.is_zero() {
                    Q::zero()
                } else {
                    q_div(&net_cash, endpoint)?
                };
                if let Some(rows) = owned_by_col.get(&j) {
                    for &r in rows {
                        if !prices[r].is_zero() && !domain.bounds[r].is_zero() {
                            score = score.add(&prices[r].mul(&domain.bounds[r]));
                        }
                    }
                }
                for term in &scope.terms {
                    if term.world != w
                        || prices[term.row].is_zero()
                        || !term.legs.iter().all(|&l| witness.fills[s][l])
                    {
                        continue;
                    }
                    let mut touched = Vec::new();
                    for &l in &term.legs {
                        let c = scope.legs[l].column;
                        if units[c] != held[c] && !touched.contains(&c) {
                            touched.push(c);
                        }
                    }
                    if touched.contains(&j) {
                        let charge = prices[term.row].mul(&term.coefficient);
                        let share = if touched.len() == 1 {
                            charge
                        } else {
                            let count = u64::try_from(touched.len())
                                .map_err(|_| invalid("leg term count overflow"))?;
                            q_div(&charge, &Q::from_u64(count))?
                        };
                        score = score.sub(&share);
                    }
                }
                if dual_hint.is_none() && score.is_positive() {
                    let mut downside = Q::zero();
                    for leg in &scope.legs {
                        if leg.column != j {
                            continue;
                        }
                        let mut worst_leg = Q::zero();
                        for c in &leg.cash {
                            let flow = dx.mul(c);
                            if q_lt(&flow, &worst_leg) {
                                worst_leg = flow;
                            }
                        }
                        if worst_leg.is_negative() {
                            downside = downside.add(&worst_leg.neg());
                        }
                    }
                    if downside.is_positive() {
                        score = q_div(&score, &downside)?;
                    }
                }
                scored.push((j, score));
            }
            let has_pos = scored.iter().any(|(_, v)| v.is_positive());
            let has_non_pos = scored.iter().any(|(_, v)| !v.is_positive());
            let to_drop: Vec<usize> = if has_pos && has_non_pos {
                scored
                    .iter()
                    .filter(|(_, v)| !v.is_positive())
                    .map(|&(j, _)| j)
                    .collect()
            } else {
                scored.sort_by(|a, b| crate::qmath::q_cmp(&a.1, &b.1).then(a.0.cmp(&b.0)));
                // classified(measured_machine): single-column pruning on <= 6 columns preserves every winner while binary halving keeps larger single-scope bundles O(log n).
                const SINGLE_COL_PRUNE_LIMIT: usize = 6;
                let drop_count = if scored.len() <= SINGLE_COL_PRUNE_LIMIT {
                    1
                } else {
                    // classified(wire_fact): binary column halving drops ceil(n/2) lowest-ranked columns per step so O(log n) steps reach the largest Kelly-certifiable subset.
                    scored.len().div_ceil(2)
                };
                scored.iter().take(drop_count).map(|&(j, _)| j).collect()
            };
            for j_drop in to_drop {
                units[j_drop] = held[j_drop].clone();
            }
            return Ok(true);
        }
    }
    Ok(false)
}

/// Shared exact kernel finalizer for any candidate direction achieving strictly positive
/// `same_law_lower` / `endpoint_floor`.
#[allow(clippy::too_many_arguments)]
fn finalize_certified(
    p: &FactoredProblem,
    hold: &[Q],
    upper: &[Q],
    terms: u64,
    law: &Support,
    trial: Option<&Trial>,
    units: &[Q],
    mut dual: FactoredDual,
    gain: Q,
    endpoints: bool,
    profile: bool,
    start: std::time::Instant,
) -> Result<Option<(WorstCase, Allocation)>> {
    let d = &p.domain;
    let restored;
    let proposed = if let Some(t) = trial {
        check_deadline()?;
        restored = t.columns.restore(units);
        dual.rows = t.rows.restore(&dual.rows);
        &restored
    } else {
        units
    };
    let check_gain = || -> Result<()> {
        if trial.is_some() {
            let checked = if endpoints {
                endpoint_floor(d, proposed, hold, &dual.rows)?
            } else {
                verdict_to_result(same_law_lower(d, proposed, hold, &dual))?
            };
            if gain != checked {
                return Err(invalid("direction support changed the joint comparison"));
            }
        }
        Ok(())
    };
    let Ok(primal) = hold_point(p, proposed) else {
        check_gain()?;
        return Ok(None);
    };
    let funded = verdict_to_result(check_sparse_primal(&p.portfolio_a, &p.portfolio_b, &primal));
    if funded.is_err() {
        check_gain()?;
        funded?;
    }
    let ((checked, check_gain_s), (held_wc, baseline_s), (worst, worst_s), (tangent, tangent_s)) =
        independent(
            d.columns,
            || {
                let t = std::time::Instant::now();
                (check_gain(), t.elapsed().as_secs_f64())
            },
            || {
                let t = std::time::Instant::now();
                (baseline(d, hold, terms, law.clone()), t.elapsed().as_secs_f64())
            },
            || {
                let t = std::time::Instant::now();
                (
                    absolute(d, proposed, dual.clone(), law.points.clone(), law.masses.clone()),
                    t.elapsed().as_secs_f64(),
                )
            },
            || {
                let t = std::time::Instant::now();
                (upper_tangent(p, hold, upper, law), t.elapsed().as_secs_f64())
            },
        );
    checked?;
    let held_wc = held_wc?;
    let (prices, bound) = tangent?;
    if q_lt(&bound, &gain) {
        return Err(invalid("portfolio tangent below checked gain"));
    }
    let worst = worst?;
    if profile {
        eprintln!(
            "direction_checked seconds={} check_gain_s={check_gain_s:.3} baseline_s={baseline_s:.3} worst_s={worst_s:.3} tangent_s={tangent_s:.3} pts={} scopes={}",
            start.elapsed().as_secs_f64(),
            law.points.len(),
            d.scopes.len()
        );
    }
    Ok(Some((
        held_wc,
        Allocation {
            units: proposed.to_vec(),
            worst,
            gain,
            upper: bound,
            prices,
            rounds: 1,
            generated: law.points.len(),
        },
    )))
}

/// Witness-guided net-reduced-cost batch pruning and O(log N) Kelly scope halving for multi-leg
/// direction trials blocked by Fréchet-artifact legs or over-sized 1-lot bundles.
#[allow(clippy::too_many_arguments)]
fn certify_pruned_subset(
    p: &FactoredProblem,
    hold: &[Q],
    upper: &[Q],
    terms: u64,
    law: &Support,
    trial: Option<&Trial>,
    domain: &FactoredDomain,
    held: &[Q],
    start_units: &[Q],
    lin_prices: &[Q],
    held_low: &Q,
    held_high: &Q,
    initial_blocking: Option<(FactoredPoint, Vec<Q>, Q)>,
    test_initial: bool,
    profile: bool,
    start: std::time::Instant,
) -> Result<Option<(WorstCase, Allocation)>> {
    // classified(measured_machine): binary scope halving reaches 1 scope from 4096 in 12 steps while keeping pruning strictly sub-second.
    const MAX_PRUNE_STEPS: usize = 12;
    let mut pruned = start_units.to_vec();
    let owners = scope_row_owners(domain);
    let mut owned_rows: Vec<Vec<usize>> = vec![Vec::new(); domain.scopes.len()];
    for (r, owner) in owners.into_iter().enumerate() {
        if let Some(s) = owner {
            owned_rows[s].push(r);
        }
    }
    let precision = u32::try_from(terms)
        .map_err(|_| invalid("direction precision"))?
        .checked_mul(2)
        .ok_or_else(|| invalid("direction precision overflow"))?;
    let (mut witness, mut blocking_dual) = match initial_blocking {
        Some((w, rows, ep)) => (w, Some((rows, ep))),
        None => (poorest(domain, &pruned), None),
    };
    for step in 0..=MAX_PRUNE_STEPS {
        if step > 0 || !test_initial {
            if step == MAX_PRUNE_STEPS {
                break;
            }
            if !prune_blocking_scope_or_leg(
                domain,
                &mut pruned,
                held,
                &witness,
                blocking_dual.as_ref().map(|(y, ep)| (y.as_slice(), ep)),
                lin_prices,
                &owned_rows,
            )? {
                break;
            }
        }
        check_deadline()?;
        if pruned == held {
            break;
        }
        let (p_lo, p_hi) = wealth_range(domain, &pruned);
        if !p_lo.is_positive() {
            witness = poorest(domain, &pruned);
            blocking_dual = None;
            continue;
        }
        let bound_lo = p_lo.min(held_low);
        let bound_hi = p_hi.max(held_high);
        let Some(rows) =
            optimal_scaled_dual(domain, &pruned, held, held_low, held_high, &bound_lo, &bound_hi)?
        else {
            witness = poorest(domain, &pruned);
            blocking_dual = None;
            continue;
        };
        let mut blocked: Option<(FactoredPoint, Q)> =
            blocking_witness(domain, &pruned, held, &rows, held_low, false, terms)?
                .map(|w| (w, held_low.clone()));
        if blocked.is_none() {
            blocked = blocking_witness(domain, &pruned, held, &rows, held_high, true, terms)?
                .map(|w| (w, held_high.clone()));
        }
        if blocked.is_none() && q_lt(&p_lo, held_low) {
            blocked = blocking_witness(domain, &pruned, held, &rows, &p_lo, false, terms)?
                .map(|w| (w, p_lo.clone()));
        }
        if let Some((next_w, ep)) = blocked {
            witness = next_w;
            blocking_dual = Some((rows, ep));
            continue;
        }
        let mut grid = super::super::two_to(precision);
        let lo = loop {
            let lower = crate::qmath::q_floor_on_grid(&p_lo, &grid);
            if lower.is_positive() {
                break lower;
            }
            grid = grid.mul(&grid);
        };
        let floor = |v: &Q| crate::qmath::q_floor_on_grid(v, &grid);
        let ceil = |v: &Q| floor(&v.neg()).neg();
        let hi = ceil(&p_hi);
        let left = floor(held_low).max(&lo).min(&hi);
        let right = ceil(held_high).max(&lo).min(&hi);
        let mut knots = vec![lo, left, right, hi.clone()];
        knots.dedup();
        if knots.len() == 1 {
            knots.push(hi.add(&hi));
        }
        let dual = FactoredDual {
            normalization: Q::zero(),
            rows,
            breakpoints: knots,
            log_terms: terms,
        };
        let mut gain = verdict_to_result(same_law_lower(domain, &pruned, held, &dual))?;
        let endpoints = !gain.is_positive();
        if endpoints {
            gain = endpoint_floor(domain, &pruned, held, &dual.rows)?;
        }
        if gain.is_positive() {
            if profile {
                let kept = pruned
                    .iter()
                    .zip(held)
                    .filter(|(u, h)| u != h)
                    .count();
                eprintln!(
                    "direction_pruned_certified kept={kept} seconds={:.3}",
                    start.elapsed().as_secs_f64()
                );
            }
            if let Some(cert) = finalize_certified(
                p,
                hold,
                upper,
                terms,
                law,
                trial,
                &pruned,
                dual,
                gain,
                endpoints,
                profile,
                start,
            )? {
                return Ok(Some(cert));
            }
        }
        witness = poorest(domain, &pruned);
        blocking_dual = None;
    }
    Ok(None)
}

/// Solve the exact active-scope LP for the globally optimal nonnegative dual prices `y >= 0`
/// maximizing the worst-case concave log-growth floor over the incumbent wealth range `[h_lo, h_hi]`:
///   `y · b + min_{ω, f} (sum_i log_gain_i(ω, f) - y · A(ω, f))`
/// where each positive increment uses exact `log((h_hi + Δ)/h_hi)` (strictly minimizing over
/// `B in [h_lo, h_hi]`) and each negative increment uses exact `log((h_lo + Δ)/h_lo)` (or the
/// conservative linear slope `Δ / lo` when `h_lo + Δ <= 0` in an offsetting multi-leg bundle).
/// Handles both modest stochastic-holding spreads and large nonlinear multi-component swings
/// without scalar step-over heuristics.
pub(super) fn optimal_scaled_dual(
    domain: &FactoredDomain,
    units: &[Q],
    held: &[Q],
    h_lo: &Q,
    h_hi: &Q,
    lo: &Q,
    hi: &Q,
) -> Result<Option<Vec<Q>>> {
    if !lo.is_positive()
        || !h_lo.is_positive()
        || q_lt(hi, lo)
        || q_lt(h_hi, h_lo)
        || units.len() != domain.columns
        || held.len() != domain.columns
    {
        return Ok(None);
    }
    let delta: Vec<Q> = units.iter().zip(held).map(|(u, h)| u.sub(h)).collect();
    let changed_legs: usize = domain
        .scopes
        .iter()
        .flat_map(|s| &s.legs)
        .filter(|leg| !delta[leg.column].is_zero())
        .count();
    if changed_legs == 0 {
        return Ok(None);
    }
    let single_changed = changed_legs == 1;
    let n_scopes = domain.scopes.len();
    let n_rows = domain.bounds.len();
    let mut row_scopes: Vec<Vec<usize>> = vec![Vec::new(); n_rows];
    let mut scope_atoms: Vec<Vec<usize>> = vec![Vec::new(); n_scopes];
    for (s, scope) in domain.scopes.iter().enumerate() {
        for term in &scope.terms {
            row_scopes[term.row].push(s);
        }
    }
    for (a_idx, atom) in domain.atoms.iter().enumerate() {
        for test in &atom.tests {
            row_scopes[atom.row].push(test.scope);
            scope_atoms[test.scope].push(a_idx);
        }
    }
    let mut active_scope = vec![false; n_scopes];
    let mut active_row = vec![false; n_rows];
    let mut stack = Vec::new();
    for (s, scope) in domain.scopes.iter().enumerate() {
        if scope.legs.iter().any(|leg| !delta[leg.column].is_zero()) {
            active_scope[s] = true;
            stack.push(s);
        }
    }
    while let Some(s) = stack.pop() {
        for term in &domain.scopes[s].terms {
            if !active_row[term.row] {
                active_row[term.row] = true;
                for &other in &row_scopes[term.row] {
                    if !active_scope[other] {
                        active_scope[other] = true;
                        stack.push(other);
                    }
                }
            }
        }
        for &a_idx in &scope_atoms[s] {
            let row = domain.atoms[a_idx].row;
            if !active_row[row] {
                active_row[row] = true;
                for &other in &row_scopes[row] {
                    if !active_scope[other] {
                        active_scope[other] = true;
                        stack.push(other);
                    }
                }
            }
        }
    }
    let scopes_idx = eliminate::Index::keep(&active_scope);
    if scopes_idx.old.is_empty() {
        return Ok(None);
    }
    let rows_idx = eliminate::Index::keep(&active_row);
    // classified(measured_machine): 2^-48 outward dyadic grid keeps the tiny active-scope dual LP single-limb
    const RECIP_GRID_BITS: u32 = 48;
    // classified(measured_machine): 12-term exact rational log enclosure bounds log(1 + delta / B) tightly for dual LP
    const DUAL_LOG_TERMS: u64 = 12;
    let grid = super::super::two_to(RECIP_GRID_BITS);
    let floor_grid = |v: &Q| crate::qmath::q_floor_on_grid(v, &grid);
    let ceil_grid = |v: &Q| crate::qmath::q_floor_on_grid(&v.neg(), &grid).neg();
    let inv_hi_down = floor_grid(&q_div(&Q::one(), hi)?);
    let inv_lo_up = ceil_grid(&q_div(&Q::one(), lo)?);

    let mut local_scopes = Vec::with_capacity(scopes_idx.old.len());
    for &s in &scopes_idx.old {
        let src = &domain.scopes[s];
        let mut legs = Vec::with_capacity(src.legs.len());
        for leg in &src.legs {
            let dx = &delta[leg.column];
            let mut cash = Vec::with_capacity(leg.cash.len());
            for c in &leg.cash {
                let prod = c.mul(dx);
                // For multi-leg bundles (`!single_changed`), simultaneous gains/losses can reach
                // `[lo, hi]`, so exact concavity requires the unconditional `[lo, hi]` endpoint
                // slopes `prod / hi` (wins) and `prod / lo` (losses) — matching `endpoint_floor`
                // identically across all worlds. For a single changed leg (`single_changed`),
                // wealth moves strictly along that leg so exact `log((h + prod)/h)` is valid and
                // strictly tighter on high-upside binaries.
                let val = if prod.is_positive() {
                    if single_changed {
                        let ratio = q_div(&h_hi.add(&prod), h_hi)?;
                        match exact::logarithm::log_interval(&ratio, DUAL_LOG_TERMS) {
                            Opt::Some { value } => floor_grid(&value.lower),
                            Opt::None => floor_grid(&prod.mul(&inv_hi_down)),
                        }
                    } else {
                        floor_grid(&prod.mul(&inv_hi_down))
                    }
                } else if prod.is_negative() {
                    if single_changed {
                        let after = h_lo.add(&prod);
                        if after.is_positive() {
                            let ratio = q_div(&after, h_lo)?;
                            match exact::logarithm::log_interval(&ratio, DUAL_LOG_TERMS) {
                                Opt::Some { value } => floor_grid(&value.lower),
                                Opt::None => floor_grid(&prod.mul(&inv_lo_up)),
                            }
                        } else {
                            floor_grid(&prod.mul(&inv_lo_up))
                        }
                    } else {
                        floor_grid(&prod.mul(&inv_lo_up))
                    }
                } else {
                    Q::zero()
                };
                cash.push(val);
            }
            legs.push(exact::factored::FactoredLeg { column: 0, cash });
        }
        let terms = src
            .terms
            .iter()
            .map(|t| exact::factored::FactoredTerm {
                world: t.world,
                row: rows_idx.new[t.row],
                legs: t.legs.clone(),
                coefficient: t.coefficient.clone(),
            })
            .collect();
        local_scopes.push(exact::factored::FactoredScope {
            worlds: src.worlds,
            base: vec![Q::zero(); src.worlds],
            continuation: vec![Q::zero(); src.worlds],
            legs,
            terms,
        });
    }
    let local_atoms = domain
        .atoms
        .iter()
        .filter(|a| active_row[a.row])
        .map(|a| {
            let mut copy = a.clone();
            copy.row = rows_idx.new[copy.row];
            for test in &mut copy.tests {
                test.scope = scopes_idx.new[test.scope];
            }
            copy
        })
        .collect();
    let local = FactoredDomain {
        free_wealth: Q::zero(),
        columns: 1,
        bounds: rows_idx.select(&domain.bounds),
        scopes: local_scopes,
        atoms: local_atoms,
    };
    let mut matrix = Rows::default();
    let cap_row = matrix.push(Q::one());
    matrix.add(cap_row, 0, Q::one());
    let mut cost = vec![Q::zero()];
    let _events = price_worlds(&mut matrix, &mut cost, &local, Some(&[false]))?;
    let native = cost.len();
    let (matrix, rhs, cost) = matrix.standard(cost);
    let Some(solution) = funding::solve(&matrix, &rhs, &cost, native, 1)? else {
        return Ok(None);
    };
    if !solution.objective.is_negative() {
        return Ok(None);
    }
    let z0 = &solution.primal[0];
    if !z0.is_positive() {
        return Ok(None);
    }
    let raw_rows: Vec<Q> = if *z0 == Q::one() {
        solution.primal[1..1 + local.bounds.len()].to_vec()
    } else {
        solution.primal[1..1 + local.bounds.len()]
            .iter()
            .map(|y| if y.is_zero() { Ok(Q::zero()) } else { q_div(y, z0) })
            .collect::<Result<Vec<_>>>()?
    };
    Ok(Some(rows_idx.restore(&raw_rows)))
}

/// For each *same* outcome with X,H in [L,U], the derivative of log
/// between X and H lies in [1/U,1/L]. Hence log(X/H) is bounded below
/// by min((X-H)/L, (X-H)/U). Minimize both affine forms over the full
/// joint domain at identical nonnegative prices before adding y.b once.
/// This avoids assuming that gains and losses share the same marginal.
pub(super) fn endpoint_floor(domain: &FactoredDomain, units: &[Q], held: &[Q], prices: &[Q]) -> Result<Q> {
    verdict_to_result(check_domain(domain, units))?;
    verdict_to_result(check_domain(domain, held))?;
    if prices.len() != domain.bounds.len() || prices.iter().any(Q::is_negative) {
        return Err(invalid("invalid endpoint prices"));
    }
    let (x_low, x_high) = wealth_range(domain, units);
    let (h_low, h_high) = wealth_range(domain, held);
    let low = x_low.min(&h_low);
    let high = x_high.max(&h_high);
    if !low.is_positive() {
        return Err(invalid("nonpositive endpoint wealth"));
    }
    let delta: Vec<_> = units.iter().zip(held).map(|(u, h)| u.sub(h)).collect();
    let difference = difference_domain(domain, &delta, prices)?;
    let floor = |endpoint: &Q| -> Result<Q> {
        check_deadline()?;
        let slope = q_div(&Q::one(), endpoint)?;
        Ok(exact::factored::secant_minimum(&difference, &Q::zero(), &slope, &delta, prices))
    };
    Ok(floor(&low)?.min(&floor(&high)?).add(&q_dot(prices, &domain.bounds)?))
}

fn certify(
    p: &FactoredProblem,
    hold: &[Q],
    upper: &[Q],
    terms: u64,
    law: &Support,
    mut change: Direction,
) -> Result<Option<(WorstCase, Allocation)>> {
    let d = &p.domain;
    let profile = std::env::var_os("SEMARB_DESK_PROFILE").is_some();
    let start = std::time::Instant::now();
    let before = change.multipliers.iter().filter(|v| !v.is_zero()).count();
    support::restrict_prices(d, hold, &change.units, &mut change.multipliers);
    let trial = Trial::project(d, hold, &change)?;
    let local_hold;
    let (domain, held, mut units, multipliers) = match &trial {
        Some(t) => {
            local_hold = t.columns.select(hold);
            (
                &t.domain,
                local_hold.as_slice(),
                t.columns.select(&change.units),
                t.rows.select(&change.multipliers),
            )
        }
        None => (d.as_ref(), hold, change.units, change.multipliers),
    };
    if profile {
        eprintln!("direction_trial nonzero={} prices_before={before} retained={} columns={} terms={}",
            units.iter().filter(|v| !v.is_zero()).count(), multipliers.iter().filter(|x| !x.is_zero()).count(),
            domain.columns, domain.scopes.iter().map(|s| s.terms.len()).sum::<usize>());
    }
    let mut multipliers = multipliers;
    let marginal = change.marginal;
    let proofs = TrialProofs::get(domain, held, &units, &multipliers, &marginal, terms);
    let marginal_at = marginal_columns(domain);
    let mut trial_index = 0;
    let mut rounded = false;
    let mut next_candidate = 0;
    let mut next_knots = None;
    let mut can_resume = true;
    let (held_low, held_high) = wealth_range(domain, held);
    let mut scale = Q::one();
    let two = Q::from_u64(2);
    let mut last_blocking: Option<(FactoredPoint, Vec<Q>, Q)> = None;
    let mut tried_bracket_prune = false;
    let mut tried_rounded_prune = false;
    if let Some(resume) = proofs.checkpoint.lock().expect("trial state").clone() {
        trial_index = resume.index;
        scale = resume.scale;
        units = resume.units;
        multipliers = resume.prices;
        rounded = resume.rounded;
        next_candidate = resume.candidate;
        next_knots = resume.knots;
        if profile { eprintln!("direction_resume unchanged={trial_index}"); }
    }
    while units != held {
        check_deadline()?;
        // Integer rounding can extinguish a whole component. It then has
        // no marginal value to pay for the component's old shadow prices.
        support::restrict_prices(domain, held, &units, &mut multipliers);
        let (lo, hi) = wealth_range(domain, &units);
        if lo.is_positive() {
            // The secant from the incumbent to a win discounts that win;
            // a loss is charged at the steeper left derivative. A dual
            // that overstates either term fails the original separation.
            // Enclose proposed secants on the tangent grid. All quantities,
            // cash flows and the check of actual wealth coverage remain exact.
            let precision = u32::try_from(terms).map_err(|_| invalid("direction precision"))?.checked_mul(2)
                .ok_or_else(|| invalid("direction precision overflow"))?;
            let mut grid = super::super::two_to(precision);
            let lo = loop {
                let lower = crate::qmath::q_floor_on_grid(&lo, &grid);
                if lower.is_positive() { break lower }
                grid = grid.mul(&grid);
            };
            let floor = |v: &Q| crate::qmath::q_floor_on_grid(v, &grid);
            let ceil = |v: &Q| floor(&v.neg()).neg();
            let hi = ceil(&hi);
            let factor = q_div(&scale, &hi)?;
            let target = marginal.mul(&factor);
            // Refine the *enclosed* held interval. Comparing an outward
            // grid knot to the exact endpoint excludes the interval itself.
            let left = floor(&held_low).max(&lo).min(&hi);
            let right = ceil(&held_high).max(&lo).min(&hi);
            let mut knots = vec![lo.clone(), left.clone(), right.clone(), hi.clone()];
            knots.dedup();
            if knots.len() == 1 {
                knots.push(hi.add(&hi));
            }
            let dual = FactoredDual {
                normalization: Q::zero(),
                rows: multipliers
                    .iter()
                    .zip(&domain.bounds)
                    .zip(&marginal_at)
                    .map(|((v, b), &single)| {
                        if v.is_zero() { return Ok(Q::zero()) }
                        let scaled = if let Some(j) = single.filter(|&j| proofs.units[j] != held[j]) {
                            let actual = units[j].sub(&held[j]).abs();
                            let start = proofs.units[j].sub(&held[j]).abs();
                            if actual == start { v.clone() } else { v.mul(&q_div(&actual, &start)?) }
                        } else {
                            v.mul(&scale)
                        };
                        q_div(&scaled, if b.is_negative() { &lo } else { &hi })
                    })
                    .collect::<Result<_>>()?,
                breakpoints: knots.clone(),
                log_terms: terms,
            };
            // Screen connected credal components on EVERY halving step (not just `rounded || scale == 1`):
            // when a multi-lot bundle scales down from linear LP size (e.g. 15,000 contracts on cheap
            // binaries) into the Kelly zone, `profitable_subset` certifies the winning components on
            // the very first Kelly-sized halving in milliseconds instead of waiting for Pass 2 (`rounded`).
            let subset = support::profitable_subset(domain, held, &units, &dual, &lo, &hi)?;
            if profile && subset.is_some() {
                eprintln!("direction_subset full_columns={} trial={trial_index}", domain.columns);
            }
            let mut common = dual.clone();
            for ((price, bound), value) in common.rows.iter_mut().zip(&domain.bounds).zip(&multipliers) {
                *price = q_div(&value.mul(&scale), if bound.is_negative() { &lo } else { &hi })?;
            }
            // Test the full joint direction before dropping legs via `profitable_subset` so a full
            // joint bundle always takes precedence over a subset; defer `optimal_scaled_dual` lazily
            // until cheap `full` / `subset` / `repriced` candidates fail on this step.
            let repriced = (rounded && common.rows != dual.rows).then(|| (units.clone(), dual, false));
            let full = (!rounded).then(|| (units.clone(), common, false));
            let mut candidates: Vec<(Vec<Q>, FactoredDual, bool)> = full
                .into_iter()
                .chain(subset.map(|(u, d)| (u, d, true)))
                .chain(repriced)
                .collect();
            let checkpoint = |index, candidate, knots| {
                let mut saved = proofs.checkpoint.lock().expect("trial state");
                if saved.as_ref().is_none_or(|prev| prev.index < index) {
                    *saved = Some(Checkpoint {
                        index, scale: scale.clone(), units: units.clone(), prices: multipliers.clone(),
                        rounded, candidate, knots,
                    });
                }
            };
            let mut tried_bracket = false;
            let mut bracket_produced = false;
            let mut i = std::mem::take(&mut next_candidate);
            loop {
                if i >= candidates.len() {
                    // Only solve `optimal_scaled_dual` after cheap `full`/`subset`/`repriced`
                    // candidates failed on this step, and skip multi-leg LP solves while curvature
                    // `hi / lo` is still extreme (`> MAX_MULTI_LEG_CURVATURE_RATIO`), letting fast
                    // halving + `profitable_subset` bring `units` into the Kelly zone first.
                    let changed_count = units.iter().zip(held).filter(|(u, h)| u != h).count();
                    // classified(measured_machine): skip expensive multi-leg optimal_scaled_dual LP solves when hi/lo > 16x (deep outside Kelly curvature; single-leg still runs exact log).
                    const MAX_MULTI_LEG_CURVATURE_RATIO: u64 = 16;
                    let curvature_ok = changed_count <= 1
                        || !q_lt(&lo.mul(&Q::from_u64(MAX_MULTI_LEG_CURVATURE_RATIO)), &hi);
                    if !tried_bracket
                        && !rounded
                        && (lo != hi || held_low != held_high)
                        && curvature_ok
                    {
                        tried_bracket = true;
                        let bound_lo = lo.min(&held_low);
                        let bound_hi = hi.max(&held_high);
                        if let Some(rows) = optimal_scaled_dual(
                            domain, &units, held, &held_low, &held_high, &bound_lo, &bound_hi,
                        )? {
                            bracket_produced = true;
                            let bd = FactoredDual {
                                normalization: Q::zero(),
                                rows,
                                breakpoints: knots.clone(),
                                log_terms: terms,
                            };
                            if let Some((sub_u, sub_d)) =
                                support::profitable_subset(domain, held, &units, &bd, &lo, &hi)?
                            {
                                candidates.push((units.clone(), bd, true));
                                candidates.push((sub_u, sub_d, true));
                            } else {
                                candidates.push((units.clone(), bd, true));
                            }
                            continue;
                        }
                    }
                    break;
                }
                let (cand_units, mut dual, use_endpoints) = candidates[i].clone();
                let mut first_mesh = next_knots.is_none();
                if let Some(knots) = next_knots.take() {
                    dual.breakpoints = knots;
                }
                loop {
                    check_deadline()?;
                    // A fixed-price witness rules out the very first mesh
                    // as well as its refinements. Keep the same trial index
                    // and checkpoint when skipping that first separation.
                    let first = std::mem::take(&mut first_mesh);
                    let mut blocked: Option<(FactoredPoint, Q)> = None;
                    if first {
                        blocked = blocking_witness(
                            domain, &cand_units, held, &dual.rows, &held_low, false, terms,
                        )?
                        .map(|w| (w, held_low.clone()));
                        if blocked.is_none() {
                            blocked = blocking_witness(
                                domain, &cand_units, held, &dual.rows, &held_high, true, terms,
                            )?
                            .map(|w| (w, held_high.clone()));
                        }
                        if blocked.is_none() && q_lt(&lo, &held_low) {
                            blocked = blocking_witness(
                                domain, &cand_units, held, &dual.rows, &lo, false, terms,
                            )?
                            .map(|w| (w, lo.clone()));
                        }
                    }
                    if let Some((pt, ep)) = blocked {
                        if !rounded && (use_endpoints || last_blocking.is_none()) {
                            last_blocking = Some((pt, dual.rows.clone(), ep));
                        }
                        trial_index += 1;
                        if profile { eprintln!("direction_blocked trial={trial_index}"); }
                        break;
                    }
                    if profile {
                        eprintln!("certifying pieces={} scopes={} log_terms={terms} seconds={}", dual.breakpoints.len() - 1, domain.scopes.len(), start.elapsed().as_secs_f64());
                    }
                    let mut gain = verdict_to_result(same_law_lower(domain, &cand_units, held, &dual))?;
                    let endpoints = !gain.is_positive() && use_endpoints && first;
                    if endpoints {
                        gain = endpoint_floor(domain, &cand_units, held, &dual.rows)?;
                        if profile { eprintln!("direction_endpoints positive={}", gain.is_positive()); }
                    }
                    trial_index += 1;
                    if profile {
                        eprintln!("certified trial={trial_index} positive={} seconds={}", gain.is_positive(), start.elapsed().as_secs_f64());
                    }
                    if gain.is_positive() {
                        // A positive gain may fail the current funding rows.
                        // Another cut must reconsider that candidate.
                        can_resume = false;
                        match finalize_certified(
                            p,
                            hold,
                            upper,
                            terms,
                            law,
                            trial.as_ref(),
                            &cand_units,
                            dual,
                            gain,
                            endpoints,
                            profile,
                            start,
                        )? {
                            Some(certified) => return Ok(Some(certified)),
                            None => break,
                        }
                    }
                    let mut refined = Vec::new();
                    for pair in dual.breakpoints.windows(2) {
                        refined.push(pair[0].clone());
                        if q_lt(&pair[0], &left) || q_lt(&right, &pair[1]) {
                            continue;
                        }
                        let width = q_div(&pair[1].sub(&pair[0]), &pair[0])?;
                        if q_lt(&target, &width.mul(&width)) {
                            refined.push(q_div(&pair[0].add(&pair[1]), &two)?);
                        }
                    }
                    refined.push(hi.clone());
                    if refined.len() == dual.breakpoints.len() {
                        break;
                    }
                    dual.breakpoints = refined;
                    if can_resume {
                        checkpoint(trial_index, i, Some(dual.breakpoints.clone()));
                    }
                }
                i += 1;
                if can_resume {
                    checkpoint(trial_index, i, None);
                }
            }
            // When `optimal_scaled_dual` returned a strictly positive relaxed `[lo, hi]` dual yet
            // `blocking_witness` still refuted it on a bundle with Fréchet-relaxed products/atoms
            // or multiple legs inside a single scope (where `profitable_subset` cannot drop
            // individual legs), uniform halving cannot cure the poisoning. Prune the blocked
            // legs/scopes immediately instead of burning halving steps and branch budgets.
            let has_frechet_or_single_scope = !domain.atoms.is_empty()
                || domain
                    .scopes
                    .iter()
                    .any(|s| s.terms.iter().any(|t| t.legs.len() > 1))
                || domain
                    .scopes
                    .iter()
                    .filter(|s| s.legs.iter().any(|l| units[l.column] != held[l.column]))
                    .count()
                    == 1;
            if bracket_produced
                && has_frechet_or_single_scope
                && !tried_bracket_prune
                && !rounded
                && units.iter().zip(held).filter(|(u, h)| u != h).count() > 1
            {
                tried_bracket_prune = true;
                if let Some(certified) = certify_pruned_subset(
                    p,
                    hold,
                    upper,
                    terms,
                    law,
                    trial.as_ref(),
                    domain,
                    held,
                    &units,
                    &proofs.multipliers,
                    &held_low,
                    &held_high,
                    last_blocking.take(),
                    false,
                    profile,
                    start,
                )? {
                    return Ok(Some(certified));
                }
            }
        }
        // A second pass starts strictly below the initial scale.
        let prev_units = units.clone();
        let mut entered_rounded = false;
        loop {
            scale = q_div(&scale, &two)?;
            for (v, h) in units.iter_mut().zip(held) {
                let half = q_div(&v.sub(h).abs(), &two)?.floored().floor.to_q();
                *v = if q_lt(v, h) {
                    h.sub(&half)
                } else {
                    h.add(&half)
                };
            }
            if units != held || rounded {
                break;
            }
            rounded = true;
            entered_rounded = true;
            units.clone_from(&proofs.units);
            multipliers.clone_from(&proofs.multipliers);
            scale = Q::one();
        }
        // Once multi-lot halvings reach the 1-lot floor (`entered_rounded`, e.g. mixed-lot or
        // small-bankroll bundles where halving extinguished 1-lot legs on step 1 leaving only 1
        // surviving column in `prev_units`), reconstruct the full 1-lot active set from
        // `proofs.units` whenever `prev_units` collapsed to <= 1 leg and run witness-guided
        // net-reduced-cost / O(log N) binary pruning before Pass 2.
        if !tried_rounded_prune && entered_rounded {
            let prev_changed = prev_units.iter().zip(held).filter(|(u, h)| u != h).count();
            let one_lot: Vec<Q> = proofs
                .units
                .iter()
                .zip(held)
                .map(|(u, h)| {
                    if u == h {
                        h.clone()
                    } else if q_lt(u, h) {
                        h.sub(&Q::one())
                    } else {
                        h.add(&Q::one())
                    }
                })
                .collect();
            let one_lot_changed = one_lot.iter().zip(held).filter(|(u, h)| u != h).count();
            let prune_seed = if prev_changed > 1 {
                Some((prev_units.as_slice(), last_blocking.take(), false))
            } else if one_lot_changed > 1 {
                Some((one_lot.as_slice(), None, true))
            } else {
                None
            };
            if let Some((seed_units, seed_blocking, test_initial)) = prune_seed {
                tried_rounded_prune = true;
                if let Some(certified) = certify_pruned_subset(
                    p,
                    hold,
                    upper,
                    terms,
                    law,
                    trial.as_ref(),
                    domain,
                    held,
                    seed_units,
                    &proofs.multipliers,
                    &held_low,
                    &held_high,
                    seed_blocking,
                    test_initial,
                    profile,
                    start,
                )? {
                    return Ok(Some(certified));
                }
            }
        }
        if can_resume {
            let mut checkpoint = proofs.checkpoint.lock().expect("trial state");
            if checkpoint.as_ref().is_none_or(|prev| prev.index <= trial_index) {
                *checkpoint = Some(Checkpoint {
                    index: trial_index, scale: scale.clone(), units: units.clone(), prices: multipliers.clone(),
                    rounded, candidate: 0, knots: None,
                });
            }
        }
    }
    if profile {
        let init_nonzero = proofs.units.iter().zip(held).filter(|(u, h)| u != h).count();
        eprintln!(
            "direction_exhausted trials={trial_index} init_nonzero={init_nonzero} pruned_bracket={tried_bracket_prune} pruned_rounded={tried_rounded_prune} scopes={} cols={} atoms={} terms={} seconds={:.3}",
            domain.scopes.len(),
            domain.columns,
            domain.atoms.len(),
            domain.scopes.iter().map(|s| s.terms.len()).sum::<usize>(),
            start.elapsed().as_secs_f64()
        );
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::*;
    use exact::factored::{FactoredLeg, FactoredScope, FactoredTerm};

    #[test]
    fn tangent_cash_units_preserve_prices_and_bound_on_fractional_draw() {
        let two = Q::from_u64(2);
        let three = Q::from_u64(3);
        let scope = FactoredScope {
            worlds: 1,
            base: vec![Q::one()],
            continuation: vec![Q::zero()],
            legs: vec![
                FactoredLeg { column: 0, cash: vec![three.clone()] },
                FactoredLeg { column: 1, cash: vec![two.clone()] },
            ],
            terms: vec![],
        };
        let mut p = super::super::tests::problem(vec![scope], Vec::new(), 2);
        let mut rows = Rows::default();
        let r = rows.push(three);
        rows.add(r, 0, Q::one());
        rows.add(r, 1, two.clone());
        let (a, b, _) = rows.standard(vec![Q::zero(); 2]);
        p.portfolio_a = a.into();
        p.portfolio_b = b.into();
        let point = contact(&p.domain);
        let held = [Q::one(), Q::zero()];
        let caps = [two.clone(), two.clone()];
        let one = Support { points: vec![point.clone()], masses: vec![Q::one()] };
        let checked = upper_tangent(&p, &held, &caps, &one).unwrap();
        // Splitting the mass repeats the original per-world division.
        let split = Support {
            points: vec![point.clone(), point],
            masses: vec![q_div(&Q::one(), &two).unwrap(); 2],
        };
        assert!(checked == upper_tangent(&p, &held, &caps, &split).unwrap());
        assert!(checked.0[r] == q_div(&Q::one(), &Q::from_u64(14)).unwrap());
        assert!(checked.1 == q_div(&two, &Q::from_u64(7)).unwrap());
    }

    #[test]
    fn trial_preserves_held_risk_and_untraded_bits_of_priced_products() {
        let hold = vec![Q::one(), Q::zero(), Q::zero(), Q::zero()];
        let change = Direction {
            units: vec![Q::zero(), Q::zero(), Q::one(), Q::zero()],
            multipliers: vec![Q::zero(), Q::one()],
            marginal: Q::one(),
        };
        let domain = FactoredDomain {
            columns: hold.len(),
            bounds: vec![Q::zero(), Q::one()],
            free_wealth: Q::from_u64(10),
            atoms: vec![],
            scopes: vec![FactoredScope {
                worlds: 2,
                base: vec![Q::zero(), Q::one()],
                continuation: vec![Q::zero(); 2],
                legs: (0..hold.len()).map(|column| FactoredLeg {
                    column,
                    cash: vec![Q::one(), Q::one().neg()],
                }).collect(),
                terms: vec![
                    FactoredTerm { row: 0, world: 0, legs: vec![1], coefficient: Q::one() },
                    FactoredTerm { row: 1, world: 0, legs: vec![2, 3], coefficient: Q::one() },
                ],
            }],
        };
        let mut domain = domain;
        domain.scopes.insert(0, FactoredScope {
            worlds: 2, base: vec![Q::zero(); 2], continuation: vec![Q::zero(); 2],
            legs: vec![], terms: vec![],
        });
        let trial = Trial::project(&domain, &hold, &change).unwrap().unwrap();
        assert_eq!(trial.domain.scopes.len(), 1);
        assert_eq!(trial.columns.old, [0, 2, 3]);
        assert_eq!(trial.domain.scopes[0].terms[0].legs, [1, 2]);
        let mut dual = FactoredDual {
            normalization: Q::zero(),
            rows: change.multipliers.clone(),
            breakpoints: vec![Q::from_u64(9), Q::from_u64(10), Q::from_u64(12)],
            log_terms: 8,
        };
        let full = verdict_to_result(same_law_lower(&domain, &change.units, &hold, &dual)).unwrap();
        dual.rows = trial.rows.select(&dual.rows);
        let sparse = verdict_to_result(same_law_lower(
            &trial.domain,
            &trial.columns.select(&change.units),
            &trial.columns.select(&hold),
            &dual,
        )).unwrap();
        assert!(sparse == full);
    }

    #[test]
    fn endpoint_certificate_matches_every_joint_world_and_fill() {
        use exact::factored::joint::{JointAtom, WorldTest};
        let mut d = FactoredDomain {
            columns: 2,
            free_wealth: Q::from_u64(10),
            bounds: vec![Q::one(); 3],
            scopes: (0..2).map(|column| FactoredScope {
                worlds: 2,
                base: vec![Q::zero(), Q::one()],
                continuation: vec![Q::one(), Q::zero()],
                legs: vec![FactoredLeg {
                    column, cash: vec![Q::one().neg(), Q::from_u64(3)],
                }],
                terms: (0..2).map(|world| FactoredTerm {
                    row: column, world, legs: vec![0], coefficient: Q::one(),
                }).collect(),
            }).collect(),
            atoms: vec![JointAtom {
                row: 2, coefficient: Q::one(),
                tests: (0..2).map(|scope| WorldTest { scope, worlds: vec![1] }).collect(),
            }],
        };
        let x = [Q::one(), Q::zero()];
        let h = [Q::zero(), Q::one()];
        let prices = vec![crate::qmath::q_ratio_u64(1, 5).unwrap(); 3];
        let certified = endpoint_floor(&d, &x, &h, &prices).unwrap();
        let mut least: Option<Q> = None;
        for a in 0..2 {
            for b in 0..2 {
                for fa in [false, true] {
                    for fb in [false, true] {
                        let p = FactoredPoint { worlds: vec![a, b], fills: vec![vec![fa], vec![fb]] };
                        let (wealth, _, rows) = evaluate(&d, &x, &p).unwrap();
                        let held = evaluate(&d, &h, &p).unwrap().0;
                        let delta = wealth.sub(&held);
                        let credit = q_dot(&prices, &d.bounds).unwrap().sub(&q_dot(&prices, &rows).unwrap());
                        let value = q_div(&delta, &Q::from_u64(9)).unwrap()
                            .min(&q_div(&delta, &Q::from_u64(15)).unwrap()).add(&credit);
                        let Opt::Some { value: log } = log_interval(&q_div(&wealth, &held).unwrap(), 16)
                            else { panic!("positive joint wealth") };
                        assert!(!q_lt(&log.upper.add(&credit), &value));
                        least = Some(match least {
                            Some(v) => v.min(&value),
                            None => value,
                        });
                    }
                }
            }
        }
        assert!(least == Some(certified));
        assert!(endpoint_floor(&d, &x, &h, &[]).is_err());
        assert!(endpoint_floor(&d, &x, &h, &[Q::one().neg(), Q::zero(), Q::zero()]).is_err());
        d.free_wealth = Q::one();
        assert!(endpoint_floor(&d, &x, &[Q::zero(), Q::zero()], &prices).is_err());
        assert!(endpoint_floor(&d, &[Q::zero(), Q::zero()], &h, &prices).is_err());
    }

    #[test]
    fn blocked_first_mesh_preserves_the_smaller_repriced_fill() {
        use crate::qmath::q_ratio_u64;
        let scope = FactoredScope {
            worlds: 2,
            base: vec![Q::zero(); 2],
            continuation: vec![Q::zero(); 2],
            legs: vec![FactoredLeg { column: 0, cash: vec![Q::one(), Q::one().neg()] }],
            terms: vec![FactoredTerm {
                row: 0, world: 0, legs: vec![0], coefficient: Q::one(),
            }],
        };
        let p = super::super::tests::problem(vec![scope], vec![q_ratio_u64(3, 5).unwrap()], 1);
        let law = support::feasible(&p.domain).unwrap();
        let hold = [Q::zero()];
        let initial = [Q::from_u64(3)];
        let cold = |size: u64, price: Q| {
            let dual = FactoredDual {
                normalization: Q::zero(), rows: vec![price],
                breakpoints: vec![Q::from_u64(10 - size), Q::from_u64(10), Q::from_u64(10 + size)],
                log_terms: 8,
            };
            let units = [Q::from_u64(size)];
            let gain = verdict_to_result(same_law_lower(&p.domain, &units, &hold, &dual)).unwrap();
            let blocked = blocks_refinement(&p.domain, &units, &hold, &dual.rows, &Q::from_u64(10), false, 8).unwrap();
            assert_eq!(blocked, !gain.is_positive());
            gain
        };
        assert!(!cold(3, q_ratio_u64(6, 13).unwrap()).is_positive());
        assert!(!cold(1, q_ratio_u64(3, 11).unwrap()).is_positive());
        let expected = cold(1, q_ratio_u64(2, 11).unwrap());
        assert!(expected.is_positive());
        for _ in 0..2 {
            let trial = Direction {
                units: initial.to_vec(), multipliers: vec![Q::from_u64(6)], marginal: q_ratio_u64(3, 5).unwrap(),
            };
            let (_, best) = certify(&p, &hold, &initial, 8, &law, trial).unwrap().unwrap();
            assert!(
                best.units[0].is_positive() && !q_lt(&best.gain, &expected),
                "optimal bracket dual must certify at least the halved size-1 gain without falsely blocking"
            );
            assert!(!q_lt(&best.upper, &best.gain));
        }
    }

    #[test]
    fn publication_screen_retains_joint_rows_and_rejects_an_unprofitable_component() {
        let scope = |column, payoff| FactoredScope {
            worlds: 1,
            base: vec![Q::zero()],
            continuation: vec![Q::zero()],
            legs: vec![FactoredLeg { column, cash: vec![payoff] }],
            terms: vec![FactoredTerm {
                row: column, world: 0, legs: vec![0], coefficient: Q::one(),
            }],
        };
        let mut domain = FactoredDomain {
            columns: 2, bounds: vec![Q::one(); 2],
            free_wealth: Q::from_u64(10), atoms: vec![],
            scopes: vec![scope(0, Q::one()), scope(1, Q::one().neg())],
        };
        let dual = FactoredDual {
            normalization: Q::zero(),
            rows: vec![crate::qmath::q_ratio_u64(1, 11).unwrap(); 2],
            breakpoints: vec![Q::from_u64(9), Q::from_u64(10), Q::from_u64(11)],
            log_terms: 8,
        };
        let held = vec![Q::zero(); 2];
        let units = vec![Q::one(); 2];
        let propose = |d: &FactoredDomain| support::profitable_subset(
            d, &held, &units, &dual, &Q::from_u64(9), &Q::from_u64(11),
        ).unwrap();
        let (subset, prices) = propose(&domain).unwrap();
        // The loss can fill by itself. Its supporting world defeats the
        // full proposal at these prices but leaves the subset certifiable.
        for high in [false, true] {
            assert!(blocks_refinement(
                &domain, &units, &held, &dual.rows, &domain.free_wealth, high, 8,
            ).unwrap());
            assert!(!blocks_refinement(
                &domain, &subset, &held, &prices.rows, &domain.free_wealth, high, 8,
            ).unwrap());
        }
        let mut refined = dual.clone();
        for _ in 0..4 {
            let cold = verdict_to_result(same_law_lower(&domain, &units, &held, &refined)).unwrap();
            assert!(!cold.is_positive());
            let mut next = Vec::new();
            for pair in refined.breakpoints.windows(2) {
                next.push(pair[0].clone());
                next.push(q_div(&pair[0].add(&pair[1]), &Q::from_u64(2)).unwrap());
            }
            next.push(refined.breakpoints.last().unwrap().clone());
            refined.breakpoints = next;
        }
        assert!(subset == [Q::one(), Q::zero()] && prices.rows[1].is_zero());
        let gain = verdict_to_result(same_law_lower(&domain, &subset, &held, &prices)).unwrap();
        assert!(gain.is_positive());
        assert!(endpoint_floor(&domain, &subset, &held, &prices.rows).unwrap().is_positive());
        assert!(!endpoint_floor(&domain, &units, &held, &dual.rows).unwrap().is_positive());
        // With two independent held risks the coarse common mesh fails,
        // even though the same joint proposal has an exact endpoint proof.
        let risk = FactoredScope {
            worlds: 2, base: vec![Q::zero(), Q::from_u64(10)],
            continuation: vec![Q::zero(); 2], legs: vec![], terms: vec![],
        };
        let mut scopes = domain.scopes.clone();
        scopes.extend([risk.clone(), risk]);
        let p = super::super::tests::problem(scopes, domain.bounds.clone(), 3);
        let law = support::feasible(&p.domain).unwrap();
        let hold = vec![Q::zero(); 3];
        let upper = vec![Q::one(), Q::one(), Q::zero()];
        let change = Direction {
            units: upper.clone(), multipliers: vec![Q::one(); 2], marginal: Q::one(),
        };
        let (_, best) = certify(&p, &hold, &upper, 8, &law, change).unwrap().unwrap();
        assert!(best.units == [Q::one(), Q::zero(), Q::zero()]);
        let cold = verdict_to_result(same_law_lower(&p.domain, &best.units, &hold, &best.worst.dual)).unwrap();
        assert!(!cold.is_positive());
        assert!(best.gain.is_positive() && !q_lt(&best.upper, &best.gain));
        assert!(best.gain == endpoint_floor(&p.domain, &best.units, &hold, &best.worst.dual.rows).unwrap());
        domain.scopes[1].terms.push(FactoredTerm {
            row: 0, world: 0, legs: vec![0], coefficient: Q::one(),
        });
        assert!(propose(&domain).is_none());
    }

    #[test]
    fn an_outward_held_knot_still_refines_until_the_gain_is_certified() {
        let base = crate::qmath::q_ratio_u64(10, 3).unwrap();
        let tick = crate::qmath::q_ratio_u64(1, 10).unwrap();
        let held_risk = FactoredScope {
            worlds: 2,
            base: vec![Q::zero(), base],
            continuation: vec![Q::zero(); 2],
            legs: vec![],
            terms: vec![],
        };
        let fill = FactoredScope {
            worlds: 1, base: vec![Q::zero()], continuation: vec![Q::zero()],
            legs: vec![FactoredLeg { column: 0, cash: vec![tick.clone()] }],
            terms: vec![FactoredTerm {
                row: 0, world: 0, legs: vec![0], coefficient: Q::one(),
            }],
        };
        let columns = 257;
        let p = super::super::tests::problem(vec![held_risk.clone(), held_risk, fill], vec![Q::one()], columns);
        let law = support::feasible(&p.domain).unwrap();
        let held = vec![Q::zero(); columns];
        let mut upper = held.clone();
        upper[0] = Q::one();
        let run = || {
            let change = Direction {
                units: upper.clone(),
                multipliers: vec![tick.clone()],
                marginal: tick.clone(),
            };
            certify(&p, &held, &upper, 8, &law, change).unwrap().unwrap()
        };
        let (base, result) = run();
        let _permit = crate::sparse_portfolio::numerical::PROOF_DISPATCH.lock().unwrap();
        let (serial_base, serial) = run();
        assert!(base.dual == serial_base.dual && result.worst.dual == serial.worst.dual);
        assert!(result.gain == serial.gain && result.upper == serial.upper);
        assert!(result.units == serial.units && result.prices == serial.prices);
        assert!(result.gain.is_positive() && result.worst.dual.breakpoints.len() > 4);
        let checked = verdict_to_result(same_law_lower(
            &p.domain, &result.units, &held, &result.worst.dual,
        )).unwrap();
        assert!(checked == result.gain);
    }

    #[test]
    fn direction_certify_blocks_curvature_refuted_bracket_dual_before_mesh_explosion() {
        // Locking regression test for W1B (live cut=569002111 / 610163833 `pieces=6851` storm):
        // With stochastic open holdings (`held_low = 100 < held_high = 120`) and a tiny marginal
        // `target`, a binary leg whose loss world has positive linear `(X-H)/H + credit > 0` yet
        // negative concave `log(X/H) + credit <= 0` must be refuted immediately on the first
        // witness check (zero exponential mesh refinement into thousands of pieces).
        let held_risk = FactoredScope {
            worlds: 2,
            base: vec![Q::zero(), Q::from_u64(20)],
            continuation: vec![Q::zero(); 2],
            legs: Vec::new(),
            terms: Vec::new(),
        };
        // Candidate leg: +20 in world 0 (P >= 51/100), -20 in world 1.
        // At `units = [2]`, cash = +40 / -40 on `H = 100`: `log(60/100) ≈ -0.5108` vs
        // `log(140/100) ≈ +0.3365`, so even at `y = 0.42`:
        // - linear `(X - H)/H + credit` on loss world (X=60, H=100, A=0): `-0.40 + 0.42 * 0.51 = -0.1858`,
        // - and at `y = 0.85`: linear on loss world is `-0.40 + 0.85 * 0.51 = +0.0335 > 0`,
        //   while exact `log(60/100) + 0.85 * 0.51 = -0.5108 + 0.4335 = -0.0773 < 0`!
        let bet = FactoredScope {
            worlds: 2,
            base: vec![Q::zero(); 2],
            continuation: vec![Q::zero(); 2],
            legs: vec![FactoredLeg {
                column: 0,
                cash: vec![Q::from_u64(20), Q::from_u64(20).neg()],
            }],
            terms: vec![FactoredTerm {
                row: 0,
                world: 0,
                legs: vec![0],
                coefficient: Q::one(),
            }],
        };
        let domain = FactoredDomain {
            free_wealth: Q::from_u64(100),
            columns: 1,
            bounds: vec![crate::qmath::q_ratio_u64(51, 100).unwrap()],
            scopes: vec![held_risk.clone(), bet.clone()],
            atoms: Vec::new(),
        };
        let held = vec![Q::zero()];
        let units = vec![Q::from_u64(2)];
        let y_curv = vec![crate::qmath::q_ratio_u64(85, 100).unwrap()];
        // Verify the exact curvature regime: linear witness at H=100 is positive, exact log is negative!
        let loss_world = FactoredPoint {
            worlds: vec![0, 1],
            fills: vec![vec![], vec![true]],
        };
        let (x, _, act) = evaluate(&domain, &units, &loss_world).unwrap();
        let (h, _, _) = evaluate(&domain, &held, &loss_world).unwrap();
        let credit = q_dot(&y_curv, &domain.bounds).unwrap().sub(&q_dot(&y_curv, &act).unwrap());
        assert!(x.sub(&h).add(&h.mul(&credit)).is_positive(), "test setup: linear upper must be positive");
        assert!(
            blocks_refinement(&domain, &units, &held, &y_curv, &Q::from_u64(60), false, 8).unwrap(),
            "exact log_interval witness at endpoint=lo must refute curvature-negative dual immediately"
        );

        // Now run full `certify` with tiny `marginal` (`1/100000`, which would otherwise force
        // thousands of `[100, 120]` breakpoint splits on any unblocked `use_endpoints = true` dual):
        // `units = [2]` is concave-negative on `H in [100, 120]`, while halving to `[1]` is also
        // concave-negative (`0.51*ln(120/100) + 0.49*ln(80/100) < 0` on `H=100`!), so `certify`
        // must finish fast with zero mesh explosion!
        let p = FactoredProblem {
            domain: domain.into(),
            portfolio_a: SparseMatrix {
                rows: 1,
                columns: 2,
                coefficients: vec![
                    SparseCoefficient { row: 0, column: 0, value: Q::one() },
                    SparseCoefficient { row: 0, column: 1, value: Q::one() },
                ],
            }
            .into(),
            portfolio_b: vec![Q::from_u64(2)].into(),
        };
        let law = support::feasible(&p.domain).unwrap();
        let trial = Direction {
            units: vec![Q::from_u64(2)],
            multipliers: vec![Q::from_u64(20)],
            marginal: crate::qmath::q_ratio_u64(1, 100_000).unwrap(),
        };
        let t0 = std::time::Instant::now();
        let result = certify(&p, &held, &[Q::from_u64(2)], 8, &law, trial).unwrap();
        let elapsed_ms = t0.elapsed().as_millis();
        assert!(result.is_none(), "concave-negative binary leg must not falsely certify");
        assert!(
            elapsed_ms < 250,
            "certify took {elapsed_ms} ms on refuted bracket dual (expected < 250 ms, zero mesh storm)"
        );
    }

    #[test]
    fn witness_guided_pruning_certifies_winning_scopes_when_poisoned_scope_blocks_bundle() {
        // 4-scope bundle sharing one cash pool: scopes 0..3 have genuine +EV binary bets
        // (`P(win) >= 0.70`, +1 on win / -1 on loss), while scope 3 is a losing leg
        // (`P(win) >= 0.10`, +1 on win / -10 on loss) that poisons the combined 4-leg bundle at
        // every scale (`scale = 1, 1/2, ...`). Witness-guided pruning must drop scope 3 and
        // certify the 3 winning legs directly via `certify` instead of returning `None` into Search.
        let p_good = crate::qmath::q_ratio_u64(7, 10).unwrap();
        let p_bad = crate::qmath::q_ratio_u64(1, 10).unwrap();
        let mut scopes = Vec::new();
        for s in 0..3usize {
            scopes.push(FactoredScope {
                worlds: 2,
                base: vec![Q::zero(), Q::zero()],
                continuation: vec![Q::zero(), Q::zero()],
                legs: vec![FactoredLeg {
                    column: s,
                    cash: vec![Q::one().neg(), Q::one()],
                }],
                terms: vec![
                    FactoredTerm {
                        row: s,
                        world: 1,
                        legs: vec![0],
                        coefficient: Q::one(),
                    },
                ],
            });
        }
        scopes.push(FactoredScope {
            worlds: 2,
            base: vec![Q::zero(), Q::zero()],
            continuation: vec![Q::zero(), Q::zero()],
            legs: vec![FactoredLeg {
                column: 3,
                cash: vec![Q::from_u64(10).neg(), Q::one()],
            }],
            terms: vec![FactoredTerm {
                row: 3,
                world: 1,
                legs: vec![0],
                coefficient: Q::one(),
            }],
        });
        let domain = FactoredDomain {
            free_wealth: Q::from_u64(100),
            columns: 4,
            scopes,
            bounds: vec![p_good.clone(), p_good.clone(), p_good, p_bad],
            atoms: Vec::new(),
        };
        let p = FactoredProblem {
            domain: domain.into(),
            portfolio_a: SparseMatrix {
                rows: 1,
                columns: 5,
                coefficients: vec![
                    SparseCoefficient { row: 0, column: 0, value: Q::one() },
                    SparseCoefficient { row: 0, column: 1, value: Q::one() },
                    SparseCoefficient { row: 0, column: 2, value: Q::one() },
                    SparseCoefficient { row: 0, column: 3, value: Q::from_u64(10) },
                    SparseCoefficient { row: 0, column: 4, value: Q::one() },
                ],
            }
            .into(),
            portfolio_b: vec![Q::from_u64(50)].into(),
        };
        let held = vec![Q::zero(); 4];
        let upper = vec![Q::from_u64(10); 4];
        let law = support::feasible(&p.domain).unwrap();
        let trial = Direction {
            units: vec![Q::one(), Q::one(), Q::one(), Q::one()],
            multipliers: vec![Q::one(); 4],
            marginal: crate::qmath::q_ratio_u64(1, 1000).unwrap(),
        };
        let t0 = std::time::Instant::now();
        let (_, alloc) = certify(&p, &held, &upper, 8, &law, trial)
            .expect("certify succeeds")
            .expect("witness-guided pruning must certify the 3 winning scopes without falling into Search");
        let elapsed_ms = t0.elapsed().as_millis();
        assert!(alloc.gain.is_positive(), "certified subset must have positive log growth");
        assert!(alloc.units[3].is_zero(), "poisoned scope 3 must be pruned to 0");
        assert!(
            alloc.units[0].is_positive()
                && alloc.units[1].is_positive()
                && alloc.units[2].is_positive(),
            "all 3 winning scopes must survive pruning"
        );
        assert!(
            elapsed_ms < 500,
            "witness-guided pruning took {elapsed_ms} ms (expected < 500 ms)"
        );
    }

    #[test]
    fn sub_one_lot_continuous_direction_tests_single_lot_before_falling_into_search() {
        // Verify `incumbent` certifies a 1-lot positive-growth leg directly without falling into
        // `Search::solve` (including when fractional continuous primal coordinates round down).
        let p_win = crate::qmath::q_ratio_u64(7, 10).unwrap();
        let domain = FactoredDomain {
            free_wealth: Q::from_u64(100),
            columns: 1,
            scopes: vec![FactoredScope {
                worlds: 2,
                base: vec![Q::zero(), Q::zero()],
                continuation: vec![Q::zero(), Q::zero()],
                legs: vec![FactoredLeg {
                    column: 0,
                    cash: vec![Q::one().neg(), Q::one()],
                }],
                terms: vec![FactoredTerm {
                    row: 0,
                    world: 1,
                    legs: vec![0],
                    coefficient: Q::one(),
                }],
            }],
            bounds: vec![p_win],
            atoms: Vec::new(),
        };
        let p = FactoredProblem {
            domain: domain.into(),
            portfolio_a: SparseMatrix {
                rows: 1,
                columns: 2,
                coefficients: vec![
                    SparseCoefficient { row: 0, column: 0, value: Q::one() },
                    SparseCoefficient { row: 0, column: 1, value: Q::one() },
                ],
            }
            .into(),
            portfolio_b: vec![Q::one()].into(),
        };
        let held = vec![Q::zero()];
        let upper = vec![Q::one()];
        let mut cached = None;
        let mut screened = None;
        let (_, alloc) = incumbent(&p, &held, &upper, 8, &mut cached, &mut screened)
            .expect("incumbent succeeds")
            .expect("1-lot positive-growth leg must certify directly");
        assert!(alloc.units[0] == Q::one() && alloc.gain.is_positive());
    }

    #[test]
    fn multi_leg_pure_cash_kelly_certifies_via_endpoint_slopes_and_prunes_poisoned_scopes() {
        // Live-shaped PMUS scenario ($132 pure cash, 12 winning scopes + 12 negative-edge scopes
        // whose raw downside (-$2) is SMALLER than the winners' downside (-$3), while total bundle
        // EV is negative so raw-cash pruning would delete all 12 winners first, whereas net-witness
        // pruning drops ONLY the 12 poisoned scopes and certifies all 12 winners via [lo, hi] slopes).
        let p_win = crate::qmath::q_ratio_u64(68, 100).unwrap();
        let p_bad = crate::qmath::q_ratio_u64(5, 100).unwrap();
        let n_good = 12usize;
        let n_bad = 12usize;
        let total = n_good + n_bad;
        let mut scopes = Vec::with_capacity(total);
        let mut bounds = Vec::with_capacity(total);
        let mut coeffs = Vec::new();
        for i in 0..n_good {
            // Winning scope: risks $3 to make +$3 with P(win) >= 0.68 (EV = +$1.08, raw loss -$3).
            scopes.push(FactoredScope {
                worlds: 2,
                base: vec![Q::zero(), Q::zero()],
                continuation: vec![Q::zero(), Q::zero()],
                legs: vec![FactoredLeg {
                    column: i,
                    cash: vec![Q::from_u64(3).neg(), Q::from_u64(3)],
                }],
                terms: vec![FactoredTerm {
                    row: i,
                    world: 1,
                    legs: vec![0],
                    coefficient: Q::one(),
                }],
            });
            bounds.push(p_win.clone());
            coeffs.push(SparseCoefficient {
                row: 0,
                column: i,
                value: Q::from_u64(3),
            });
        }
        for k in 0..n_bad {
            // Poisoned scope: smaller raw loss -$2 (< winners' -$3), bad odds P(win) >= 0.05 (EV = -$1.85).
            let i = n_good + k;
            scopes.push(FactoredScope {
                worlds: 2,
                base: vec![Q::zero(), Q::zero()],
                continuation: vec![Q::zero(), Q::zero()],
                legs: vec![FactoredLeg {
                    column: i,
                    cash: vec![Q::from_u64(2).neg(), Q::one()],
                }],
                terms: vec![FactoredTerm {
                    row: i,
                    world: 1,
                    legs: vec![0],
                    coefficient: Q::one(),
                }],
            });
            bounds.push(p_bad.clone());
            coeffs.push(SparseCoefficient {
                row: 0,
                column: i,
                value: Q::from_u64(2),
            });
        }
        coeffs.push(SparseCoefficient {
            row: 0,
            column: total,
            value: Q::one(),
        });
        let domain = FactoredDomain {
            free_wealth: Q::from_u64(132),
            columns: total,
            scopes,
            bounds,
            atoms: Vec::new(),
        };
        let p = FactoredProblem {
            domain: domain.into(),
            portfolio_a: SparseMatrix {
                rows: 1,
                columns: total + 1,
                coefficients: coeffs,
            }
            .into(),
            portfolio_b: vec![Q::from_u64(132)].into(),
        };
        let held = vec![Q::zero(); total];
        let upper = vec![Q::one(); total];
        let law = support::feasible(&p.domain).unwrap();
        let trial = Direction {
            units: vec![Q::one(); total],
            multipliers: (0..total)
                .map(|i| if i < n_good { Q::from_u64(6) } else { Q::from_u64(3) })
                .collect(),
            marginal: crate::qmath::q_ratio_u64(1, 1000).unwrap(),
        };
        let t0 = std::time::Instant::now();
        let (_, alloc) = certify(&p, &held, &upper, 8, &law, trial)
            .expect("certify succeeds")
            .expect("net-witness pruning must certify all 12 winning scopes on pure cash");
        let elapsed_ms = t0.elapsed().as_millis();
        assert!(alloc.gain.is_positive(), "certified bundle must have positive log growth");
        for (i, u) in alloc.units.iter().enumerate().take(n_good) {
            assert!(
                u.is_positive(),
                "winning scope {i} must survive pruning (raw-cash bug would have deleted it)"
            );
        }
        for k in 0..n_bad {
            assert!(
                alloc.units[n_good + k].is_zero(),
                "poisoned scope {} must be pruned to 0",
                n_good + k
            );
        }
        assert!(
            elapsed_ms < 500,
            "multi-leg net-witness pruning took {elapsed_ms} ms (expected < 500 ms)"
        );
    }

    #[test]
    fn small_bankroll_one_lot_bundle_binary_prunes_to_kelly_subset_instead_of_halving_to_zero() {
        // Live-shaped Kalshi scenario ($20.49 bankroll, 45 1-lot winning bets risking $0.45 each =
        // $20.25 total -> lo = $0.24, U/L > 180x, and integer quantity halving drops all 1-lot
        // bets to 0). Binary scope pruning must certify a positive Kelly subset in < 500 ms.
        let bankroll = crate::qmath::q_ratio_u64(2049, 100).unwrap();
        let risk = crate::qmath::q_ratio_u64(45, 100).unwrap();
        let win = crate::qmath::q_ratio_u64(55, 100).unwrap();
        let p_win = crate::qmath::q_ratio_u64(75, 100).unwrap();
        let n = 45usize;
        let mut scopes = Vec::with_capacity(n);
        let mut bounds = Vec::with_capacity(n);
        let mut coeffs = Vec::new();
        for i in 0..n {
            scopes.push(FactoredScope {
                worlds: 2,
                base: vec![Q::zero(), Q::zero()],
                continuation: vec![Q::zero(), Q::zero()],
                legs: vec![FactoredLeg {
                    column: i,
                    cash: vec![risk.neg(), win.clone()],
                }],
                terms: vec![FactoredTerm {
                    row: i,
                    world: 1,
                    legs: vec![0],
                    coefficient: Q::one(),
                }],
            });
            bounds.push(p_win.clone());
            coeffs.push(SparseCoefficient {
                row: 0,
                column: i,
                value: risk.clone(),
            });
        }
        coeffs.push(SparseCoefficient {
            row: 0,
            column: n,
            value: Q::one(),
        });
        let domain = FactoredDomain {
            free_wealth: bankroll.clone(),
            columns: n,
            scopes,
            bounds,
            atoms: Vec::new(),
        };
        let p = FactoredProblem {
            domain: domain.into(),
            portfolio_a: SparseMatrix {
                rows: 1,
                columns: n + 1,
                coefficients: coeffs,
            }
            .into(),
            portfolio_b: vec![bankroll].into(),
        };
        let held = vec![Q::zero(); n];
        let upper = vec![Q::one(); n];
        let law = support::feasible(&p.domain).unwrap();
        let trial = Direction {
            units: vec![Q::one(); n],
            multipliers: vec![Q::one(); n],
            marginal: crate::qmath::q_ratio_u64(1, 1000).unwrap(),
        };
        let t0 = std::time::Instant::now();
        let (_, alloc) = certify(&p, &held, &upper, 8, &law, trial)
            .expect("certify succeeds")
            .expect("binary scope pruning must certify a Kelly-sized subset of the 45 1-lot bets");
        let elapsed_ms = t0.elapsed().as_millis();
        let kept = alloc.units.iter().filter(|u| u.is_positive()).count();
        assert!(alloc.gain.is_positive(), "certified subset must have positive log growth");
        assert!(
            kept >= 5 && kept < n,
            "expected Kelly subset between 5 and 44 of 45 1-lot bets, got {kept}"
        );
        assert!(
            elapsed_ms < 500,
            "Kalshi 45-scope 1-lot binary pruning took {elapsed_ms} ms (expected < 500 ms)"
        );
    }

    #[test]
    fn high_quantity_pmus_bundle_certifies_winning_subset_on_pass_one_without_search_fallback() {
        // Live-shaped PMUS Decision #680 scenario ($132 bankroll, 6 high-quantity winning binary
        // legs at 1c risking $0.008 to win $0.992 starting at linear LP size `units = 15,000`
        // contracts each, mixed with 4 poisoned negative-edge legs). Pass 1 `profitable_subset`
        // must certify all 6 winning legs at Kelly size in < 200 ms without waiting for Pass 2.
        let risk = crate::qmath::q_ratio_u64(8, 1000).unwrap();
        let win = crate::qmath::q_ratio_u64(992, 1000).unwrap();
        let bad_risk = crate::qmath::q_ratio_u64(40, 1000).unwrap();
        let bad_win = crate::qmath::q_ratio_u64(960, 1000).unwrap();
        let p_good = crate::qmath::q_ratio_u64(25, 1000).unwrap();
        let p_bad = crate::qmath::q_ratio_u64(1, 1000).unwrap();
        let n_good = 6usize;
        let n_bad = 4usize;
        let total = n_good + n_bad;
        let mut scopes = Vec::with_capacity(total);
        let mut bounds = Vec::with_capacity(total);
        let mut coeffs = Vec::new();
        for i in 0..total {
            let (leg_risk, leg_win) = if i < n_good {
                (risk.clone(), win.clone())
            } else {
                (bad_risk.clone(), bad_win.clone())
            };
            scopes.push(FactoredScope {
                worlds: 2,
                base: vec![Q::zero(), Q::zero()],
                continuation: vec![Q::zero(), Q::zero()],
                legs: vec![FactoredLeg {
                    column: i,
                    cash: vec![leg_risk.neg(), leg_win],
                }],
                terms: vec![FactoredTerm {
                    row: i,
                    world: 1,
                    legs: vec![0],
                    coefficient: Q::one(),
                }],
            });
            bounds.push(if i < n_good {
                p_good.clone()
            } else {
                p_bad.clone()
            });
            coeffs.push(SparseCoefficient {
                row: 0,
                column: i,
                value: if i < n_good {
                    risk.clone()
                } else {
                    bad_risk.clone()
                },
            });
        }
        coeffs.push(SparseCoefficient {
            row: 0,
            column: total,
            value: Q::one(),
        });
        let domain = FactoredDomain {
            free_wealth: Q::from_u64(132),
            columns: total,
            scopes,
            bounds,
            atoms: Vec::new(),
        };
        let p = FactoredProblem {
            domain: domain.into(),
            portfolio_a: SparseMatrix {
                rows: 1,
                columns: total + 1,
                coefficients: coeffs,
            }
            .into(),
            portfolio_b: vec![Q::from_u64(132)].into(),
        };
        let held = vec![Q::zero(); total];
        let upper = vec![Q::from_u64(15_000); total];
        let law = support::feasible(&p.domain).unwrap();
        let trial = Direction {
            units: vec![Q::from_u64(15_000); total],
            multipliers: vec![Q::from_u64(15_000); total],
            marginal: crate::qmath::q_ratio_u64(1, 1000).unwrap(),
        };
        let t0 = std::time::Instant::now();
        let (_, alloc) = certify(&p, &held, &upper, 8, &law, trial)
            .expect("certify succeeds")
            .expect("Pass 1 profitable_subset must certify the 6 Kelly-sized winning legs");
        let elapsed_ms = t0.elapsed().as_millis();
        assert!(alloc.gain.is_positive(), "certified bundle must have positive log growth");
        for (i, u) in alloc.units.iter().enumerate().take(n_good) {
            assert!(u.is_positive(), "winning PMUS leg {i} must survive Pass 1 subset");
        }
        for k in 0..n_bad {
            assert!(
                alloc.units[n_good + k].is_zero(),
                "poisoned PMUS leg {} must be dropped",
                n_good + k
            );
        }
        assert!(
            elapsed_ms < 500,
            "high-quantity PMUS Pass 1 certification took {elapsed_ms} ms (expected < 500 ms)"
        );
    }

    #[test]
    fn mixed_lot_kalshi_bundle_recovers_all_one_lot_legs_on_entered_rounded() {
        // Live-shaped Kalshi scenario ($20.49 bankroll): 1 large-quantity negative-edge leg
        // (`qty = 64`) mixed with 24 winning 1-lot legs (`qty = 1`, risking $0.85 to win $0.20 at
        // p >= 0.90). Halving wipes all 24 1-lot legs on step 1, leaving only the 1 large leg in
        // `prev_units` when `entered_rounded` fires. Reconstructing `one_lot` from `proofs.units`
        // must recover the winning Kalshi subset in < 500 ms.
        let bankroll = crate::qmath::q_ratio_u64(2049, 100).unwrap();
        let bad_risk = crate::qmath::q_ratio_u64(30, 100).unwrap();
        let bad_win = crate::qmath::q_ratio_u64(70, 100).unwrap();
        let p_bad = crate::qmath::q_ratio_u64(20, 100).unwrap();
        let good_risk = crate::qmath::q_ratio_u64(85, 100).unwrap();
        let good_win = crate::qmath::q_ratio_u64(20, 100).unwrap();
        let p_good = crate::qmath::q_ratio_u64(90, 100).unwrap();
        let n = 25usize;
        let mut scopes = Vec::with_capacity(n);
        let mut bounds = Vec::with_capacity(n);
        let mut coeffs = Vec::new();
        let mut start_units = Vec::with_capacity(n);
        let mut upper = Vec::with_capacity(n);
        for i in 0..n {
            if i == 0 {
                scopes.push(FactoredScope {
                    worlds: 2,
                    base: vec![Q::zero(), Q::zero()],
                    continuation: vec![Q::zero(), Q::zero()],
                    legs: vec![FactoredLeg {
                        column: i,
                        cash: vec![bad_risk.neg(), bad_win.clone()],
                    }],
                    terms: vec![FactoredTerm {
                        row: i,
                        world: 1,
                        legs: vec![0],
                        coefficient: Q::one(),
                    }],
                });
                bounds.push(p_bad.clone());
                coeffs.push(SparseCoefficient {
                    row: 0,
                    column: i,
                    value: bad_risk.clone(),
                });
                start_units.push(Q::from_u64(64));
                upper.push(Q::from_u64(64));
            } else {
                scopes.push(FactoredScope {
                    worlds: 2,
                    base: vec![Q::zero(), Q::zero()],
                    continuation: vec![Q::zero(), Q::zero()],
                    legs: vec![FactoredLeg {
                        column: i,
                        cash: vec![good_risk.neg(), good_win.clone()],
                    }],
                    terms: vec![FactoredTerm {
                        row: i,
                        world: 1,
                        legs: vec![0],
                        coefficient: Q::one(),
                    }],
                });
                bounds.push(p_good.clone());
                coeffs.push(SparseCoefficient {
                    row: 0,
                    column: i,
                    value: good_risk.clone(),
                });
                start_units.push(Q::one());
                upper.push(Q::one());
            }
        }
        coeffs.push(SparseCoefficient {
            row: 0,
            column: n,
            value: Q::one(),
        });
        let domain = FactoredDomain {
            free_wealth: bankroll.clone(),
            columns: n,
            scopes,
            bounds,
            atoms: Vec::new(),
        };
        let p = FactoredProblem {
            domain: domain.into(),
            portfolio_a: SparseMatrix {
                rows: 1,
                columns: n + 1,
                coefficients: coeffs,
            }
            .into(),
            portfolio_b: vec![bankroll].into(),
        };
        let held = vec![Q::zero(); n];
        let law = support::feasible(&p.domain).unwrap();
        let trial = Direction {
            units: start_units,
            multipliers: vec![Q::one(); n],
            marginal: crate::qmath::q_ratio_u64(1, 1000).unwrap(),
        };
        let t0 = std::time::Instant::now();
        let (_, alloc) = certify(&p, &held, &upper, 8, &law, trial)
            .expect("certify succeeds")
            .expect("one_lot reconstruction must recover Kalshi's winning 1-lot legs");
        let elapsed_ms = t0.elapsed().as_millis();
        assert!(alloc.gain.is_positive(), "certified Kalshi subset must have positive log growth");
        assert!(alloc.units[0].is_zero(), "bad large-lot leg must be pruned");
        let kept = alloc.units[1..].iter().filter(|u| u.is_positive()).count();
        assert!(kept >= 4, "expected >= 4 surviving winning Kalshi legs, got {kept}");
        assert!(
            elapsed_ms < 500,
            "mixed-lot Kalshi 1-lot recovery took {elapsed_ms} ms (expected < 500 ms)"
        );
    }

    #[test]
    fn single_scope_45_leg_frechet_poisoned_branch_certifies_in_milliseconds() {
        // Live-shaped PMUS conditional branch (`active_scopes = 1, nonzero = 45, columns = 45`)
        // mixing 15 genuine winning legs with 30 legs coupled via a negative product constraint
        // whose Fréchet relaxation produces a positive LP dual that `blocking_witness` refutes
        // on every halving. Immediate bracket-blocked intra-scope pruning must certify the
        // winning legs well inside `LIVE_BRANCH_BUDGET = 2s`.
        let n_good = 15usize;
        let n_bad = 30usize;
        let n = n_good + n_bad;
        let bankroll = Q::from_u64(100);
        let mut legs = Vec::with_capacity(n);
        let mut terms = Vec::new();
        let mut bounds = Vec::new();
        let mut coeffs = Vec::new();
        let risk = crate::qmath::q_ratio_u64(50, 100).unwrap();
        let win = crate::qmath::q_ratio_u64(70, 100).unwrap();
        let bad_risk = crate::qmath::q_ratio_u64(55, 100).unwrap();
        let bad_win = crate::qmath::q_ratio_u64(45, 100).unwrap();
        let p_good = crate::qmath::q_ratio_u64(60, 100).unwrap();
        for i in 0..n_good {
            legs.push(FactoredLeg {
                column: i,
                cash: vec![risk.neg(), win.clone()],
            });
            let r = bounds.len();
            bounds.push(p_good.clone());
            terms.push(FactoredTerm {
                row: r,
                world: 1,
                legs: vec![i],
                coefficient: Q::one(),
            });
            coeffs.push(SparseCoefficient {
                row: 0,
                column: i,
                value: risk.clone(),
            });
        }
        let p_bad_fill = crate::qmath::q_ratio_u64(40, 100).unwrap();
        let pair_cap = crate::qmath::q_ratio_u64(20, 100).unwrap().neg();
        for k in 0..n_bad {
            let i = n_good + k;
            legs.push(FactoredLeg {
                column: i,
                cash: vec![bad_risk.neg(), bad_win.clone()],
            });
            let r = bounds.len();
            bounds.push(p_bad_fill.clone());
            terms.push(FactoredTerm {
                row: r,
                world: 1,
                legs: vec![i],
                coefficient: Q::one(),
            });
            coeffs.push(SparseCoefficient {
                row: 0,
                column: i,
                value: bad_risk.clone(),
            });
        }
        for k in (0..n_bad).step_by(2) {
            let a = n_good + k;
            let b = n_good + k + 1;
            let r = bounds.len();
            bounds.push(pair_cap.clone());
            terms.push(FactoredTerm {
                row: r,
                world: 0,
                legs: vec![a, b],
                coefficient: Q::one().neg(),
            });
        }
        terms.sort_by_key(|t| (t.world, t.row));
        coeffs.push(SparseCoefficient {
            row: 0,
            column: n,
            value: Q::one(),
        });
        let scope = FactoredScope {
            worlds: 2,
            base: vec![Q::zero(), Q::zero()],
            continuation: vec![Q::zero(), Q::zero()],
            legs,
            terms,
        };
        let domain = FactoredDomain {
            free_wealth: bankroll.clone(),
            columns: n,
            scopes: vec![scope],
            bounds,
            atoms: Vec::new(),
        };
        let p = FactoredProblem {
            domain: domain.into(),
            portfolio_a: SparseMatrix {
                rows: 1,
                columns: n + 1,
                coefficients: coeffs,
            }
            .into(),
            portfolio_b: vec![bankroll].into(),
        };
        let held = vec![Q::zero(); n];
        let upper = vec![Q::from_u64(4); n];
        let law = support::feasible(&p.domain).unwrap();
        let trial = Direction {
            units: vec![Q::from_u64(4); n],
            multipliers: vec![Q::one(); p.domain.bounds.len()],
            marginal: crate::qmath::q_ratio_u64(1, 1000).unwrap(),
        };
        let t0 = std::time::Instant::now();
        let (_, alloc) = certify(&p, &held, &upper, 8, &law, trial)
            .expect("certify succeeds")
            .expect("single-scope 45-leg branch must prune bad legs and certify winners");
        let elapsed_ms = t0.elapsed().as_millis();
        assert!(alloc.gain.is_positive(), "certified single-scope subset must have positive gain");
        let kept_good = alloc.units[..n_good].iter().filter(|u| u.is_positive()).count();
        let kept_bad = alloc.units[n_good..].iter().filter(|u| u.is_positive()).count();
        assert!(kept_good >= 1, "expected at least 1 good leg certified, got {kept_good}");
        assert_eq!(kept_bad, 0, "all bad legs must be pruned, got {kept_bad}");
        assert!(
            elapsed_ms < 500,
            "single-scope 45-leg conditional branch took {elapsed_ms} ms (expected < 500 ms)"
        );
    }

    #[test]
    fn zero_headroom_fractional_direction_returns_stationary_without_search() {
        // Live-shaped conditional branch where an attractive column only has fractional headroom
        // `upper = 1/2` (`floor(upper) = 0 = hold`), so integer `units == hold`. `incumbent` must
        // immediately certify `hold` as integer-stationary (`gain = 0, upper = 0`) instead of
        // returning `Ok(None)` and dumping into `Search::solve`.
        let bankroll = Q::from_u64(100);
        let risk = crate::qmath::q_ratio_u64(20, 100).unwrap();
        let win = crate::qmath::q_ratio_u64(80, 100).unwrap();
        let p_win = crate::qmath::q_ratio_u64(60, 100).unwrap();
        let scope = FactoredScope {
            worlds: 2,
            base: vec![Q::zero(), Q::zero()],
            continuation: vec![Q::zero(), Q::zero()],
            legs: vec![FactoredLeg {
                column: 0,
                cash: vec![risk.neg(), win],
            }],
            terms: vec![FactoredTerm {
                row: 0,
                world: 1,
                legs: vec![0],
                coefficient: Q::one(),
            }],
        };
        let domain = FactoredDomain {
            free_wealth: bankroll.clone(),
            columns: 1,
            scopes: vec![scope],
            bounds: vec![p_win],
            atoms: Vec::new(),
        };
        let p = FactoredProblem {
            domain: domain.into(),
            portfolio_a: SparseMatrix {
                rows: 1,
                columns: 2,
                coefficients: vec![
                    SparseCoefficient { row: 0, column: 0, value: risk },
                    SparseCoefficient { row: 0, column: 1, value: Q::one() },
                ],
            }
            .into(),
            portfolio_b: vec![bankroll].into(),
        };
        let held = vec![Q::zero()];
        let upper = vec![crate::qmath::q_ratio_u64(1, 2).unwrap()];
        let mut cached = None;
        let mut screened = None;
        let result = incumbent(&p, &held, &upper, 8, &mut cached, &mut screened)
            .expect("incumbent succeeds")
            .expect("zero integer headroom must return stationary hold immediately");
        assert!(result.1.units == held);
        assert!(result.1.gain.is_zero());
        assert!(result.1.upper.is_zero());
    }

    #[test]
    fn pure_cash_upper_tangent_handles_2500_scopes_and_2000_points_in_milliseconds() {
        // Live-shaped PMUS `finalize_certified` upper_tangent scale: 2,500 scopes × 2,000 support
        // points on pure cash (`held_scopes.is_empty()`). Must avoid cloning scopes and per-point
        // `q_div`, matching exact cash-unit division in < 250 ms.
        let n_scopes = 2_500usize;
        let n_pts = 2_000usize;
        let bankroll = crate::qmath::q_ratio_u64(13_260, 100).unwrap();
        let risk = crate::qmath::q_ratio_u64(40, 100).unwrap();
        let win = crate::qmath::q_ratio_u64(60, 100).unwrap();
        let mut scopes = Vec::with_capacity(n_scopes);
        let mut coeffs = Vec::with_capacity(n_scopes + 1);
        for s in 0..n_scopes {
            scopes.push(FactoredScope {
                worlds: 2,
                base: vec![Q::zero(), Q::zero()],
                continuation: vec![Q::zero(), Q::zero()],
                legs: vec![FactoredLeg {
                    column: s,
                    cash: vec![risk.neg(), win.clone()],
                }],
                terms: Vec::new(),
            });
            coeffs.push(SparseCoefficient {
                row: 0,
                column: s,
                value: risk.clone(),
            });
        }
        coeffs.push(SparseCoefficient {
            row: 0,
            column: n_scopes,
            value: Q::one(),
        });
        let domain = FactoredDomain {
            free_wealth: bankroll.clone(),
            columns: n_scopes,
            scopes,
            bounds: Vec::new(),
            atoms: Vec::new(),
        };
        let p = FactoredProblem {
            domain: domain.into(),
            portfolio_a: SparseMatrix {
                rows: 1,
                columns: n_scopes + 1,
                coefficients: coeffs,
            }
            .into(),
            portfolio_b: vec![bankroll.clone()].into(),
        };
        let held = vec![Q::zero(); n_scopes];
        let upper = vec![Q::one(); n_scopes];
        let mass = crate::qmath::q_ratio_u64(1, u64::try_from(n_pts).unwrap()).unwrap();
        let mut points = Vec::with_capacity(n_pts);
        for k in 0..n_pts {
            let w0 = usize::from(k < (n_pts * 3) / 4);
            let mut worlds = vec![0usize; n_scopes];
            worlds[0] = w0;
            points.push(FactoredPoint {
                worlds,
                fills: vec![vec![true]; n_scopes],
            });
        }
        let law = Support {
            points,
            masses: vec![mass; n_pts],
        };
        let t0 = std::time::Instant::now();
        let (_, bound) = upper_tangent(&p, &held, &upper, &law).expect("upper_tangent succeeds");
        let elapsed_ms = t0.elapsed().as_millis();
        // Scope 0 wins 3/4 of the time (+0.60) and loses 1/4 (-0.40) => E[cash] = +0.35;
        // all other scopes lose (-0.40) => bound = 0.35 / 132.60.
        let expected = q_div(&crate::qmath::q_ratio_u64(35, 100).unwrap(), &bankroll).unwrap();
        assert!(bound == expected);
        assert!(
            elapsed_ms < 2_000,
            "2,500-scope × 2,000-point pure-cash upper_tangent took {elapsed_ms} ms (expected < 2,000 ms)"
        );
    }
}
