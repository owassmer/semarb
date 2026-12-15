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
    law: &Support,
) -> Result<Option<(WorstCase, Allocation)>> {
    let d = &p.domain;
    let active = match support::screen(p, hold, upper)? {
        support::Reduction::Stationary(witness) => {
            return stationary(p, hold, upper, terms, witness);
        }
        support::Reduction::Active(mask) => mask,
    };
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
    if let Some(proposal) = crate::sparse_portfolio::numerical::suggest(
        &matrix,
        &rhs,
        &cost,
        native,
        n + local.bounds.len(),
    )? {
        let mut units = hold.to_vec();
        for (j, amount) in proposal.coordinates[..n].iter().enumerate() {
            let change = amount
                .add(&q_div(&Q::one(), &Q::from_u64(2))?)
                .floored()
                .floor
                .to_q();
            let original = cols.old[j];
            units[original] = if retire[j] {
                hold[original].sub(&change).max(&Q::zero())
            } else {
                hold[original].add(&change).min(&upper[original].floored().floor.to_q())
            };
        }
        if units != hold {
            if std::env::var_os("SEMARB_JOINT_PROFILE").is_some() {
                eprintln!(
                    "direction: {n} columns, {} numerical pivots",
                    proposal.pivots
                );
            }
            let candidate = Direction {
                units,
                multipliers: laws.restore(&proposal.coordinates[n..]),
                marginal: proposal.scale,
            };
            if let Some(checked) = certify(p, hold, upper, terms, law, candidate)? {
                return Ok(Some(checked));
            }
        }
    }
    // Reconstruct only the selected face. If it cannot be certified,
    // seek a feasible supporting law directly. A failed witness leaves
    // the original problem open for the full same-law search.
    let Some(solution) = crate::sparse_portfolio::numerical::checked_face(
        &matrix, &rhs, &cost, native, false,
    )?
    else {
        let Some(witness) = support::adverse(d, hold, upper)? else {
            return Ok(None);
        };
        return stationary(p, hold, upper, terms, witness);
    };
    if std::env::var_os("SEMARB_JOINT_PROFILE").is_some() {
        eprintln!(
            "direction: {} columns, {} pivots, favorable={}",
            n,
            solution.pivots,
            solution.objective.is_negative()
        );
    }
    if !solution.objective.is_negative() {
        let projected = (scopes.old.len() == d.scopes.len()).then(|| support::orientations(d)).flatten()
            .map(|ends| support::reconstruct(d, &events, &solution.dual, &ends))
            .transpose()?;
        // Dual prices already encode a candidate least-favorable law.
        // Wealth-dependent derivatives must still be priced over the
        // *whole* funding polytope. A nonzero bound proves no verdict.
        if let Some(law) = projected {
            if let Some(checked) = stationary(p, hold, upper, terms, law)? {
                return Ok(Some(checked));
            }
        }
        let Some(witness) = support::adverse(d, hold, upper)? else {
            return Ok(None);
        };
        return stationary(p, hold, upper, terms, witness);
    }
    let mut units = hold.to_vec();
    for (i, &j) in cols.old.iter().enumerate() {
        let count = solution.primal[i].floored().floor.to_q();
        units[j] = if retire[i] {
            hold[j].sub(&count)
        } else {
            hold[j].add(&count)
        };
    }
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
    // The price denominator depends only on held cash flows. The
    // original evidence rows are checked by absolute() for both laws.
    let mut held = d.clone();
    held.atoms.clear();
    held.bounds.clear();
    for scope in &mut held.scopes {
        scope.terms.clear();
    }
    let mut prefix = vec![Q::zero()];
    for (i, (point, mass)) in law.points.iter().zip(&law.masses).enumerate() {
        check_deadline()?;
        let wealth = evaluate(&held, hold, point)?.0;
        prefix.push(prefix[i].add(&q_div(mass, &wealth)?));
    }
    for (s, scope) in d.scopes.iter().enumerate() {
        check_deadline()?;
        for (i, leg) in scope.legs.iter().enumerate() {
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
                    *g = g.add(&leg.cash[world].mul(&weight));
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
    let (_, prices, ceiling) = maximize(p, &slope, upper)?;
    Ok((prices, ceiling.sub(&q_dot(&slope, hold)?)))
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

fn certify(
    p: &FactoredProblem,
    hold: &[Q],
    upper: &[Q],
    terms: u64,
    law: &Support,
    change: Direction,
) -> Result<Option<(WorstCase, Allocation)>> {
    let d = &p.domain;
    let Direction {
        mut units,
        multipliers,
        marginal,
    } = change;
    let (held_low, held_high) = wealth_range(d, hold);
    let mut scale = Q::one();
    let two = Q::from_u64(2);
    while units != hold {
        check_deadline()?;
        let (lo, hi) = wealth_range(d, &units);
        if lo.is_positive() {
            // The secant from the incumbent to a win discounts that win;
            // a loss is charged at the steeper left derivative. A dual
            // that overstates either term fails the original separation.
            let factor = q_div(&scale, &hi)?;
            let target = marginal.mul(&factor);
            let mut knots = vec![
                lo.clone(),
                held_low.max(&lo).min(&hi),
                held_high.max(&lo).min(&hi),
                hi.clone(),
            ];
            knots.dedup();
            if knots.len() == 1 {
                knots.push(hi.add(&hi));
            }
            let mut dual = FactoredDual {
                normalization: Q::zero(),
                rows: multipliers
                    .iter()
                    .zip(&d.bounds)
                    .map(|(v, b)| {
                        if b.is_negative() {
                            q_div(&v.mul(&scale), &lo)
                        } else {
                            Ok(v.mul(&factor))
                        }
                    })
                    .collect::<Result<_>>()?,
                breakpoints: knots,
                log_terms: terms,
            };
            loop {
                check_deadline()?;
                let gain = verdict_to_result(same_law_lower(d, &units, hold, &dual))?;
                if gain.is_positive() {
                    // Rounding coupled quantities can break a funding row.
                    // Shrink the joint candidate before trying another face.
                    let Ok(primal) = hold_point(p, &units) else {
                        break;
                    };
                    verdict_to_result(check_sparse_primal(
                        &p.portfolio_a,
                        &p.portfolio_b,
                        &primal,
                    ))?;
                    let held = baseline(d, hold, terms, law.clone())?;
                    let (prices, bound) = upper_tangent(p, hold, upper, law)?;
                    if q_lt(&bound, &gain) {
                        return Err(invalid("portfolio tangent below checked gain"));
                    }
                    let worst = absolute(d, &units, dual, law.points.clone(), law.masses.clone())?;
                    return Ok(Some((
                        held,
                        Allocation {
                            units,
                            worst,
                            gain,
                            upper: bound,
                            prices,
                            rounds: 1,
                            generated: law.points.len(),
                        },
                    )));
                }
                let mut refined = Vec::new();
                for pair in dual.breakpoints.windows(2) {
                    refined.push(pair[0].clone());
                    if q_lt(&pair[0], &held_low) || q_lt(&held_high, &pair[1]) {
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
            }
        }
        // Scale the entire joint proposal, including its evidence prices.
        scale = q_div(&scale, &two)?;
        for (v, h) in units.iter_mut().zip(hold) {
            let half = q_div(&v.sub(h).abs(), &two)?.floored().floor.to_q();
            *v = if q_lt(v, h) {
                h.sub(&half)
            } else {
                h.add(&half)
            };
        }
    }
    Ok(None)
}
