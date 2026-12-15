//! When the worst law may choose no executions, every riskless entry
//! ties the incumbent at zero. Break this tie by maximizing the sum of
//! the lower proceeds of the selected lots conditional on execution.
//! A single losing prefix disqualifies that direction from this face.
//! There is no assumed arrival probability.
use super::{
    absolute, check_deadline, check_sparse_primal, hold_point, invalid, q_dot, q_lt,
    verdict_to_result, wealth_range, Allocation, FactoredDomain, FactoredProblem, GrowingMaster,
    Node, Result, Rows, WorstCase, Q,
};
use exact::factored::contingent_surplus;

fn floors(domain: &FactoredDomain, reverse: bool) -> Vec<Option<Q>> {
    let mut result: Vec<Option<Q>> = vec![None; domain.columns];
    for scope in &domain.scopes {
        for leg in &scope.legs {
            for cash in &leg.cash {
                let signed = if reverse { cash.neg() } else { cash.clone() };
                let value = &mut result[leg.column];
                *value = Some(match value.take() {
                    Some(other) => other.min(&signed),
                    None => signed,
                });
            }
        }
    }
    result
}

/// Proposal only. The exact kernel certifies every changed leg of the
/// final integer portfolio, including any cancelled working exposure.
pub fn strict_entries(domain: &FactoredDomain) -> Vec<bool> {
    floors(domain, false)
        .iter()
        .map(|v| v.as_ref().is_some_and(Q::is_positive))
        .collect()
}

pub(super) fn resolve(
    problem: &FactoredProblem,
    hold: &[Q],
    upper: &[Q],
    incumbent: &WorstCase,
    allocation: &mut Allocation,
) -> Result<()> {
    let d = &problem.domain;
    let mut x = hold.to_vec();
    if hold.iter().any(Q::is_positive) {
        for (v, cost) in x.iter_mut().zip(floors(d, true)) {
            if cost.is_some_and(|c| c.is_positive()) {
                *v = Q::zero();
            }
        }
    }
    let mut variables = Vec::new();
    let mut caps = Vec::new();
    let mut gain = Vec::new();
    for (j, floor) in floors(d, false).into_iter().enumerate() {
        let Some(amount) = floor.filter(Q::is_positive) else {
            continue;
        };
        let cap = upper[j].sub(&x[j]).floored().floor.to_q();
        if cap.is_positive() {
            variables.push(j);
            caps.push(cap);
            gain.push(amount);
        }
    }
    if !variables.is_empty() {
        // Charge new commitments against pre-cancel resources. A request to
        // cancel has not yet made its collateral spendable.
        let mut position = vec![None; d.columns];
        for (i, &j) in variables.iter().enumerate() {
            position[j] = Some(i);
        }
        let mut constraints = Vec::new();
        let mut rows = vec![None; problem.portfolio_a.rows];
        let available = hold_point(problem, hold)?;
        let mut limits = Vec::new();
        for e in &problem.portfolio_a.coefficients {
            let Some(&Some(i)) = position.get(e.column) else {
                continue;
            };
            let row = *rows[e.row].get_or_insert_with(|| {
                limits.push(available[d.columns + e.row].clone());
                limits.len() - 1
            });
            if e.value.is_negative() {
                return Err(invalid("negative reservation coefficient"));
            }
            constraints.push((row, i, &e.value));
        }

        let mut pending = vec![Node {
            lower: vec![Q::zero(); caps.len()],
            upper: caps,
        }];
        let mut best = Q::zero();
        let cost: Vec<_> = gain.iter().map(Q::neg).collect();
        while let Some(node) = pending.pop() {
            check_deadline()?;
            let mut feasible = Rows {
                rhs: limits.clone(),
                ..Rows::default()
            };
            for &(row, i, value) in &constraints {
                feasible.add(row, i, value.clone());
                feasible.rhs[row] = feasible.rhs[row].sub(&value.mul(&node.lower[i]));
            }
            if feasible.rhs.iter().any(Q::is_negative) {
                continue;
            }
            for (i, (lo, hi)) in node.lower.iter().zip(&node.upper).enumerate() {
                let row = feasible.push(hi.sub(lo));
                feasible.add(row, i, Q::one());
            }
            let lp = feasible.minimize(cost.clone(), &mut GrowingMaster::default())?;
            let bound = q_dot(&gain, &node.lower)?.sub(&lp.objective);
            if !q_lt(&best, &bound) {
                continue;
            }
            let units: Vec<_> = node
                .lower
                .iter()
                .zip(&lp.primal)
                .map(|(a, b)| a.add(b))
                .collect();
            let whole: Vec<_> = units.iter().map(|v| v.floored().floor.to_q()).collect();
            let value = q_dot(&gain, &whole)?;
            if q_lt(&best, &value) {
                best = value;
                for (&j, count) in variables.iter().zip(&whole) {
                    x[j] = hold[j].add(count);
                }
            }
            if let Some(i) = whole.iter().zip(&units).position(|(a, b)| a != b) {
                let mut below = node.clone();
                below.upper[i] = whole[i].clone();
                pending.push(below);
                let mut above = node;
                above.lower[i] = whole[i].add(&Q::one());
                pending.push(above);
            }
        }
    }
    if x == hold {
        return Ok(());
    }
    let primal = hold_point(problem, &x)?;
    verdict_to_result(check_sparse_primal(
        &problem.portfolio_a,
        &problem.portfolio_b,
        &primal,
    ))?;
    if !verdict_to_result(contingent_surplus(d, &x, hold))? {
        return Err(invalid("executable contingent surplus refuted"));
    }
    let mut dual = incumbent.dual.clone();
    let (lo, hi) = wealth_range(d, &x);
    let end = if lo == hi { lo.add(&lo) } else { hi };
    dual.breakpoints = vec![lo, end];
    allocation.worst = absolute(
        d,
        &x,
        dual,
        incumbent.support.clone(),
        incumbent.law.clone(),
    )?;
    allocation.units = x;
    allocation.gain = Q::zero();
    Ok(())
}
