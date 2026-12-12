//! One decision through the next release of capital, in actual native balances.
//! This is a finite holding-period certificate, never an invented recurrent
//! capital template. The probability distribution is over *whole* actions.

use exact::num::Q;
use exact::policy_certificate::{
    derive_policy_moments, PolicyActionMoments, PolicyCoordinates, PolicyModel,
};

use crate::qmath::{q_cmp, q_div, q_dot, q_gt, q_lt, verdict_to_result, ProposerError};
use crate::simplex::{solve_standard_form, verify_lp_solution, LpSolution, StandardFormLp};

/// For any common randomized choice x, its robust rate is at most upper.
/// The returned x earns at least lower. The upper mixture is a separating
/// hyperplane over the individual law constraints, not a new trajectory law.
#[derive(Clone, PartialEq, Eq)]
pub struct ReleaseSolution {
    pub action_probability: Vec<Q>,
    pub upper_weights: Vec<Q>,
    pub lower: Q,
    pub upper: Q,
    pub log_terms: u64,
}

/// At trial rate r solve max_x min_h x·(g_h-r*t_h). The sign brackets the
/// optimum even when no two actions or laws have the same recovery time.
/// The dual's signed law multipliers sum to -1 because z is free.
fn game(moments: &[Vec<PolicyActionMoments>], r: &Q) -> Result<(Vec<Q>, Vec<Q>), ProposerError> {
    let n = moments[0].len();
    let width = n + 2 + moments.len();
    let mut a = vec![vec![Q::zero(); width]; 1 + moments.len()];
    let mut b = vec![Q::zero(); 1 + moments.len()];
    a[0][..n].fill(Q::one());
    b[0] = Q::one();
    for (h, row) in moments.iter().enumerate() {
        let constraint = &mut a[h + 1];
        for (j, m) in row.iter().enumerate() {
            constraint[j] = r.mul(&m.duration).sub(&m.gain_lower);
        }
        constraint[n] = Q::one();
        constraint[n + 1] = Q::one().neg();
        constraint[n + 2 + h] = Q::one();
    }
    let mut c = vec![Q::zero(); width];
    c[n] = Q::one().neg();
    c[n + 1] = Q::one();
    let lp = StandardFormLp::build(a, b, c)?;
    let sol = solve_standard_form(&lp)?;
    verify_lp_solution(&lp, &sol)?;
    let LpSolution::Optimal {
        mut primal, dual, ..
    } = sol
    else {
        return Err(ProposerError::VerificationFailed(
            "unbounded or infeasible release game".into(),
        ));
    };
    primal.truncate(n);
    Ok((primal, dual[1..].iter().map(Q::neg).collect()))
}

/// Evaluate ratios only after mixing the cash-derived log gains and the
/// corresponding durations with the same weights. No averaging of rates.
fn rate<'a>(
    weights: &[Q],
    rows: impl Iterator<Item = &'a PolicyActionMoments>,
    upper: bool,
) -> Result<Q, ProposerError> {
    let (gain, time): (Vec<Q>, Vec<Q>) = rows
        .map(|m| {
            (
                if upper {
                    m.gain_upper.clone()
                } else {
                    m.gain_lower.clone()
                },
                m.duration.clone(),
            )
        })
        .unzip();
    q_div(&q_dot(weights, &gain)?, &q_dot(weights, &time)?)
}

fn minimum(xs: impl Iterator<Item = Result<Q, ProposerError>>) -> Result<Q, ProposerError> {
    xs.collect::<Result<Vec<_>, _>>()?
        .into_iter()
        .min_by(q_cmp)
        .ok_or(ProposerError::EmptyWorldSet)
}

fn maximum(xs: impl Iterator<Item = Result<Q, ProposerError>>) -> Result<Q, ProposerError> {
    xs.collect::<Result<Vec<_>, _>>()?
        .into_iter()
        .max_by(q_cmp)
        .ok_or(ProposerError::EmptyWorldSet)
}

/// All rows start at one observable decision, with each successor a native
/// balance at the release boundary. No policy-state reset or repeatability is
/// assumed. Coverage of all executable acts, clocks and posting laws is a
/// caller premise, separate from certification of the supplied numeric model.
pub fn solve_release(
    model: &PolicyModel,
    log_terms: u64,
    rate_gap: &Q,
) -> Result<ReleaseSolution, ProposerError> {
    if !rate_gap.is_positive()
        || model.coordinates != PolicyCoordinates::NativeBalances
        || model.actions.iter().any(|a| a.from_state != 0)
    {
        return Err(ProposerError::InvalidInput(
            "release requires native balances, one decision state and a positive rate gap".into(),
        ));
    }
    let moments = verdict_to_result(derive_policy_moments(model, log_terms))?;
    solve_moments(&moments, log_terms, rate_gap)
}

fn solve_moments(
    moments: &[Vec<PolicyActionMoments>],
    log_terms: u64,
    rate_gap: &Q,
) -> Result<ReleaseSolution, ProposerError> {
    let width = maximum(
        moments
            .iter()
            .flatten()
            .map(|m| q_div(&m.gain_upper.sub(&m.gain_lower), &m.duration)),
    )?;
    if !q_lt(&width, rate_gap) {
        return Err(ProposerError::InvalidInput(
            "log enclosure too wide for release rate gap".into(),
        ));
    }
    let mut lo = minimum(
        moments
            .iter()
            .flatten()
            .map(|m| q_div(&m.gain_lower, &m.duration)),
    )?;
    let mut hi = maximum(
        moments
            .iter()
            .flatten()
            .map(|m| q_div(&m.gain_lower, &m.duration)),
    )?;
    let mut best: Option<ReleaseSolution> = None;
    loop {
        let trial = q_div(&lo.add(&hi), &Q::from_u64(2))?;
        let (x, weights) = game(moments, &trial)?;
        let lower = minimum(moments.iter().map(|row| rate(&x, row.iter(), false)))?;
        let upper =
            maximum((0..x.len()).map(|a| rate(&weights, moments.iter().map(|row| &row[a]), true)))?;
        // Bisect the lower-log problem. Above its optimum the same dual
        // bounds true rates by trial + width. Thus finite termination needs
        // no iteration cutoff even for disparate action-conditional clocks.
        if q_lt(&lower, &trial) {
            hi = trial;
        } else {
            lo = trial;
        }
        match &mut best {
            None => {
                best = Some(ReleaseSolution {
                    action_probability: x,
                    upper_weights: weights,
                    lower,
                    upper,
                    log_terms,
                })
            }
            Some(b) => {
                if q_gt(&lower, &b.lower) {
                    b.lower = lower;
                    b.action_probability = x;
                }
                if q_lt(&upper, &b.upper) {
                    b.upper = upper;
                    b.upper_weights = weights;
                }
            }
        }
        // If the optimal value equals the initial upper extreme, no prior
        // infeasible midpoint need exist. Obtain its dual at the endpoint.
        let b = best.as_mut().ok_or(ProposerError::EmptyWorldSet)?;
        if !q_gt(&hi.sub(&lo).add(&width), rate_gap) && q_gt(&b.upper.sub(&b.lower), rate_gap) {
            let (_, w) = game(moments, &hi)?;
            let u = maximum(
                (0..moments[0].len()).map(|a| rate(&w, moments.iter().map(|row| &row[a]), true)),
            )?;
            if q_lt(&u, &b.upper) {
                b.upper = u;
                b.upper_weights = w;
            }
        }
        if !q_gt(&b.upper.sub(&b.lower), rate_gap) {
            let sol = best.ok_or(ProposerError::EmptyWorldSet)?;
            verify_rates(moments, &sol, rate_gap)?;
            return Ok(sol);
        }
    }
}

/// Pin both rate claims independently to exact LP primal/dual feasibility.
/// At L every row of the lower game admits z >= 0 for the common x. At U
/// weighted upper-game excess is <= 0 for *every* possible action, hence
/// some original law caps any mixture at U. The exact LP checker verifies
/// both probability simplexes and every slack, including unchosen actions.
fn verify_rates(
    moments: &[Vec<PolicyActionMoments>],
    solution: &ReleaseSolution,
    gap: &Q,
) -> Result<(), ProposerError> {
    use exact::certificate::check_lp_primal;
    let n = moments[0].len();
    let h = moments.len();
    if solution.action_probability.len() != n
        || solution.upper_weights.len() != h
        || q_gt(&solution.lower, &solution.upper)
        || q_gt(&solution.upper.sub(&solution.lower), gap)
        || !gap.is_positive()
    {
        return Err(ProposerError::VerificationFailed(
            "invalid release bracket".into(),
        ));
    }
    for upper in [false, true] {
        let (weights, rows) = if upper {
            (&solution.upper_weights, n)
        } else {
            (&solution.action_probability, h)
        };
        let k = weights.len();
        let mut witness = weights.clone();
        let mut a = vec![vec![Q::zero(); k + rows]; rows + 1];
        let mut b = vec![Q::zero(); rows + 1];
        a[0][..k].fill(Q::one());
        b[0] = Q::one();
        for i in 0..rows {
            let row = &mut a[i + 1];
            for j in 0..k {
                row[j] = if upper {
                    let m = &moments[j][i];
                    m.gain_upper.sub(&solution.upper.mul(&m.duration))
                } else {
                    let m = &moments[i][j];
                    solution.lower.mul(&m.duration).sub(&m.gain_lower)
                };
            }
            row[k + i] = Q::one();
            witness.push(q_dot(weights, &row[..k])?.neg());
        }
        verdict_to_result(check_lp_primal(&a, &b, &witness))?;
    }
    Ok(())
}

pub fn verify_release(
    model: &PolicyModel,
    solution: &ReleaseSolution,
    gap: &Q,
) -> Result<(), ProposerError> {
    if model.coordinates != PolicyCoordinates::NativeBalances
        || model.actions.iter().any(|a| a.from_state != 0)
    {
        return Err(ProposerError::InvalidInput(
            "different release domain".into(),
        ));
    }
    let moments = verdict_to_result(derive_policy_moments(model, solution.log_terms))?;
    verify_rates(&moments, solution, gap)
}

/// Sharp worst-time bracket when final cash is fixed and a marked duration
/// ranges independently from the recorded lower endpoint to arbitrarily late.
/// These witnesses are for two different LPs. Neither is a fictitious finite
/// recovery forecast. Every structural path was checked before restriction.
#[derive(Clone, PartialEq, Eq)]
pub struct RecoverySolution {
    pub action_probability: Vec<Q>,
    pub lower: Q,
    pub upper: Q,
    pub endpoints: ReleaseSolution,
    pub bounded_actions: Vec<usize>,
    pub bounded: Option<ReleaseSolution>,
    pub right_censored: Vec<Vec<bool>>,
    /// Robust rates of committing to each whole action, not marginal legs.
    pub pure: Vec<(Q, Q)>,
}

fn bounded_actions(model: &PolicyModel, mask: &[Vec<bool>]) -> Result<Vec<usize>, ProposerError> {
    if mask.len() != model.actions.len()
        || mask
            .iter()
            .zip(&model.actions)
            .any(|(m, a)| m.len() != a.outcomes.len())
    {
        return Err(ProposerError::InvalidInput(
            "recovery clock dimensions".into(),
        ));
    }
    Ok(mask
        .iter()
        .enumerate()
        .filter_map(|(a, row)| {
            let unbounded = model.laws.iter().any(|law| {
                row.iter()
                    .zip(&law.probabilities[a])
                    .any(|(c, p)| *c && p.is_positive())
            });
            (!unbounded).then_some(a)
        })
        .collect())
}

fn restrict(rows: &[Vec<PolicyActionMoments>], ids: &[usize]) -> Vec<Vec<PolicyActionMoments>> {
    rows.iter()
        .map(|row| ids.iter().map(|&a| row[a].clone()).collect())
        .collect()
}

fn pure_bounds(
    rows: &[Vec<PolicyActionMoments>],
    bounded_actions: &[usize],
) -> Result<Vec<(Q, Q)>, ProposerError> {
    let mut pure = Vec::new();
    for a in 0..rows.first().ok_or(ProposerError::EmptyWorldSet)?.len() {
        let cap = |v: Q| {
            if bounded_actions.binary_search(&a).is_ok() {
                v
            } else {
                v.min(&Q::zero())
            }
        };
        pure.push((
            cap(minimum(
                rows.iter().map(|r| q_div(&r[a].gain_lower, &r[a].duration)),
            )?),
            cap(minimum(
                rows.iter().map(|r| q_div(&r[a].gain_upper, &r[a].duration)),
            )?),
        ));
    }
    Ok(pure)
}

/// A deterministic alternative to a randomized optimum. Each index describes
/// a complete executable policy, never a trade selected from a mixture.
#[derive(Clone, PartialEq, Eq)]
pub struct PureComparison {
    /// Largest positive certified lower rate strictly above the upper bound
    /// on the *worst* hold rate. None if no such certificate was established.
    pub best: Option<usize>,
    /// Stronger: positive and better than hold under every common mixture
    /// of the supplied laws, for every compatible clock completion.
    pub dominant: Option<usize>,
    pub hold_upper: Q,
    pub hold_uniform_upper: Q,
    /// Worst-completion intervals in native policy order. None for an open
    /// execution even if an optimistic law gives that branch zero probability.
    pub rates: Vec<Option<(Q, Q)>>,
}

// With a positive lower rate the action uses only bounded clocks. Hold
// with negative gain can never beat it, and with positive gain is best at
// the shortest clock. Vertex-wise ratio comparisons alone are insufficient:
// each action changes the relative *time* weights. If dominance fails at
// some mixture with hold rate r, minimize g_a - r t_a on the simplex cut
// by g_hold - r t_hold = 0. An extreme minimizer uses at most two vertices.
// On each edge the cross-product has form ax²+bxy+cy²; it is positive on
// the nonnegative quadrant off zero iff a,c>0 and b>=0 or b²<4ac.
fn dominates(rows: &[Vec<PolicyActionMoments>], a: usize, hold: usize) -> bool {
    let cross = |i: usize, j: usize| {
        rows[i][a]
            .gain_lower
            .mul(&rows[j][hold].duration)
            .sub(&rows[i][hold].gain_upper.mul(&rows[j][a].duration))
    };
    let d: Vec<_> = (0..rows.len()).map(|i| cross(i, i)).collect();
    if d.iter().any(|v| !v.is_positive()) {
        return false;
    }
    for i in 0..rows.len() {
        for j in 0..i {
            let b = cross(i, j).add(&cross(j, i));
            if b.is_negative() && !q_lt(&b.mul(&b), &Q::from_u64(4).mul(&d[i]).mul(&d[j])) {
                return false;
            }
        }
    }
    true
}

/// Checks the full native posting and solvency model before any projection.
/// A marked clock has fixed gain and arbitrary finite delay at constant costs.
/// A missing execution is *not* a mere delay. Holds must have known cash flows.
/// An issuer must independently establish coverage of these law vertices.
pub fn compare_pure(
    model: &PolicyModel,
    right_censored: &[Vec<bool>],
    open_execution: &[Vec<bool>],
    hold: usize,
    log_terms: u64,
) -> Result<PureComparison, ProposerError> {
    if model.coordinates != PolicyCoordinates::NativeBalances
        || model.actions.iter().any(|a| a.from_state != 0)
        || hold >= model.actions.len()
        || open_execution.len() != model.actions.len()
        || open_execution
            .iter()
            .zip(&model.actions)
            .any(|(m, a)| m.len() != a.outcomes.len())
        || open_execution[hold].iter().any(|v| *v)
    {
        return Err(ProposerError::InvalidInput(
            "invalid pure release scope or open hold".into(),
        ));
    }
    let rows = verdict_to_result(derive_policy_moments(model, log_terms))?;
    let bounded = bounded_actions(model, right_censored)?;
    let bounds = pure_bounds(&rows, &bounded)?;
    let hold_upper = bounds[hold].1.clone();
    let mut hold_uniform_upper = maximum(
        rows.iter()
            .map(|row| q_div(&row[hold].gain_upper, &row[hold].duration)),
    )?;
    if bounded.binary_search(&hold).is_err() {
        hold_uniform_upper = hold_uniform_upper.max(&Q::zero());
    }
    let mut candidates: Vec<_> = (0..bounds.len())
        .filter(|&i| {
            i != hold
                && !open_execution[i].iter().any(|v| *v)
                && bounds[i].0.is_positive()
                && q_gt(&bounds[i].0, &hold_upper)
        })
        .collect();
    candidates.sort_by(|&a, &b| {
        q_cmp(&bounds[b].0, &bounds[a].0).then_with(|| {
            model.actions[a]
                .decision_id
                .cmp(&model.actions[b].decision_id)
        })
    });
    let best = candidates.first().copied();
    let dominant = candidates
        .into_iter()
        .find(|&i| q_gt(&bounds[i].0, &hold_uniform_upper) || dominates(&rows, i, hold));
    let rates = bounds
        .into_iter()
        .zip(open_execution)
        .map(|(r, m)| (!m.iter().any(|v| *v)).then_some(r))
        .collect();
    Ok(PureComparison {
        best,
        dominant,
        hold_upper,
        hold_uniform_upper,
        rates,
    })
}

fn combine(
    rows: &[Vec<PolicyActionMoments>],
    right_censored: Vec<Vec<bool>>,
    endpoints: ReleaseSolution,
    bounded_actions: Vec<usize>,
    bounded: Option<ReleaseSolution>,
) -> Result<RecoverySolution, ProposerError> {
    // For any strategy using a marked path with positive mass, a single
    // admissible law can stretch its expected time without bound. Negative
    // gain is worst at the shortest time. Thus V=max(V_B,min(0,V_all)).
    let mut lower = endpoints.lower.min(&Q::zero());
    let mut upper = endpoints.upper.min(&Q::zero());
    let mut x = endpoints.action_probability.clone();
    if let Some(b) = &bounded {
        upper = upper.max(&b.upper);
        if !q_lt(&b.lower, &lower) {
            x.fill(Q::zero());
            for (&i, p) in bounded_actions.iter().zip(&b.action_probability) {
                x[i] = p.clone();
            }
            lower = b.lower.clone();
        }
    }
    let pure = pure_bounds(rows, &bounded_actions)?;
    Ok(RecoverySolution {
        action_probability: x,
        lower,
        upper,
        endpoints,
        bounded_actions,
        bounded,
        right_censored,
        pure,
    })
}

pub fn solve_recovery(
    model: &PolicyModel,
    mask: &[Vec<bool>],
    terms: u64,
    gap: &Q,
) -> Result<RecoverySolution, ProposerError> {
    if !gap.is_positive()
        || model.coordinates != PolicyCoordinates::NativeBalances
        || model.actions.iter().any(|a| a.from_state != 0)
    {
        return Err(ProposerError::InvalidInput(
            "invalid native recovery game".into(),
        ));
    }
    let rows = verdict_to_result(derive_policy_moments(model, terms))?;
    let ids = bounded_actions(model, mask)?;
    let endpoints = solve_moments(&rows, terms, gap)?;
    let bounded = if ids.is_empty() {
        None
    } else if ids.len() == model.actions.len() {
        Some(endpoints.clone())
    } else {
        Some(solve_moments(&restrict(&rows, &ids), terms, gap)?)
    };
    combine(&rows, mask.to_vec(), endpoints, ids, bounded)
}

/// Recompute cash, time exposure and support from the supplied evidence.
/// No reoptimization or reliance on a solver success flag.
pub fn verify_recovery(
    model: &PolicyModel,
    mask: &[Vec<bool>],
    s: &RecoverySolution,
    gap: &Q,
) -> Result<(), ProposerError> {
    if model.coordinates != PolicyCoordinates::NativeBalances
        || model.actions.iter().any(|a| a.from_state != 0)
    {
        return Err(ProposerError::InvalidInput(
            "different recovery domain".into(),
        ));
    }
    let rows = verdict_to_result(derive_policy_moments(model, s.endpoints.log_terms))?;
    let ids = bounded_actions(model, mask)?;
    verify_rates(&rows, &s.endpoints, gap)?;
    match &s.bounded {
        Some(b) if !ids.is_empty() && b.log_terms == s.endpoints.log_terms => {
            verify_rates(&restrict(&rows, &ids), b, gap)?
        }
        None if ids.is_empty() => (),
        _ => {
            return Err(ProposerError::VerificationFailed(
                "invalid bounded action witness".into(),
            ))
        }
    }
    if &combine(
        &rows,
        mask.to_vec(),
        s.endpoints.clone(),
        ids,
        s.bounded.clone(),
    )? != s
    {
        return Err(ProposerError::VerificationFailed(
            "invalid completion bracket".into(),
        ));
    }
    Ok(())
}
