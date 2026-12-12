//! Initial-state, whole-law recovery for one stationary information policy.
//!
//! Untrusted witness generation, never authorization. Each marked path's
//! elapsed field is a positive lower endpoint; unmarked clocks are fixed.
//! Completions may independently extend marked clocks to any finite value
//! with unchanged transitions, gains and path costs. The limit is taken
//! for each fixed completion BEFORE its infimum. In particular a transient
//! unresolved duration need not admit a uniform finite-horizon bound.
//! Infinite non-return or incremental carry needs a different outcome model.

use crate::qmath::{q_div, q_dot, q_sum, verdict_to_result, ProposerError};
use crate::simplex::invert_matrix;
use exact::certificate::RejectReason;
use exact::num::Q;
use exact::policy_certificate::{
    check_information_policy, derive_policy_moments, PolicyActionMoments, PolicyModel,
};

#[derive(Clone, PartialEq, Eq)]
pub struct Interval {
    pub lower: Q,
    pub upper: Q,
}

pub struct RateBounds {
    /// The infimum over eligible clock completions of this fixed policy.
    pub worst: Interval,
    /// An enclosure for every eligible completion, not an attained range.
    pub all: Interval,
}

/// Rates are per unit of the model's elapsed coordinate. The occupation
/// weights are *per decision*, not per unit time; mix before dividing.
pub struct Class {
    pub states: Vec<usize>,
    pub absorption: Q,
    pub stationary: Vec<Q>,
    pub gain: Interval,
    pub elapsed_lower: Q,
    pub unbounded_paths: Vec<(usize, usize)>,
    pub rates: RateBounds,
}

pub struct LawRecovery {
    pub law_id: u64,
    pub transient_states: Vec<usize>,
    pub transient_unbounded_paths: Vec<(usize, usize)>,
    pub classes: Vec<Class>,
    /// In original state order, zeros on unreachable states.
    /// uP = u and u + v - vP = delta_initial. These two equations give
    /// sum_{k<n} delta_initial P^k = n u + v - v P^n, even for periodic P.
    pub occupation: Vec<Q>,
    pub bias: Vec<Q>,
    pub gain: Interval,
    pub elapsed_lower: Q,
    pub rates: RateBounds,
}

pub struct RecoveryBracket {
    pub laws: Vec<LawRecovery>,
    /// Infimum over persistent laws and eligible clocks for this policy,
    /// NOT an upper bound on competitors or a uniform finite-horizon rate.
    pub worst: Interval,
}

fn rates(gain: &Interval, elapsed: &Q, open: bool) -> Result<RateBounds, ProposerError> {
    let lo = q_div(&gain.lower, elapsed)?;
    let hi = q_div(&gain.upper, elapsed)?;
    let zero = Q::zero();
    let lower = if open { lo.min(&zero) } else { lo };
    Ok(RateBounds {
        worst: Interval {
            lower: lower.clone(),
            upper: if open { hi.min(&zero) } else { hi.clone() },
        },
        all: Interval {
            lower,
            upper: if open { hi.max(&zero) } else { hi },
        },
    })
}

/// Positive support is law-specific. Finite DFS stacks avoid a process-stack
/// depth limit on a long chain of contingent orders.
fn partition(p: &[Vec<Q>], initial: usize) -> (Vec<usize>, Vec<Vec<usize>>) {
    let n = p.len();
    let mut seen = vec![false; n];
    let mut reverse = vec![Vec::new(); n];
    let mut order = Vec::new();
    let mut stack = vec![(initial, 0)];
    seen[initial] = true;
    while let Some((i, j)) = stack.last_mut() {
        if *j == n {
            order.push(*i);
            stack.pop();
            continue;
        }
        let target = *j;
        *j += 1;
        if p[*i][target].is_positive() {
            reverse[target].push(*i);
            if !seen[target] {
                seen[target] = true;
                stack.push((target, 0));
            }
        }
    }
    let mut trans = Vec::new();
    let mut closed = Vec::new();
    for &root in order.iter().rev() {
        if !seen[root] {
            continue;
        }
        let mut group = Vec::new();
        let mut todo = vec![root];
        seen[root] = false;
        while let Some(i) = todo.pop() {
            group.push(i);
            for &j in &reverse[i] {
                if seen[j] {
                    seen[j] = false;
                    todo.push(j);
                }
            }
        }
        group.sort_unstable();
        if group.iter().any(|&i| {
            p[i].iter()
                .enumerate()
                .any(|(j, q)| q.is_positive() && group.binary_search(&j).is_err())
        }) {
            trans.extend(group);
        } else {
            closed.push(group);
        }
    }
    trans.sort_unstable();
    (trans, closed)
}

fn unit(equal: bool) -> Q {
    if equal {
        Q::one()
    } else {
        Q::zero()
    }
}

/// (I-Q)^-1 on the transient block. On a closed irreducible block,
/// adding the all-ones matrix fixes the stationary null direction; the
/// column sums of that inverse are the normalized stationary visits.
fn fundamental(p: &[Vec<Q>], states: &[usize], closed: bool) -> Result<Vec<Vec<Q>>, ProposerError> {
    let matrix = states
        .iter()
        .map(|&i| {
            states
                .iter()
                .map(|&j| unit(i == j).sub(&p[i][j]).add(&unit(closed)))
                .collect()
        })
        .collect::<Vec<_>>();
    invert_matrix(&matrix)
}

fn project(
    law_id: u64,
    initial: usize,
    p: &[Vec<Q>],
    gains: &[Interval],
    durations: &[Q],
    unresolved: &[Vec<(usize, usize)>],
) -> Result<LawRecovery, ProposerError> {
    let n = p.len();
    let (transient_states, closed) = partition(p, initial);
    let mut occupation = vec![Q::zero(); n];
    let mut bias = vec![Q::zero(); n];
    let mut transient_unbounded_paths = Vec::new();
    let mut entrance = vec![Q::zero(); n];
    entrance[initial] = Q::one();
    if let Ok(start) = transient_states.binary_search(&initial) {
        let visits = fundamental(p, &transient_states, false)?;
        for (&i, v) in transient_states.iter().zip(&visits[start]) {
            bias[i] = v.clone();
            transient_unbounded_paths.extend_from_slice(&unresolved[i]);
            for (a, prob) in entrance.iter_mut().zip(&p[i]) {
                *a = a.add(&v.mul(prob));
            }
        }
    }
    let invalid = || {
        ProposerError::VerificationFailed(
            "invalid class absorption or occupation witness".to_owned(),
        )
    };
    let mut classes = Vec::new();
    let mut elapsed_lower = Q::zero();
    let mut gain = Interval {
        lower: Q::zero(),
        upper: Q::zero(),
    };
    for states in closed {
        let inverse = fundamental(p, &states, true)?;
        let absorption = states.iter().fold(Q::zero(), |s, &j| s.add(&entrance[j]));
        if !absorption.is_positive() {
            return Err(invalid());
        }
        let mut stationary = Vec::with_capacity(states.len());
        let mut class_gain = Interval {
            lower: Q::zero(),
            upper: Q::zero(),
        };
        let mut time = Q::zero();
        let mut paths = Vec::new();
        for (i, &s) in states.iter().enumerate() {
            let w = inverse.iter().fold(Q::zero(), |a, row| a.add(&row[i]));
            if !w.is_positive() {
                return Err(invalid());
            }
            occupation[s] = absorption.mul(&w);
            class_gain.lower = class_gain.lower.add(&w.mul(&gains[s].lower));
            class_gain.upper = class_gain.upper.add(&w.mul(&gains[s].upper));
            time = time.add(&w.mul(&durations[s]));
            paths.extend_from_slice(&unresolved[s]);
            stationary.push(w);
        }
        if q_sum(&stationary) != Q::one() {
            return Err(invalid());
        }
        // The transient inflow generally enters away from stationarity.
        for (&i, row) in states.iter().zip(&inverse) {
            let residual = entrance[i].sub(&occupation[i]);
            for (&j, w) in states.iter().zip(row) {
                bias[j] = bias[j].add(&residual.mul(w));
            }
        }
        gain.lower = gain.lower.add(&absorption.mul(&class_gain.lower));
        gain.upper = gain.upper.add(&absorption.mul(&class_gain.upper));
        elapsed_lower = elapsed_lower.add(&absorption.mul(&time));
        let bounds = rates(&class_gain, &time, !paths.is_empty())?;
        classes.push(Class {
            states,
            absorption,
            stationary,
            gain: class_gain,
            elapsed_lower: time,
            unbounded_paths: paths,
            rates: bounds,
        });
    }
    if q_sum(&occupation) != Q::one() || elapsed_lower != q_dot(&occupation, durations)? {
        return Err(invalid());
    }
    for j in 0..n {
        let mut inflow = Q::zero();
        let mut correction = Q::zero();
        for (i, row) in p.iter().enumerate() {
            inflow = inflow.add(&occupation[i].mul(&row[j]));
            correction = correction.add(&bias[i].mul(&row[j]));
        }
        if inflow != occupation[j]
            || occupation[j].add(&bias[j]).sub(&correction) != unit(initial == j)
        {
            return Err(invalid());
        }
    }
    let bounds = rates(
        &gain,
        &elapsed_lower,
        classes.iter().any(|c| !c.unbounded_paths.is_empty()),
    )?;
    Ok(LawRecovery {
        law_id,
        transient_states,
        transient_unbounded_paths,
        classes,
        occupation,
        bias,
        gain,
        elapsed_lower,
        rates: bounds,
    })
}

/// The exact kernel first derives all cash, funding and successor moments,
/// including each zero-mass outcome. No fitted intervention or release law
/// is licensed by this calculation. The mask indexes [action][outcome].
pub fn evaluate_recovery(
    model: &PolicyModel,
    initial: usize,
    unbounded: &[Vec<bool>],
    policy: &[Q],
    log_terms: u64,
) -> Result<RecoveryBracket, ProposerError> {
    let n = model.states.len();
    if initial >= n {
        return Err(ProposerError::Rejected(RejectReason::InvalidIndex));
    }
    if unbounded.len() != model.actions.len()
        || model
            .actions
            .iter()
            .zip(unbounded)
            .any(|(a, mask)| a.outcomes.len() != mask.len())
    {
        return Err(ProposerError::Rejected(RejectReason::DimensionMismatch));
    }
    let moments = verdict_to_result(derive_policy_moments(model, log_terms))?;
    verdict_to_result(check_information_policy(model, policy))?;
    if model
        .actions
        .iter()
        .flat_map(|a| &a.outcomes)
        .any(|o| !o.elapsed.is_positive())
    {
        return Err(ProposerError::Rejected(
            RejectReason::PolicyDurationNonPositive,
        ));
    }
    let mut laws = Vec::new();
    let mut worst: Option<Interval> = None;
    for (law, rows) in model.laws.iter().zip(&moments) {
        let mut p = vec![vec![Q::zero(); n]; n];
        let mut gain = vec![
            Interval {
                lower: Q::zero(),
                upper: Q::zero()
            };
            n
        ];
        let mut time = vec![Q::zero(); n];
        let mut paths = vec![Vec::new(); n];
        for (i, action) in model.actions.iter().enumerate() {
            let s = action.from_state;
            let w = &policy[i];
            if w.is_zero() {
                continue;
            }
            let PolicyActionMoments {
                gain_lower,
                gain_upper,
                duration,
                next_state_probability,
            } = &rows[i];
            for (a, prob) in p[s].iter_mut().zip(next_state_probability) {
                *a = a.add(&w.mul(prob));
            }
            time[s] = time[s].add(&w.mul(duration));
            gain[s].lower = gain[s].lower.add(&w.mul(gain_lower));
            gain[s].upper = gain[s].upper.add(&w.mul(gain_upper));
            for (j, prob) in law.probabilities[i].iter().enumerate() {
                if prob.is_positive() && unbounded[i][j] {
                    paths[s].push((i, j));
                }
            }
        }
        let witness = project(law.law_id, initial, &p, &gain, &time, &paths)?;
        let bound = &witness.rates.worst;
        worst = Some(match worst {
            Some(old) => Interval {
                lower: old.lower.min(&bound.lower),
                upper: old.upper.min(&bound.upper),
            },
            None => bound.clone(),
        });
        laws.push(witness);
    }
    Ok(RecoveryBracket {
        laws,
        worst: worst.ok_or(ProposerError::EmptyWorldSet)?,
    })
}
