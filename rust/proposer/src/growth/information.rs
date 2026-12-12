//! Conditional value of a public signal under the same persistent laws.
//!
//! Compare committing to a whole action now with choosing after the signal.
//! The objective is log gain minus a positive continuation hurdle times
//! elapsed time, in nats. This is a one-decision information relaxation,
//! not a licensed prior, a cash amount, or permission to fund a read.
//! All counterfactual menus must mean the same native instructions, start
//! from the same pools and have the same joint law before conditioning.
//! The caller separately establishes signal availability and accounts for
//! inquiry price, execution decay and delay in the same utility units.

pub mod successor;

use super::continuing_recovery::Interval;
use crate::credal::DiscreteLaw;
use crate::qmath::{q_cmp, q_sum, verdict_to_result, ProposerError};
use crate::sparse_portfolio::solve_with_slack_basis;
use exact::num::Q;
use exact::policy_certificate::{derive_policy_moments, PolicyActionMoments, PolicyModel};
use exact::sparse::{SparseCoefficient, SparseMatrix};
use std::collections::BTreeMap;

pub struct InformationValue {
    /// Best robust excess with a shared decision across every state.
    pub committed: Interval,
    /// Best robust excess when the observed information class can be used.
    pub informed: Interval,
    /// Informed minus committed; not the difference of two laws chosen
    /// independently for each possible answer to the inquiry.
    pub improvement: Interval,
    /// Common whole-action policy achieving the informed lower bound,
    /// indexed by information class and observable decision tag.
    pub policy: BTreeMap<u64, BTreeMap<u64, Q>>,
}

impl InformationValue {
    /// A positive lower endpoint is necessary for strict improvement
    /// net of the supplied costs. It does not establish funding.
    pub fn net(&self, cost: &Interval) -> Result<Interval, ProposerError> {
        if cost.lower.is_negative() || cost.upper.sub(&cost.lower).is_negative() {
            return Err(invalid("invalid acquisition disutility"));
        }
        Ok(Interval {
            lower: self.improvement.lower.sub(&cost.upper),
            upper: self.improvement.upper.sub(&cost.lower),
        })
    }
}

fn invalid(s: &str) -> ProposerError {
    ProposerError::InvalidInput(s.to_owned())
}

struct Arm {
    id: u64,
    /// One *unconditional contribution* for this observation and law.
    /// No renormalizing to make a rare observation appear frequent.
    contribution: Vec<Interval>,
}
struct Menu {
    label: u64,
    arms: Vec<Arm>,
}

/// For each observation eliminate the last arm with x_last=1−sum x.
/// Each law sees the sum over observations before taking the minimum.
/// The slack on the observation row is the last arm's actual probability.
fn game(menus: &[Menu], law_count: usize, upper: bool) -> Result<(Q, Vec<Vec<Q>>), ProposerError> {
    let pay = |v: &Interval| {
        if upper {
            v.upper.clone()
        } else {
            v.lower.clone()
        }
    };
    let mut reference = vec![Q::zero(); law_count];
    let mut offsets = Vec::new();
    let mut z = 0usize;
    for m in menus {
        let base = m
            .arms
            .last()
            .ok_or_else(|| invalid("no bounded common action"))?;
        for (b, c) in reference.iter_mut().zip(&base.contribution) {
            *b = b.add(&pay(c));
        }
        offsets.push(z);
        z += m.arms.len() - 1;
    }
    let floor = reference
        .iter()
        .min_by(|a, b| q_cmp(a, b))
        .ok_or(ProposerError::EmptyWorldSet)?;
    let rows = menus.len() + law_count;
    let columns = z + 1 + rows;
    let mut coefficients = Vec::new();
    let mut bounds = vec![Q::one(); menus.len()];
    let mut push = |row, column, value: Q| {
        if !value.is_zero() {
            coefficients.push(SparseCoefficient { row, column, value });
        }
    };
    for (r, m) in menus.iter().enumerate() {
        for j in 0..m.arms.len() - 1 {
            push(r, offsets[r] + j, Q::one());
        }
        push(r, z + 1 + r, Q::one());
    }
    for (h, base) in reference.iter().enumerate() {
        let r = menus.len() + h;
        bounds.push(base.sub(floor));
        for (m, &offset) in menus.iter().zip(&offsets) {
            let (last, others) = m.arms.split_last().ok_or(ProposerError::EmptyWorldSet)?;
            let last_pay = pay(&last.contribution[h]);
            for (j, arm) in others.iter().enumerate() {
                push(r, offset + j, last_pay.sub(&pay(&arm.contribution[h])));
            }
        }
        push(r, z, Q::one());
        push(r, z + 1 + r, Q::one());
    }
    let matrix = SparseMatrix {
        rows,
        columns,
        coefficients,
    };
    let mut c = vec![Q::zero(); columns];
    c[z] = Q::one().neg();
    let sol = solve_with_slack_basis(&matrix, &bounds, &c, z + 1)?;
    let mut weights = Vec::new();
    for (i, m) in menus.iter().enumerate() {
        let mut row = sol.primal[offsets[i]..offsets[i] + m.arms.len() - 1].to_vec();
        row.push(sol.primal[z + 1 + i].clone());
        weights.push(row);
    }
    let value = floor.sub(&sol.objective);
    for h in 0..law_count {
        let mut total = Q::zero();
        for (m, row) in menus.iter().zip(&weights) {
            if q_sum(row) != Q::one() {
                return Err(invalid("signal probabilities"));
            }
            for (arm, p) in m.arms.iter().zip(row) {
                total = total.add(&p.mul(&pay(&arm.contribution[h])));
            }
        }
        if total.sub(&value).is_negative() {
            return Err(invalid("signal witness below value"));
        }
    }
    Ok((value, weights))
}

struct Problem<'a> {
    model: &'a PolicyModel,
    prior: Vec<&'a [Q]>,
    moments: Vec<Vec<PolicyActionMoments>>,
    acts: Vec<BTreeMap<u64, usize>>,
    unbounded: &'a [Vec<bool>],
    hurdle: &'a Q,
}

impl Problem<'_> {
    fn menu(&self, label: u64, states: &[usize]) -> Menu {
        let mut arms = Vec::new();
        'decision: for &id in self.acts[states[0]].keys() {
            let mut contribution = Vec::new();
            for (h, law) in self.model.laws.iter().enumerate() {
                let mut sum = Interval {
                    lower: Q::zero(),
                    upper: Q::zero(),
                };
                for &s in states {
                    let a = self.acts[s][&id];
                    let weight = &self.prior[h][s];
                    if weight.is_zero() {
                        continue;
                    }
                    // For positive hurdle, any positive mass on a time
                    // unbounded above gives infimal excess minus infinity.
                    if self.unbounded[a]
                        .iter()
                        .zip(&law.probabilities[a])
                        .any(|(mark, p)| *mark && p.is_positive())
                    {
                        continue 'decision;
                    }
                    let m = &self.moments[h][a];
                    let charge = self.hurdle.mul(&m.duration);
                    sum.lower = sum.lower.add(&weight.mul(&m.gain_lower.sub(&charge)));
                    sum.upper = sum.upper.add(&weight.mul(&m.gain_upper.sub(&charge)));
                }
                contribution.push(sum);
            }
            arms.push(Arm { id, contribution });
        }
        Menu { label, arms }
    }
}

/// The prior maps each law ID to probabilities over model states. States
/// without actions are terminal only and must have no prior mass. A visit
/// selects one whole action, not an independent choice for each leg.
pub fn value_signal(
    model: &PolicyModel,
    prior: &BTreeMap<u64, DiscreteLaw>,
    unbounded: &[Vec<bool>],
    hurdle: &Q,
    terms: u64,
) -> Result<InformationValue, ProposerError> {
    if !hurdle.is_positive()
        || unbounded.len() != model.actions.len()
        || model
            .actions
            .iter()
            .zip(unbounded)
            .any(|(a, m)| a.outcomes.len() != m.len())
    {
        return Err(invalid("signal clock or mask"));
    }
    let moments = verdict_to_result(derive_policy_moments(model, terms))?;
    if prior.len() != model.laws.len() {
        return Err(invalid("signal prior population"));
    }
    let mut acts = vec![BTreeMap::new(); model.states.len()];
    for (i, a) in model.actions.iter().enumerate() {
        acts[a.from_state].insert(a.decision_id, i);
    }
    let mut weights = Vec::new();
    for h in &model.laws {
        let ps = prior
            .get(&h.law_id)
            .ok_or_else(|| invalid("missing signal prior"))?
            .probs();
        if ps.len() != acts.len()
            || ps
                .iter()
                .zip(&acts)
                .any(|(p, m)| p.is_positive() && m.is_empty())
        {
            return Err(invalid("invalid signal state"));
        }
        weights.push(ps);
    }
    let start = model.actions[0].from_state;
    let mut all = Vec::new();
    let mut groups = BTreeMap::<u64, Vec<usize>>::new();
    for (s, menu) in acts.iter().enumerate() {
        if menu.is_empty() {
            continue;
        }
        if !menu.keys().eq(acts[start].keys()) || model.states[s].pools != model.states[start].pools
        {
            return Err(invalid("signal changed menu or starting inventory"));
        }
        groups
            .entry(model.states[s].information_class)
            .or_default()
            .push(s);
        all.push(s);
    }
    let p = Problem {
        model,
        prior: weights,
        moments,
        acts,
        unbounded,
        hurdle,
    };
    let fixed = [p.menu(0, &all)];
    let contingent = groups
        .iter()
        .map(|(&id, ss)| p.menu(id, ss))
        .collect::<Vec<_>>();
    let n = model.laws.len();
    let committed = Interval {
        lower: game(&fixed, n, false)?.0,
        upper: game(&fixed, n, true)?.0,
    };
    let (lower, policy) = game(&contingent, n, false)?;
    let informed = Interval {
        lower,
        upper: game(&contingent, n, true)?.0,
    };
    let improvement = Interval {
        lower: informed.lower.sub(&committed.upper).max(&Q::zero()),
        upper: informed.upper.sub(&committed.lower),
    };
    let policy = contingent
        .iter()
        .zip(policy)
        .map(|(m, w)| (m.label, m.arms.iter().map(|a| a.id).zip(w).collect()))
        .collect();
    Ok(InformationValue {
        committed,
        informed,
        improvement,
        policy,
    })
}
