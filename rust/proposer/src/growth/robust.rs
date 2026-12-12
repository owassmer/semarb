//! Common-policy improvement. Never choose a different action in two hidden states
//! or a different hypothesis at each visit. These LPs only *propose*; the kernel
//! independently checks all occupancies, all-state Bellman rows and both rates.

use std::collections::BTreeMap;

use exact::certificate::RejectReason;
use exact::num::Q;
use exact::policy_certificate::{bellman_excess, PolicyActionMoments, PolicyModel};

use super::{
    fixed_policy_witness, moments_as_actions, policy_lp_optimum, solve_semi_markov_log_growth,
};
use crate::qmath::{q_div, q_dot, q_gt, q_lt, ProposerError};
use crate::simplex::StandardFormLp;

pub(super) struct Candidate {
    pub policy: Vec<Q>,
    pub occupancy: Vec<Vec<Q>>,
    pub lower_bias: Vec<Vec<Q>>,
    pub lower_rate: Q,
}

impl Candidate {
    fn evaluate(
        model: &PolicyModel,
        moments: &[Vec<PolicyActionMoments>],
        policy: Vec<Q>,
    ) -> Result<Self, ProposerError> {
        let mut occupancy = Vec::new();
        let mut lower_bias = Vec::new();
        let mut lower_rate: Option<Q> = None;
        for law in moments {
            let (mu, rate, bias) = fixed_policy_witness(model, law, &policy)?;
            occupancy.push(mu);
            lower_bias.push(bias);
            if lower_rate.as_ref().is_none_or(|old| q_lt(&rate, old)) {
                lower_rate = Some(rate);
            }
        }
        Ok(Self {
            policy,
            occupancy,
            lower_bias,
            lower_rate: lower_rate.ok_or(ProposerError::EmptyWorldSet)?,
        })
    }
}

/// Within a class, each row is a hidden state; columns are the same observable
/// decision tags in sorted order, not the order in which a venue presented them.
struct Menu {
    rows: Vec<(usize, Vec<usize>)>,
}

fn menus(model: &PolicyModel) -> Result<Vec<Menu>, ProposerError> {
    let mismatch = ProposerError::Rejected(RejectReason::PolicyInformationMismatch);
    let mut acts = vec![BTreeMap::new(); model.states.len()];
    for (i, act) in model.actions.iter().enumerate() {
        if acts[act.from_state].insert(act.decision_id, i).is_some() {
            return Err(mismatch);
        }
    }
    let mut classes = BTreeMap::<u64, Vec<usize>>::new();
    for (s, state) in model.states.iter().enumerate() {
        classes.entry(state.information_class).or_default().push(s);
    }
    let mut result = Vec::new();
    for states in classes.values() {
        let reference = &acts[states[0]];
        let mut rows = Vec::new();
        for &s in states {
            if reference.is_empty() || !reference.keys().eq(acts[s].keys()) {
                return Err(mismatch);
            }
            rows.push((s, acts[s].values().copied().collect()));
        }
        result.push(Menu { rows });
    }
    Ok(result)
}

impl Menu {
    fn assign(&self, policy: &mut [Q], weights: &[Q]) -> Result<(), ProposerError> {
        let mass = weights.iter().fold(Q::zero(), |sum, x| sum.add(x));
        for (_, row) in &self.rows {
            for (&a, weight) in row.iter().zip(weights) {
                policy[a] = q_div(weight, &mass)?;
            }
        }
        Ok(())
    }

    /// Maximize the minimum Bellman improvement over every (law, hidden state).
    /// x is decision mass per unit of worst-case time: sum_a max_{h,s} t_hsa x_a = 1.
    /// z <= sum_a x_a (g_hsa + P_hsa b_h - b_hs - rho t_hsa) for every h,s.
    /// The incumbent is feasible at z=0. For z>=0 this proves at least rho+z,
    /// since actual time under each row is <=1. Normalize x back to probabilities.
    /// With common action durations this solves the fixed-bias rate problem exactly;
    /// differing clocks still get evaluated with their *actual* conditional times.
    fn improve(
        &self,
        moments: &[Vec<PolicyActionMoments>],
        incumbent: &Candidate,
        policy: &mut [Q],
    ) -> Result<(), ProposerError> {
        let n = self.rows[0].1.len();
        if n == 1 {
            return Ok(());
        }
        let constraints = self.rows.len() * moments.len();
        let width = n + 1 + constraints;
        let mut matrix = vec![vec![Q::zero(); width]; constraints + 1];
        let mut rhs = vec![Q::zero(); constraints + 1];
        rhs[0] = Q::one();
        for (h, law) in moments.iter().enumerate() {
            let bias = &incumbent.lower_bias[h];
            for (i, (s, actions)) in self.rows.iter().enumerate() {
                let r = 1 + h * self.rows.len() + i;
                for (j, &a) in actions.iter().enumerate() {
                    let m = &law[a];
                    matrix[0][j] = matrix[0][j].max(&m.duration);
                    matrix[r][j] = bellman_excess(
                        &m.gain_lower,
                        &q_dot(&m.next_state_probability, bias)?,
                        &bias[*s],
                        &incumbent.lower_rate,
                        &m.duration,
                    )
                    .neg();
                }
                matrix[r][n] = Q::one();
                matrix[r][n + r] = Q::one();
            }
        }
        let mut objective = vec![Q::zero(); width];
        objective[n] = Q::one().neg();
        let primal = policy_lp_optimum(&StandardFormLp::build(matrix, rhs, objective)?)?;
        if primal[n].is_positive() {
            self.assign(policy, &primal[..n])?;
        }
        Ok(())
    }
}

/// Use every whole-law optimizer as a seed, then jointly improve across hidden
/// states and laws. No convergence claim: the independent upper witness retains
/// the entire gap, including relaxation of information and law uncertainty.
pub(super) fn propose(
    model: &PolicyModel,
    moments: &[Vec<PolicyActionMoments>],
) -> Result<Candidate, ProposerError> {
    let menus = menus(model)?;
    let mut best: Option<Candidate> = None;
    let mut order: Vec<_> = (0..model.laws.len()).collect();
    order.sort_by_key(|&i| model.laws[i].law_id);
    for i in order {
        let proposal = solve_semi_markov_log_growth(
            model.states.len(),
            &moments_as_actions(model, &moments[i], false)?,
        )?;
        let mut policy = vec![Q::zero(); model.actions.len()];
        for menu in &menus {
            let mut mass = vec![Q::zero(); menu.rows[0].1.len()];
            for (_, row) in &menu.rows {
                for (x, &a) in mass.iter_mut().zip(row) {
                    *x = x.add(&proposal.occupancy_mu[a]);
                }
            }
            // A zero-occupancy class still needs a common initial-state policy.
            if mass.iter().all(Q::is_zero) {
                mass.fill(Q::one());
            }
            menu.assign(&mut policy, &mass)?;
        }
        if best.as_ref().is_some_and(|x| x.policy == policy) {
            continue;
        }
        let seed = Candidate::evaluate(model, moments, policy)?;
        if best
            .as_ref()
            .is_none_or(|b| q_gt(&seed.lower_rate, &b.lower_rate))
        {
            best = Some(seed);
        }
    }
    let incumbent = best.ok_or(ProposerError::EmptyWorldSet)?;
    let mut policy = incumbent.policy.clone();
    for menu in &menus {
        menu.improve(moments, &incumbent, &mut policy)?;
    }
    if policy == incumbent.policy {
        return Ok(incumbent);
    }
    let next = Candidate::evaluate(model, moments, policy)?;
    if q_lt(&next.lower_rate, &incumbent.lower_rate) {
        return Err(ProposerError::VerificationFailed(
            "Bellman improvement lost its lower bound".into(),
        ));
    }
    Ok(next)
}
