//! Engine 5 (Pillars 2, 3, 4, 5, 6, 8): The Unified 100x Continuation-Value & Compound-Growth
//! Engine over `exact::num::Q`.
//!
//! Directly realizes:
//! - Pillar 4 (`FundedGrowth.lean::dinkelbach_optimal_quote_set_exact`): Exact unique fixed point
//!   `rho* = sum_j alpha_j * [g_j - rho* * tau_j]_+` over ALL `2^m` quote subsets in `O(m log m)`!
//! - Pillar 5 (`EndogenousGrowth.lean::marshallOlkinRenewalRate`, `exploit_simultaneous_sweep_offset_maker`):
//!   Marshall-Olkin common-shock shared-BP renewal rate (catching toxic correlated sweeps AND
//!   harvesting zero-margin simultaneous sweeps!);
//! - Pillar 5 (`EndogenousGrowth.lean::semi_markov_log_growth_strong_duality`,
//!   `endogenous_transfer_wedge_iff`, `exploit_endogenous_two_office_teleportation`):
//!   Endogenous multi-venue Semi-Markov log-growth strong LP duality solving stationary occupancy
//!   `mu*(s, a)` AND Bellman bias potentials `(rho*, h*(s))`, deriving the exact Davis-Norman
//!   transfer wedge `h*(s') - h*(s) < ln(1 + f) + rho* * tau_tr` and 4.5x synthetic teleportation!
//! - Pillar 2 + 3 + 8 (`CollateralNetwork.lean::unified_nonAtomic_collateral_strong_duality`,
//!   `SequenceFinancing.lean::coupled_sequence_allocation_weak_duality`):
//!   Unified Non-Atomic Fill-Coupled + Signed Collateral Strong Minimax LP (three-term reduced
//!   profit: static edge + fill-tilt `Cov(phi, Y)` - signed shadow carry/teleportation, supporting
//!   cash-releasing exits `lockup < 0` that unlock cash-constrained entries!);
//! - Pillar 4 (`FundedGrowth.lean::counterexample_linear_ev_vs_kelly_log_growth`):
//!   Exact Rational Concave-Log Credal Kelly Hypograph LP (`q_ln_bracket` provable lower envelope
//!   of `ln(W)`) refuting expected-dollar over-betting with zero floating-point arithmetic;
//! - Anti-Martingale Treasury Transfer & Funded Value-of-Information (`VoI_C(Z)`) proposals.

use std::collections::BTreeMap;

use exact::num::{PosQ, Sign, Q};

use crate::credal::DiscreteLaw;
use crate::execution::{
    build_and_verify_funding_witness, verify_funding_witness, FundingSpec, FundingWitness,
    PoolBalance, PoolKey,
};
use crate::qmath::{
    q_cmp, q_div, q_gt, q_is_nonneg, q_ln_bracket, q_lt, q_pos_from_q, verdict_to_result,
    ProposerError,
};
use crate::simplex::{solve_standard_form, verify_lp_solution, LpSolution, StandardFormLp};

// =================================================================================================
// Part A — Pillar 4: Exact Dinkelbach Optimal Quote-Set Fixed Point (`dinkelbach_optimal_quote_set_exact`)
// =================================================================================================

/// One competing shared-BP opportunity `(alpha_j, g_j, tau_j)` in Pillar 4's renewal model.
#[derive(Clone, PartialEq, Eq)]
pub struct RenewalOpportunity {
    pub id: String,
    /// Fill intensity `alpha_j >= 0`.
    pub intensity_alpha: Q,
    /// Expected cycle log-wealth gain `g_j`.
    pub log_gain_g: Q,
    /// Mean capital occupation duration `tau_j >= 0`.
    pub occupation_tau: Q,
}

/// Exact globally optimal quote subset across all `2^m` subsets (`dinkelbach_optimal_quote_set_exact`).
#[derive(Clone, PartialEq, Eq)]
pub struct DinkelbachQuoteSet {
    pub optimal_growth_rate_rho: Q,
    pub selected_indices: Vec<usize>,
}

/// Solve the exact unique nonnegative fixed point `rho* = sum_j alpha_j * max(0, g_j - rho* * tau_j)`
/// via exact Dinkelbach Newton iterations (finite exact termination over rational ratios `g_j / tau_j`!).
pub fn solve_dinkelbach_optimal_quote_set(
    opps: &[RenewalOpportunity],
) -> Result<DinkelbachQuoteSet, ProposerError> {
    for op in opps {
        if !q_is_nonneg(&op.intensity_alpha) || !q_is_nonneg(&op.occupation_tau) {
            return Err(ProposerError::InvalidInput(
                "RenewalOpportunity requires intensity_alpha >= 0 and occupation_tau >= 0"
                    .to_owned(),
            ));
        }
    }
    let mut rho = Q::zero();
    let max_iter = opps.len() + 2;
    let mut iter: usize = 0;
    loop {
        let mut num = Q::zero();
        let mut den = Q::one();
        let mut selected: Vec<usize> = Vec::new();
        let mut j: usize = 0;
        while j < opps.len() {
            let op = &opps[j];
            let margin = op.log_gain_g.sub(&rho.mul(&op.occupation_tau));
            if op.intensity_alpha.is_positive() && margin.is_positive() {
                selected.push(j);
                num = num.add(&op.intensity_alpha.mul(&op.log_gain_g));
                den = den.add(&op.intensity_alpha.mul(&op.occupation_tau));
            }
            j += 1;
        }
        let next_rho = q_div(&num, &den)?;
        if next_rho == rho || iter >= max_iter {
            // Verify exact fixed-point identity `rho* == sum_j alpha_j * [g_j - rho* * tau_j]_+`.
            let mut rhs = Q::zero();
            for op in opps {
                let m = op.log_gain_g.sub(&next_rho.mul(&op.occupation_tau));
                if m.is_positive() {
                    rhs = rhs.add(&op.intensity_alpha.mul(&m));
                }
            }
            if rhs != next_rho {
                return Err(ProposerError::VerificationFailed(
                    "Dinkelbach fixed point failed exact equality verification".to_owned(),
                ));
            }
            return Ok(DinkelbachQuoteSet {
                optimal_growth_rate_rho: next_rho,
                selected_indices: selected,
            });
        }
        rho = next_rho;
        iter += 1;
    }
}

// =================================================================================================
// Part B — Pillar 5: Marshall-Olkin Common-Shock Shared Buying Power Renewal Rate
//          (`marshallOlkinRenewalRate`, `orthogonal_clusters_zero_shock_collision`,
//           `exploit_simultaneous_sweep_offset_maker`)
// =================================================================================================

/// One common-shock channel hitting subset `footprint` of quoted instruments at rate `beta_k >= 0`.
#[derive(Clone, PartialEq, Eq)]
pub struct CommonShockSpec {
    pub rate_beta: Q,
    /// Indices of instruments simultaneously swept by this common shock.
    pub footprint: Vec<usize>,
    /// Joint log-wealth gain when `>= 2` active quoted instruments are simultaneously hit
    /// (negative for toxic correlated sweeps; strictly positive `G_joint > 0` for recognized
    /// zero-post-margin directional/mutually-exclusive offset making!).
    pub joint_collision_gain: Q,
    /// Joint capital occupation duration on a multi-instrument collision (`0` for zero-margin offsets!).
    pub joint_collision_tau: Q,
}

/// Evaluate exact Pillar 5 `marshallOlkinRenewalRate` on active subset `active_indices`:
/// - Idiosyncratic arrivals: `alpha_j` -> `(g_j, tau_j)`;
/// - Common shock `k` hitting exactly 1 active instrument `j`: adds `beta_k` to `j`'s effective intensity;
/// - Common shock `k` hitting `>= 2` active instruments: triggers `(joint_collision_gain, joint_collision_tau)`
///   at rate `beta_k`.
pub fn marshall_olkin_renewal_rate(
    opps: &[RenewalOpportunity],
    shocks: &[CommonShockSpec],
    active_indices: &[usize],
) -> Result<Q, ProposerError> {
    let mut num = Q::zero();
    let mut den = Q::one();
    let mut unique_active: Vec<usize> = Vec::with_capacity(active_indices.len());
    for &idx in active_indices {
        if idx >= opps.len() {
            return Err(ProposerError::InvalidInput(
                "active opportunity index out of bounds".to_owned(),
            ));
        }
        if !unique_active.contains(&idx) {
            unique_active.push(idx);
        }
    }
    for &idx in &unique_active {
        let op = &opps[idx];
        if !q_is_nonneg(&op.intensity_alpha) || !q_is_nonneg(&op.occupation_tau) {
            return Err(ProposerError::InvalidInput(
                "RenewalOpportunity requires intensity_alpha >= 0 and occupation_tau >= 0"
                    .to_owned(),
            ));
        }
        num = num.add(&op.intensity_alpha.mul(&op.log_gain_g));
        den = den.add(&op.intensity_alpha.mul(&op.occupation_tau));
    }
    for sh in shocks {
        if !q_is_nonneg(&sh.rate_beta) || !q_is_nonneg(&sh.joint_collision_tau) {
            return Err(ProposerError::InvalidInput(
                "CommonShockSpec requires rate_beta >= 0 and joint_collision_tau >= 0".to_owned(),
            ));
        }
        let mut hit_active: Vec<usize> = Vec::new();
        for &fi in &sh.footprint {
            if unique_active.contains(&fi) && !hit_active.contains(&fi) {
                hit_active.push(fi);
            }
        }
        if hit_active.len() == 1 {
            let op = &opps[hit_active[0]];
            num = num.add(&sh.rate_beta.mul(&op.log_gain_g));
            den = den.add(&sh.rate_beta.mul(&op.occupation_tau));
        } else if hit_active.len() >= 2 {
            num = num.add(&sh.rate_beta.mul(&sh.joint_collision_gain));
            den = den.add(&sh.rate_beta.mul(&sh.joint_collision_tau));
        }
    }
    q_div(&num, &den)
}

// =================================================================================================
// Part C — Pillar 5: Endogenous Multi-Venue Semi-Markov Log-Growth Strong LP Duality
//          (`semi_markov_log_growth_strong_duality`, `endogenous_transfer_wedge_iff`,
//           `exploit_endogenous_two_office_teleportation`)
// =================================================================================================

/// One action `(s, a)` in the rational LP used to propose a semi-Markov witness.
/// Supplied gains are solver inputs; economic admission uses `solve_certified_policy`, which
/// derives them from the exact model's occurrence-bound, after-cost cash paths.
#[derive(Clone, PartialEq, Eq)]
pub struct SemiMarkovAction {
    pub name: String,
    pub from_state: usize,
    /// Expected log-wealth gain `g(s, a)` on taking action `a` in funding state `s`.
    pub expected_log_gain: Q,
    /// Strictly positive expected duration `tau(s, a) > 0`.
    pub duration_tau: PosQ,
    /// Next-state transition distribution `P(s' | s, a)` over `0..num_states`.
    pub next_state_law: DiscreteLaw,
}

/// Self-witnessing exact solution to Pillar 5's Semi-Markov Log-Growth LP (`semi_markov_log_growth_strong_duality`):
///
///   maximize    sum_{s,a} mu(s,a) * g(s,a)
///   subject to  forall s': sum_a mu(s',a) - sum_{s,a} mu(s,a) P(s'|s,a) = 0  (flow balance)
///               sum_{s,a} mu(s,a) * tau(s,a) = 1                             (unit wall-clock time)
///               mu(s,a) >= 0
///
/// Extracts BOTH exact stationary occupancy `mu*(s, a)` AND exact dual Bellman bias potentials
/// `(optimal_growth_rho, bias_potential_h)` satisfying
/// `g(s,a) + sum_{s'} P(s'|s,a) h*(s') - h*(s) <= rho* * tau(s,a)` for every action!
#[derive(Clone, PartialEq, Eq)]
pub struct SemiMarkovGrowthSolution {
    pub occupancy_mu: Vec<Q>,
    pub optimal_growth_rho: Q,
    pub bias_potential_h: Vec<Q>,
}

pub fn solve_semi_markov_log_growth(
    num_states: usize,
    actions: &[SemiMarkovAction],
) -> Result<SemiMarkovGrowthSolution, ProposerError> {
    if num_states == 0 || actions.is_empty() {
        return Err(ProposerError::InvalidInput(
            "Semi-Markov model requires >= 1 state and >= 1 action".to_owned(),
        ));
    }
    let m_act = actions.len();
    for act in actions {
        if act.from_state >= num_states {
            return Err(ProposerError::InvalidInput(
                "SemiMarkovAction from_state out of bounds".to_owned(),
            ));
        }
        if act.next_state_law.len() != num_states {
            return Err(ProposerError::DimensionMismatch {
                expected: num_states,
                actual: act.next_state_law.len(),
            });
        }
    }

    // Rows `0..num_states`: flow balance `sum_{a: from=s'} mu_a - sum_a P(s'|a) mu_a = 0`.
    // Row `num_states`: unit wall-clock time `sum_a tau_a * mu_a = 1`.
    // Structural row reduction (`RA = 0`) in `simplex.rs` automatically removes the 1 redundant
    // flow-balance row (sum of flow rows = 0) and pins one bias potential to 0!
    let mut a: Vec<Vec<Q>> = Vec::with_capacity(num_states + 1);
    let mut b: Vec<Q> = Vec::with_capacity(num_states + 1);

    let mut sp: usize = 0;
    while sp < num_states {
        let mut row = vec![Q::zero(); m_act];
        let mut ai: usize = 0;
        while ai < m_act {
            let out_flow = if actions[ai].from_state == sp {
                Q::one()
            } else {
                Q::zero()
            };
            let in_flow = &actions[ai].next_state_law.probs()[sp];
            row[ai] = out_flow.sub(in_flow);
            ai += 1;
        }
        a.push(row);
        b.push(Q::zero());
        sp += 1;
    }
    let mut time_row = Vec::with_capacity(m_act);
    for act in actions {
        time_row.push(act.duration_tau.to_q());
    }
    a.push(time_row);
    b.push(Q::one());

    // Minimize `-sum_a g_a * mu_a`.
    let mut c: Vec<Q> = Vec::with_capacity(m_act);
    for act in actions {
        c.push(act.expected_log_gain.neg());
    }

    let lp = StandardFormLp::build(a, b, c)?;
    let sol = solve_standard_form(&lp)?;
    verify_lp_solution(&lp, &sol)?;

    let (primal, dual, obj) = match sol {
        LpSolution::Optimal {
            primal,
            dual,
            objective,
            basis: _,
            pivots: _,
        } => (primal, dual, objective),
        LpSolution::Infeasible {
            farkas_ray: _,
            from_structural_reduction: _,
        }
        | LpSolution::Unbounded { point: _, ray: _ } => {
            return Err(ProposerError::VerificationFailed(
                "Semi-Markov growth LP failed feasibility/boundedness".to_owned(),
            ));
        }
    };

    // Dual interpretation: `A^T y <= c = -g` where `A[s', a] = 1_{from=s'} - P(s'|a)` and `A[S, a] = tau_a`.
    // Expanding: `y[from] - sum_{s'} P(s'|a) y[s'] + tau_a * y[S] <= -g_a`.
    // Rearranging with `h(s) = -y[s]` and `rho = -y[S]`:
    //   `g_a + sum_{s'} P(s'|a) h(s') - h(from) <= rho * tau_a`,
    // already independently verified across EVERY action inside `#![no_std]`
    // `exact::certificate::check_lp_solution` via `verify_lp_solution(&lp, &sol)?` above!
    let optimal_growth_rho = obj.neg();
    let mut bias_potential_h: Vec<Q> = Vec::with_capacity(num_states);
    let mut s_i: usize = 0;
    while s_i < num_states {
        bias_potential_h.push(dual[s_i].neg());
        s_i += 1;
    }

    Ok(SemiMarkovGrowthSolution {
        occupancy_mu: primal,
        optimal_growth_rho,
        bias_potential_h,
    })
}

/// A common information-consistent policy and its independently checked time-normalized bracket.
/// The gap concerns the supplied whole-law model, including all its declared economic outcomes.
#[derive(Clone, PartialEq, Eq)]
pub struct CertifiedPolicySolution {
    pub witness: exact::policy_certificate::PolicyWitness,
    pub checked: exact::policy_certificate::CheckedPolicy,
}

fn policy_lp_optimum(lp: &StandardFormLp) -> Result<Vec<Q>, ProposerError> {
    let solution = solve_standard_form(lp)?;
    verify_lp_solution(lp, &solution)?;
    match solution {
        LpSolution::Optimal {
            primal,
            dual: _,
            objective: _,
            basis: _,
            pivots: _,
        } => Ok(primal),
        LpSolution::Infeasible {
            farkas_ray: _,
            from_structural_reduction: _,
        }
        | LpSolution::Unbounded { point: _, ray: _ } => Err(ProposerError::VerificationFailed(
            "fixed-policy flow or Bellman problem has no bounded feasible witness".to_owned(),
        )),
    }
}

/// Solve flow and the all-state lower Bellman inequalities for one *fixed* policy and law.
/// Every other law is evaluated with the same policy, rather than optimized independently.
fn fixed_policy_witness(
    model: &exact::policy_certificate::PolicyModel,
    moments: &[exact::policy_certificate::PolicyActionMoments],
    policy: &[Q],
) -> Result<(Vec<Q>, Q, Vec<Q>), ProposerError> {
    let states = model.states.len();
    let mut transition = vec![vec![Q::zero(); states]; states];
    let mut duration = vec![Q::zero(); states];
    let mut gain = vec![Q::zero(); states];
    for (a, action) in model.actions.iter().enumerate() {
        let state = action.from_state;
        duration[state] = duration[state].add(&policy[a].mul(&moments[a].duration));
        gain[state] = gain[state].add(&policy[a].mul(&moments[a].gain_lower));
        for next in 0..states {
            transition[state][next] = transition[state][next]
                .add(&policy[a].mul(&moments[a].next_state_probability[next]));
        }
    }
    let mut flow_matrix = Vec::new();
    let mut flow_rhs = Vec::new();
    for target in 0..states {
        let mut row = Vec::new();
        for (source, transitions) in transition.iter().enumerate() {
            let outgoing = if source == target {
                Q::one()
            } else {
                Q::zero()
            };
            row.push(outgoing.sub(&transitions[target]));
        }
        flow_matrix.push(row);
        flow_rhs.push(Q::zero());
    }
    flow_matrix.push(duration.clone());
    flow_rhs.push(Q::one());
    let state_occupancy = policy_lp_optimum(&StandardFormLp::build(
        flow_matrix,
        flow_rhs,
        vec![Q::zero(); states],
    )?)?;
    let occupancy = model
        .actions
        .iter()
        .enumerate()
        .map(|(a, action)| state_occupancy[action.from_state].mul(&policy[a]))
        .collect();

    // tau*rho + (I-P)h + slack = gain. Split free rho and h into positive/negative
    // coordinates, minimize -rho, and retain a lower inequality for *every* state.
    let width = 2 + 3 * states;
    let mut matrix = Vec::new();
    for state in 0..states {
        let mut row = vec![Q::zero(); width];
        row[0] = duration[state].clone();
        row[1] = duration[state].neg();
        for next in 0..states {
            let own = if state == next { Q::one() } else { Q::zero() };
            let coefficient = own.sub(&transition[state][next]);
            row[2 + next] = coefficient.clone();
            row[2 + states + next] = coefficient.neg();
        }
        row[2 + 2 * states + state] = Q::one();
        matrix.push(row);
    }
    let mut objective = vec![Q::zero(); width];
    objective[0] = Q::one().neg();
    objective[1] = Q::one();
    let primal = policy_lp_optimum(&StandardFormLp::build(matrix, gain, objective)?)?;
    let rate = primal[0].sub(&primal[1]);
    let bias = (0..states)
        .map(|s| primal[2 + s].sub(&primal[2 + states + s]))
        .collect();
    Ok((occupancy, rate, bias))
}

fn moments_as_actions(
    model: &exact::policy_certificate::PolicyModel,
    moments: &[exact::policy_certificate::PolicyActionMoments],
    upper: bool,
) -> Result<Vec<SemiMarkovAction>, ProposerError> {
    model
        .actions
        .iter()
        .enumerate()
        .map(|(a, action)| {
            Ok(SemiMarkovAction {
                name: action.decision_id.to_string(),
                from_state: action.from_state,
                expected_log_gain: if upper {
                    moments[a].gain_upper.clone()
                } else {
                    moments[a].gain_lower.clone()
                },
                duration_tau: q_pos_from_q(&moments[a].duration)?,
                next_state_law: DiscreteLaw::of(moments[a].next_state_probability.clone())?,
            })
        })
        .collect()
}

fn common_policy_from_occupancy(
    model: &exact::policy_certificate::PolicyModel,
    occupancy: &[Q],
) -> Result<Vec<Q>, ProposerError> {
    let mut policy = vec![Q::zero(); model.actions.len()];
    for (state, _) in model.states.iter().enumerate() {
        let representative = model
            .states
            .iter()
            .position(|s| s.information_class == model.states[state].information_class)
            .ok_or_else(|| {
                ProposerError::InvalidInput("information class has no state".to_owned())
            })?;
        let mut mass = Q::zero();
        let mut first = None;
        for (a, action) in model.actions.iter().enumerate() {
            if action.from_state == representative {
                mass = mass.add(&occupancy[a]);
                if first.is_none() {
                    first = Some(action.decision_id);
                }
            }
        }
        let first = first.ok_or_else(|| {
            ProposerError::InvalidInput("state has no available action".to_owned())
        })?;
        for (a, action) in model.actions.iter().enumerate() {
            if action.from_state == state {
                let reference = model
                    .actions
                    .iter()
                    .position(|candidate| {
                        candidate.from_state == representative
                            && candidate.decision_id == action.decision_id
                    })
                    .ok_or(ProposerError::Rejected(
                        exact::certificate::RejectReason::PolicyInformationMismatch,
                    ))?;
                policy[a] = if mass.is_zero() {
                    if action.decision_id == first {
                        Q::one()
                    } else {
                        Q::zero()
                    }
                } else {
                    q_div(&occupancy[reference], &mass)?
                };
            }
        }
    }
    Ok(policy)
}

/// When complete laws have identical state-transition and duration moments, they share the
/// stationary occupation measure of any one policy. The worst complete-law gain is then an
/// exact LP over that common measure. This check is an equality on the actual law moments,
/// never a replacement of coupled laws by independently selected action-row adversaries.
fn common_occupancy_candidate(
    model: &exact::policy_certificate::PolicyModel,
    moments: &[Vec<exact::policy_certificate::PolicyActionMoments>],
) -> Result<Option<Vec<Q>>, ProposerError> {
    let reference = moments.first().ok_or(ProposerError::EmptyWorldSet)?;
    if moments.iter().any(|law| {
        law.iter().zip(reference).any(|(left, right)| {
            left.duration != right.duration
                || left.next_state_probability != right.next_state_probability
        })
    }) {
        return Ok(None);
    }
    let actions = model.actions.len();
    let laws = moments.len();
    let width = actions + 2 + laws;
    let mut matrix = Vec::new();
    let mut rhs = Vec::new();
    for (state, _) in model.states.iter().enumerate() {
        let mut row = vec![Q::zero(); width];
        for (index, action) in model.actions.iter().enumerate() {
            let outgoing = if action.from_state == state {
                Q::one()
            } else {
                Q::zero()
            };
            row[index] = outgoing.sub(&reference[index].next_state_probability[state]);
        }
        matrix.push(row);
        rhs.push(Q::zero());
    }
    let mut duration = vec![Q::zero(); width];
    for (index, action) in reference.iter().enumerate() {
        duration[index] = action.duration.clone();
    }
    matrix.push(duration);
    rhs.push(Q::one());
    for (law_index, law) in moments.iter().enumerate() {
        let mut row = vec![Q::zero(); width];
        for (index, action) in law.iter().enumerate() {
            row[index] = action.gain_lower.neg();
        }
        row[actions] = Q::one();
        row[actions + 1] = Q::one().neg();
        row[actions + 2 + law_index] = Q::one();
        matrix.push(row);
        rhs.push(Q::zero());
    }
    let mut objective = vec![Q::zero(); width];
    objective[actions] = Q::one().neg();
    objective[actions + 1] = Q::one();
    let occupancy = policy_lp_optimum(&StandardFormLp::build(matrix, rhs, objective)?)?;
    common_policy_from_occupancy(model, &occupancy[..actions]).map(Some)
}

struct CommonPolicyEvaluation {
    policy: Vec<Q>,
    occupancy: Vec<Vec<Q>>,
    lower_bias: Vec<Vec<Q>>,
    lower_domain_duals: Vec<Vec<Vec<Q>>>,
    lower_rate: Q,
}

fn dense_policy_matrix(matrix: &exact::sparse::SparseMatrix) -> Result<Vec<Vec<Q>>, ProposerError> {
    verdict_to_result(exact::sparse::check_sparse_structure(matrix))?;
    let mut rows = vec![vec![Q::zero(); matrix.columns]; matrix.rows];
    for entry in &matrix.coefficients {
        rows[entry.row][entry.column] = entry.value.clone();
    }
    Ok(rows)
}

/// Find a member with positive action holding times. The auxiliary cap is only the scale of
/// a strict-feasibility witness; it is not inserted into K or asserted as a source clock law.
struct UpperRegion<'a> {
    gains: &'a [Vec<exact::logarithm::LogInterval>],
    bias: &'a [Q],
    rate: &'a Q,
}

fn region_member(
    model: &exact::policy_certificate::PolicyModel,
    domain: &exact::policy_domain::PolicyMomentDomain,
    upper: Option<UpperRegion<'_>>,
) -> Result<Vec<Q>, ProposerError> {
    let columns = domain.constraints.columns;
    let extra_rows = if upper.is_some() {
        model.actions.len()
    } else {
        0
    };
    let cap_slack = columns + 1 + model.actions.len();
    let width = cap_slack + 1 + extra_rows;
    let mut matrix = dense_policy_matrix(&domain.constraints)?;
    for row in &mut matrix {
        row.resize(width, Q::zero());
    }
    let mut rhs = domain.rhs.clone();
    let occupation = dense_policy_matrix(&domain.occupation)?;
    let mut offset = 0;
    for (action, act) in model.actions.iter().enumerate() {
        let mut row = vec![Q::zero(); width];
        for outcome in 0..act.outcomes.len() {
            let coefficients = occupation.get(offset + outcome).ok_or_else(|| {
                ProposerError::InvalidInput("occupation projection omits an outcome".to_owned())
            })?;
            for (column, value) in coefficients.iter().enumerate() {
                row[column] = row[column].add(value);
            }
        }
        offset += act.outcomes.len();
        row[columns] = Q::one().neg();
        row[columns + 1 + action] = Q::one().neg();
        matrix.push(row);
        rhs.push(Q::zero());
    }
    if offset != occupation.len() {
        return Err(ProposerError::InvalidInput(
            "occupation projection has extra outcomes".to_owned(),
        ));
    }
    let mut cap = vec![Q::zero(); width];
    cap[columns] = Q::one();
    cap[cap_slack] = Q::one();
    matrix.push(cap);
    rhs.push(Q::one());
    if let Some(upper) = upper {
        let probability = dense_policy_matrix(&domain.probability)?;
        let mut offset = 0;
        for (action, act) in model.actions.iter().enumerate() {
            let mut row = vec![Q::zero(); width];
            for (outcome, path) in act.outcomes.iter().enumerate() {
                let value = upper.gains[action][outcome]
                    .upper
                    .add(&upper.bias[path.next_state])
                    .sub(&upper.bias[act.from_state]);
                for (column, p) in probability[offset + outcome].iter().enumerate() {
                    row[column] = row[column]
                        .add(&p.mul(&value))
                        .sub(&occupation[offset + outcome][column].mul(upper.rate));
                }
            }
            offset += act.outcomes.len();
            row[cap_slack + 1 + action] = Q::one();
            matrix.push(row);
            rhs.push(Q::zero());
        }
    }
    let mut objective = vec![Q::zero(); width];
    objective[columns] = Q::one().neg();
    let point = policy_lp_optimum(&StandardFormLp::build(matrix, rhs, objective)?)?;
    if !point[columns].is_positive() {
        return Err(ProposerError::Rejected(
            exact::certificate::RejectReason::PolicyDurationNonPositive,
        ));
    }
    let lift = point[..columns].to_vec();
    verdict_to_result(exact::policy_domain::check_region_member(domain, &lift))?;
    Ok(lift)
}

struct RegionBellmanWitness {
    rate: Q,
    bias: Vec<Vec<Q>>,
    duals: Vec<Vec<Vec<Q>>>,
}

/// A fixed common policy has linear Bellman inequalities in its rate, region-indexed biases,
/// and joint-domain duals. This solves those inequalities as one LP. A uniform bias inside a
/// region can leave a genuine gap; the final exact bracket retains that gap.
fn region_bellman_witness(
    model: &exact::policy_certificate::PolicyModel,
    gains: &[Vec<exact::logarithm::LogInterval>],
    policy: &[Q],
) -> Result<RegionBellmanWitness, ProposerError> {
    let states = model.states.len();
    let laws = model.laws.len();
    let mut scalar_count = 1 + states * laws;
    let mut dual_offsets = Vec::new();
    for law in &model.laws {
        dual_offsets.push(scalar_count);
        scalar_count += states * law.domain.constraints.rows;
    }
    let inequalities: usize = model
        .laws
        .iter()
        .map(|law| states * (law.domain.constraints.columns + 1))
        .sum();
    let width = 2 * scalar_count + inequalities;
    let mut matrix = Vec::new();
    let mut rhs = Vec::new();
    let mut slack = 2 * scalar_count;
    for (law_index, law) in model.laws.iter().enumerate() {
        let constraints = dense_policy_matrix(&law.domain.constraints)?;
        let probabilities = dense_policy_matrix(&law.domain.probability)?;
        let occupations = dense_policy_matrix(&law.domain.occupation)?;
        if probabilities.len() != occupations.len() {
            return Err(ProposerError::InvalidInput(
                "joint moment projections disagree".to_owned(),
            ));
        }
        for state in 0..states {
            let mut constants = vec![Q::zero(); law.domain.constraints.columns];
            let mut coefficients =
                vec![vec![Q::zero(); 1 + states]; law.domain.constraints.columns];
            let mut offset = 0;
            for (action, act) in model.actions.iter().enumerate() {
                for (outcome, path) in act.outcomes.iter().enumerate() {
                    let probability = probabilities.get(offset + outcome).ok_or_else(|| {
                        ProposerError::InvalidInput(
                            "probability projection omits an outcome".to_owned(),
                        )
                    })?;
                    if act.from_state == state {
                        for column in 0..law.domain.constraints.columns {
                            let weight = policy[action].mul(&probability[column]);
                            constants[column] =
                                constants[column].add(&weight.mul(&gains[action][outcome].lower));
                            coefficients[column][1 + path.next_state] =
                                coefficients[column][1 + path.next_state].add(&weight);
                            coefficients[column][1 + state] =
                                coefficients[column][1 + state].sub(&weight);
                            coefficients[column][0] = coefficients[column][0]
                                .sub(&policy[action].mul(&occupations[offset + outcome][column]));
                        }
                    }
                }
                offset += act.outcomes.len();
            }
            if offset != probabilities.len() {
                return Err(ProposerError::InvalidInput(
                    "probability projection has extra outcomes".to_owned(),
                ));
            }
            for column in 0..law.domain.constraints.columns {
                let mut row = vec![Q::zero(); width];
                for (coordinate, coefficient) in coefficients[column].iter().enumerate() {
                    let scalar = if coordinate == 0 {
                        0
                    } else {
                        1 + law_index * states + coordinate - 1
                    };
                    row[scalar] = coefficient.neg();
                    row[scalar_count + scalar] = coefficient.clone();
                }
                for (constraint, source_row) in constraints.iter().enumerate() {
                    let scalar = dual_offsets[law_index] + state * constraints.len() + constraint;
                    row[scalar] = source_row[column].clone();
                    row[scalar_count + scalar] = source_row[column].neg();
                }
                row[slack] = Q::one();
                slack += 1;
                matrix.push(row);
                rhs.push(constants[column].clone());
            }
            let mut row = vec![Q::zero(); width];
            for (constraint, value) in law.domain.rhs.iter().enumerate() {
                let scalar = dual_offsets[law_index] + state * constraints.len() + constraint;
                row[scalar] = value.clone();
                row[scalar_count + scalar] = value.neg();
            }
            row[slack] = Q::one().neg();
            slack += 1;
            matrix.push(row);
            rhs.push(Q::zero());
        }
    }
    let mut objective = vec![Q::zero(); width];
    objective[0] = Q::one().neg();
    objective[scalar_count] = Q::one();
    let point = policy_lp_optimum(&StandardFormLp::build(matrix, rhs, objective)?)?;
    let value = |index: usize| point[index].sub(&point[scalar_count + index]);
    let bias = (0..laws)
        .map(|law| {
            (0..states)
                .map(|state| value(1 + law * states + state))
                .collect()
        })
        .collect();
    let duals = model
        .laws
        .iter()
        .enumerate()
        .map(|(law, region)| {
            (0..states)
                .map(|state| {
                    (0..region.domain.constraints.rows)
                        .map(|row| {
                            value(dual_offsets[law] + state * region.domain.constraints.rows + row)
                        })
                        .collect()
                })
                .collect()
        })
        .collect();
    Ok(RegionBellmanWitness {
        rate: value(0),
        bias,
        duals,
    })
}

/// Produce an executable exact policy certificate from occurrence-bound economic outcomes.
/// Candidate search considers every complete-law optimum and the common-occupancy robust LP
/// when its transition/time equalities hold, then evaluates each common policy under every
/// whole law. A favorable recurrent class never stands in for the initial-state guarantee.
/// An all-action upper witness comes from one actual member of the family. Failure to close the
/// requested gap is returned as the exact kernel counterexample, not an optimizer success flag.
pub fn solve_certified_policy(
    model: &exact::policy_certificate::PolicyModel,
    log_terms: u64,
    maximum_gap: &Q,
) -> Result<CertifiedPolicySolution, ProposerError> {
    use crate::qmath::verdict_to_result;
    use exact::policy_certificate::{
        check_policy_certificate, derive_policy_gains, derive_policy_moments, PolicyWitness,
    };

    let law_lifts = model
        .laws
        .iter()
        .map(|law| region_member(model, &law.domain, None))
        .collect::<Result<Vec<_>, _>>()?;
    let gains = verdict_to_result(derive_policy_gains(model, log_terms))?;
    let mut law_lifts = law_lifts;
    let mut moments = verdict_to_result(derive_policy_moments(model, &law_lifts, log_terms))?;
    let mut candidates = Vec::new();
    for law in &moments {
        let proposal = solve_semi_markov_log_growth(
            model.states.len(),
            &moments_as_actions(model, law, false)?,
        )?;
        let candidate = common_policy_from_occupancy(model, &proposal.occupancy_mu)?;
        if !candidates.contains(&candidate) {
            candidates.push(candidate);
        }
    }
    if let Some(candidate) = common_occupancy_candidate(model, &moments)? {
        if !candidates.contains(&candidate) {
            candidates.push(candidate);
        }
    }
    let mut best: Option<CommonPolicyEvaluation> = None;
    for candidate in candidates {
        let mut occupancy = Vec::new();
        for law in &moments {
            let (mu, _, _) = fixed_policy_witness(model, law, &candidate)?;
            occupancy.push(mu);
        }
        let robust = region_bellman_witness(model, &gains, &candidate)?;
        let lower_rate = robust.rate;
        if best
            .as_ref()
            .is_none_or(|current| q_lt(&current.lower_rate, &lower_rate))
        {
            best = Some(CommonPolicyEvaluation {
                policy: candidate,
                occupancy,
                lower_bias: robust.bias,
                lower_domain_duals: robust.duals,
                lower_rate,
            });
        }
    }
    let CommonPolicyEvaluation {
        policy,
        mut occupancy,
        lower_bias,
        lower_domain_duals,
        lower_rate,
    } = best.ok_or(ProposerError::EmptyWorldSet)?;
    let mut upper_rate: Option<Q> = None;
    let mut upper_bias = Vec::new();
    let mut upper_law = 0;
    for (law, law_moments) in moments.iter().enumerate() {
        let upper = solve_semi_markov_log_growth(
            model.states.len(),
            &moments_as_actions(model, law_moments, true)?,
        )?;
        if upper_rate
            .as_ref()
            .is_none_or(|current| q_lt(&upper.optimal_growth_rho, current))
        {
            upper_rate = Some(upper.optimal_growth_rho);
            upper_bias = upper.bias_potential_h;
            upper_law = law;
        }
    }
    let target = lower_rate.add(maximum_gap);
    if upper_rate.as_ref().is_some_and(|rate| q_lt(&target, rate)) {
        // Search for an actual adverse whole-law member at the requested upper bound.
        // An unbounded occupation domain can approach a zero robust rate through finite
        // members; selecting one as a witness never caps or otherwise shrinks that domain.
        for law in 0..model.laws.len() {
            let reference = solve_semi_markov_log_growth(
                model.states.len(),
                &moments_as_actions(model, &moments[law], true)?,
            )?;
            let lift = match region_member(
                model,
                &model.laws[law].domain,
                Some(UpperRegion {
                    gains: &gains,
                    bias: &reference.bias_potential_h,
                    rate: &target,
                }),
            ) {
                Ok(lift) => lift,
                Err(ProposerError::VerificationFailed(_)) => continue,
                Err(error) => return Err(error),
            };
            let mut trial = law_lifts.clone();
            trial[law] = lift;
            let trial_moments = verdict_to_result(derive_policy_moments(model, &trial, log_terms))?;
            let upper = solve_semi_markov_log_growth(
                model.states.len(),
                &moments_as_actions(model, &trial_moments[law], true)?,
            )?;
            if upper_rate
                .as_ref()
                .is_none_or(|current| q_lt(&upper.optimal_growth_rho, current))
            {
                upper_rate = Some(upper.optimal_growth_rho);
                upper_bias = upper.bias_potential_h;
                upper_law = law;
                law_lifts = trial;
                moments = trial_moments;
            }
        }
        occupancy = moments
            .iter()
            .map(|law| fixed_policy_witness(model, law, &policy).map(|w| w.0))
            .collect::<Result<Vec<_>, _>>()?;
    }
    let witness = PolicyWitness {
        action_probability: policy,
        law_lifts,
        lower_domain_duals,
        occupancy,
        lower_bias,
        upper_law,
        upper_bias,
        lower_rate,
        upper_rate: upper_rate.ok_or(ProposerError::EmptyWorldSet)?,
        maximum_gap: maximum_gap.clone(),
    };
    let checked = verdict_to_result(check_policy_certificate(model, &witness, log_terms))?;
    Ok(CertifiedPolicySolution { witness, checked })
}

/// **Exact Davis-Norman Endogenous Transfer Wedge Check (`endogenous_transfer_wedge_iff`):**
/// A physical transfer `from_state -> to_state` with proportional fee `fee_rate >= 0` and latency
/// `transit_tau >= 0` strictly exits the Davis-Norman no-trade wedge ONLY when:
///   `h*(to_state) - h*(from_state) > ln_upper(1 + fee_rate) + rho* * transit_tau`
/// (computed with provably conservative `q_ln_bracket` upper bound on `ln(1 + fee_rate)` so a
/// transfer NEVER fires inside the no-trade wedge!).
pub fn clears_davis_norman_transfer_wedge(
    sol: &SemiMarkovGrowthSolution,
    from_state: usize,
    to_state: usize,
    fee_rate: &Q,
    transit_tau: &Q,
) -> Result<(bool, Q), ProposerError> {
    if from_state >= sol.bias_potential_h.len() || to_state >= sol.bias_potential_h.len() {
        return Err(ProposerError::InvalidInput(
            "transfer state index out of bounds".to_owned(),
        ));
    }
    if !q_is_nonneg(fee_rate) || !q_is_nonneg(transit_tau) {
        return Err(ProposerError::InvalidInput(
            "fee_rate and transit_tau must be non-negative".to_owned(),
        ));
    }
    let one_plus_f = q_pos_from_q(&Q::one().add(fee_rate))?;
    let (_ln_lo, ln_hi) = q_ln_bracket(&one_plus_f, 5);
    let threshold = ln_hi.add(&sol.optimal_growth_rho.mul(transit_tau));
    let spread = sol.bias_potential_h[to_state].sub(&sol.bias_potential_h[from_state]);
    let excess = spread.sub(&threshold);
    Ok((excess.is_positive(), excess))
}

// =================================================================================================
// Part D — Pillar 2 + 3 + 8: Unified Non-Atomic Fill-Coupled + Signed Collateral Strong Minimax LP
//          (`unified_nonAtomic_collateral_strong_duality`,
//           `unified_shadow_fill_tilt_master_decomposition`,
//           `cash_releasing_exit_unlocks_coupled_gain`)
// =================================================================================================

/// One executable level / swap / cash-releasing exit / bridge inside Pillar 2+3+8's unified LP.
#[derive(Clone, PartialEq, Eq)]
pub struct CollateralFillLevel {
    pub id: String,
    /// Depth cap `d_l > 0`.
    pub depth: Q,
    /// Signed direction `sigma_l` (`+1` buy, `-1` sell).
    pub direction_sign: Q,
    /// Execution price `p_l` (net of per-unit fees).
    pub price: Q,
    /// Per-law expected fill `E_P[phi_l]`, expected settlement `E_P[Y_l]`, and exact fill-payout
    /// covariance `Cov_P(phi_l, Y_l)` across every law `P in P_exec` (length `= num_laws`).
    pub expected_fill_by_law: Vec<Q>,
    pub expected_payoff_by_law: Vec<Q>,
    pub fill_payoff_cov_by_law: Vec<Q>,
    /// **Signed** collateral consumption vector across segregated pools/venue-time nodes:
    /// POSITIVE for capital-consuming opens, **NEGATIVE for cash-releasing exits/buybacks**!
    pub signed_pool_lockup: BTreeMap<PoolKey, Q>,
}

impl CollateralFillLevel {
    /// Pillar 2 exact expected profit at full depth `u_l = 1` under law index `law_idx`:
    /// `d_l * sigma_l * (E_P[phi_l] * (E_P[Y_l] - p_l) + Cov_P(phi_l, Y_l))`.
    pub fn expected_profit_under_law(&self, law_idx: usize) -> Q {
        let static_part = self.expected_fill_by_law[law_idx]
            .mul(&self.expected_payoff_by_law[law_idx].sub(&self.price));
        let total_unit = static_part.add(&self.fill_payoff_cov_by_law[law_idx]);
        self.depth.mul(&self.direction_sign).mul(&total_unit)
    }
}

/// Self-witnessing solution to Pillar 2+3+8's Unified Non-Atomic Fill-Coupled + Signed Collateral LP.
#[derive(Clone, PartialEq, Eq)]
pub struct UnifiedFillCollateralSolution {
    /// Optimal submission fractions `u_l in [0, 1]`.
    pub fractions: Vec<Q>,
    /// Guaranteed worst-case expected profit across ALL laws `P in P_exec`.
    pub guaranteed_worst_law_profit: Q,
    /// Endogenous minimax worst-case mixture over laws `alpha*(P)` (`sum = 1`).
    pub dual_law_weights: Vec<Q>,
    /// Exact segregated-pool shadow multipliers `lambda*_p >= 0`.
    pub pool_shadow_prices: BTreeMap<PoolKey, Q>,
    /// Three-term master reduced profit per level `tilde_pi_l = static + cov - shadow_carry`.
    pub level_reduced_profits: Vec<Q>,
}

/// **Pillar 2 + 3 + 8 Unified Non-Atomic Fill-Coupled + Signed Collateral Strong Minimax LP:**
///
///   maximize    v
///   subject to  forall law P:  sum_l u_l * E_P[pi_l] >= v
///               forall pool p: sum_l signed_lockup(l, p) * u_l <= free_headroom(p)
///               forall l:      0 <= u_l <= 1
///
/// Handles negative-static-spread synthetic teleportation, favorable fill-tilt covariance (`Cov(phi,Y) > 0`),
/// adverse-selection killing static arb (`Cov(phi,Y) < 0`), and cash-releasing exits (`signed_lockup < 0`)
/// unlocking cash-constrained entries in ONE exact LP!
pub fn solve_unified_fill_collateral_lp(
    pools: &[PoolBalance],
    levels: &[CollateralFillLevel],
    num_laws: usize,
) -> Result<UnifiedFillCollateralSolution, ProposerError> {
    if num_laws == 0 {
        return Err(ProposerError::EmptyWorldSet);
    }
    let m_pools = pools.len();
    let n_lvl = levels.len();
    let mut pool_idx: BTreeMap<&PoolKey, usize> = BTreeMap::new();
    let mut budgets: Vec<Q> = Vec::with_capacity(m_pools);
    let mut pi: usize = 0;
    while pi < m_pools {
        if pool_idx.insert(&pools[pi].pool, pi).is_some() {
            return Err(ProposerError::InvalidInput(
                "duplicate pool in solve_unified_fill_collateral_lp".to_owned(),
            ));
        }
        let free = pools[pi].free_headroom();
        if free.is_negative() {
            return Err(ProposerError::VerificationFailed(
                "pool has negative free headroom".to_owned(),
            ));
        }
        budgets.push(free);
        pi += 1;
    }
    for lv in levels {
        if lv.expected_fill_by_law.len() != num_laws
            || lv.expected_payoff_by_law.len() != num_laws
            || lv.fill_payoff_cov_by_law.len() != num_laws
        {
            return Err(ProposerError::DimensionMismatch {
                expected: num_laws,
                actual: lv.expected_fill_by_law.len(),
            });
        }
        for pk in lv.signed_pool_lockup.keys() {
            if !pool_idx.contains_key(pk) {
                return Err(ProposerError::InvalidInput(
                    "level references unknown pool".to_owned(),
                ));
            }
        }
    }

    // Columns:
    //   0..n_lvl                       : u_l in [0, 1]
    //   v_pos, v_neg                   : free variable v = v_pos - v_neg
    //   law_slack: .. + num_laws       : r_p >= 0
    //   pool_slack: .. + m_pools       : s_k >= 0
    //   cap_slack: .. + n_lvl          : w_l >= 0
    let v_pos = n_lvl;
    let v_neg = v_pos + 1;
    let law_slack_start = v_neg + 1;
    let pool_slack_start = law_slack_start + num_laws;
    let cap_slack_start = pool_slack_start + m_pools;
    let total_cols = cap_slack_start + n_lvl;
    let total_rows = num_laws + m_pools + n_lvl;

    let mut a: Vec<Vec<Q>> = Vec::with_capacity(total_rows);
    let mut b: Vec<Q> = Vec::with_capacity(total_rows);

    // 1. Law rows: sum_l E_P[pi_l] u_l - v_pos + v_neg - r_p = 0.
    let mut lw: usize = 0;
    while lw < num_laws {
        let mut row = vec![Q::zero(); total_cols];
        let mut l: usize = 0;
        while l < n_lvl {
            row[l] = levels[l].expected_profit_under_law(lw);
            l += 1;
        }
        row[v_pos] = Q::one().neg();
        row[v_neg] = Q::one();
        row[law_slack_start + lw] = Q::one().neg();
        a.push(row);
        b.push(Q::zero());
        lw += 1;
    }

    // 2. Signed segregated-pool budget rows: sum_l signed_lockup(l, p) u_l + s_p = free_headroom(p).
    let mut p_i: usize = 0;
    while p_i < m_pools {
        let mut row = vec![Q::zero(); total_cols];
        let mut l: usize = 0;
        while l < n_lvl {
            if let Some(lock) = levels[l].signed_pool_lockup.get(&pools[p_i].pool) {
                row[l] = lock.clone();
            }
            l += 1;
        }
        row[pool_slack_start + p_i] = Q::one();
        a.push(row);
        b.push(budgets[p_i].clone());
        p_i += 1;
    }

    // 3. Unit cap rows: u_l + w_l = 1.
    let mut l2: usize = 0;
    while l2 < n_lvl {
        let mut row = vec![Q::zero(); total_cols];
        row[l2] = Q::one();
        row[cap_slack_start + l2] = Q::one();
        a.push(row);
        b.push(Q::one());
        l2 += 1;
    }

    // Minimize `-v = -v_pos + v_neg`.
    let mut c = vec![Q::zero(); total_cols];
    c[v_pos] = Q::one().neg();
    c[v_neg] = Q::one();

    let lp = StandardFormLp::build(a, b, c)?;
    let sol = solve_standard_form(&lp)?;
    verify_lp_solution(&lp, &sol)?;

    let (primal, dual, obj) = match sol {
        LpSolution::Optimal {
            primal,
            dual,
            objective,
            basis: _,
            pivots: _,
        } => (primal, dual, objective),
        LpSolution::Infeasible {
            farkas_ray: _,
            from_structural_reduction: _,
        }
        | LpSolution::Unbounded { point: _, ray: _ } => {
            return Err(ProposerError::VerificationFailed(
                "unified fill-collateral LP must be feasible (u=0) and bounded".to_owned(),
            ));
        }
    };

    let fractions = primal[0..n_lvl].to_vec();
    let guaranteed_worst_law_profit = obj.neg();
    let dual_law_weights = dual[0..num_laws].to_vec();
    let mut pool_shadow_prices: BTreeMap<PoolKey, Q> = BTreeMap::new();
    let mut p2: usize = 0;
    while p2 < m_pools {
        pool_shadow_prices.insert(pools[p2].pool.clone(), dual[num_laws + p2].neg());
        p2 += 1;
    }

    // Compute Pillar 3 master three-term reduced profit at `(alpha*, lambda*)`:
    // `tilde_pi_l = sum_P alpha*(P) E_P[pi_l] - sum_p lambda*_p signed_lockup(l, p)`.
    let mut level_reduced_profits = Vec::with_capacity(n_lvl);
    let mut l3: usize = 0;
    while l3 < n_lvl {
        let mut exp_pi = Q::zero();
        let mut lw2: usize = 0;
        while lw2 < num_laws {
            exp_pi =
                exp_pi.add(&dual_law_weights[lw2].mul(&levels[l3].expected_profit_under_law(lw2)));
            lw2 += 1;
        }
        let mut shadow_carry = Q::zero();
        for (pk, lock) in &levels[l3].signed_pool_lockup {
            if let Some(lam) = pool_shadow_prices.get(pk) {
                shadow_carry = shadow_carry.add(&lam.mul(lock));
            }
        }
        level_reduced_profits.push(exp_pi.sub(&shadow_carry));
        l3 += 1;
    }

    Ok(UnifiedFillCollateralSolution {
        fractions,
        guaranteed_worst_law_profit,
        dual_law_weights,
        pool_shadow_prices,
        level_reduced_profits,
    })
}

// =================================================================================================
// Part E — Pillar 4: Exact Rational Concave-Log Credal Kelly Hypograph LP
//          (`attainable_wealth_log_growth_strong_duality`,
//           `counterexample_linear_ev_vs_kelly_log_growth`)
// =================================================================================================

/// Exact-core checked candidate and nonlinear objective bracket over the convex hull of the
/// supplied joint laws. The candidate is proposed by a secant LP; its returned nonlinear gap
/// states the achieved precision.
#[derive(Clone, PartialEq, Eq)]
pub struct CredalKellyAllocation {
    /// Fractional sizes `0 <= f_i <= max_fractions[i]`.
    pub fractions: Vec<Q>,
    /// Terminal wealth multiplier `W(s) = 1 + sum_i f_i * r_i(s)` in every outcome `s`.
    pub terminal_wealth_by_state: Vec<Q>,
    /// Checked lower bound for every real law in the convex hull of the supplied joint laws.
    pub certified_log_growth_lower_bound: Q,
    /// Independently checked tangent upper bound on every feasible portfolio guarantee.
    pub certified_log_growth_upper_bound: Q,
    /// The actual nonlinear certificate gap. This is not the secant LP's solver gap.
    pub certified_log_growth_gap: Q,
}

/// **Pillar 4 Exact Rational Concave-Log Credal Kelly Hypograph LP:**
/// Given candidate net return vectors `strategy_returns[i][s]` (net return per unit fraction in
/// outcome `s`, so `W(s) = 1 + sum_i f_i * r_i(s)`), credal probability laws `anchors`, strictly
/// positive wealth knot grid `wealth_knots` (`0 < u_0 < u_1 < ... < u_{K-1}`), and per-strategy
/// upper caps `max_fractions`:
///
/// Maximizes the exact concave piecewise-linear secant lower envelope of `min_{P in anchors} E_P[ln W]`
/// (using `q_ln_bracket(u_k).0 <= ln(u_k)` at every knot!) subject to `W(s) >= u_0 > 0` (ruin
/// impossible!) and `0 <= f_i <= max_fractions[i]`.
///
/// Returns a separately checked nonlinear lower/upper bracket. The declared return vectors must
/// include all charges and remain affine throughout the declared position range. Rounded,
/// ticket, tiered and path-dependent charges require a representation that resolves those
/// branches before this affine interface is used; a quote-time per-unit estimate does not do so.
pub fn solve_credal_kelly_log_growth_lp(
    anchors: &[DiscreteLaw],
    strategy_returns: &[Vec<Q>],
    max_fractions: &[Q],
    wealth_knots: &[PosQ],
    ln_series_terms: u64,
) -> Result<CredalKellyAllocation, ProposerError> {
    if anchors.is_empty() {
        return Err(ProposerError::EmptyWorldSet);
    }
    let n_states = anchors[0].len();
    let n_strat = strategy_returns.len();
    let n_knots = wealth_knots.len();
    if n_strat == 0 || max_fractions.len() != n_strat || n_knots < 2 {
        return Err(ProposerError::InvalidInput(
            "Credal Kelly LP requires >= 1 strategy, matching max_fractions, and >= 2 wealth knots"
                .to_owned(),
        ));
    }
    for anc in anchors {
        if anc.len() != n_states {
            return Err(ProposerError::DimensionMismatch {
                expected: n_states,
                actual: anc.len(),
            });
        }
    }
    for sr in strategy_returns {
        if sr.len() != n_states {
            return Err(ProposerError::DimensionMismatch {
                expected: n_states,
                actual: sr.len(),
            });
        }
    }
    let mut knot_ln_lo: Vec<Q> = Vec::with_capacity(n_knots);
    let mut k_i: usize = 0;
    while k_i < n_knots {
        if k_i > 0 && !q_lt(&wealth_knots[k_i - 1].to_q(), &wealth_knots[k_i].to_q()) {
            return Err(ProposerError::InvalidInput(
                "wealth_knots must be strictly increasing".to_owned(),
            ));
        }
        let (lo, _hi) = q_ln_bracket(&wealth_knots[k_i], ln_series_terms);
        knot_ln_lo.push(lo);
        k_i += 1;
    }

    // Convex-combination representation of concave piecewise-linear lower envelope of `ln(W(s))`:
    // For each state `s`, introduce weights `lam_{s, k} >= 0` (`k = 0..n_knots`) with:
    //   `sum_k lam_{s, k} = 1`
    //   `sum_k lam_{s, k} * u_k - sum_i r_i(s) * f_i = 1`   (since `W(s) = 1 + sum_i r_i(s) f_i`)
    // Because `ln` is strictly concave, maximizing `g` subject to
    //   `forall anchor a: sum_s P_a(s) * sum_k lam_{s,k} * ln_lo(u_k) - g >= 0`
    // automatically puts weight strictly on the two adjacent knots bracketing `W(s)`, producing
    // an EXACT rational lower bound on `min_a E_{P_a}[ln W]`!
    let n_anc = anchors.len();
    let lam_start = n_strat;
    let g_pos = lam_start + n_states * n_knots;
    let g_neg = g_pos + 1;
    let anc_slack_start = g_neg + 1;
    let cap_slack_start = anc_slack_start + n_anc;
    let total_cols = cap_slack_start + n_strat;
    let total_rows = n_states + n_states + n_anc + n_strat;

    let mut a: Vec<Vec<Q>> = Vec::with_capacity(total_rows);
    let mut b: Vec<Q> = Vec::with_capacity(total_rows);

    // 1. State convexity rows: `sum_k lam_{s, k} = 1`.
    let mut s: usize = 0;
    while s < n_states {
        let mut row = vec![Q::zero(); total_cols];
        let mut k: usize = 0;
        while k < n_knots {
            row[lam_start + s * n_knots + k] = Q::one();
            k += 1;
        }
        a.push(row);
        b.push(Q::one());
        s += 1;
    }
    // 2. State wealth identity rows: `sum_k u_k * lam_{s, k} - sum_i r_i(s) * f_i = 1`.
    let mut s2: usize = 0;
    while s2 < n_states {
        let mut row = vec![Q::zero(); total_cols];
        let mut i: usize = 0;
        while i < n_strat {
            row[i] = strategy_returns[i][s2].neg();
            i += 1;
        }
        let mut k: usize = 0;
        while k < n_knots {
            row[lam_start + s2 * n_knots + k] = wealth_knots[k].to_q();
            k += 1;
        }
        a.push(row);
        b.push(Q::one());
        s2 += 1;
    }
    // 3. Anchor expected log-growth rows: `sum_{s,k} P_a(s) ln_lo(u_k) lam_{s,k} - g_pos + g_neg - r_a = 0`.
    let mut a_idx: usize = 0;
    while a_idx < n_anc {
        let mut row = vec![Q::zero(); total_cols];
        let mut s3: usize = 0;
        while s3 < n_states {
            let p_s = &anchors[a_idx].probs()[s3];
            let mut k: usize = 0;
            while k < n_knots {
                row[lam_start + s3 * n_knots + k] = p_s.mul(&knot_ln_lo[k]);
                k += 1;
            }
            s3 += 1;
        }
        row[g_pos] = Q::one().neg();
        row[g_neg] = Q::one();
        row[anc_slack_start + a_idx] = Q::one().neg();
        a.push(row);
        b.push(Q::zero());
        a_idx += 1;
    }
    // 4. Strategy cap rows: `f_i + cap_i = max_fractions[i]`.
    let mut i2: usize = 0;
    while i2 < n_strat {
        let mut row = vec![Q::zero(); total_cols];
        row[i2] = Q::one();
        row[cap_slack_start + i2] = Q::one();
        a.push(row);
        b.push(max_fractions[i2].clone());
        i2 += 1;
    }

    // Minimize `-g = -g_pos + g_neg`.
    let mut c = vec![Q::zero(); total_cols];
    c[g_pos] = Q::one().neg();
    c[g_neg] = Q::one();

    let lp = StandardFormLp::build(a, b, c)?;
    let sol = solve_standard_form(&lp)?;
    verify_lp_solution(&lp, &sol)?;

    let primal = match sol {
        LpSolution::Optimal {
            primal,
            dual: _,
            objective: _,
            basis: _,
            pivots: _,
        } => primal,
        LpSolution::Infeasible {
            farkas_ray: _,
            from_structural_reduction: _,
        }
        | LpSolution::Unbounded { point: _, ray: _ } => {
            return Err(ProposerError::VerificationFailed(
                "Credal Kelly LP infeasible (ensure wealth_knots span W=1)".to_owned(),
            ));
        }
    };

    let fractions = primal[0..n_strat].to_vec();
    let mut terminal_wealth_by_state = Vec::with_capacity(n_states);
    let mut s4: usize = 0;
    while s4 < n_states {
        let mut w_s = Q::one();
        let mut i3: usize = 0;
        while i3 < n_strat {
            w_s = w_s.add(&fractions[i3].mul(&strategy_returns[i3][s4]));
            i3 += 1;
        }
        terminal_wealth_by_state.push(w_s);
        s4 += 1;
    }

    // Independently certify strictly positive terminal wealth across EVERY state inside
    // `#![no_std]` `exact::certificate::check_multi_basis_payoff_infimum` (ruin impossible!).
    let worst_wealth =
        crate::qmath::verdict_to_result(exact::certificate::check_multi_basis_payoff_infimum(&[
            exact::certificate::CertPayoffBasis::DiscreteWorlds {
                payoffs: terminal_wealth_by_state.clone(),
            },
        ]))?;
    if q_lt(&worst_wealth, &wealth_knots[0].to_q()) {
        return Err(ProposerError::VerificationFailed(
            "Credal Kelly terminal wealth violated positive solvency knot floor".to_owned(),
        ));
    }

    let checked = certify_credal_kelly_candidate(
        anchors,
        strategy_returns,
        max_fractions,
        &fractions,
        &terminal_wealth_by_state,
        ln_series_terms,
    )?;
    Ok(CredalKellyAllocation {
        fractions,
        terminal_wealth_by_state: checked.candidate_wealth,
        certified_log_growth_lower_bound: checked.lower,
        certified_log_growth_upper_bound: checked.upper,
        certified_log_growth_gap: checked.gap,
    })
}

/// Propose witnesses for the exact static checker. The credal domain is the convex hull of the
/// caller's complete joint laws, represented by mixture coordinates, not by independent marginals.
/// All economic arithmetic below is a witness proposal; `check_growth` independently recomputes it.
fn certify_credal_kelly_candidate(
    anchors: &[DiscreteLaw],
    returns: &[Vec<Q>],
    caps: &[Q],
    fractions: &[Q],
    wealth: &[Q],
    terms: u64,
) -> Result<exact::growth_certificate::CheckedGrowth, ProposerError> {
    use exact::growth_certificate::{
        check_growth, GrowthCertificate, GrowthProblem, ProjectedCredalDomain,
    };
    let n = wealth.len();
    let strategies = fractions.len();
    let columns = 2 * strategies;
    let mut lower_values = Vec::with_capacity(n);
    let mut upper_values = Vec::with_capacity(n);
    for value in wealth {
        // Witnesses must use exactly the series order carried by this certificate.
        let interval = match exact::logarithm::log_interval(value, terms) {
            exact::opt::Opt::Some { value } => value,
            exact::opt::Opt::None => {
                return Err(ProposerError::InvalidInput(
                    "Credal Kelly candidate wealth must be positive".to_owned(),
                ));
            }
        };
        lower_values.push(interval.lower);
        upper_values.push(interval.upper);
    }
    let mut adverse = 0usize;
    let mut lower = Q::zero();
    for (index, anchor) in anchors.iter().enumerate() {
        let mut value = Q::zero();
        for (p, log_lower) in anchor.probs().iter().zip(&lower_values) {
            value = value.add(&p.mul(log_lower));
        }
        if index == 0 || q_lt(&value, &lower) {
            lower = value;
            adverse = index;
        }
    }
    let law = anchors[adverse].probs();
    let mut projection = Vec::with_capacity(n);
    let mut cash_flow = Vec::with_capacity(n);
    for (w, _) in wealth.iter().enumerate() {
        projection.push(
            anchors
                .iter()
                .map(|anchor| anchor.probs()[w].clone())
                .collect(),
        );
        let mut row = vec![Q::zero(); columns];
        for j in 0..strategies {
            row[j] = returns[j][w].clone();
        }
        cash_flow.push(row);
    }
    let mut portfolio_a = Vec::with_capacity(strategies);
    let mut candidate = fractions.to_vec();
    for j in 0..strategies {
        let mut row = vec![Q::zero(); columns];
        row[j] = Q::one();
        row[strategies + j] = Q::one();
        portfolio_a.push(row);
        candidate.push(caps[j].sub(&fractions[j]));
    }
    let mut constant = Q::zero();
    for w in 0..n {
        let correction = q_div(&Q::one().sub(&wealth[w]), &wealth[w])?;
        constant = constant.add(&law[w].mul(&upper_values[w].add(&correction)));
    }
    let mut portfolio_dual = Vec::with_capacity(strategies);
    let mut upper = constant;
    for j in 0..strategies {
        let mut coefficient = Q::zero();
        for w in 0..n {
            coefficient = coefficient.add(&q_div(&law[w].mul(&returns[j][w]), &wealth[w])?);
        }
        let dual = Q::zero().min(&coefficient.neg());
        upper = upper.sub(&caps[j].mul(&dual));
        portfolio_dual.push(dual);
    }
    let mut adverse_lift = vec![Q::zero(); anchors.len()];
    adverse_lift[adverse] = Q::one();
    let problem = GrowthProblem {
        portfolio_a,
        portfolio_b: caps.to_vec(),
        credal: ProjectedCredalDomain {
            a: vec![vec![Q::one(); anchors.len()]],
            b: vec![Q::one()],
            projection,
        },
        bankroll: PosQ::one(),
        base_cash: vec![Q::one(); n],
        fixed_cost: vec![Q::zero(); n],
        cash_flow,
        unit_cost: vec![vec![Q::zero(); columns]; n],
        continuation: vec![Q::zero(); n],
    };
    let certificate = GrowthCertificate {
        candidate,
        reference: wealth.to_vec(),
        probability_dual: vec![lower.clone()],
        adverse_lifts: vec![adverse_lift],
        mixture: vec![Q::one()],
        portfolio_dual,
        log_terms: terms,
        maximum_gap: upper.sub(&lower),
    };
    crate::qmath::verdict_to_result(check_growth(&problem, &certificate))
}

// =================================================================================================
// Part F — Unified Multi-Pool Allocation, Counterfactual Shadow Prices, Anti-Martingale Transfer &
//          Funded Value-of-Information (`VoI_C(Z)`) DeskWork Proposals
// =================================================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProposalTier {
    Tier1CertifiedSurplus,
    Tier2RiskBudgeted,
    RiskReducingCancel,
    TreasuryTransfer,
    FundedDeskWork,
}

#[derive(Clone, PartialEq, Eq)]
pub struct CandidateMove {
    pub id: String,
    pub tier: ProposalTier,
    pub net_gain: Q,
    pub recovery_seconds: PosQ,
    pub pool_lockup: BTreeMap<PoolKey, Q>,
    pub funding: FundingWitness,
}

impl CandidateMove {
    pub fn net_gain_per_second(&self) -> Q {
        self.net_gain.over(Sign::Pos, &self.recovery_seconds)
    }

    pub fn capital_velocity(&self) -> Result<Option<Q>, ProposerError> {
        let mut total_lock = Q::zero();
        for amt in self.pool_lockup.values() {
            if !q_is_nonneg(amt) {
                return Err(ProposerError::InvalidInput(
                    "pool lockup must be non-negative".to_owned(),
                ));
            }
            total_lock = total_lock.add(amt);
        }
        if total_lock.is_zero() {
            return Ok(None);
        }
        let denom = total_lock.mul(&self.recovery_seconds.to_q());
        Ok(Some(q_div(&self.net_gain, &denom)?))
    }
}

#[derive(Clone, PartialEq, Eq)]
pub struct MultiPoolAllocation {
    pub fractions: Vec<Q>,
    pub total_gain_per_second: Q,
    pub pool_shadow_prices_per_sec: BTreeMap<PoolKey, Q>,
    /// Verified joint segregated-pool funding witness across ALL simultaneously allocated candidates.
    pub aggregate_funding: FundingWitness,
}

pub fn allocate_across_pools(
    pools: &[PoolBalance],
    candidates: &[CandidateMove],
) -> Result<MultiPoolAllocation, ProposerError> {
    let m_pools = pools.len();
    let n_cand = candidates.len();

    let mut pool_index: BTreeMap<&PoolKey, usize> = BTreeMap::new();
    let mut budgets: Vec<Q> = Vec::with_capacity(m_pools);
    let mut pi: usize = 0;
    while pi < m_pools {
        if pool_index.insert(&pools[pi].pool, pi).is_some() {
            return Err(ProposerError::InvalidInput(
                "duplicate pool in allocate_across_pools".to_owned(),
            ));
        }
        let free = pools[pi].free_headroom();
        if free.is_negative() {
            return Err(ProposerError::VerificationFailed(
                "pool has negative free headroom before allocation".to_owned(),
            ));
        }
        budgets.push(free);
        pi += 1;
    }

    if n_cand == 0 {
        let mut shadows = BTreeMap::new();
        for pb in pools {
            shadows.insert(pb.pool.clone(), Q::zero());
        }
        let empty_funding = FundingWitness {
            per_pool_additional_reserve: BTreeMap::new(),
            per_pool_post_encumbrance_floor: BTreeMap::new(),
        };
        verify_funding_witness(pools, &empty_funding)?;
        return Ok(MultiPoolAllocation {
            fractions: Vec::new(),
            total_gain_per_second: Q::zero(),
            pool_shadow_prices_per_sec: shadows,
            aggregate_funding: empty_funding,
        });
    }

    let s_pool_start = n_cand;
    let u_cap_start = s_pool_start + m_pools;
    let total_cols = u_cap_start + n_cand;
    let total_rows = m_pools + n_cand;

    let mut a: Vec<Vec<Q>> = Vec::with_capacity(total_rows);
    let mut b: Vec<Q> = Vec::with_capacity(total_rows);

    let mut p_idx: usize = 0;
    while p_idx < m_pools {
        let mut row = vec![Q::zero(); total_cols];
        let mut ci: usize = 0;
        while ci < n_cand {
            if let Some(lock) = candidates[ci].pool_lockup.get(&pools[p_idx].pool) {
                if !q_is_nonneg(lock) {
                    return Err(ProposerError::InvalidInput(
                        "negative pool lockup".to_owned(),
                    ));
                }
                row[ci] = lock.clone();
            }
            ci += 1;
        }
        row[s_pool_start + p_idx] = Q::one();
        a.push(row);
        b.push(budgets[p_idx].clone());
        p_idx += 1;
    }

    for cand in candidates {
        for (pk, amt) in &cand.pool_lockup {
            if amt.is_positive() && !pool_index.contains_key(pk) {
                return Err(ProposerError::InvalidInput(
                    "candidate references unknown pool".to_owned(),
                ));
            }
        }
    }

    let mut ci2: usize = 0;
    while ci2 < n_cand {
        let mut row = vec![Q::zero(); total_cols];
        row[ci2] = Q::one();
        row[u_cap_start + ci2] = Q::one();
        a.push(row);
        b.push(Q::one());
        ci2 += 1;
    }

    let mut c = vec![Q::zero(); total_cols];
    let mut ci3: usize = 0;
    while ci3 < n_cand {
        c[ci3] = candidates[ci3].net_gain_per_second().neg();
        ci3 += 1;
    }

    let lp = StandardFormLp::build(a, b, c)?;
    let sol = solve_standard_form(&lp)?;
    verify_lp_solution(&lp, &sol)?;

    let (primal, dual, obj) = match sol {
        LpSolution::Optimal {
            primal,
            dual,
            objective,
            basis: _,
            pivots: _,
        } => (primal, dual, objective),
        LpSolution::Infeasible {
            farkas_ray: _,
            from_structural_reduction: _,
        }
        | LpSolution::Unbounded { point: _, ray: _ } => {
            return Err(ProposerError::VerificationFailed(
                "allocation LP must be feasible (x=0) and bounded (x<=1)".to_owned(),
            ));
        }
    };

    let fractions = primal[0..n_cand].to_vec();
    let total_gain_per_second = obj.neg();
    let mut shadows: BTreeMap<PoolKey, Q> = BTreeMap::new();
    let mut p2: usize = 0;
    while p2 < m_pools {
        shadows.insert(pools[p2].pool.clone(), dual[p2].neg());
        p2 += 1;
    }

    // Build and independently verify joint multi-candidate segregated-pool funding, preserving
    // BOTH scaled per-pool additional reserves AND all active post-cancel encumbrance floors!
    let mut agg_res: BTreeMap<PoolKey, Q> = BTreeMap::new();
    let mut agg_post_enc: BTreeMap<PoolKey, Q> = BTreeMap::new();
    let mut ci4: usize = 0;
    while ci4 < n_cand {
        if fractions[ci4].is_positive() {
            for (pk, lock) in &candidates[ci4].pool_lockup {
                let scaled = fractions[ci4].mul(lock);
                if scaled.is_positive() {
                    match agg_res.get_mut(pk) {
                        Some(prev) => *prev = prev.add(&scaled),
                        None => {
                            agg_res.insert(pk.clone(), scaled);
                        }
                    }
                }
            }
            for (pk, floor) in &candidates[ci4].funding.per_pool_post_encumbrance_floor {
                match agg_post_enc.get_mut(pk) {
                    Some(prev) => {
                        if q_gt(floor, prev) {
                            *prev = floor.clone();
                        }
                    }
                    None => {
                        agg_post_enc.insert(pk.clone(), floor.clone());
                    }
                }
            }
        }
        ci4 += 1;
    }
    let aggregate_funding = FundingWitness {
        per_pool_additional_reserve: agg_res,
        per_pool_post_encumbrance_floor: agg_post_enc,
    };
    verify_funding_witness(pools, &aggregate_funding)?;

    Ok(MultiPoolAllocation {
        fractions,
        total_gain_per_second,
        pool_shadow_prices_per_sec: shadows,
        aggregate_funding,
    })
}

pub fn counterfactual_pool_shadow_price(
    pools: &[PoolBalance],
    candidates: &[CandidateMove],
    target_pool: &PoolKey,
    delta: &PosQ,
) -> Result<Q, ProposerError> {
    let base = allocate_across_pools(pools, candidates)?;
    let mut bumped: Vec<PoolBalance> = pools.to_vec();
    let mut found = false;
    for pb in &mut bumped {
        if &pb.pool == target_pool {
            pb.cash = pb.cash.add(&delta.to_q());
            found = true;
            break;
        }
    }
    if !found {
        return Err(ProposerError::InvalidInput(
            "target_pool not found in pools".to_owned(),
        ));
    }
    let after = allocate_across_pools(&bumped, candidates)?;
    let diff = after.total_gain_per_second.sub(&base.total_gain_per_second);
    Ok(diff.over(Sign::Pos, delta))
}

#[derive(Clone, PartialEq, Eq)]
pub struct TreasuryTransferRequest {
    pub id: String,
    pub from_pool: PoolKey,
    pub to_pool: PoolKey,
    pub amount: PosQ,
    pub transfer_fee: Q,
    pub transit_secs: Q,
    pub horizon_secs: PosQ,
    pub verified_equity_migration: Q,
}

pub fn propose_treasury_transfer(
    pools: &[PoolBalance],
    shadow_prices_per_sec: &BTreeMap<PoolKey, Q>,
    req: TreasuryTransferRequest,
) -> Result<Option<CandidateMove>, ProposerError> {
    if !q_is_nonneg(&req.transfer_fee) || !q_is_nonneg(&req.transit_secs) {
        return Err(ProposerError::InvalidInput(
            "transfer_fee and transit_secs must be non-negative".to_owned(),
        ));
    }
    if !req.verified_equity_migration.is_positive() {
        return Ok(None);
    }
    let lam_from = match shadow_prices_per_sec.get(&req.from_pool) {
        Some(v) => v,
        None => {
            return Err(ProposerError::InvalidInput(
                "from_pool missing from shadow_prices".to_owned(),
            ));
        }
    };
    let lam_to = match shadow_prices_per_sec.get(&req.to_pool) {
        Some(v) => v,
        None => {
            return Err(ProposerError::InvalidInput(
                "to_pool missing from shadow_prices".to_owned(),
            ));
        }
    };
    let amt_q = req.amount.to_q();
    let from_pb = pools
        .iter()
        .find(|p| p.pool == req.from_pool)
        .ok_or(ProposerError::Rejected(
            exact::certificate::RejectReason::PoolMissing,
        ))?;
    if !pools.iter().any(|p| p.pool == req.to_pool) {
        return Err(ProposerError::Rejected(
            exact::certificate::RejectReason::PoolMissing,
        ));
    }
    // Enforce anti-Martingale `amount <= verified_equity_migration`, unencumbered source balance,
    // and equity conservation directly through `#![no_std]` `exact::certificate::check_treasury_transfer`!
    let mut total_cash = Q::zero();
    for p in pools {
        total_cash = total_cash.add(&p.cash);
    }
    let from_id = 1u64;
    let to_id = if req.from_pool == req.to_pool {
        1u64
    } else {
        2u64
    };
    let to_pb = pools
        .iter()
        .find(|p| p.pool == req.to_pool)
        .ok_or(ProposerError::Rejected(
            exact::certificate::RejectReason::PoolMissing,
        ))?;
    match exact::certificate::check_treasury_transfer(
        from_id,
        to_id,
        &from_pb.cash,
        &from_pb.existing_encumbrance,
        &to_pb.cash,
        &req.verified_equity_migration,
        &total_cash,
        &Q::zero(),
        &amt_q,
        &req.transfer_fee,
    ) {
        exact::certificate::Verdict::Established { .. } => {}
        exact::certificate::Verdict::Rejected {
            reason: exact::certificate::RejectReason::MigrationUnavailable,
        } => return Ok(None),
        other @ exact::certificate::Verdict::Refuted { .. }
        | other @ exact::certificate::Verdict::Rejected { .. } => {
            let _ = crate::qmath::verdict_to_result(other)?;
        }
    }
    let gross_benefit = lam_to
        .sub(lam_from)
        .mul(&amt_q)
        .mul(&req.horizon_secs.to_q());
    let transit_opp_cost = lam_from.mul(&amt_q).mul(&req.transit_secs);
    let net_gain = gross_benefit.sub(&req.transfer_fee).sub(&transit_opp_cost);
    if !net_gain.is_positive() {
        return Ok(None);
    }

    let spec = FundingSpec::Transfer {
        from_pool: req.from_pool.clone(),
        to_pool: req.to_pool,
        amount: amt_q.clone(),
        fee: req.transfer_fee.clone(),
    };
    let funding = build_and_verify_funding_witness(pools, &spec)?;
    let mut pool_lockup = BTreeMap::new();
    pool_lockup.insert(req.from_pool, amt_q.add(&req.transfer_fee));
    Ok(Some(CandidateMove {
        id: req.id,
        tier: ProposalTier::TreasuryTransfer,
        net_gain,
        recovery_seconds: req.horizon_secs,
        pool_lockup,
        funding,
    }))
}

#[derive(Clone, PartialEq, Eq)]
pub struct DeskWorkVoiRequest {
    pub id: String,
    pub cost_pool: PoolKey,
    pub current_lower_bound: Q,
    pub current_upper_bound: Q,
    pub expected_voi_gain: Q,
    pub liquidity_decay_cost: Q,
    pub max_cost: Q,
    pub expected_latency_secs: PosQ,
}

pub fn propose_desk_work_voi(
    pools: &[PoolBalance],
    req: DeskWorkVoiRequest,
) -> Result<Option<CandidateMove>, ProposerError> {
    if !q_is_nonneg(&req.expected_voi_gain)
        || !q_is_nonneg(&req.liquidity_decay_cost)
        || !q_is_nonneg(&req.max_cost)
    {
        return Err(ProposerError::InvalidInput(
            "VoI gain, decay cost, and max_cost must be non-negative".to_owned(),
        ));
    }
    let eff_u = Q::zero().max(&req.current_upper_bound);
    let eff_l = Q::zero().max(&req.current_lower_bound);
    let gap = eff_u.sub(&eff_l);
    if !gap.is_positive() {
        return Ok(None);
    }
    let pool_headroom = pools
        .iter()
        .find(|p| p.pool == req.cost_pool)
        .map(PoolBalance::free_headroom)
        .ok_or(ProposerError::Rejected(
            exact::certificate::RejectReason::PoolMissing,
        ))?;
    match exact::certificate::check_voi_claim(
        &req.current_lower_bound,
        &req.current_upper_bound,
        &req.expected_voi_gain,
        &req.max_cost,
        &pool_headroom,
    ) {
        exact::certificate::Verdict::Established { .. } => {}
        exact::certificate::Verdict::Rejected {
            reason: exact::certificate::RejectReason::VoiNotExceedingCost,
        } => return Ok(None),
        other @ exact::certificate::Verdict::Refuted { .. }
        | other @ exact::certificate::Verdict::Rejected { .. } => {
            let _ = crate::qmath::verdict_to_result(other)?;
        }
    }
    let net_gain = req
        .expected_voi_gain
        .sub(&req.liquidity_decay_cost)
        .sub(&req.max_cost);
    if !net_gain.is_positive() {
        return Ok(None);
    }
    let funding = build_and_verify_funding_witness(
        pools,
        &FundingSpec::DeskWork {
            cost_pool: req.cost_pool.clone(),
            max_cost: req.max_cost.clone(),
        },
    )?;
    let mut pool_lockup = BTreeMap::new();
    pool_lockup.insert(req.cost_pool, req.max_cost);
    Ok(Some(CandidateMove {
        id: req.id,
        tier: ProposalTier::FundedDeskWork,
        net_gain,
        recovery_seconds: req.expected_latency_secs,
        pool_lockup,
        funding,
    }))
}

pub fn rank_candidates_by_growth_rate(candidates: &[CandidateMove]) -> Vec<usize> {
    let mut order: Vec<usize> = (0..candidates.len()).collect();
    order.sort_by(|&a, &b| {
        let ga = candidates[a].net_gain_per_second();
        let gb = candidates[b].net_gain_per_second();
        if q_gt(&gb, &ga) {
            std::cmp::Ordering::Greater
        } else if q_gt(&ga, &gb) {
            std::cmp::Ordering::Less
        } else {
            q_cmp(&candidates[b].net_gain, &candidates[a].net_gain)
        }
    });
    order
}
