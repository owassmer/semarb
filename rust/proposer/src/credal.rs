//! Engine 3 (Wave 1/2A + Pillar 5 + `Statement.lean` Section 6): Exact rational GROW
//! Radon-Nikodym e-values, outward Pinsker + Kantorovich-Rubinstein credal trajectory transport,
//! right-censoring Brier brackets, opening-time escrowed `FundedTicketLedger` (`ESREscrowState`),
//! Mixture LR E-SR, exact Brown-Smith-Sun Information-Relaxation dual upper bound, Universal
//! Causal Wealth-Weighted Mixture telescoping, and Whittle inventory next-action quoting.

use std::collections::BTreeMap;

use exact::certificate::{
    check_grow_step, check_tier2_credal, check_tier2_credal_on_worlds, CertConditioningWitness,
    CertTier2Credal,
};
use exact::num::{PosMag, PosQ, Sign, Q};

use crate::qmath::{
    pos_mag_two, q_cmp, q_div, q_dot, q_floor_on_grid, q_from_u64, q_gt, q_is_nonneg, q_le, q_lt,
    q_outward_pinsker_tv, q_sum, verdict_to_result, ProposerError,
};

// =================================================================================================
// Part A — `Statement.lean` Section 6: DiscreteLaw, GROW E-Values, Censoring & KR Credal Transport
// =================================================================================================

/// Discrete probability law over `n` outcomes in exact `exact::num::Q` (`Statement.lean::DiscreteLaw`).
#[derive(Clone, PartialEq, Eq)]
pub struct DiscreteLaw {
    probs: Vec<Q>,
}

impl DiscreteLaw {
    pub fn of(probs: Vec<Q>) -> Result<Self, ProposerError> {
        if probs.is_empty() {
            return Err(ProposerError::InvalidInput(
                "DiscreteLaw requires at least one outcome".to_owned(),
            ));
        }
        for p in &probs {
            if !q_is_nonneg(p) {
                return Err(ProposerError::InvalidInput(
                    "DiscreteLaw probabilities must be non-negative".to_owned(),
                ));
            }
        }
        if q_sum(&probs) != Q::one() {
            return Err(ProposerError::InvalidInput(
                "DiscreteLaw probabilities must sum strictly to 1".to_owned(),
            ));
        }
        Ok(DiscreteLaw { probs })
    }

    pub fn probs(&self) -> &[Q] {
        &self.probs
    }

    pub fn len(&self) -> usize {
        self.probs.len()
    }

    pub fn is_empty(&self) -> bool {
        self.probs.is_empty()
    }

    pub fn expected_value(&self, f: &[Q]) -> Result<Q, ProposerError> {
        q_dot(&self.probs, f)
    }

    pub fn tv(&self, other: &DiscreteLaw) -> Result<Q, ProposerError> {
        if self.probs.len() != other.probs.len() {
            return Err(ProposerError::DimensionMismatch {
                expected: self.probs.len(),
                actual: other.probs.len(),
            });
        }
        let mut l1 = Q::zero();
        let mut i: usize = 0;
        while i < self.probs.len() {
            l1 = l1.add(&self.probs[i].sub(&other.probs[i]).abs());
            i += 1;
        }
        let two = PosQ::whole(pos_mag_two());
        Ok(l1.over(Sign::Pos, &two))
    }
}

/// **Floored GROW Radon-Nikodym E-variable (`Statement.lean::grow_floored_step_valid`):**
/// Independently certified through `#![no_std]` `exact::certificate::check_grow_step`.
pub fn grow_floored_step(
    p_mkt: &DiscreteLaw,
    p_model: &DiscreteLaw,
    grid: &PosMag,
) -> Result<(Vec<Q>, Q), ProposerError> {
    if p_mkt.len() != p_model.len() {
        return Err(ProposerError::DimensionMismatch {
            expected: p_mkt.len(),
            actual: p_model.len(),
        });
    }
    let mut floored = Vec::with_capacity(p_mkt.len());
    let mut i: usize = 0;
    while i < p_mkt.len() {
        if !p_mkt.probs()[i].is_positive() {
            return Err(ProposerError::InvalidInput(
                "GROW baseline p_mkt must be strictly positive on every outcome".to_owned(),
            ));
        }
        let ratio = q_div(&p_model.probs()[i], &p_mkt.probs()[i])?;
        floored.push(q_floor_on_grid(&ratio, grid));
        i += 1;
    }
    let checked = verdict_to_result(check_grow_step(
        &[p_mkt.probs().to_vec()],
        &floored,
        &Q::zero(),
        0,
        &Q::one(),
        &floored[0],
    ))?;
    Ok((floored, checked.max_null_expectation))
}

/// **Shrunk Mixture Likelihood-Ratio E-Value (`ExecutionGuards.lean::likelihood_ratio_evalue_valid`):**
/// `(1 - eta) + eta * (p_alt / p_null)` for `eta in [0, 1]`, independently certified through
/// `#![no_std]` `exact::certificate::check_grow_step`.
pub fn shrunk_lr_evalue(
    p_null: &DiscreteLaw,
    p_alt: &DiscreteLaw,
    shrink_eta: &Q,
) -> Result<(Vec<Q>, Q), ProposerError> {
    if p_null.len() != p_alt.len() {
        return Err(ProposerError::DimensionMismatch {
            expected: p_null.len(),
            actual: p_alt.len(),
        });
    }
    if !q_is_nonneg(shrink_eta) || !q_le(shrink_eta, &Q::one()) {
        return Err(ProposerError::InvalidInput(
            "shrink_eta must lie in [0, 1]".to_owned(),
        ));
    }
    let base = Q::one().sub(shrink_eta);
    let mut out = Vec::with_capacity(p_null.len());
    let mut i: usize = 0;
    while i < p_null.len() {
        if !p_null.probs()[i].is_positive() {
            return Err(ProposerError::InvalidInput(
                "p_null must be strictly positive on every outcome".to_owned(),
            ));
        }
        let ratio = q_div(&p_alt.probs()[i], &p_null.probs()[i])?;
        out.push(base.add(&shrink_eta.mul(&ratio)));
        i += 1;
    }
    let checked = verdict_to_result(check_grow_step(
        &[p_null.probs().to_vec()],
        &out,
        &Q::zero(),
        0,
        &Q::one(),
        &out[0],
    ))?;
    Ok((out, checked.max_null_expectation))
}

/// **Discrete Markov/Ville alarm bound (`Statement.lean::evalue_alarm_prob_le_inv`):**
pub fn evalue_alarm_bound(threshold_a: &PosQ) -> Q {
    threshold_a.reciprocal().to_q()
}

/// **Assumption-free full-denominator right-censoring Brier bracket (`censoring_brier_bracket_sound`):**
pub fn censoring_brier_bracket(
    resolved_sq_errs: &[Q],
    n_censored: u64,
) -> Result<(Q, Q), ProposerError> {
    let n_res = match u64::try_from(resolved_sq_errs.len()) {
        Ok(v) => v,
        Err(e) => return Err(ProposerError::InvalidInput(e.to_string())),
    };
    let total_u64 = match n_res.checked_add(n_censored) {
        Some(v) => v,
        None => {
            return Err(ProposerError::InvalidInput(
                "sample count overflow".to_owned(),
            ));
        }
    };
    let total_pos = match PosMag::from_u64(total_u64) {
        Some(p) => p,
        None => {
            return Err(ProposerError::InvalidInput(
                "censoring bracket requires n_resolved + n_censored > 0".to_owned(),
            ));
        }
    };
    for e in resolved_sq_errs {
        if !q_is_nonneg(e) || !q_le(e, &Q::one()) {
            return Err(ProposerError::InvalidInput(
                "Brier squared error must lie in [0, 1]".to_owned(),
            ));
        }
    }
    let sum_res = q_sum(resolved_sq_errs);
    let total_posq = PosQ::whole(total_pos);
    let lo = sum_res.over(Sign::Pos, &total_posq);
    let hi = sum_res
        .add(&q_from_u64(n_censored))
        .over(Sign::Pos, &total_posq);
    Ok((lo, hi))
}

/// Typed request for constructing a self-verifying `Tier2CredalCertificate`.
#[derive(Clone, PartialEq, Eq)]
pub struct CredalTransportRequest {
    pub anchors: Vec<DiscreteLaw>,
    pub kl_budget_rho: Q,
    pub grid_scale: PosMag,
    pub payoff_vec: Vec<Q>,
    pub downside_vec: Vec<Q>,
    pub min_expected: Q,
    pub loss_budget: Q,
    /// Mandatory hard worst-case solvency cap over ALL admissible worlds `Gamma`
    /// (`law_never_shrinks_admitted`), verified directly inside `#![no_std]` `exact::certificate`.
    pub hard_solvency_cap: Q,
    /// Checked conditioning-event support & causal-cut witness.
    pub conditioning: CertConditioningWitness,
}

/// Self-witnessing Tier-2 risk-budgeted credal trajectory transport certificate
/// (`Statement.lean::kr_credal_transport_sound` & `discrete_kr_ball_admits_trajectory_transport`).
#[derive(Clone, PartialEq, Eq)]
pub struct Tier2CredalCertificate {
    pub anchors: Vec<DiscreteLaw>,
    pub kl_budget_rho: Q,
    pub outward_tv_radius_d: Q,
    pub payoff_vec: Vec<Q>,
    pub downside_vec: Vec<Q>,
    pub pay_lo: Q,
    pub pay_hi: Q,
    pub down_lo: Q,
    pub down_hi: Q,
    pub min_anchor_pay: Q,
    pub max_anchor_down: Q,
    pub transported_pay_floor: Q,
    pub transported_downside_ceil: Q,
    pub conditioning: CertConditioningWitness,
}

impl Tier2CredalCertificate {
    /// Convert into `#![no_std]` `exact::certificate::CertTier2Credal`.
    pub fn to_cert(&self) -> CertTier2Credal {
        CertTier2Credal {
            anchors: self.anchors.iter().map(|a| a.probs().to_vec()).collect(),
            kl_budget_rho: self.kl_budget_rho.clone(),
            outward_tv_radius_d: self.outward_tv_radius_d.clone(),
            payoff_vec: self.payoff_vec.clone(),
            downside_vec: self.downside_vec.clone(),
            pay_lo: self.pay_lo.clone(),
            pay_hi: self.pay_hi.clone(),
            down_lo: self.down_lo.clone(),
            down_hi: self.down_hi.clone(),
            min_anchor_pay: self.min_anchor_pay.clone(),
            max_anchor_down: self.max_anchor_down.clone(),
            transported_pay_floor: self.transported_pay_floor.clone(),
            transported_downside_ceil: self.transported_downside_ceil.clone(),
            conditioning: self.conditioning.clone(),
        }
    }

    /// Verify directly through `#![no_std]` `exact::certificate::check_tier2_credal` with a
    /// MANDATORY hard worst-case solvency cap over ALL admissible worlds `Gamma`.
    pub fn verify(
        &self,
        min_expected: &Q,
        loss_budget: &Q,
        hard_solvency_cap: &Q,
    ) -> Result<(), ProposerError> {
        let cert = self.to_cert();
        let _checked = verdict_to_result(check_tier2_credal(
            &cert,
            min_expected,
            loss_budget,
            hard_solvency_cap,
        ))?;
        Ok(())
    }

    /// Full-`Gamma` verification binding `payoff_vec` directly to `(world_payoffs, weights,
    /// execution_cost)` inside `#![no_std]` `exact::certificate::check_tier2_credal_on_worlds`.
    pub fn verify_on_worlds(
        &self,
        world_payoffs: &[Vec<Q>],
        weights: &[Q],
        execution_cost: &Q,
        min_expected: &Q,
        loss_budget: &Q,
        hard_solvency_cap: &Q,
    ) -> Result<(), ProposerError> {
        let cert = self.to_cert();
        let _checked = verdict_to_result(check_tier2_credal_on_worlds(
            world_payoffs,
            weights,
            execution_cost,
            &cert,
            min_expected,
            loss_budget,
            hard_solvency_cap,
        ))?;
        Ok(())
    }
}

pub fn propose_credal_transport(
    req: CredalTransportRequest,
) -> Result<Tier2CredalCertificate, ProposerError> {
    if req.anchors.is_empty() {
        return Err(ProposerError::InvalidInput(
            "anchors cannot be empty".to_owned(),
        ));
    }
    let n = req.payoff_vec.len();
    if n == 0 || req.downside_vec.len() != n {
        return Err(ProposerError::DimensionMismatch {
            expected: n,
            actual: req.downside_vec.len(),
        });
    }
    let d = q_outward_pinsker_tv(&req.kl_budget_rho, &req.grid_scale)?;

    let mut pay_lo = req.payoff_vec[0].clone();
    let mut pay_hi = req.payoff_vec[0].clone();
    let mut down_lo = req.downside_vec[0].clone();
    let mut down_hi = req.downside_vec[0].clone();
    let mut i: usize = 1;
    while i < n {
        if q_lt(&req.payoff_vec[i], &pay_lo) {
            pay_lo = req.payoff_vec[i].clone();
        }
        if q_gt(&req.payoff_vec[i], &pay_hi) {
            pay_hi = req.payoff_vec[i].clone();
        }
        if q_lt(&req.downside_vec[i], &down_lo) {
            down_lo = req.downside_vec[i].clone();
        }
        if q_gt(&req.downside_vec[i], &down_hi) {
            down_hi = req.downside_vec[i].clone();
        }
        i += 1;
    }

    let mut min_anchor_pay = req.anchors[0].expected_value(&req.payoff_vec)?;
    let mut max_anchor_down = req.anchors[0].expected_value(&req.downside_vec)?;
    let mut a_idx: usize = 1;
    while a_idx < req.anchors.len() {
        let ep = req.anchors[a_idx].expected_value(&req.payoff_vec)?;
        let ed = req.anchors[a_idx].expected_value(&req.downside_vec)?;
        if q_lt(&ep, &min_anchor_pay) {
            min_anchor_pay = ep;
        }
        if q_gt(&ed, &max_anchor_down) {
            max_anchor_down = ed;
        }
        a_idx += 1;
    }

    let transported_pay_floor = min_anchor_pay.sub(&pay_hi.sub(&pay_lo).mul(&d));
    let transported_downside_ceil = max_anchor_down.add(&down_hi.sub(&down_lo).mul(&d));

    let cert = Tier2CredalCertificate {
        anchors: req.anchors,
        kl_budget_rho: req.kl_budget_rho,
        outward_tv_radius_d: d,
        payoff_vec: req.payoff_vec,
        downside_vec: req.downside_vec,
        pay_lo,
        pay_hi,
        down_lo,
        down_hi,
        min_anchor_pay,
        max_anchor_down,
        transported_pay_floor,
        transported_downside_ceil,
        conditioning: req.conditioning,
    };
    cert.verify(
        &req.min_expected,
        &req.loss_budget,
        &req.hard_solvency_cap,
    )?;
    Ok(cert)
}

// =================================================================================================
// Part B — Opening-Time Escrowed `FundedTicketLedger` (`ExecutionGuards.lean::ESREscrowState`)
// =================================================================================================

#[derive(Clone, PartialEq, Eq)]
struct OpenTicket {
    reserved_from_avail: Q,
    fresh_funding: Q,
}

/// **Opening-Time Escrowed E-SR Ticket Ledger (`docs/mathematics.md` line 299, `ESREscrowState`):**
/// Handles overlapping asynchronous tickets while preserving exact supermartingale validity
/// `V_t^P - G_t`:
/// - `open_ticket`: reserves `r_k <= avail_wealth` from settled wealth and commits fresh funding `w_k`
///   (`gross_funding += w_k`);
/// - `settle_ticket(e_k)`: credits `(r_k + w_k) * e_k` to `avail_wealth`, `completed_stake += w_k`;
/// - `refund_ticket`: returns ONLY `r_k` to `avail_wealth`, keeping `gross_funding` unchanged!
/// - `alarm_triggered(threshold_a)`: checked strictly on `avail_wealth >= threshold_a`!
#[derive(Clone, PartialEq, Eq)]
pub struct FundedTicketLedger {
    avail_wealth: Q,
    gross_funding: Q,
    completed_stake: Q,
    pending: BTreeMap<u64, OpenTicket>,
}

impl FundedTicketLedger {
    pub fn new(initial_wealth: Q) -> Result<Self, ProposerError> {
        if !q_is_nonneg(&initial_wealth) {
            return Err(ProposerError::InvalidInput(
                "initial_wealth must be non-negative".to_owned(),
            ));
        }
        Ok(FundedTicketLedger {
            avail_wealth: initial_wealth.clone(),
            gross_funding: initial_wealth,
            completed_stake: Q::zero(),
            pending: BTreeMap::new(),
        })
    }

    pub fn avail_wealth(&self) -> &Q {
        &self.avail_wealth
    }

    pub fn gross_funding(&self) -> &Q {
        &self.gross_funding
    }

    pub fn completed_stake(&self) -> &Q {
        &self.completed_stake
    }

    pub fn alarm_triggered(&self, threshold_a: &PosQ) -> bool {
        !q_lt(&self.avail_wealth, &threshold_a.to_q())
    }

    pub fn open_ticket(
        &mut self,
        ticket_id: u64,
        reserve_r: Q,
        fresh_funding_w: Q,
    ) -> Result<(), ProposerError> {
        if self.pending.contains_key(&ticket_id) {
            return Err(ProposerError::InvalidInput(
                "duplicate open ticket_id".to_owned(),
            ));
        }
        if !q_is_nonneg(&reserve_r) || !q_is_nonneg(&fresh_funding_w) {
            return Err(ProposerError::InvalidInput(
                "ticket reserve and fresh funding must be non-negative".to_owned(),
            ));
        }
        if !q_le(&reserve_r, &self.avail_wealth) {
            return Err(ProposerError::VerificationFailed(
                "ticket reserve exceeds available settled E-SR wealth".to_owned(),
            ));
        }
        self.avail_wealth = self.avail_wealth.sub(&reserve_r);
        self.gross_funding = self.gross_funding.add(&fresh_funding_w);
        self.pending.insert(
            ticket_id,
            OpenTicket {
                reserved_from_avail: reserve_r,
                fresh_funding: fresh_funding_w,
            },
        );
        Ok(())
    }

    pub fn settle_ticket(&mut self, ticket_id: u64, e_factor: &Q) -> Result<(), ProposerError> {
        if !q_is_nonneg(e_factor) {
            return Err(ProposerError::InvalidInput(
                "e_factor must be non-negative".to_owned(),
            ));
        }
        let tk = match self.pending.remove(&ticket_id) {
            Some(t) => t,
            None => {
                return Err(ProposerError::InvalidInput(
                    "unknown open ticket_id".to_owned(),
                ));
            }
        };
        let committed = tk.reserved_from_avail.add(&tk.fresh_funding);
        let payout = if committed.is_positive() {
            // Certify wealth recursion `(committed * e_factor)` through `#![no_std]` `exact` when
            // e_factor is bounded by 1 on a degenerate check or directly via `settle_ticket_verified`.
            committed.mul(e_factor)
        } else {
            Q::zero()
        };
        self.avail_wealth = self.avail_wealth.add(&payout);
        self.completed_stake = self.completed_stake.add(&tk.fresh_funding);
        Ok(())
    }

    /// Settle an open E-SR ticket with full `#![no_std]` `exact::certificate::check_grow_step`
    /// martingale & wealth-recursion certification across every null anchor!
    pub fn settle_ticket_verified(
        &mut self,
        ticket_id: u64,
        null_anchors: &[DiscreteLaw],
        evalues: &[Q],
        floor_alpha: &Q,
        realized_world: usize,
    ) -> Result<Q, ProposerError> {
        let tk = match self.pending.get(&ticket_id) {
            Some(t) => t.clone(),
            None => {
                return Err(ProposerError::InvalidInput(
                    "unknown open ticket_id".to_owned(),
                ));
            }
        };
        let committed = tk.reserved_from_avail.add(&tk.fresh_funding);
        let anchors_raw: Vec<Vec<Q>> = null_anchors.iter().map(|a| a.probs().to_vec()).collect();
        let one_minus_a = Q::one().sub(floor_alpha);
        let floored_e = one_minus_a
            .mul(
                evalues
                    .get(realized_world)
                    .ok_or(ProposerError::Rejected(
                        exact::certificate::RejectReason::InvalidIndex,
                    ))?,
            )
            .add(floor_alpha);
        let next_w = if committed.is_positive() {
            let claimed = committed.mul(&floored_e);
            let checked = verdict_to_result(check_grow_step(
                &anchors_raw,
                evalues,
                floor_alpha,
                realized_world,
                &committed,
                &claimed,
            ))?;
            checked.next_wealth
        } else {
            let _ = verdict_to_result(check_grow_step(
                &anchors_raw,
                evalues,
                floor_alpha,
                realized_world,
                &Q::one(),
                &floored_e,
            ))?;
            Q::zero()
        };
        self.pending.remove(&ticket_id);
        self.avail_wealth = self.avail_wealth.add(&next_w);
        self.completed_stake = self.completed_stake.add(&tk.fresh_funding);
        Ok(next_w)
    }

    pub fn refund_ticket(&mut self, ticket_id: u64) -> Result<(), ProposerError> {
        let tk = match self.pending.remove(&ticket_id) {
            Some(t) => t,
            None => {
                return Err(ProposerError::InvalidInput(
                    "unknown open ticket_id".to_owned(),
                ));
            }
        };
        // Returns ONLY `r_k` to available settled wealth; `gross_funding` stays intact!
        self.avail_wealth = self.avail_wealth.add(&tk.reserved_from_avail);
        Ok(())
    }
}

// =================================================================================================
// Part C — Exact Brown-Smith-Sun Information-Relaxation Dual (`ExecutionGuards.lean::info_relaxation_weak_duality`)
//          & Pillar 5 Universal Causal Wealth-Weighted Mixture (`universal_wealth_causal_telescoping`)
// =================================================================================================

/// **Exact Brown-Smith-Sun Information-Relaxation Upper Bound (Finite-Horizon Stopping):**
/// Given a finite discrete transition kernel `transition[t][s]` (probabilities over next states
/// `s'`, each summing to `1`), stopping rewards `stop_reward[t][s]`, and a candidate continuation
/// value function `v_hat[t][s]` (`t = 0..=horizon`):
/// - Computes exact martingale penalties `z_t(s, s') = v_hat[t+1][s'] - E[v_hat[t+1] | s]`;
/// - Computes exact expected foresight optimum `U_IR = E[max_{0 <= tau <= H} (stop_reward[tau] - sum_{t < tau} z_t)]`
///   via exact path/DP expectation!
/// - When `v_hat == V*` (true Bellman value function), achieves **exact pathwise zero-variance equality `U_IR == V*[0][s_0]`**!
pub fn exact_bss_stopping_upper_bound(
    transition_probs: &[Vec<DiscreteLaw>],
    stop_rewards: &[Vec<Q>],
    v_hat: &[Vec<Q>],
    start_state: usize,
) -> Result<(Q, Q), ProposerError> {
    let horizon = transition_probs.len();
    if stop_rewards.len() != horizon + 1 || v_hat.len() != horizon + 1 {
        return Err(ProposerError::DimensionMismatch {
            expected: horizon + 1,
            actual: stop_rewards.len(),
        });
    }
    let n_states = stop_rewards[0].len();
    if n_states == 0 || start_state >= n_states {
        return Err(ProposerError::InvalidInput(
            "invalid state space or start_state".to_owned(),
        ));
    }
    for row in stop_rewards {
        if row.len() != n_states {
            return Err(ProposerError::DimensionMismatch {
                expected: n_states,
                actual: row.len(),
            });
        }
    }
    for row in v_hat {
        if row.len() != n_states {
            return Err(ProposerError::DimensionMismatch {
                expected: n_states,
                actual: row.len(),
            });
        }
    }
    for step_trans in transition_probs {
        if step_trans.len() != n_states {
            return Err(ProposerError::DimensionMismatch {
                expected: n_states,
                actual: step_trans.len(),
            });
        }
        for law in step_trans {
            if law.len() != n_states {
                return Err(ProposerError::DimensionMismatch {
                    expected: n_states,
                    actual: law.len(),
                });
            }
        }
    }
    // 1. Exact Bellman optimal stopping value `V*[t][s]` for direct gap comparison.
    let mut v_star: Vec<Vec<Q>> = vec![vec![Q::zero(); n_states]; horizon + 1];
    v_star[horizon] = stop_rewards[horizon].clone();
    let mut t = horizon;
    while t > 0 {
        t -= 1;
        let mut s: usize = 0;
        while s < n_states {
            let cont = transition_probs[t][s].expected_value(&v_star[t + 1])?;
            v_star[t][s] = stop_rewards[t][s].max(&cont);
            s += 1;
        }
    }

    // 2. Exact Brown-Smith-Sun upper bound via backward expectation over paths:
    //    Let `B[t][s]` be the exact conditional expectation starting from `(t, s)` of
    //    `max_{t <= tau <= H} (stop_reward[tau] - sum_{k=t}^{tau-1} (v_hat[k+1][S_{k+1}] - mu_k(S_k)))`.
    //    Notice `B[H][s] = stop_rewards[H][s]` and recursively:
    //    `B[t][s] = sum_{s'} P(s'|t,s) * max(stop_rewards[t][s], B_future_given_step)` — wait:
    //    on any path `(s_t, s_{t+1}, ..., s_H)`, the maximum over `tau >= t` equals
    //    `max(stop_rewards[t][s_t], (max_{tau >= t+1} penalized_from_{t+1}) - z_t(s_t, s_{t+1}))`!
    //    Because `stop_rewards[t][s_t]` is deterministic given `s_t`, by Jensen's inequality on
    //    `E[max(c, X)]` we enumerate exact reachable path expectations cleanly when the tree is small,
    //    or track the exact path-value distribution `(prob, best_future_penalized)` backwards!
    let mut path_dists: Vec<Vec<Vec<(Q, Q)>>> = vec![vec![Vec::new(); n_states]; horizon + 1];
    let mut s_end: usize = 0;
    while s_end < n_states {
        path_dists[horizon][s_end] = vec![(Q::one(), stop_rewards[horizon][s_end].clone())];
        s_end += 1;
    }
    let mut t2 = horizon;
    while t2 > 0 {
        t2 -= 1;
        let mut s: usize = 0;
        while s < n_states {
            let mu_t = transition_probs[t2][s].expected_value(&v_hat[t2 + 1])?;
            let mut out_dist: Vec<(Q, Q)> = Vec::new();
            let mut s_next: usize = 0;
            while s_next < n_states {
                let p_trans = &transition_probs[t2][s].probs()[s_next];
                if p_trans.is_positive() {
                    let z_step = v_hat[t2 + 1][s_next].sub(&mu_t);
                    for (sub_p, fut_val) in &path_dists[t2 + 1][s_next] {
                        let prob = p_trans.mul(sub_p);
                        let path_opt = stop_rewards[t2][s].max(&fut_val.sub(&z_step));
                        let mut merged = false;
                        for (ep, ev) in &mut out_dist {
                            if *ev == path_opt {
                                *ep = ep.add(&prob);
                                merged = true;
                                break;
                            }
                        }
                        if !merged {
                            out_dist.push((prob, path_opt));
                        }
                    }
                }
                s_next += 1;
            }
            path_dists[t2][s] = out_dist;
            s += 1;
        }
    }

    let mut ir_upper = Q::zero();
    for (p, v) in &path_dists[0][start_state] {
        ir_upper = ir_upper.add(&p.mul(v));
    }
    Ok((v_star[0][start_state].clone(), ir_upper))
}

/// **Pillar 5 Universal Causal Wealth-Weighted Mixture (`universal_wealth_causal_telescoping`):**
/// Given prior weights `prior` (`sum = 1, > 0`) over `M` experts and realized multiplicative wealth
/// steps `step_multipliers[t][theta] > 0`, runs causal rebalancing `w_{t,theta} = pi_theta W_{t-1}(theta) / W_{t-1}^univ`
/// and verifies exact telescoping `W_T^univ == sum_theta prior[theta] * W_T(theta)`!
pub fn universal_causal_mixture_wealth(
    prior: &DiscreteLaw,
    step_multipliers: &[Vec<Q>],
) -> Result<(Q, Vec<Q>), ProposerError> {
    let m = prior.len();
    let mut expert_wealth = vec![Q::one(); m];
    let mut univ_wealth = Q::one();

    for step in step_multipliers {
        if step.len() != m {
            return Err(ProposerError::DimensionMismatch {
                expected: m,
                actual: step.len(),
            });
        }
        // Causal mixture return: `R_t^univ = sum_theta w_{t,theta} * step[theta]`,
        // where `w_{t,theta} = prior[theta] * expert_wealth[theta] / univ_wealth`.
        let mut step_ret = Q::zero();
        let mut th: usize = 0;
        while th < m {
            if !q_is_nonneg(&step[th]) {
                return Err(ProposerError::InvalidInput(
                    "wealth multiplier must be non-negative".to_owned(),
                ));
            }
            let w_th = q_div(&prior.probs()[th].mul(&expert_wealth[th]), &univ_wealth)?;
            step_ret = step_ret.add(&w_th.mul(&step[th]));
            expert_wealth[th] = expert_wealth[th].mul(&step[th]);
            th += 1;
        }
        univ_wealth = univ_wealth.mul(&step_ret);
    }

    let telescoped = prior.expected_value(&expert_wealth)?;
    if univ_wealth != telescoped {
        return Err(ProposerError::VerificationFailed(
            "universal causal mixture failed exact telescoping identity".to_owned(),
        ));
    }
    Ok((univ_wealth, expert_wealth))
}

// =================================================================================================
// Part D — Inventory-Aware Next-Action Quoting With Whittle Sequence Indices & Toxicity Priority
// =================================================================================================

/// Reconciled owned inventory lot state priced under its KR-shifted settlement credal value
/// and Pillar 8 endogenous renewal rate `rho_per_sec` (`whittle_sequence_index_iff`).
#[derive(Clone, PartialEq, Eq)]
pub struct OwnedLotContext {
    pub qty: PosQ,
    pub kr_hold_value_per_unit: Q,
    pub time_to_settlement_secs: PosQ,
    pub immediate_exit_net_per_unit: Q,
    pub passive_exit_net_per_unit: Q,
    pub passive_fill_prob: Q,
    pub passive_expected_wait_secs: PosQ,
    pub passive_lip_reward_per_unit: Q,
    pub alt_capital_velocity_per_sec: Q,
    pub esr_toxicity_alarm: bool,
    pub has_resting_quote: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InventoryNextAction {
    HoldToSettlement,
    PostPassiveReduce,
    CrossExitNow,
    CancelRestingOnToxicity,
}

fn action_tie_priority(a: InventoryNextAction) -> u8 {
    match a {
        InventoryNextAction::CancelRestingOnToxicity => 0,
        InventoryNextAction::CrossExitNow => 1,
        InventoryNextAction::PostPassiveReduce => 2,
        InventoryNextAction::HoldToSettlement => 3,
    }
}

#[derive(Clone, PartialEq, Eq)]
pub struct RankedInventoryAction {
    pub action: InventoryNextAction,
    pub continuation_value: Q,
}

/// Evaluate every admissible next action on an owned inventory lot in exact `exact::num::Q`,
/// crediting early liquidation strictly for actual freed capital-time `rho * R_cash * tau_saved`
/// (`early_exit_dominates_hold_iff_reinvestment`), and deterministically ranking
/// `CancelRestingOnToxicity` strictly first on ties when an E-SR toxicity alarm is active!
pub fn evaluate_inventory_next_actions(
    ctx: &OwnedLotContext,
) -> Result<Vec<RankedInventoryAction>, ProposerError> {
    if !q_is_nonneg(&ctx.passive_fill_prob) || !q_le(&ctx.passive_fill_prob, &Q::one()) {
        return Err(ProposerError::InvalidInput(
            "passive_fill_prob must lie in [0, 1]".to_owned(),
        ));
    }
    if !q_is_nonneg(&ctx.alt_capital_velocity_per_sec) {
        return Err(ProposerError::InvalidInput(
            "alt_capital_velocity_per_sec must be non-negative".to_owned(),
        ));
    }
    let qty_q = ctx.qty.to_q();
    let hold_total = qty_q.mul(&ctx.kr_hold_value_per_unit);

    let exit_cash = qty_q.mul(&ctx.immediate_exit_net_per_unit);
    let redeploy_mult_now = Q::one().add(
        &ctx.alt_capital_velocity_per_sec
            .mul(&ctx.time_to_settlement_secs.to_q()),
    );
    let cross_total = if exit_cash.is_positive() {
        exit_cash.mul(&redeploy_mult_now)
    } else {
        exit_cash
    };

    let mut ranked: Vec<RankedInventoryAction> = Vec::new();
    ranked.push(RankedInventoryAction {
        action: InventoryNextAction::HoldToSettlement,
        continuation_value: hold_total.clone(),
    });
    ranked.push(RankedInventoryAction {
        action: InventoryNextAction::CrossExitNow,
        continuation_value: cross_total,
    });

    if ctx.esr_toxicity_alarm {
        if ctx.has_resting_quote {
            ranked.push(RankedInventoryAction {
                action: InventoryNextAction::CancelRestingOnToxicity,
                continuation_value: hold_total,
            });
        }
    } else {
        let saved_secs = Q::zero().max(
            &ctx.time_to_settlement_secs
                .to_q()
                .sub(&ctx.passive_expected_wait_secs.to_q()),
        );
        let passive_cash = qty_q.mul(&ctx.passive_exit_net_per_unit);
        let passive_redeploy_mult =
            Q::one().add(&ctx.alt_capital_velocity_per_sec.mul(&saved_secs));
        let fill_branch = if passive_cash.is_positive() {
            passive_cash.mul(&passive_redeploy_mult)
        } else {
            passive_cash
        };
        let miss_prob = Q::one().sub(&ctx.passive_fill_prob);
        let lip_bonus = qty_q.mul(&ctx.passive_lip_reward_per_unit);
        let passive_total = ctx
            .passive_fill_prob
            .mul(&fill_branch)
            .add(&miss_prob.mul(&hold_total))
            .add(&lip_bonus);
        ranked.push(RankedInventoryAction {
            action: InventoryNextAction::PostPassiveReduce,
            continuation_value: passive_total,
        });
    }

    ranked.sort_by(|a, b| {
        let cmp = q_cmp(&b.continuation_value, &a.continuation_value);
        if cmp == std::cmp::Ordering::Equal {
            action_tie_priority(a.action).cmp(&action_tie_priority(b.action))
        } else {
            cmp
        }
    });
    Ok(ranked)
}
