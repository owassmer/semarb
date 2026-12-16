//! Engine 4 (Pillars 2, 3, 4, 6, 8, 9.2 + `Query.lean` Section 6): Execution Truth, Exact
//! Clearing Portfolio Margin, Originating-Event Tranche Recycling, 4-Account Treasury Conservation,
//! Prefix Cash Feasibility, and Segregated-Pool `Funded` Witness Construction in `exact::num::Q`.
//!
//! Directly realizes:
//! - Pillar 2 (`AsynchronousExecution.lean`): Galois-monotone `FillInterval` joint cash+inventory
//!   `O(|I|)` worst-case P&L, `O(n)` arbitrary-size `exact_proper_subset_min`, global `n!`-optimal
//!   division-free fragility ordering `p_a(1-p_b)u_a <= p_b(1-p_a)u_b`, adaptive recourse option;
//! - Pillar 3 (`CollateralNetwork.lean`): Canonical 4-account `TreasuryState` (`cash`, keyed
//!   `escrow`, `inv_equity`, provenance-matched `mig_avail`) with exact conservation & zero
//!   Martingale loss-funding;
//! - Pillar 4 (`FundedGrowth.lean`): Exact clearing portfolio margin (`mutually_exclusive_margin`,
//!   `directional_ladder_margin`) and self-financing tranche-chunked margin recycling;
//! - Pillar 6 (`CapacityComboVoI.lean`): Originating-event finite-capacity fixed point `C*` and
//!   exact multi-event whole-contract tranche planner (`$10 -> $1,000` in `1,003` tranches!);
//! - Pillar 8 & 9.2 (`SequenceFinancing.lean`, `PublicationSeam.lean`): Prefix cash feasibility
//!   strictly gated on confirmed Phase-1 release + CFTC-safe disjoint RFQ vs passive-exit partition;
//! - `Query.lean` Section 6: All 12 venue-agnostic segregated-pool `Funded` invariants.

use std::collections::BTreeMap;

use exact::amount::Rounding;
use exact::certificate::{
    check_cancel_relief, check_clearing_margin, check_disjoint_rfq_exit,
    check_partial_fill_exposure, check_phase2_prefix_release, check_pool_funding,
    check_sequential_prefix_exposure, check_treasury_transition,
    directional_ladder_margin as cert_directional_ladder_margin, mutually_exclusive_margin,
    CertClearingRule, CertEscrowStatus, CertPoolBalance, CertPoolEntry, CertTreasuryOp,
};
use exact::fees::FeeSchedule;
use exact::funding::linear_order_bounds;
use exact::name::Agreement;
use exact::num::{PosMag, PosQ, Sign, Q};
use exact::opt::Opt;
use exact::schema::Side;

use crate::qmath::{q_cmp, q_div, q_gt, q_is_nonneg, q_le, q_lt, verdict_to_result, ProposerError};

// =================================================================================================
// Part A — Pillar 2: Galois-Monotone `FillInterval`, `O(n)` Partial-Fill Min & Fragility Ordering
// =================================================================================================

/// Zero-gauge Galois-monotone pending-order fill interval `f_i in [f_lo, f_hi]`
/// (`AsynchronousExecution.lean::jointCashInventory_min_exact`).
#[derive(Clone, PartialEq, Eq)]
pub struct PendingOrderInterval {
    /// Target contract index in the mark/settlement vectors.
    pub contract_idx: usize,
    /// Signed direction (`+1` buy, `-1` sell).
    pub direction_sign: Q,
    /// Limit execution price `p_i`.
    pub limit_price: Q,
    /// Lower and upper bounds on confirmed/possible exchange fill `0 <= f_lo <= f_hi`.
    pub f_lo: Q,
    pub f_hi: Q,
}

impl PendingOrderInterval {
    pub fn new(
        contract_idx: usize,
        is_buy: bool,
        limit_price: Q,
        f_lo: Q,
        f_hi: Q,
    ) -> Result<Self, ProposerError> {
        if !q_is_nonneg(&f_lo) || !q_le(&f_lo, &f_hi) {
            return Err(ProposerError::InvalidInput(
                "FillInterval requires 0 <= f_lo <= f_hi".to_owned(),
            ));
        }
        Ok(PendingOrderInterval {
            contract_idx,
            direction_sign: if is_buy { Q::one() } else { Q::one().neg() },
            limit_price,
            f_lo,
            f_hi,
        })
    }

    /// Check whether `refined` is a valid Galois refinement (`[f_lo', f_hi'] subseteq [f_lo, f_hi]`).
    pub fn is_refined_by(&self, refined: &Self) -> bool {
        self.contract_idx == refined.contract_idx
            && self.direction_sign == refined.direction_sign
            && self.limit_price == refined.limit_price
            && q_le(&self.f_lo, &refined.f_lo)
            && q_le(&refined.f_hi, &self.f_hi)
    }
}

/// **Exact `O(|I|)` Joint Cash+Inventory Worst-Case Mark-to-Settlement P&L
/// (`AsynchronousExecution.lean::jointCashInventory_min_exact`):**
/// Evaluates `sum_j q_0[j]*(y[j] - m[j]) + sum_i min(f_lo_i * sigma_i*(y - p_i), f_hi_i * sigma_i*(y - p_i))`
/// and returns `(worst_pnl, worst_fill_vector)`. Never separates mark loss from pending notional via `max`!
pub fn joint_cash_inventory_min_pnl(
    confirmed_qty: &[Q],
    current_mark: &[Q],
    settlement_y: &[Q],
    pending: &[PendingOrderInterval],
) -> Result<(Q, Vec<Q>), ProposerError> {
    let n = confirmed_qty.len();
    if current_mark.len() != n || settlement_y.len() != n {
        return Err(ProposerError::DimensionMismatch {
            expected: n,
            actual: current_mark.len(),
        });
    }
    let mut base = Q::zero();
    let mut j: usize = 0;
    while j < n {
        base = base.add(&confirmed_qty[j].mul(&settlement_y[j].sub(&current_mark[j])));
        j += 1;
    }
    let mut worst_fills = Vec::with_capacity(pending.len());
    for ord in pending {
        if ord.contract_idx >= n {
            return Err(ProposerError::InvalidInput(
                "pending order contract_idx out of bounds".to_owned(),
            ));
        }
        let unit_pnl = ord
            .direction_sign
            .mul(&settlement_y[ord.contract_idx].sub(&ord.limit_price));
        let lo_val = ord.f_lo.mul(&unit_pnl);
        let hi_val = ord.f_hi.mul(&unit_pnl);
        if q_le(&lo_val, &hi_val) {
            base = base.add(&lo_val);
            worst_fills.push(ord.f_lo.clone());
        } else {
            base = base.add(&hi_val);
            worst_fills.push(ord.f_hi.clone());
        }
    }
    Ok((base, worst_fills))
}

/// **Exact `O(|Gamma| * M)` Fractional Partial-Fill Exposure Over All Worlds & Partial Fills:**
/// Delegates directly to `#![no_std]` `exact::certificate::check_partial_fill_exposure` (zero `2^M`
/// enumeration, zero fixed leg cutoff, exact multi-world payoff correlation + flat ticket fees).
pub fn verify_partial_fill_exposure(
    world_payoffs: &[Vec<Q>],
    signed_qtys: &[Q],
    leg_costs: &[Q],
    leg_flat_fees: &[Q],
    max_loss_bound: Option<&Q>,
) -> Result<Q, ProposerError> {
    let cap = match max_loss_bound {
        Some(c) => Opt::Some { value: c.clone() },
        None => Opt::None,
    };
    verdict_to_result(check_partial_fill_exposure(
        world_payoffs,
        signed_qtys,
        leg_costs,
        leg_flat_fees,
        &cap,
    ))
}

/// **Exact `O(|Gamma| * M)` Sequential Execution-Prefix Exposure Over All Worlds:**
/// Delegates directly to `#![no_std]` `exact::certificate::check_sequential_prefix_exposure`.
pub fn verify_sequential_prefix_exposure(
    world_payoffs: &[Vec<Q>],
    signed_qtys: &[Q],
    leg_costs: &[Q],
    leg_flat_fees: &[Q],
    max_loss_bound: Option<&Q>,
) -> Result<Q, ProposerError> {
    let cap = match max_loss_bound {
        Some(c) => Opt::Some { value: c.clone() },
        None => Opt::None,
    };
    verdict_to_result(check_sequential_prefix_exposure(
        world_payoffs,
        signed_qtys,
        leg_costs,
        leg_flat_fees,
        &cap,
    ))
}

/// One leg in a sequential multi-leg execution schedule (`seqExpectedUnwindCost_global_perm_optimal`).
#[derive(Clone, PartialEq, Eq)]
pub struct SequentialLegSpec {
    pub id: usize,
    /// Conditional fill probability `p_i in [0, 1]`.
    pub fill_prob: Q,
    /// Expected unwind cost `u_i >= 0` if this leg fills and a subsequent leg misses.
    pub unwind_cost: Q,
}

fn fragility_tier(leg: &SequentialLegSpec) -> u8 {
    let one_minus_p = Q::one().sub(&leg.fill_prob);
    if one_minus_p.is_positive() {
        if leg.fill_prob.is_zero() || leg.unwind_cost.is_zero() {
            0
        } else {
            1
        }
    } else if leg.unwind_cost.is_zero() {
        2
    } else {
        3
    }
}

/// **Global `n!`-Optimal Execution Fragility Ordering (`seqExpectedUnwindCost_global_perm_optimal`):**
/// Sorts legs under the strict transitive total preorder on fragility `p u / (1 - p) in [0, +inf]`:
/// - Tier 0 (`p < 1 && (p == 0 || u == 0)`): fragility `0` (executed first);
/// - Tier 1 (`0 < p < 1 && u > 0`): ordered by exact cross-multiplication
///   `p_a * u_a * (1 - p_b) <= p_b * u_b * (1 - p_a)` (strictly transitive since `1 - p > 0`);
/// - Tier 2 (`p == 1 && u == 0`): zero-cost guaranteed leg (neutral);
/// - Tier 3 (`p == 1 && u > 0`): fragility `+inf` (guaranteed fill with positive unwind cost,
///   strictly placed LAST!).
///
/// Ties break deterministically by `leg.id`. Returns `(sorted_indices, expected_unwind_cost)`.
pub fn optimal_fragility_order(
    legs: &[SequentialLegSpec],
) -> Result<(Vec<usize>, Q), ProposerError> {
    for leg in legs {
        if !q_is_nonneg(&leg.fill_prob)
            || !q_le(&leg.fill_prob, &Q::one())
            || !q_is_nonneg(&leg.unwind_cost)
        {
            return Err(ProposerError::InvalidInput(
                "SequentialLegSpec requires fill_prob in [0, 1] and unwind_cost >= 0".to_owned(),
            ));
        }
    }
    let mut order: Vec<usize> = (0..legs.len()).collect();
    order.sort_by(|&a, &b| {
        let ta = fragility_tier(&legs[a]);
        let tb = fragility_tier(&legs[b]);
        let tier_cmp = ta.cmp(&tb);
        if tier_cmp != std::cmp::Ordering::Equal {
            return tier_cmp;
        }
        if ta == 1 {
            let one_minus_b = Q::one().sub(&legs[b].fill_prob);
            let one_minus_a = Q::one().sub(&legs[a].fill_prob);
            let lhs = legs[a]
                .fill_prob
                .mul(&one_minus_b)
                .mul(&legs[a].unwind_cost);
            let rhs = legs[b]
                .fill_prob
                .mul(&one_minus_a)
                .mul(&legs[b].unwind_cost);
            let ratio_cmp = q_cmp(&lhs, &rhs);
            if ratio_cmp != std::cmp::Ordering::Equal {
                return ratio_cmp;
            }
        }
        legs[a].id.cmp(&legs[b].id)
    });

    // Exact sequential expected unwind cost:
    // `sum_{k=0..n-1} (prod_{j < k} p_j) * p_k * (1 - prod_{j > k} p_j) * u_k`.
    let n = order.len();
    let mut suffix_prod = vec![Q::one(); n + 1];
    let mut k = n;
    while k > 0 {
        k -= 1;
        suffix_prod[k] = suffix_prod[k + 1].mul(&legs[order[k]].fill_prob);
    }
    let mut pref = Q::one();
    let mut expected_cost = Q::zero();
    let mut i: usize = 0;
    while i < n {
        let leg = &legs[order[i]];
        let fail_later = Q::one().sub(&suffix_prod[i + 1]);
        expected_cost = expected_cost.add(
            &pref
                .mul(&leg.fill_prob)
                .mul(&fail_later)
                .mul(&leg.unwind_cost),
        );
        pref = pref.mul(&leg.fill_prob);
        i += 1;
    }
    Ok((order, expected_cost))
}

/// **Post-Leg-1 Adaptive Recourse Option Identity (`adaptive_recourse_option_identity`):**
/// Returns exact `max(1 - c_1 - a_2_prime, p_1_prime - c_1) = (p_1_prime - c_1) + max(0, 1 - p_1_prime - a_2_prime)`.
pub fn adaptive_recourse_value(c_1: &Q, a_2_prime: &Q, p_1_prime: &Q) -> Q {
    let complete = Q::one().sub(c_1).sub(a_2_prime);
    let hold_mark = p_1_prime.sub(c_1);
    complete.max(&hold_mark)
}

// =================================================================================================
// Part B — Pillar 4 & 6: Clearing Portfolio Margin, Tranche Recycling & Originating-Event Capacity
// =================================================================================================

/// **Pillar 4 Exact Clearing Margin on Mutually Exclusive Shorts (`mutually_exclusive_margin_exact`):**
/// Delegates directly to `#![no_std]` `exact::certificate::mutually_exclusive_margin`.
pub fn mutually_exclusive_short_margin(short_sizes: &[Q]) -> Result<Q, ProposerError> {
    verdict_to_result(mutually_exclusive_margin(short_sizes))
}

/// **Pillar 4 Exact Directional Threshold Ladder Margin (`directional_ladder_margin_exact`):**
/// Delegates directly to `#![no_std]` `exact::certificate::directional_ladder_margin`.
pub fn directional_ladder_margin(signed_positions: &[Q]) -> Q {
    cert_directional_ladder_margin(signed_positions)
}

/// Largest pre-fill step at a known per-unit debit. Each row is a distinct
/// pool or shared funding constraint. The balance already includes every
/// confirmed release, so no forecast proceeds enter the prefix proof.
pub fn confirmed_tranche(
    capacity: &Q,
    available_and_cost: &[(&Q, &Q)],
    whole_units: bool,
) -> Result<Q, ProposerError> {
    if capacity.is_negative() || available_and_cost.is_empty() {
        return Err(ProposerError::InvalidInput("missing tranche capacity or funding".into()));
    }
    let mut step = capacity.clone();
    for &(free, cost) in available_and_cost {
        if free.is_negative() || cost.is_negative() {
            return Err(ProposerError::InvalidInput("negative tranche resource".into()));
        }
        if cost.is_positive() {
            step = step.min(&q_div(free, cost)?);
        }
    }
    if whole_units {
        step = step.floored().floor.to_q();
    }
    for &(free, cost) in available_and_cost {
        verify_phase2_prefix_release(free, &Q::zero(), &cost.mul(&step))?;
    }
    Ok(step)
}

/// **Pillar 4 Self-Financing Tranche-Chunked Margin Recycling (`tranche_chunked_recycling_breakthrough`):**
/// On a recognized zero-post-margin directional offset (`buy lower @ ask_a`, `sell higher @ bid_b`,
/// `0 < ask_a < bid_b < 1`, standalone pre-fill peak funding `c_peak = ask_a + (1 - bid_b)`):
/// decomposes depth `total_depth` into sequential pre-fill-funded tranches `delta_q_k = min(rem, B_{k-1} / c_peak)`
/// (floored to `whole_contracts` when `integer_tranches == true`), returning `(tranche_sizes, final_cash)`.
pub fn plan_self_financing_tranches(
    seed_cash_b0: &Q,
    ask_a: &Q,
    bid_b: &Q,
    total_depth: &Q,
    integer_tranches: bool,
) -> Result<(Vec<Q>, Q), ProposerError> {
    if !seed_cash_b0.is_positive()
        || !ask_a.is_positive()
        || !q_lt(ask_a, bid_b)
        || !q_lt(bid_b, &Q::one())
        || !q_is_nonneg(total_depth)
    {
        return Err(ProposerError::InvalidInput(
            "tranche recycling requires B_0 > 0, 0 < ask_a < bid_b < 1, total_depth >= 0"
                .to_owned(),
        ));
    }
    let c_peak = ask_a.add(&Q::one().sub(bid_b));
    let edge = bid_b.sub(ask_a);
    let mut cash = seed_cash_b0.clone();
    let mut rem = total_depth.clone();
    let mut tranches: Vec<Q> = Vec::new();
    while rem.is_positive() {
        let step = confirmed_tranche(&rem, &[(&cash, &c_peak)], integer_tranches)?;
        if !step.is_positive() {
            break;
        }
        cash = cash.add(&step.mul(&edge));
        rem = rem.sub(&step);
        tranches.push(step);
    }
    Ok((tranches, cash))
}

/// One clearing event under originating-event returned-collateral rules (`Pillar 6`).
#[derive(Clone, PartialEq, Eq)]
pub struct OriginatingEventSpec {
    pub depth: Q,
    /// Net profit per completed offset unit `epsilon_e > 0`.
    pub net_edge_per_unit: Q,
    /// Returned collateral per unit `r_e > 0` (`b_e = C - r_e * q_e`, peak funding `c_e = r_e - epsilon_e`).
    pub returned_collateral_per_unit: Q,
}

/// Result of Pillar 6's exact originating-event multi-event capacity fixed point and tranche plan
/// (`CapacityComboVoI.lean::capacityMap_unique_fixed_point_and_upper_bound`,
/// `whole_contract_100x_exact_1003_tranches`).
#[derive(Clone, PartialEq, Eq)]
pub struct OriginatingEventCapacityPlan {
    /// Unique concave fixed point `C* = B_0 + sum_e eps_e * min(D_e, C* / r_e)`.
    pub fixed_point_cash_ceiling: Q,
    /// Minimum seed capital `B_min = max(0, max_e(r_e * D_e) - sum_e eps_e * D_e)` for full depth.
    pub min_seed_for_full_depth: Q,
    /// Number of whole-contract tranches executed round-robin across events.
    pub tranches_executed: usize,
    /// Final reconciled cash after round-robin whole-contract execution.
    pub realized_final_cash: Q,
    /// Total completed units across all events.
    pub total_units_executed: Q,
}

/// Compute the exact Pillar 6 fixed-point capacity ceiling `C*` (piecewise-linear fixed point via
/// exact sorted breakpoints `r_e * D_e`!) AND execute the exact whole-contract round-robin tranche
/// plan (`whole_contract_100x_exact_1003_tranches`).
pub fn plan_originating_event_capacity(
    seed_cash_b0: &Q,
    events: &[OriginatingEventSpec],
    max_tranches: usize,
) -> Result<OriginatingEventCapacityPlan, ProposerError> {
    if !seed_cash_b0.is_positive() || events.is_empty() {
        return Err(ProposerError::InvalidInput(
            "originating-event capacity requires B_0 > 0 and >= 1 event".to_owned(),
        ));
    }
    let mut full_profit = Q::zero();
    let mut max_rd = Q::zero();
    for ev in events {
        if !q_is_nonneg(&ev.depth)
            || !ev.net_edge_per_unit.is_positive()
            || !ev.returned_collateral_per_unit.is_positive()
            || !q_lt(&ev.net_edge_per_unit, &ev.returned_collateral_per_unit)
        {
            return Err(ProposerError::InvalidInput(
                "OriginatingEventSpec requires depth >= 0 and 0 < net_edge < returned_collateral"
                    .to_owned(),
            ));
        }
        full_profit = full_profit.add(&ev.net_edge_per_unit.mul(&ev.depth));
        let rd = ev.returned_collateral_per_unit.mul(&ev.depth);
        if q_gt(&rd, &max_rd) {
            max_rd = rd;
        }
    }
    let min_seed_for_full_depth = Q::zero().max(&max_rd.sub(&full_profit));

    // Exact unique positive fixed point `C* = B_0 + sum_e eps_e * min(D_e, C* / r_e)`!
    // Check sorted kink intervals `C in [k_m, k_{m+1}]` where `k` are `{0} union {r_e * D_e}`:
    // on each interval, `F(C) = const_part + slope * C` is affine, so `C* = const_part / (1 - slope)`.
    let mut thresholds: Vec<Q> = events
        .iter()
        .map(|ev| ev.returned_collateral_per_unit.mul(&ev.depth))
        .collect();
    thresholds.sort_by(q_cmp);
    thresholds.dedup();

    let mut fixed_point = seed_cash_b0.add(&full_profit);
    // Test above largest threshold first (full-depth regime):
    let max_thresh = match thresholds.last() {
        Some(t) => t.clone(),
        None => Q::zero(),
    };
    if !q_ge_ref(&fixed_point, &max_thresh) {
        // Scan intervals `[lo, hi]` bounded by thresholds.
        let mut prev = Q::zero();
        for hi in &thresholds {
            let mut const_part = seed_cash_b0.clone();
            let mut slope = Q::zero();
            for ev in events {
                let rd = ev.returned_collateral_per_unit.mul(&ev.depth);
                if q_le(&rd, &prev) {
                    const_part = const_part.add(&ev.net_edge_per_unit.mul(&ev.depth));
                } else {
                    slope = slope.add(&q_div(
                        &ev.net_edge_per_unit,
                        &ev.returned_collateral_per_unit,
                    )?);
                }
            }
            let one_minus = Q::one().sub(&slope);
            if one_minus.is_positive() {
                let cand = q_div(&const_part, &one_minus)?;
                if q_ge_ref(&cand, &prev) && q_le(&cand, hi) {
                    fixed_point = cand;
                    break;
                }
            }
            prev = hi.clone();
        }
    }

    // Exact whole-contract round-robin execution under originating-event eligibility `b_e = C - r_e * q_e`.
    let n = events.len();
    let mut cash = seed_cash_b0.clone();
    let mut q_done = vec![Q::zero(); n];
    let mut tranches_executed: usize = 0;
    let mut total_units = Q::zero();

    while tranches_executed < max_tranches {
        let mut progressed = false;
        let mut e: usize = 0;
        while e < n && tranches_executed < max_tranches {
            let rem = events[e].depth.sub(&q_done[e]);
            if rem.is_positive() {
                let elig = cash.sub(&events[e].returned_collateral_per_unit.mul(&q_done[e]));
                let c_peak = events[e]
                    .returned_collateral_per_unit
                    .sub(&events[e].net_edge_per_unit);
                if elig.is_positive() {
                    let max_tr = q_div(&elig, &c_peak)?;
                    let step = rem.min(&max_tr).floored().floor.to_q();
                    if step.is_positive() {
                        q_done[e] = q_done[e].add(&step);
                        cash = cash.add(&step.mul(&events[e].net_edge_per_unit));
                        total_units = total_units.add(&step);
                        tranches_executed += 1;
                        progressed = true;
                    }
                }
            }
            e += 1;
        }
        if !progressed {
            break;
        }
    }

    Ok(OriginatingEventCapacityPlan {
        fixed_point_cash_ceiling: fixed_point,
        min_seed_for_full_depth,
        tranches_executed,
        realized_final_cash: cash,
        total_units_executed: total_units,
    })
}

fn q_ge_ref(a: &Q, b: &Q) -> bool {
    !q_lt(a, b)
}

// =================================================================================================
// Part C — Segregated-Pool Prefix `Funded` Witness Builder (All 12 `Query.lean` Section 6 Theorems)
//          + Pillar 8 Prefix Release Gate + Pillar 9.2 CFTC-Safe Disjoint RFQ/Exit Partition
// =================================================================================================

/// Opaque writer-scoped pool identity `(registry_bytes, code_bytes)` derived from `exact::name::Agreement`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PoolKey {
    pub registry: Vec<u8>,
    pub code: Vec<u8>,
}

impl PoolKey {
    pub fn from_agreement(ag: &Agreement) -> Self {
        PoolKey {
            registry: ag.id().registry().to_vec(),
            code: ag.id().code().to_vec(),
        }
    }

    pub fn of(registry: &[u8], code: &[u8]) -> Self {
        PoolKey {
            registry: registry.to_vec(),
            code: code.to_vec(),
        }
    }
}

/// Current authenticated balance & existing maintenance encumbrance of one segregated pool.
#[derive(Clone, PartialEq, Eq)]
pub struct PoolBalance {
    pub pool: PoolKey,
    pub cash: Q,
    pub existing_encumbrance: Q,
}

impl PoolBalance {
    pub fn free_headroom(&self) -> Q {
        self.cash.sub(&self.existing_encumbrance)
    }
}

/// One leg of a multi-pool asynchronous execution (`two_pool_partial_fill_prefix_funded`).
#[derive(Clone, PartialEq, Eq)]
pub struct AsyncLegFundingSpec {
    pub pool: PoolKey,
    pub qty: Q,
    pub limit_px: Q,
    pub max_fee_per_ct: Q,
    pub post_fill_collateral_per_ct: Q,
    pub max_flat_fee: Q,
}

impl AsyncLegFundingSpec {
    pub fn required_gross_reserve(&self) -> Result<Q, ProposerError> {
        if !q_is_nonneg(&self.qty)
            || !q_is_nonneg(&self.limit_px)
            || !q_is_nonneg(&self.max_fee_per_ct)
            || !q_is_nonneg(&self.post_fill_collateral_per_ct)
            || !q_is_nonneg(&self.max_flat_fee)
        {
            return Err(ProposerError::InvalidInput(
                "async leg funding parameters must be non-negative".to_owned(),
            ));
        }
        let unit = self
            .limit_px
            .add(&self.max_fee_per_ct)
            .add(&self.post_fill_collateral_per_ct);
        Ok(self.qty.mul(&unit).add(&self.max_flat_fee))
    }
}

/// Positive MECE specification of what economic mechanism a proposed move funds.
#[derive(Clone, PartialEq, Eq)]
pub enum FundingSpec {
    CashSecured {
        pool: PoolKey,
        qty: Q,
        limit_px: Q,
        max_fee_per_ct: Q,
        max_flat_fee: Q,
    },
    AtomicDebitVertical {
        pool: PoolKey,
        qty: Q,
        k_lo: Q,
        k_hi: Q,
        multiplier: Q,
        max_debit: Q,
        max_fee_per_ct: Q,
        max_flat_fee: Q,
    },
    AtomicCreditVertical {
        pool: PoolKey,
        qty: Q,
        k_lo: Q,
        k_hi: Q,
        multiplier: Q,
        min_credit: Q,
        max_fee_per_ct: Q,
        max_flat_fee: Q,
    },
    MultiLegAsync {
        legs: Vec<AsyncLegFundingSpec>,
    },
    CancelOrder {
        pool: PoolKey,
        post_cancel_encumbrance: Q,
    },
    Transfer {
        from_pool: PoolKey,
        to_pool: PoolKey,
        amount: Q,
        fee: Q,
    },
    DeskWork {
        cost_pool: PoolKey,
        max_cost: Q,
    },
}

/// Self-witnessing per-pool funding reserve requirement ready for `exact::certificate`.
#[derive(Clone, PartialEq, Eq)]
pub struct FundingWitness {
    pub per_pool_additional_reserve: BTreeMap<PoolKey, Q>,
    pub per_pool_post_encumbrance_floor: BTreeMap<PoolKey, Q>,
}

pub fn build_and_verify_funding_witness(
    pools: &[PoolBalance],
    spec: &FundingSpec,
) -> Result<FundingWitness, ProposerError> {
    let mut reserves: BTreeMap<PoolKey, Q> = BTreeMap::new();
    let mut post_enc: BTreeMap<PoolKey, Q> = BTreeMap::new();

    match spec {
        FundingSpec::CashSecured {
            pool,
            qty,
            limit_px,
            max_fee_per_ct,
            max_flat_fee,
        } => {
            if !q_is_nonneg(qty)
                || !q_is_nonneg(limit_px)
                || !q_is_nonneg(max_fee_per_ct)
                || !q_is_nonneg(max_flat_fee)
            {
                return Err(ProposerError::InvalidInput(
                    "CashSecured parameters must be non-negative".to_owned(),
                ));
            }
            let req = if qty.is_zero() {
                max_flat_fee.clone()
            } else if limit_px.is_zero() {
                // Zero-price acquisition: only per-contract + flat fees.
                let grid = PosQ::unit_fraction(PosMag::from_u64(1_000_000_000).expect("nz"));
                let fee_sched = FeeSchedule::PerContract {
                    rate: max_fee_per_ct.clone(),
                    rounding: Rounding::Up,
                    quantum: grid.clone(),
                };
                match exact::fees::fill_fee(&fee_sched, qty, &Q::zero(), &Q::one()) {
                    Opt::Some { value } => value.add(max_flat_fee),
                    Opt::None => {
                        return Err(ProposerError::Rejected(
                            exact::certificate::RejectReason::InvalidFeeSchedule,
                        ));
                    }
                }
            } else {
                // Compute exact cash-secured outlay inside `#![no_std]` `exact::funding::linear_order_bounds`!
                let fine_grid = PosQ::unit_fraction(PosMag::from_u64(1_000_000_000_000).expect("nz"));
                let var_sched = FeeSchedule::PerContract {
                    rate: max_fee_per_ct.clone(),
                    rounding: Rounding::Up,
                    quantum: fine_grid.clone(),
                };
                let qty_pos = match qty {
                    Q::Of {
                        sign: Sign::Pos,
                        size,
                    } => size.clone(),
                    Q::Zero | Q::Of { sign: Sign::Neg, .. } => {
                        return Err(ProposerError::Rejected(
                            exact::certificate::RejectReason::NegativeQuantity,
                        ));
                    }
                };
                match linear_order_bounds(
                    Side::Buy,
                    qty,
                    &qty_pos,
                    limit_px,
                    &Opt::None,
                    false,
                    &Opt::None,
                    &[var_sched],
                    &fine_grid,
                ) {
                    Opt::Some { value } => value.worst_debit.add(max_flat_fee),
                    Opt::None => {
                        return Err(ProposerError::Rejected(
                            exact::certificate::RejectReason::InvalidFeeSchedule,
                        ));
                    }
                }
            };
            reserves.insert(pool.clone(), req);
        }
        FundingSpec::AtomicDebitVertical {
            pool,
            qty,
            k_lo,
            k_hi,
            multiplier,
            max_debit,
            max_fee_per_ct,
            max_flat_fee,
        } => {
            if !q_le(k_lo, k_hi)
                || !q_is_nonneg(multiplier)
                || !q_is_nonneg(qty)
                || !q_is_nonneg(max_debit)
                || !q_is_nonneg(max_fee_per_ct)
                || !q_is_nonneg(max_flat_fee)
            {
                return Err(ProposerError::InvalidInput(
                    "AtomicDebitVertical requires k_lo <= k_hi and non-negative parameters"
                        .to_owned(),
                ));
            }
            // Route atomic BAG vertical margin directly through `#![no_std]` `exact::certificate::check_clearing_margin`!
            let debit_total = qty.mul(&max_debit.add(max_fee_per_ct)).add(max_flat_fee);
            let req = verdict_to_result(check_clearing_margin(&CertClearingRule::AtomicBagVertical {
                is_debit: true,
                long_strike: multiplier.mul(k_lo),
                short_strike: multiplier.mul(k_hi),
                qty: qty.clone(),
                debit_cost_or_credit_proceeds: debit_total,
                credit_offsets_margin: false,
            }))?;
            reserves.insert(pool.clone(), req);
        }
        FundingSpec::AtomicCreditVertical {
            pool,
            qty,
            k_lo,
            k_hi,
            multiplier,
            min_credit,
            max_fee_per_ct,
            max_flat_fee,
        } => {
            if !q_le(k_lo, k_hi)
                || !q_is_nonneg(multiplier)
                || !q_is_nonneg(qty)
                || !q_is_nonneg(max_fee_per_ct)
                || !q_is_nonneg(max_flat_fee)
            {
                return Err(ProposerError::InvalidInput(
                    "AtomicCreditVertical requires k_lo <= k_hi and non-negative parameters"
                        .to_owned(),
                ));
            }
            // Route atomic BAG credit-vertical margin directly through `#![no_std]`
            // `exact::certificate::check_clearing_margin` (spread width computed inside `exact`!)!
            let net_credit = qty.mul(min_credit).sub(&qty.mul(max_fee_per_ct)).sub(max_flat_fee);
            let (credit_proceeds, fee_add) = if net_credit.is_negative() {
                (Q::zero(), net_credit.neg())
            } else {
                (net_credit, Q::zero())
            };
            let base_margin = verdict_to_result(check_clearing_margin(
                &CertClearingRule::AtomicBagVertical {
                    is_debit: false,
                    long_strike: multiplier.mul(k_lo),
                    short_strike: multiplier.mul(k_hi),
                    qty: qty.clone(),
                    debit_cost_or_credit_proceeds: credit_proceeds,
                    credit_offsets_margin: true,
                },
            ))?;
            reserves.insert(pool.clone(), base_margin.add(&fee_add));
        }
        FundingSpec::MultiLegAsync { legs } => {
            if legs.is_empty() {
                return Err(ProposerError::InvalidInput(
                    "MultiLegAsync requires at least one leg".to_owned(),
                ));
            }
            for leg in legs {
                let req = leg.required_gross_reserve()?;
                match reserves.get_mut(&leg.pool) {
                    Some(prev) => *prev = prev.add(&req),
                    None => {
                        reserves.insert(leg.pool.clone(), req);
                    }
                }
            }
        }
        FundingSpec::CancelOrder {
            pool,
            post_cancel_encumbrance,
        } => {
            if !q_is_nonneg(post_cancel_encumbrance) {
                return Err(ProposerError::InvalidInput(
                    "post_cancel_encumbrance must be non-negative".to_owned(),
                ));
            }
            post_enc.insert(pool.clone(), post_cancel_encumbrance.clone());
        }
        FundingSpec::Transfer {
            from_pool,
            to_pool,
            amount,
            fee,
        } => {
            if from_pool == to_pool {
                return Err(ProposerError::InvalidInput(
                    "transfer requires distinct source and destination pools".to_owned(),
                ));
            }
            if !amount.is_positive() || !q_is_nonneg(fee) {
                return Err(ProposerError::InvalidInput(
                    "transfer requires amount > 0 and fee >= 0".to_owned(),
                ));
            }
            reserves.insert(from_pool.clone(), amount.add(fee));
        }
        FundingSpec::DeskWork {
            cost_pool,
            max_cost,
        } => {
            if !q_is_nonneg(max_cost) {
                return Err(ProposerError::InvalidInput(
                    "DeskWork max_cost must be non-negative".to_owned(),
                ));
            }
            reserves.insert(cost_pool.clone(), max_cost.clone());
        }
    }

    let witness = FundingWitness {
        per_pool_additional_reserve: reserves,
        per_pool_post_encumbrance_floor: post_enc,
    };
    if let FundingSpec::CancelOrder {
        pool,
        post_cancel_encumbrance,
    } = spec
    {
        // Risk-reducing cancels route through `exact::certificate::check_cancel_relief` so
        // risk-reducing cancels are admitted even at `$0` free headroom (or under maintenance
        // recovery), while cancels that increase exposure above pool cash are rejected!
        let pb = pools
            .iter()
            .find(|p| &p.pool == pool)
            .ok_or(ProposerError::Rejected(
                exact::certificate::RejectReason::PoolMissing,
            ))?;
        let _headroom = verdict_to_result(check_cancel_relief(
            &pb.cash,
            &pb.existing_encumbrance,
            post_cancel_encumbrance,
        ))?;
        return Ok(witness);
    }
    verify_funding_witness(pools, &witness)?;
    Ok(witness)
}

/// Delegate any declarative clearinghouse margin rule directly to `#![no_std]`
/// `exact::certificate::check_clearing_margin`.
pub fn verify_clearing_margin(rule: &CertClearingRule) -> Result<Q, ProposerError> {
    verdict_to_result(check_clearing_margin(rule))
}

pub fn verify_funding_witness(
    pools: &[PoolBalance],
    witness: &FundingWitness,
) -> Result<(), ProposerError> {
    let mut id_map: BTreeMap<&PoolKey, u64> = BTreeMap::new();
    let mut next_id: u64 = 1;
    let mut cert_pools: Vec<CertPoolBalance> = Vec::with_capacity(pools.len());
    for pb in pools {
        let id = match id_map.get(&pb.pool) {
            Some(&existing) => existing,
            None => {
                let assigned = next_id;
                next_id += 1;
                id_map.insert(&pb.pool, assigned);
                assigned
            }
        };
        cert_pools.push(CertPoolBalance {
            pool_id: id,
            cash: pb.cash.clone(),
            existing_encumbrance: pb.existing_encumbrance.clone(),
        });
    }
    let mut cert_adds: Vec<CertPoolEntry> =
        Vec::with_capacity(witness.per_pool_additional_reserve.len());
    for (pk, add_res) in &witness.per_pool_additional_reserve {
        let id = match id_map.get(pk) {
            Some(&existing) => existing,
            None => {
                let assigned = next_id;
                next_id += 1;
                assigned
            }
        };
        cert_adds.push(CertPoolEntry {
            pool_id: id,
            amount: add_res.clone(),
        });
    }
    let mut cert_post: Vec<CertPoolEntry> =
        Vec::with_capacity(witness.per_pool_post_encumbrance_floor.len());
    for (pk, post_req) in &witness.per_pool_post_encumbrance_floor {
        let id = match id_map.get(pk) {
            Some(&existing) => existing,
            None => {
                let assigned = next_id;
                next_id += 1;
                assigned
            }
        };
        cert_post.push(CertPoolEntry {
            pool_id: id,
            amount: post_req.clone(),
        });
    }
    let _headroom = verdict_to_result(check_pool_funding(&cert_pools, &cert_adds, &cert_post))?;
    Ok(())
}

/// **Pillar 8 Prefix Cash Feasibility Gate (`prefix_cash_feasibility_under_partial_release`):**
/// Delegates directly to `#![no_std]` `exact::certificate::check_phase2_prefix_release`.
pub fn verify_phase2_prefix_release(
    initial_free_bp: &Q,
    confirmed_phase1_release: &Q,
    phase2_cost: &Q,
) -> Result<Q, ProposerError> {
    verdict_to_result(check_phase2_prefix_release(
        initial_free_bp,
        confirmed_phase1_release,
        phase2_cost,
    ))
}

/// **Pillar 9.2 CFTC-Safe Disjoint RFQ vs Passive-Exit Partition (`disjoint_rfq_exit_partition_preserves_coverage`):**
/// Delegates directly to `#![no_std]` `exact::certificate::check_disjoint_rfq_exit`.
pub fn verify_disjoint_rfq_exit_partition(
    owned_parent_qty: &Q,
    q_rfq_cover: &Q,
    q_passive_exit: &Q,
) -> Result<Q, ProposerError> {
    verdict_to_result(check_disjoint_rfq_exit(
        owned_parent_qty,
        q_rfq_cover,
        q_passive_exit,
    ))
}

// =================================================================================================
// Part D — Pillar 3 Canonical 4-Account Treasury State Conservation & Anti-Martingale Guard
//          (`CollateralNetwork.lean::treasury_initiate_conservation`,
//           `provenance_gated_martingale_drain_impossible`)
// =================================================================================================

/// Crash-safe lifecycle status of a keyed escrow transfer (tombstones preserve idempotency across
/// retries and restarts so finalized keys can never be re-initiated or double-settled).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EscrowStatus {
    InTransit,
    Settled,
    Refunded,
}

/// One keyed rail transfer held in escrow with crash-safe idempotent tombstone status.
#[derive(Clone, PartialEq, Eq)]
pub struct EscrowTransfer {
    pub from_pool: PoolKey,
    pub to_pool: PoolKey,
    pub principal: Q,
    pub status: EscrowStatus,
}

/// **Canonical 4-Account Multi-Venue Treasury State (`CollateralNetwork.lean::TreasuryState`):**
/// Four orthogonal accounts — `cash` (with per-pool `encumbrance`), keyed tombstoned `escrow`,
/// `inv_equity`, and provenance-matched `mig_avail[(src, dst)]` — preserving exact balance-sheet
/// conservation across every rail event and structurally eliminating Martingale loss funding.
#[derive(Clone, PartialEq, Eq)]
pub struct TreasuryState {
    pub cash: BTreeMap<PoolKey, Q>,
    pub encumbrance: BTreeMap<PoolKey, Q>,
    pub escrow: BTreeMap<String, EscrowTransfer>,
    pub inv_equity: BTreeMap<PoolKey, Q>,
    pub mig_avail: BTreeMap<(PoolKey, PoolKey), Q>,
}

fn escrow_status_to_cert(status: Option<EscrowStatus>) -> CertEscrowStatus {
    match status {
        None => CertEscrowStatus::Absent,
        Some(EscrowStatus::InTransit) => CertEscrowStatus::InTransit,
        Some(EscrowStatus::Settled) => CertEscrowStatus::Settled,
        Some(EscrowStatus::Refunded) => CertEscrowStatus::Refunded,
    }
}

fn cert_to_escrow_status(status: CertEscrowStatus) -> EscrowStatus {
    match status {
        CertEscrowStatus::Absent | CertEscrowStatus::InTransit => EscrowStatus::InTransit,
        CertEscrowStatus::Settled => EscrowStatus::Settled,
        CertEscrowStatus::Refunded => EscrowStatus::Refunded,
    }
}

impl TreasuryState {
    pub fn new(cash: BTreeMap<PoolKey, Q>, inv_equity: BTreeMap<PoolKey, Q>) -> Self {
        TreasuryState {
            cash,
            encumbrance: BTreeMap::new(),
            escrow: BTreeMap::new(),
            inv_equity,
            mig_avail: BTreeMap::new(),
        }
    }

    pub fn with_encumbrance(
        cash: BTreeMap<PoolKey, Q>,
        encumbrance: BTreeMap<PoolKey, Q>,
        inv_equity: BTreeMap<PoolKey, Q>,
    ) -> Self {
        TreasuryState {
            cash,
            encumbrance,
            escrow: BTreeMap::new(),
            inv_equity,
            mig_avail: BTreeMap::new(),
        }
    }

    /// Exact total credal equity across all 4 orthogonal accounts (`cash + in_transit_escrow + inv_equity`).
    pub fn total_credal_equity(&self) -> Q {
        let mut acc = Q::zero();
        for v in self.cash.values() {
            acc = acc.add(v);
        }
        for e in self.escrow.values() {
            if e.status == EscrowStatus::InTransit {
                acc = acc.add(&e.principal);
            }
        }
        for v in self.inv_equity.values() {
            acc = acc.add(v);
        }
        acc
    }

    /// Record causal cross-venue equity migration from a verified settled opposite-side bundle.
    pub fn credit_verified_migration(
        &mut self,
        src: PoolKey,
        dst: PoolKey,
        amount: &PosQ,
    ) -> Result<(), ProposerError> {
        if src == dst {
            return Err(ProposerError::InvalidInput(
                "migration requires distinct pools".to_owned(),
            ));
        }
        let key = (src, dst);
        let next = match self.mig_avail.get(&key) {
            Some(prev) => prev.add(&amount.to_q()),
            None => amount.to_q(),
        };
        self.mig_avail.insert(key, next);
        Ok(())
    }

    /// Initiate a provenance-gated, crash-safe idempotent transfer directly through `#![no_std]`
    /// `exact::certificate::check_treasury_transition` (tombstone check, unencumbered cash check,
    /// destination balance conservation, and equity floor all verified inside `exact`!).
    pub fn initiate_transfer(
        &mut self,
        transfer_key: String,
        from: &PoolKey,
        to: &PoolKey,
        amount: &PosQ,
        fee: &Q,
        equity_floor: &Q,
    ) -> Result<bool, ProposerError> {
        let current_status = escrow_status_to_cert(self.escrow.get(&transfer_key).map(|e| e.status));
        let amt_q = amount.to_q();
        let mig_key = (from.clone(), to.clone());
        let avail_mig = match self.mig_avail.get(&mig_key) {
            Some(v) => v.clone(),
            None => Q::zero(),
        };
        let src_cash = match self.cash.get(from) {
            Some(v) => v.clone(),
            None => {
                return Err(ProposerError::Rejected(
                    exact::certificate::RejectReason::PoolMissing,
                ));
            }
        };
        let dst_cash = match self.cash.get(to) {
            Some(v) => v.clone(),
            None => {
                return Err(ProposerError::Rejected(
                    exact::certificate::RejectReason::PoolMissing,
                ));
            }
        };
        let src_enc = match self.encumbrance.get(from) {
            Some(v) => v.clone(),
            None => Q::zero(),
        };
        let total_equity = self.total_credal_equity();
        let from_id = 1u64;
        let to_id = if from == to { 1u64 } else { 2u64 };
        let checked = verdict_to_result(check_treasury_transition(
            CertTreasuryOp::Initiate,
            current_status,
            from_id,
            to_id,
            &src_cash,
            &src_enc,
            &dst_cash,
            &avail_mig,
            &total_equity,
            equity_floor,
            &amt_q,
            fee,
        ))?;
        if !checked.applied {
            return Ok(false);
        }
        self.cash.insert(from.clone(), checked.from_cash_after);
        self.cash.insert(to.clone(), checked.to_cash_after);
        self.mig_avail.insert(mig_key, avail_mig.sub(&amt_q));
        self.escrow.insert(
            transfer_key,
            EscrowTransfer {
                from_pool: from.clone(),
                to_pool: to.clone(),
                principal: amt_q,
                status: cert_to_escrow_status(checked.next_status),
            },
        );
        Ok(true)
    }

    /// Settle an in-transit escrow transfer directly through `#![no_std]`
    /// `exact::certificate::check_treasury_transition(Settle)` (conserving global equity identically).
    pub fn settle_transfer(&mut self, transfer_key: &str) -> Result<(), ProposerError> {
        let tr = match self.escrow.get(transfer_key) {
            Some(t) => t.clone(),
            None => {
                return Err(ProposerError::Rejected(
                    exact::certificate::RejectReason::InvalidEscrowTransition,
                ));
            }
        };
        let src_cash = match self.cash.get(&tr.from_pool) {
            Some(v) => v.clone(),
            None => {
                return Err(ProposerError::Rejected(
                    exact::certificate::RejectReason::PoolMissing,
                ));
            }
        };
        let dst_cash = match self.cash.get(&tr.to_pool) {
            Some(v) => v.clone(),
            None => {
                return Err(ProposerError::Rejected(
                    exact::certificate::RejectReason::PoolMissing,
                ));
            }
        };
        let src_enc = match self.encumbrance.get(&tr.from_pool) {
            Some(v) => v.clone(),
            None => Q::zero(),
        };
        let total_equity = self.total_credal_equity();
        let checked = verdict_to_result(check_treasury_transition(
            CertTreasuryOp::Settle,
            escrow_status_to_cert(Some(tr.status)),
            1u64,
            if tr.from_pool == tr.to_pool { 1u64 } else { 2u64 },
            &src_cash,
            &src_enc,
            &dst_cash,
            &tr.principal,
            &total_equity,
            &Q::zero(),
            &tr.principal,
            &Q::zero(),
        ))?;
        if let Some(slot) = self.escrow.get_mut(transfer_key) {
            slot.status = cert_to_escrow_status(checked.next_status);
        }
        self.cash.insert(tr.to_pool, checked.to_cash_after);
        Ok(())
    }

    /// Refund an aborted escrow transfer directly through `#![no_std]`
    /// `exact::certificate::check_treasury_transition(Refund)` and restore `mig_avail`.
    pub fn refund_transfer(&mut self, transfer_key: &str) -> Result<(), ProposerError> {
        let tr = match self.escrow.get(transfer_key) {
            Some(t) => t.clone(),
            None => {
                return Err(ProposerError::Rejected(
                    exact::certificate::RejectReason::InvalidEscrowTransition,
                ));
            }
        };
        let src_cash = match self.cash.get(&tr.from_pool) {
            Some(v) => v.clone(),
            None => {
                return Err(ProposerError::Rejected(
                    exact::certificate::RejectReason::PoolMissing,
                ));
            }
        };
        let dst_cash = match self.cash.get(&tr.to_pool) {
            Some(v) => v.clone(),
            None => {
                return Err(ProposerError::Rejected(
                    exact::certificate::RejectReason::PoolMissing,
                ));
            }
        };
        let src_enc = match self.encumbrance.get(&tr.from_pool) {
            Some(v) => v.clone(),
            None => Q::zero(),
        };
        let total_equity = self.total_credal_equity();
        let checked = verdict_to_result(check_treasury_transition(
            CertTreasuryOp::Refund,
            escrow_status_to_cert(Some(tr.status)),
            1u64,
            if tr.from_pool == tr.to_pool { 1u64 } else { 2u64 },
            &src_cash,
            &src_enc,
            &dst_cash,
            &tr.principal,
            &total_equity,
            &Q::zero(),
            &tr.principal,
            &Q::zero(),
        ))?;
        if let Some(slot) = self.escrow.get_mut(transfer_key) {
            slot.status = cert_to_escrow_status(checked.next_status);
        }
        self.cash
            .insert(tr.from_pool.clone(), checked.from_cash_after);
        let mig_key = (tr.from_pool, tr.to_pool);
        let mig_prev = match self.mig_avail.get(&mig_key) {
            Some(v) => v.clone(),
            None => Q::zero(),
        };
        self.mig_avail.insert(mig_key, mig_prev.add(&tr.principal));
        Ok(())
    }
}

/// Exact division helper exposing `Q / PosQ` with zero fallback.
pub fn q_over_pos(num: &Q, den: &PosQ) -> Q {
    num.over(Sign::Pos, den)
}
