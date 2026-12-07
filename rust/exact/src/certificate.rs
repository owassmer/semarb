//! Exact certified-floor and KL-ball risk-budgeted certificate verifier
//! (`World/Statement.lean`, `World/Query.lean::Certificate`, `Realization/Latent.lean::CheckerVerdict`).
//!
//! Turns learned speed (`Z*` proposals) into machine-checked exact bounds or explicit
//! counterexample worlds fed back into `Z*`'s test-time CEGIS loop.
//! 100% `#![no_std]`, zero floats, zero signed integers, Charon/Aeneas-extractable.

use crate::funding::Side;
use crate::num::{Cmp, Q};

/// Exact 3-way verifier verdict matching `Realization/Latent.lean::CheckerVerdict`.
#[derive(Clone, PartialEq, Eq)]
pub enum CheckerVerdict {
    /// Certified cash floor established across EVERY admissible world (`min_w net_payoff >= req`).
    CertifiedEstablished { certified_floor: Q },
    /// Risk-budgeted edge established across the ENTIRE credal KL/Pinsker enclosure.
    RiskBudgetedEstablished {
        min_expected_net: Q,
        worst_case_downside: Q,
    },
    /// Refuted by a concrete admissible world or credal boundary corner (`counterexample_idx`),
    /// returning the exact realized payoff so `Z*`'s CEGIS reasoner sharpens on the boundary.
    Refuted {
        counterexample_idx: u64,
        realized_or_worst_net: Q,
        worst_case_downside: Q,
    },
    /// Rejected due to missing/uninhabited evidence or malformed inputs (maps to an `OpenJob`).
    RejectedMissingEvidence { reason_code: u64 },
}

pub const REASON_EMPTY_WORLDS: u64 = 1;
pub const REASON_INVALID_PROBABILITY: u64 = 2;
pub const REASON_INVALID_PRICE_OR_QTY: u64 = 3;
pub const REASON_NEGATIVE_RADIUS: u64 = 4;

fn q_lt(a: &Q, b: &Q) -> bool {
    matches!(a.compare(b), Cmp::Less)
}

fn q_le(a: &Q, b: &Q) -> bool {
    match a.compare(b) {
        Cmp::Less | Cmp::Equal => true,
        Cmp::Greater => false,
    }
}

/// Verify a certified cash floor over an inhabited slice of admissible-world gross payoffs
/// `world_gross_payoffs` against exact worst-prefix total outlay `total_cost_with_worst_fees`.
///
/// - Empty `world_gross_payoffs` is ALWAYS rejected (vacuous truth forbidden).
/// - If any admissible world `i` yields `world_gross_payoffs[i] - total_cost < min_required_floor`,
///   returns `CheckerVerdict::Refuted` naming that exact counterexample world!
pub fn check_certified_floor(
    world_gross_payoffs: &[Q],
    total_cost_with_worst_fees: &Q,
    min_required_floor: &Q,
) -> CheckerVerdict {
    if world_gross_payoffs.is_empty() {
        return CheckerVerdict::RejectedMissingEvidence {
            reason_code: REASON_EMPTY_WORLDS,
        };
    }

    let mut min_idx: u64 = 0;
    let mut min_net = world_gross_payoffs[0].sub(total_cost_with_worst_fees);
    let mut i: usize = 1;
    let mut cur_idx: u64 = 1;
    while i < world_gross_payoffs.len() {
        let net = world_gross_payoffs[i].sub(total_cost_with_worst_fees);
        if q_lt(&net, &min_net) {
            min_net = net;
            min_idx = cur_idx;
        }
        i += 1;
        cur_idx += 1;
    }

    let worst_downside = if min_net.is_negative() {
        min_net.abs()
    } else {
        Q::zero()
    };

    if q_lt(&min_net, min_required_floor) {
        CheckerVerdict::Refuted {
            counterexample_idx: min_idx,
            realized_or_worst_net: min_net,
            worst_case_downside: worst_downside,
        }
    } else {
        CheckerVerdict::CertifiedEstablished {
            certified_floor: min_net,
        }
    }
}

/// Verify a risk-budgeted edge on a binary `$1.00`-payout contract across the entire conservative
/// KL-ball / Pinsker enclosure `[max(0, p_emp - outer_d), min(1, p_emp + outer_d)]`:
///
/// - Enforces `0 <= p_emp <= 1`, `outer_d >= 0`, `0 < limit_price < 1`, `qty > 0`;
/// - Computes exact worst-case expected net profit across ALL laws `p ∈ [p_lo, p_hi]` after
///   `worst_prefix_fee`;
/// - Computes exact worst-case cash downside under the adversarial binary settlement (`y = 0` for
///   `Buy`, `y = 1` for `Sell`);
/// - Establishes `RiskBudgetedEstablished` iff `min_expected_net >= min_required_edge` AND
///   `worst_case_downside <= max_downside_budget` (otherwise returns `Refuted` with the exact
///   violating corner: `0` = expected edge corner, `1` = downside budget corner).
#[allow(clippy::too_many_arguments)]
pub fn check_binary_kl_risk_budget(
    p_emp: &Q,
    pinsker_outer_d: &Q,
    side: Side,
    limit_price: &Q,
    qty: &Q,
    worst_prefix_fee: &Q,
    min_required_edge: &Q,
    max_downside_budget: &Q,
) -> CheckerVerdict {
    if p_emp.is_negative() || !q_le(p_emp, &Q::one()) {
        return CheckerVerdict::RejectedMissingEvidence {
            reason_code: REASON_INVALID_PROBABILITY,
        };
    }
    if pinsker_outer_d.is_negative() {
        return CheckerVerdict::RejectedMissingEvidence {
            reason_code: REASON_NEGATIVE_RADIUS,
        };
    }
    if !limit_price.is_positive()
        || !q_lt(limit_price, &Q::one())
        || !qty.is_positive()
        || worst_prefix_fee.is_negative()
    {
        return CheckerVerdict::RejectedMissingEvidence {
            reason_code: REASON_INVALID_PRICE_OR_QTY,
        };
    }

    let p_lo = p_emp.sub(pinsker_outer_d).max(&Q::zero());
    let p_hi = p_emp.add(pinsker_outer_d).min(&Q::one());

    let (min_expected_net, worst_downside) = match side {
        Side::Buy => {
            let gross_edge = p_lo.sub(limit_price);
            let exp_net = qty.mul(&gross_edge).sub(worst_prefix_fee);
            let downside = qty.mul(limit_price).add(worst_prefix_fee);
            (exp_net, downside)
        }
        Side::Sell => {
            let gross_edge = limit_price.sub(&p_hi);
            let exp_net = qty.mul(&gross_edge).sub(worst_prefix_fee);
            let one_minus_p = Q::one().sub(limit_price);
            let downside = qty.mul(&one_minus_p).add(worst_prefix_fee);
            (exp_net, downside)
        }
    };

    if q_lt(&min_expected_net, min_required_edge) {
        return CheckerVerdict::Refuted {
            counterexample_idx: 0,
            realized_or_worst_net: min_expected_net,
            worst_case_downside: worst_downside,
        };
    }

    if !q_le(&worst_downside, max_downside_budget) {
        return CheckerVerdict::Refuted {
            counterexample_idx: 1,
            realized_or_worst_net: min_expected_net,
            worst_case_downside: worst_downside,
        };
    }

    CheckerVerdict::RiskBudgetedEstablished {
        min_expected_net,
        worst_case_downside: worst_downside,
    }
}
