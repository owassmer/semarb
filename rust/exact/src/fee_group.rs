//! Order-invariant aggregate assessments of the source fee accumulator.
//!
//! A group result establishes total cash only. It does not assign a fee to a time-tied fill or
//! authorize an earlier capital release. The source layer must bind every native member and
//! the order's complete executed quantity before supplying zero opening carry.

use crate::amount::Rounding;
use crate::certificate::{RejectReason, Verdict};
use crate::conservation::{compare_amounts, sum_postings, Coordinate};
use crate::fees::{accumulator_fill_components, AccumulatorFillTerm};
use crate::num::{Cmp, PosQ, Q};
use crate::opt::Opt;

/// Components for which the nonnegative-fill-fee rebate cap cannot bind while incoming carry
/// is below one balance quantum. A zero rounding addition needs no rebate; otherwise a gross
/// fee of at least one quantum can absorb the only possible whole-quantum rebate.
pub fn group_member_components(
    fill: &AccumulatorFillTerm,
    balance_precision: &PosQ,
    full_payout: &Q,
) -> Opt<(Q, Q)> {
    let (trade, rounding) = match accumulator_fill_components(fill, balance_precision, full_payout)
    {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    if !rounding.is_zero() {
        let gross = trade.add(&rounding);
        if matches!(gross.compare(&balance_precision.to_q()), Cmp::Less) {
            return Opt::None;
        }
    }
    Opt::Some {
        value: (trade, rounding),
    }
}

/// The exact aggregate is invariant under every execution permutation satisfying the member
/// condition. The same source component evaluator is used by the ordered accumulator.
pub fn accumulator_group_total(
    fills: &[AccumulatorFillTerm],
    balance_precision: &PosQ,
    full_payout: &Q,
) -> Opt<Q> {
    if !full_payout.is_positive() {
        return Opt::None;
    }
    let mut trade_total = Q::zero();
    let mut rounding_total = Q::zero();
    let mut i = 0;
    while i < fills.len() {
        let (trade, rounding) =
            match group_member_components(&fills[i], balance_precision, full_payout) {
                Opt::None => return Opt::None,
                Opt::Some { value } => value,
            };
        trade_total = trade_total.add(&trade);
        rounding_total = rounding_total.add(&rounding);
        i += 1;
    }
    let rebate = Rounding::Down.apply(balance_precision, &rounding_total);
    Opt::Some {
        value: trade_total.add(&rounding_total.sub(&rebate)),
    }
}

/// Check the completed group's total. Individual charge reallocations preserving this total
/// are intentionally outside this proposition; the ordered checker has that stronger claim.
pub fn check_accumulator_group_fee_postings(
    fills: &[AccumulatorFillTerm],
    balance_precision: &PosQ,
    full_payout: &Q,
    charged: &[Q],
) -> Verdict<Q> {
    if fills.len() != charged.len() {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    let mut i = 0;
    while i < charged.len() {
        if charged[i].is_negative() {
            return Verdict::Rejected {
                reason: RejectReason::InvalidFeeSchedule,
            };
        }
        i += 1;
    }
    match accumulator_group_total(fills, balance_precision, full_payout) {
        Opt::None => Verdict::Rejected {
            reason: RejectReason::InvalidFeeSchedule,
        },
        Opt::Some { value } => compare_amounts(Coordinate::Cash, &value, &sum_postings(charged)),
    }
}
