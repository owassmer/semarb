//! Source-bound execution fee postings. The source layer supplies the applicable schedule and
//! the ordered native executions; charged fees never supply parameters of their own law.

use alloc::vec::Vec;

use crate::amount::Rounding;
use crate::certificate::{RejectReason, Verdict};
use crate::conservation::{compare_amounts, sum_postings, Coordinate};
use crate::fees::{
    eval_accumulator_fill_fees, eval_accumulator_order_fees, eval_cumulative_cap_order_fees,
    fill_fee, AccumulatorFillTerm, FeeSchedule, FillTerm,
};
use crate::num::{PosQ, Q};
use crate::opt::Opt;

fn per_execution_fees(schedule: &FeeSchedule, fills: &[FillTerm], full_payout: &Q) -> Opt<Vec<Q>> {
    let mut expected = Vec::new();
    let mut i = 0;
    let mut valid = true;
    while i < fills.len() && valid {
        let fill = &fills[i];
        let price = match schedule {
            FeeSchedule::Quadratic { .. }
            | FeeSchedule::QuadraticCumulative { .. }
            | FeeSchedule::QuadraticAccumulator { .. } => &fill.yes_price,
            FeeSchedule::Zero
            | FeeSchedule::PerContract { .. }
            | FeeSchedule::Notional { .. }
            | FeeSchedule::FlatTicket { .. }
            | FeeSchedule::MinTicketPerContract { .. }
            | FeeSchedule::MinTicketNotional { .. }
            | FeeSchedule::TieredNotional { .. }
            | FeeSchedule::CarryFinancing { .. } => &fill.outlay_price,
        };
        match fill_fee(schedule, &fill.qty, price, full_payout) {
            Opt::None => valid = false,
            Opt::Some { value } => expected.push(value),
        }
        i += 1;
    }
    if valid {
        Opt::Some { value: expected }
    } else {
        Opt::None
    }
}

/// Evaluate the declared gross execution charges, retaining the order of each posting.
/// Later rebate payments are distinct occurrences and never reduce these custody debits.
pub fn expected_order_fees(
    schedule: &FeeSchedule,
    trade_rounding: Rounding,
    per_price_level: bool,
    fills: &[FillTerm],
    full_payout: &Q,
) -> Opt<Vec<Q>> {
    match schedule {
        FeeSchedule::QuadraticCumulative {
            rate,
            rounding,
            quantum,
            rebate_rate: _,
        } => eval_cumulative_cap_order_fees(
            rate,
            *rounding,
            quantum,
            per_price_level,
            fills,
            full_payout,
        ),
        FeeSchedule::QuadraticAccumulator {
            rate,
            trade_quantum,
            balance_precision,
        } => eval_accumulator_order_fees(
            rate,
            trade_rounding,
            trade_quantum,
            balance_precision,
            fills,
            full_payout,
        ),
        // The contract fixes one charge for the order but does not assign it to one execution.
        FeeSchedule::FlatTicket { .. } => Opt::None,
        FeeSchedule::Zero
        | FeeSchedule::PerContract { .. }
        | FeeSchedule::Notional { .. }
        | FeeSchedule::Quadratic { .. }
        | FeeSchedule::MinTicketPerContract { .. }
        | FeeSchedule::MinTicketNotional { .. }
        | FeeSchedule::TieredNotional { .. }
        | FeeSchedule::CarryFinancing { .. } => per_execution_fees(schedule, fills, full_payout),
    }
}

fn check_flat_order_fee(fee: &Q, fills: &[FillTerm], charged: &[Q]) -> Verdict<Q> {
    let mut quantities = Vec::new();
    let mut valid = !fee.is_negative();
    let mut i = 0;
    while i < fills.len() {
        let nonnegative = !fills[i].qty.is_negative();
        valid &= nonnegative;
        quantities.push(fills[i].qty.clone());
        i += 1;
    }
    i = 0;
    while i < charged.len() {
        let nonnegative = !charged[i].is_negative();
        valid &= nonnegative;
        i += 1;
    }
    if !valid {
        return Verdict::Rejected {
            reason: RejectReason::InvalidFeeSchedule,
        };
    }
    let quantity = sum_postings(&quantities);
    let expected = if quantity.is_positive() {
        fee.clone()
    } else {
        Q::zero()
    };
    compare_amounts(Coordinate::Cash, &expected, &sum_postings(charged))
}

fn check_expected_fees(expected: &[Q], charged: &[Q]) -> Verdict<Q> {
    if expected.len() != charged.len() {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    let mut i = 0;
    let mut valid = true;
    let mut result = Verdict::Established { checked: Q::zero() };
    while i < charged.len() && valid {
        match compare_amounts(Coordinate::Cash, &expected[i], &charged[i]) {
            Verdict::Established { checked: _ } => {}
            Verdict::Rejected { reason } => {
                valid = false;
                result = Verdict::Rejected { reason };
            }
            Verdict::Refuted {
                kind,
                loc,
                violation,
            } => {
                valid = false;
                result = Verdict::Refuted {
                    kind,
                    loc,
                    violation,
                };
            }
        }
        i += 1;
    }
    if valid {
        Verdict::Established {
            checked: sum_postings(expected),
        }
    } else {
        result
    }
}

/// Compare execution charges with one source schedule, or a flat charge at its order scope.
/// For per-execution schedules, an equal aggregate cannot conceal an incorrect individual fee.
pub fn check_order_fee_postings(
    schedule: &FeeSchedule,
    trade_rounding: Rounding,
    per_price_level: bool,
    fills: &[FillTerm],
    full_payout: &Q,
    charged: &[Q],
) -> Verdict<Q> {
    if let FeeSchedule::FlatTicket { fee } = schedule {
        return check_flat_order_fee(fee, fills, charged);
    }
    if fills.len() != charged.len() {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    match expected_order_fees(
        schedule,
        trade_rounding,
        per_price_level,
        fills,
        full_payout,
    ) {
        Opt::None => Verdict::Rejected {
            reason: RejectReason::InvalidFeeSchedule,
        },
        Opt::Some { value } => check_expected_fees(&value, charged),
    }
}

/// Verify source-bound execution terms through their shared order accumulator. Rates, rounding
/// modes, and trade quanta may change between executions; no state is reset at that boundary.
pub fn check_accumulator_fee_postings(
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
    match eval_accumulator_fill_fees(fills, balance_precision, full_payout) {
        Opt::None => Verdict::Rejected {
            reason: RejectReason::InvalidFeeSchedule,
        },
        Opt::Some { value } => check_expected_fees(&value, charged),
    }
}
