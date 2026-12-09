//! Exact fee schedules and cash conservation laws.
//!
//! Every calculation is exact over `Q` (`crate::num::Q`) with explicit rounding quanta
//! (`crate::amount::Rounding`). Zero floating-point arithmetic, zero silent defaults.

use crate::amount::Rounding;
use crate::num::{PosQ, Q};

/// The kind of fee schedule governing fills on a venue or series.
#[derive(Clone, PartialEq, Eq)]
pub enum FeeSchedule {
    /// Zero fee (maker tiers, public reads).
    Zero,
    /// Fixed per-contract fee rounded up to `quantum` (e.g. ForecastEx $0.01/ct, CME EC $0.02/ct).
    PerContract { rate: Q, quantum: PosQ },
    /// Quadratic binary-contract fee `rate * qty * price * (1 - price)` rounded up to `quantum`
    /// (e.g. Kalshi taker 0.07 or maker 0.0175 rounded up to $0.000001; PMUS 0.0695 rounded up to $0.01).
    Quadratic { rate: Q, quantum: PosQ },
}

/// Exact charge on a single fill of `qty` contracts at price `price` under `schedule`.
pub fn fill_fee(schedule: &FeeSchedule, qty: &Q, price: &Q) -> Q {
    match schedule {
        FeeSchedule::Zero => Q::zero(),
        FeeSchedule::PerContract { rate, quantum } => {
            let raw = rate.mul(qty);
            Rounding::Up.apply(quantum, &raw)
        }
        FeeSchedule::Quadratic { rate, quantum } => {
            let one_less = Q::one().sub(price);
            let raw = rate.mul(qty).mul(price).mul(&one_less);
            Rounding::Up.apply(quantum, &raw)
        }
    }
}

/// Exact charge for a sequence of fills under an order-level cumulative accumulator:
/// each fill posts `ceil_align(running_raw) - prior_posted`, so the cumulative posted fee across
/// the order matches `ceil_align(sum_raw)` to the grid `quantum`.
pub fn accumulated_order_fee(raw_charges: &[Q], quantum: &PosQ) -> Q {
    let mut running_raw = Q::zero();
    let mut i: usize = 0;
    while i < raw_charges.len() {
        running_raw = running_raw.add(&raw_charges[i]);
        i += 1;
    }
    Rounding::Up.apply(quantum, &running_raw)
}

/// Result of comparing an account's opening balance plus all cash postings against the keeper's
/// attested balance.
#[derive(Clone, PartialEq, Eq)]
pub enum CashCheck {
    /// Opening balance plus every posting equals the keeper's attested balance exactly.
    Reconciled { balance: Q, postings: usize },
    /// Opening balance plus postings differs from the keeper's attested balance by `residual`
    /// (`computed - attested`).
    Residual {
        computed: Q,
        attested: Q,
        residual: Q,
        postings: usize,
    },
}

/// Exact cash conservation check over an account's opening balance and signed cash postings.
pub fn reconcile_cash(opening: &Q, postings: &[Q], attested: &Q) -> CashCheck {
    let mut computed = opening.clone();
    let mut i: usize = 0;
    while i < postings.len() {
        computed = computed.add(&postings[i]);
        i += 1;
    }
    let residual = computed.sub(attested);
    if residual.is_zero() {
        CashCheck::Reconciled {
            balance: computed,
            postings: postings.len(),
        }
    } else {
        CashCheck::Residual {
            computed,
            attested: attested.clone(),
            residual,
            postings: postings.len(),
        }
    }
}

/// Maximum of two exact rational numbers.
pub fn max_q(left: &Q, right: &Q) -> Q {
    if left.sub(right).is_negative() {
        right.clone()
    } else {
        left.clone()
    }
}

/// Worst-case fill fee across a slice of admissible liquidity-role schedules (e.g. maker and taker).
pub fn worst_fill_fee(schedules: &[FeeSchedule], qty: &Q, price: &Q) -> Q {
    let mut worst = Q::zero();
    let mut i: usize = 0;
    while i < schedules.len() {
        let charge = fill_fee(&schedules[i], qty, price);
        worst = max_q(&worst, &charge);
        i += 1;
    }
    worst
}

#[cfg(test)]
mod tests {
    use super::{
        accumulated_order_fee, fill_fee, reconcile_cash, worst_fill_fee, CashCheck, FeeSchedule,
    };
    use crate::num::{PosMag, PosQ, Sign, Q};

    fn ratio(numer: u64, denom: u64) -> Q {
        Q::from_u64_ratio(Sign::Pos, numer, PosMag::from_u64(denom).expect("not zero"))
    }

    fn quantum(denom: u64) -> PosQ {
        PosQ::unit_fraction(PosMag::from_u64(denom).expect("not zero"))
    }

    #[test]
    fn kalshi_quadratic_taker_fee_matches_exact_schedule() {
        let sched = FeeSchedule::Quadratic {
            rate: ratio(7, 100),
            quantum: quantum(1_000_000),
        };
        // 10 contracts at $0.50 -> 0.07 * 10 * 0.25 = 0.175
        let fee = fill_fee(&sched, &Q::from_u64(10), &ratio(50, 100));
        assert!(fee == ratio(175, 1000));
    }

    #[test]
    fn forecastex_and_cme_per_contract_fees_are_exact() {
        let fx = FeeSchedule::PerContract {
            rate: ratio(1, 100),
            quantum: quantum(100),
        };
        let cme = FeeSchedule::PerContract {
            rate: ratio(2, 100),
            quantum: quantum(100),
        };
        assert!(fill_fee(&fx, &Q::from_u64(7), &ratio(42, 100)) == ratio(7, 100));
        assert!(fill_fee(&cme, &Q::from_u64(7), &ratio(42, 100)) == ratio(14, 100));
    }

    #[test]
    fn worst_fill_fee_takes_taker_over_zero_maker() {
        let schedules = [
            FeeSchedule::Zero,
            FeeSchedule::Quadratic {
                rate: ratio(7, 100),
                quantum: quantum(1_000_000),
            },
        ];
        let worst = worst_fill_fee(&schedules, &Q::from_u64(10), &ratio(50, 100));
        assert!(worst == ratio(175, 1000));
    }

    #[test]
    fn order_accumulator_rounds_sum_once() {
        let charges = [ratio(1, 30_000), ratio(1, 30_000), ratio(1, 30_000)];
        let got = accumulated_order_fee(&charges, &quantum(10_000));
        assert!(got == ratio(1, 10_000));
    }

    #[test]
    fn cash_reconciliation_detects_exact_match_and_nonzero_residual() {
        let open = ratio(10031, 100);
        let posts = [ratio(500, 100).neg(), ratio(125, 100)];
        let expected = ratio(9656, 100);
        assert!(
            reconcile_cash(&open, &posts, &expected)
                == CashCheck::Reconciled {
                    balance: expected.clone(),
                    postings: 2
                }
        );
        let off = ratio(9655, 100);
        assert!(
            reconcile_cash(&open, &posts, &off)
                == CashCheck::Residual {
                    computed: expected,
                    attested: off,
                    residual: ratio(1, 100),
                    postings: 2
                }
        );
    }
}
