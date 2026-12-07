//! Exact prefix-closed funding and worst-prefix fee reservation (`World/Query.lean::Funded`,
//! `World/Amount.lean`, `rows/world.json`, `audit_prelive_gate.py`).
//!
//! Covers every connected venue's exact mathematical fee law and partial-fill / two-pass worst
//! prefix reservation without venue enums: schedules enter strictly as parameter structs.
//! 100% `#![no_std]`, zero floats, zero signed integers, Charon/Aeneas-extractable.

use crate::amount::{Quantum, Rounding};
use crate::fees::{per_contract_fee, quadratic_exact_fee};
use crate::num::{Cmp, Q};

/// Exact worst-prefix Kalshi quadratic fee upper bound across EVERY admissible `0.01`-contract
/// fractional-fill partition under direct-member microdollar (`$0.000001`) per-fill accumulation
/// plus balance-alignment quantum (`$0.0001`).
///
/// For `n_max = ceil(100 * qty)` fractional fills, each fill incurs `< $0.000001` rounding excess,
/// so `sum_i ceil_microdollar(raw_i) <= raw_total + n_max * $0.000001`. Rounding UP `raw_total +
/// n_max * $0.000001` to `quantum` dominates both single-fill and every admissible fractional-fill
/// debit prefix (closing `sierra-prelive-0f4e914.md` §4's `$0.9749` vs `$0.9750` control on
/// `2 ct @ $0.47` with `M = 0.07`).
fn kalshi_fractional_partition_upper(exact_total: &Q, qty: &Q, quantum: &Quantum) -> Q {
    if !exact_total.is_positive() {
        return Q::zero();
    }
    let hundred = Q::from_u64(100);
    let max_fills = Rounding::Up.apply(&Quantum::one(), &qty.mul(&hundred));
    let microdollar = Q::one().div_or(&Q::from_u64(1_000_000), &Q::one());
    let partition_excess = max_fills.mul(&microdollar);
    let single_fee = Rounding::Up.apply(quantum, exact_total);
    let part_fee = Rounding::Up.apply(quantum, &exact_total.add(&partition_excess));
    single_fee.max(&part_fee)
}

/// Economic side of a binary/contract order (`Buy` = long YES / outlay `P`, `Sell` = short YES /
/// outlay `1 - P`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Side {
    Buy,
    Sell,
}

/// Parameterized mathematical fee law for worst-prefix funding calculation.
#[derive(Clone, PartialEq, Eq)]
pub enum FeeSchedule {
    /// Zero fee (e.g., PMUS straight maker, Kalshi maker with `M = 0`).
    Zero,
    /// Single-pass quadratic fee `coeff * C * P * (1 - P)` rounded UP to `quantum`
    /// (e.g., Kalshi taker `0.07 * M`, Kalshi maker `0.0175 * M`, `$0.0001` quantum).
    QuadraticRoundUp { coeff: Q, quantum: Quantum },
    /// Two-pass quadratic fee where initial pass-0 assesses `pass0_coeff` and pass-1 adjusts to
    /// `pass1_coeff` (e.g., Kalshi `KXMVE` RFQ quoter: pass-0 `0.07`, pass-1 `0.035`). Worst
    /// prefix reserve equals `max(pass0, pass1)`.
    TwoPassQuadraticRoundUp {
        pass0_coeff: Q,
        pass1_coeff: Q,
        quantum: Quantum,
    },
    /// Capped banker's rounding (`HalfEven` to `quantum`) on `coeff * C * P * (1 - P)`
    /// (e.g., PMUS straight taker `0.0695`, combo maker `0.03`, `$0.01` quantum). Worst partial-fill
    /// partition bound: `max(single, round_up(quantum, 2 * exact))`.
    QuadraticCappedBankers { coeff: Q, quantum: Quantum },
    /// Combo taker fee `C * P * (linear_coeff * (1 - P) + quartic_coeff * (1 - P)^4)` with
    /// capped banker's rounding to `quantum` (PMUS combo taker `0.0695` + `0.06`).
    ComboTakerCappedBankers {
        linear_coeff: Q,
        quartic_coeff: Q,
        quantum: Quantum,
    },
    /// Flat per-contract fee `rate * C` rounded by `(mode, quantum)` (ForecastEx `$0.01/ct`,
    /// CME EC `$0.02/ct`).
    LinearPerContract {
        rate: Q,
        mode: Rounding,
        quantum: Quantum,
    },
}

/// Exact single-fill fee and worst-prefix cash reservation for one order.
#[derive(Clone, PartialEq, Eq)]
pub struct FeeReserve {
    pub expected_fee: Q,
    pub worst_prefix_fee: Q,
}

/// Compute exact expected fee and conservative worst-prefix fee reserve for `(schedule, price, qty)`.
pub fn fee_and_worst_prefix(schedule: &FeeSchedule, price: &Q, qty: &Q) -> FeeReserve {
    match schedule {
        FeeSchedule::Zero => FeeReserve {
            expected_fee: Q::zero(),
            worst_prefix_fee: Q::zero(),
        },
        FeeSchedule::QuadraticRoundUp { coeff, quantum } => {
            let exact = quadratic_exact_fee(coeff, price, qty);
            let fee = Rounding::Up.apply(quantum, &exact);
            let worst = kalshi_fractional_partition_upper(&exact, qty, quantum);
            FeeReserve {
                expected_fee: fee,
                worst_prefix_fee: worst,
            }
        }
        FeeSchedule::TwoPassQuadraticRoundUp {
            pass0_coeff,
            pass1_coeff,
            quantum,
        } => {
            let e0 = quadratic_exact_fee(pass0_coeff, price, qty);
            let e1 = quadratic_exact_fee(pass1_coeff, price, qty);
            let pass1 = Rounding::Up.apply(quantum, &e1);
            let worst0 = kalshi_fractional_partition_upper(&e0, qty, quantum);
            let worst1 = kalshi_fractional_partition_upper(&e1, qty, quantum);
            let worst = worst0.max(&worst1);
            FeeReserve {
                expected_fee: pass1,
                worst_prefix_fee: worst,
            }
        }
        FeeSchedule::QuadraticCappedBankers { coeff, quantum } => {
            let exact = quadratic_exact_fee(coeff, price, qty);
            let single = Rounding::HalfEven.apply(quantum, &exact);
            let twice = exact.mul(&Q::from_u64(2));
            let part_bound = Rounding::Up.apply(quantum, &twice);
            let worst = single.max(&part_bound);
            FeeReserve {
                expected_fee: single,
                worst_prefix_fee: worst,
            }
        }
        FeeSchedule::ComboTakerCappedBankers {
            linear_coeff,
            quartic_coeff,
            quantum,
        } => {
            let omp = Q::one().sub(price);
            let omp2 = omp.mul(&omp);
            let omp4 = omp2.mul(&omp2);
            let term1 = linear_coeff.mul(&omp);
            let term2 = quartic_coeff.mul(&omp4);
            let exact = qty.mul(price).mul(&term1.add(&term2));
            let single = Rounding::HalfEven.apply(quantum, &exact);
            let twice = exact.mul(&Q::from_u64(2));
            let part_bound = Rounding::Up.apply(quantum, &twice);
            let worst = single.max(&part_bound);
            FeeReserve {
                expected_fee: single,
                worst_prefix_fee: worst,
            }
        }
        FeeSchedule::LinearPerContract {
            rate,
            mode,
            quantum,
        } => {
            let fee = per_contract_fee(rate, qty, *mode, quantum);
            FeeReserve {
                expected_fee: fee.clone(),
                worst_prefix_fee: fee,
            }
        }
    }
}

/// Exact collateral outlay per contract for a binary `$1.00`-payout contract.
pub fn unit_outlay(side: Side, limit_price: &Q) -> Q {
    match side {
        Side::Buy => limit_price.clone(),
        Side::Sell => Q::one().sub(limit_price),
    }
}

/// One funding check step in a multi-leg execution sequence.
#[derive(Clone, PartialEq, Eq)]
pub struct FundingStep {
    pub buy_only_venue: bool,
    pub side: Side,
    pub limit_price: Q,
    pub qty: Q,
    pub schedule: FeeSchedule,
}

/// Positive MECE result of checking prefix-closed funding for one order or leg.
#[derive(Clone, PartialEq, Eq)]
#[allow(clippy::large_enum_variant)]
pub enum PrefixFundingVerdict {
    Funded {
        next_free_cash: Q,
        act_notional: Q,
        expected_fee: Q,
        worst_prefix_fee: Q,
        act_worst_loss: Q,
    },
    RefusedBuyOnlyVenue,
    RefusedInvalidPrice,
    RefusedNonPositiveQty,
    RefusedPrefixCashDeficit {
        shortfall: Q,
    },
}

fn q_le(a: &Q, b: &Q) -> bool {
    match a.compare(b) {
        Cmp::Less | Cmp::Equal => true,
        Cmp::Greater => false,
    }
}

/// Verify that `free_cash` strictly covers the worst reachable prefix (`notional + worst_prefix_fee`)
/// of `step`, enforcing buy-only venue admissibility (`ForecastEx`, `CME EC`) and price/quantity
/// domain bounds (`0 < limit_price < 1`, `qty > 0`).
pub fn check_prefix_funded(free_cash: &Q, step: &FundingStep) -> PrefixFundingVerdict {
    if step.buy_only_venue && step.side == Side::Sell {
        return PrefixFundingVerdict::RefusedBuyOnlyVenue;
    }
    if !step.limit_price.is_positive() || !matches!(step.limit_price.compare(&Q::one()), Cmp::Less)
    {
        return PrefixFundingVerdict::RefusedInvalidPrice;
    }
    if !step.qty.is_positive() {
        return PrefixFundingVerdict::RefusedNonPositiveQty;
    }

    let uo = unit_outlay(step.side, &step.limit_price);
    let notional = step.qty.mul(&uo);
    let fees = fee_and_worst_prefix(&step.schedule, &step.limit_price, &step.qty);
    let worst_loss = notional.add(&fees.worst_prefix_fee);

    if !q_le(&worst_loss, free_cash) {
        return PrefixFundingVerdict::RefusedPrefixCashDeficit {
            shortfall: worst_loss.sub(free_cash),
        };
    }

    let next_free_cash = free_cash.sub(&worst_loss);
    PrefixFundingVerdict::Funded {
        next_free_cash,
        act_notional: notional,
        expected_fee: fees.expected_fee,
        worst_prefix_fee: fees.worst_prefix_fee,
        act_worst_loss: worst_loss,
    }
}

/// Positive MECE result of checking an ordered multi-leg sequence for prefix-closed funding.
#[derive(Clone, PartialEq, Eq)]
pub enum SequenceFundingVerdict {
    FundedSequence {
        final_free_cash: Q,
        total_notional: Q,
        total_worst_loss: Q,
    },
    RefusedAtLeg {
        leg_index: u64,
        verdict: PrefixFundingVerdict,
    },
}

/// Verify prefix-closed funding across EVERY intermediate prefix of `steps`.
pub fn check_sequence_prefix_funded(
    initial_free_cash: &Q,
    steps: &[FundingStep],
) -> SequenceFundingVerdict {
    let mut cur_cash = initial_free_cash.clone();
    let mut total_notional = Q::zero();
    let mut total_worst_loss = Q::zero();
    let mut i: usize = 0;
    let mut leg_index: u64 = 0;
    while i < steps.len() {
        match check_prefix_funded(&cur_cash, &steps[i]) {
            PrefixFundingVerdict::Funded {
                next_free_cash,
                act_notional,
                act_worst_loss,
                ..
            } => {
                cur_cash = next_free_cash;
                total_notional = total_notional.add(&act_notional);
                total_worst_loss = total_worst_loss.add(&act_worst_loss);
            }
            refusal @ (PrefixFundingVerdict::RefusedBuyOnlyVenue
            | PrefixFundingVerdict::RefusedInvalidPrice
            | PrefixFundingVerdict::RefusedNonPositiveQty
            | PrefixFundingVerdict::RefusedPrefixCashDeficit { .. }) => {
                return SequenceFundingVerdict::RefusedAtLeg {
                    leg_index,
                    verdict: refusal,
                };
            }
        }
        i += 1;
        leg_index += 1;
    }
    SequenceFundingVerdict::FundedSequence {
        final_free_cash: cur_cash,
        total_notional,
        total_worst_loss,
    }
}
