//! Exact fee schedules and cash conservation laws.
//!
//! Every calculation is exact over `Q` (`crate::num::Q`) with explicit rounding modes and quanta
//! (`crate::amount::Rounding`). Zero floating-point arithmetic, zero silent defaults.

use alloc::vec::Vec;

use crate::amount::Rounding;
use crate::num::{Cmp, Mag, PosMag, PosQ, Sign, Q};
use crate::opt::Opt;

/// One executed fill term for exact multi-fill venue fee settlement evaluation.
#[derive(Clone, PartialEq, Eq)]
pub struct FillTerm {
    pub qty: Q,
    pub yes_price: Q,
    pub outlay_price: Q,
}

/// One progressive notional volume tier in [`FeeSchedule::TieredNotional`].
/// `upper_notional = Opt::None` denotes the open-ended top tier.
#[derive(Clone, PartialEq, Eq)]
pub struct FeeTier {
    pub upper_notional: Opt<Q>,
    pub rate: Q,
}

/// Optional outer rounding applied after summing components of [`FeeSchedule::Composite`].
#[derive(Clone, PartialEq, Eq)]
pub struct FeeRounding {
    pub rounding: Rounding,
    pub quantum: PosQ,
}

/// One non-recursive elementary fee component inside [`FeeSchedule::Composite`].
#[derive(Clone, PartialEq, Eq)]
pub enum FeeComponent {
    Zero,
    PerContract {
        rate: Q,
        rounding: Rounding,
        quantum: PosQ,
    },
    Notional {
        rate: Q,
        rounding: Rounding,
        quantum: PosQ,
    },
    Quadratic {
        rate: Q,
        rounding: Rounding,
        quantum: PosQ,
    },
    FlatTicket {
        fee: Q,
    },
    MinTicketPerContract {
        rate: Q,
        min_fee: Q,
        rounding: Rounding,
        quantum: PosQ,
    },
    MinTicketNotional {
        rate: Q,
        min_fee: Q,
        rounding: Rounding,
        quantum: PosQ,
    },
    TieredNotional {
        tiers: Vec<FeeTier>,
        rounding: Rounding,
        quantum: PosQ,
    },
    CarryFinancing {
        rate_per_period: Q,
        periods: Q,
        rounding: Rounding,
        quantum: PosQ,
    },
}

/// Open-universe declarative fee, ticket, gas, tier, and financing schedule governing fills.
#[derive(Clone, PartialEq, Eq)]
pub enum FeeSchedule {
    /// Zero fee (maker tiers, public reads).
    Zero,
    /// Fixed per-contract fee `rate * qty`, rounded by `rounding` to `quantum`
    /// (e.g. ForecastEx $0.01/ct, CME EC $0.02/ct).
    PerContract {
        rate: Q,
        rounding: Rounding,
        quantum: PosQ,
    },
    /// Notional ad-valorem fee `rate * qty * price`, rounded by `rounding` to `quantum`
    /// (e.g. Coinbase spot/derivatives bps fee).
    Notional {
        rate: Q,
        rounding: Rounding,
        quantum: PosQ,
    },
    /// Quadratic binary-contract fee `rate * qty * price * (full_payout - price) / full_payout`,
    /// rounded per fill by `rounding` to `quantum`.
    Quadratic {
        rate: Q,
        rounding: Rounding,
        quantum: PosQ,
    },
    /// Order-level cumulative quadratic fee law (Polymarket US straight schedule):
    /// `raw = rate * qty * price * (full_payout - price) / full_payout`, rounded via `rounding`
    /// (`HalfEven` to `$0.01`) with cumulative order cap `<= rounding(quantum, sum raw_i)` and
    /// optional arrears `rebate_rate` (e.g. `7/10` daily API taker rebate; gross is reserved at
    /// execution, net is `gross * (1 - rebate_rate)`).
    QuadraticCumulative {
        rate: Q,
        rounding: Rounding,
        quantum: PosQ,
        rebate_rate: Q,
    },
    /// Order-level fee-accumulator quadratic law (Kalshi schedule):
    /// `trade_fee = ceil(trade_quantum, raw)` (`$0.000001`), cash change aligned to
    /// `balance_precision` (`$0.0001` direct member or `$0.01` FCM), with per-order rounding-fee
    /// accumulator rebating whole `balance_precision` increments across fills.
    QuadraticAccumulator {
        rate: Q,
        trade_quantum: PosQ,
        balance_precision: PosQ,
    },
    /// Fixed non-convex per-order ticket, gas, or settlement-rail fee (charged whenever `qty > 0`).
    FlatTicket { fee: Q },
    /// Per-contract fee with an order/fill minimum ticket floor: `max(min_fee, round(rate * qty))`
    /// (e.g. brokerage options commissions such as IBKR OPRA `$0.65/ct`, min `$1.00`).
    MinTicketPerContract {
        rate: Q,
        min_fee: Q,
        rounding: Rounding,
        quantum: PosQ,
    },
    /// Notional fee with an order/fill minimum ticket floor: `max(min_fee, round(rate * qty * price))`.
    MinTicketNotional {
        rate: Q,
        min_fee: Q,
        rounding: Rounding,
        quantum: PosQ,
    },
    /// Dynamic volume-tiered notional fee: selects the first tier whose `upper_notional` covers
    /// `qty * price` (or the open-ended top tier), computing `round(tier.rate * qty * price)`.
    TieredNotional {
        tiers: Vec<FeeTier>,
        rounding: Rounding,
        quantum: PosQ,
    },
    /// Financing, borrow, or perpetual funding accrual over `periods` intervals:
    /// `round(rate_per_period * periods * qty * price)`.
    CarryFinancing {
        rate_per_period: Q,
        periods: Q,
        rounding: Rounding,
        quantum: PosQ,
    },
    /// Additive multi-component fee schedule (e.g. cost-plus broker notional commission +
    /// per-contract exchange fee + per-contract clearing fee + regulatory fee): evaluates each
    /// component independently, sums them, and optionally rounds the sum by `rounding`.
    Composite {
        parts: Vec<FeeComponent>,
        rounding: Opt<FeeRounding>,
    },
}

fn le_q(a: &Q, b: &Q) -> bool {
    match a.compare(b) {
        Cmp::Less | Cmp::Equal => true,
        Cmp::Greater => false,
    }
}

fn positive_size(q: &Q) -> Opt<PosQ> {
    match q {
        Q::Zero => Opt::None,
        Q::Of { sign, size } => match sign {
            Sign::Pos => Opt::Some {
                value: size.clone(),
            },
            Sign::Neg => Opt::None,
        },
    }
}

/// Exact raw (unrounded) quadratic fee `rate * qty * price * (full_payout - price) / full_payout`.
/// Returns `Opt::None` unless `0 <= rate <= 1`, `qty >= 0`, `full_payout > 0`, and
/// `0 <= price <= full_payout`.
pub fn raw_quadratic_fee(rate: &Q, qty: &Q, price: &Q, full_payout: &Q) -> Opt<Q> {
    if rate.is_negative() || !le_q(rate, &Q::one()) {
        return Opt::None;
    }
    if qty.is_negative() || price.is_negative() || !le_q(price, full_payout) {
        return Opt::None;
    }
    match positive_size(full_payout) {
        Opt::None => Opt::None,
        Opt::Some { value: fp } => {
            let complement = full_payout.sub(price);
            let numer = rate.mul(qty).mul(price).mul(&complement);
            Opt::Some {
                value: numer.over(Sign::Pos, &fp),
            }
        }
    }
}

/// What rounding a fill's fee to `quantum` can take from its raw amount: nothing when it
/// rounds up, half a quantum to the nearest, a whole quantum down.
fn rounding_allowance(rounding: &Rounding, quantum: &PosQ) -> Q {
    match rounding {
        Rounding::Up => Q::zero(),
        Rounding::HalfUp | Rounding::HalfEven => quantum
            .to_q()
            .over(Sign::Pos, &PosQ::whole(PosMag::one().plus(&Mag::one()))),
        Rounding::Down => quantum.to_q(),
    }
}

/// `raw` less `allowance`, held at zero where `raw` is a charge: a charge rounds to no less
/// than nothing, and a rebate keeps its sign.
fn floored_rate(raw: &Q, allowance: &Q) -> Q {
    if raw.is_negative() {
        return raw.sub(allowance);
    }
    raw.sub(allowance).max(&Q::zero())
}

/// Per-unit fee floor for one elementary [`FeeComponent`].
pub fn component_fee_floor_per_unit(part: &FeeComponent, price: &Q, full_payout: &Q) -> Opt<Q> {
    match part {
        FeeComponent::Zero | FeeComponent::FlatTicket { .. } => Opt::Some { value: Q::zero() },
        FeeComponent::PerContract {
            rate,
            rounding,
            quantum,
        }
        | FeeComponent::MinTicketPerContract {
            rate,
            rounding,
            quantum,
            ..
        } => Opt::Some {
            value: floored_rate(rate, &rounding_allowance(rounding, quantum)),
        },
        FeeComponent::Notional {
            rate,
            rounding,
            quantum,
        }
        | FeeComponent::MinTicketNotional {
            rate,
            rounding,
            quantum,
            ..
        } => Opt::Some {
            value: floored_rate(&rate.mul(price), &rounding_allowance(rounding, quantum)),
        },
        FeeComponent::Quadratic {
            rate,
            rounding,
            quantum,
        } => match raw_quadratic_fee(rate, &Q::one(), price, full_payout) {
            Opt::Some { value } => Opt::Some {
                value: floored_rate(&value, &rounding_allowance(rounding, quantum)),
            },
            Opt::None => Opt::None,
        },
        FeeComponent::TieredNotional {
            tiers,
            rounding,
            quantum,
        } => {
            if tiers.is_empty() {
                return Opt::None;
            }
            let mut least = tiers[0].rate.clone();
            let mut i = 1usize;
            while i < tiers.len() {
                if !le_q(&least, &tiers[i].rate) {
                    least = tiers[i].rate.clone();
                }
                i += 1;
            }
            Opt::Some {
                value: floored_rate(&least.mul(price), &rounding_allowance(rounding, quantum)),
            }
        }
        FeeComponent::CarryFinancing {
            rate_per_period,
            periods,
            rounding,
            quantum,
        } => Opt::Some {
            value: floored_rate(
                &rate_per_period.mul(periods).mul(price),
                &rounding_allowance(rounding, quantum),
            ),
        },
    }
}

/// The least fee per unit of quantity that any fill of at least one unit at `price` can be
/// charged under `schedule`: the unrounded rate, less what rounding a fill can take from it;
/// fixed tickets and minimums add nothing per unit; a tiered schedule at its lowest tier. A
/// candidate priced at this floor is never shown dead by a fee no fill would charge. `None`
/// where the schedule or price is malformed.
pub fn fee_floor_per_unit(schedule: &FeeSchedule, price: &Q, full_payout: &Q) -> Opt<Q> {
    match schedule {
        FeeSchedule::Zero => Opt::Some { value: Q::zero() },
        FeeSchedule::FlatTicket { .. } => Opt::Some { value: Q::zero() },
        FeeSchedule::PerContract {
            rate,
            rounding,
            quantum,
        }
        | FeeSchedule::MinTicketPerContract {
            rate,
            rounding,
            quantum,
            ..
        } => Opt::Some {
            value: floored_rate(rate, &rounding_allowance(rounding, quantum)),
        },
        FeeSchedule::Notional {
            rate,
            rounding,
            quantum,
        }
        | FeeSchedule::MinTicketNotional {
            rate,
            rounding,
            quantum,
            ..
        } => Opt::Some {
            value: floored_rate(&rate.mul(price), &rounding_allowance(rounding, quantum)),
        },
        FeeSchedule::Quadratic {
            rate,
            rounding,
            quantum,
        } => match raw_quadratic_fee(rate, &Q::one(), price, full_payout) {
            Opt::Some { value } => Opt::Some {
                value: floored_rate(&value, &rounding_allowance(rounding, quantum)),
            },
            Opt::None => Opt::None,
        },
        FeeSchedule::QuadraticCumulative {
            rate,
            rounding,
            quantum,
            rebate_rate,
        } => {
            if rebate_rate.is_negative() || !le_q(rebate_rate, &Q::one()) {
                return Opt::None;
            }
            match raw_quadratic_fee(rate, &Q::one(), price, full_payout) {
                Opt::Some { value } => Opt::Some {
                    value: floored_rate(
                        &value.mul(&Q::one().sub(rebate_rate)),
                        &rounding_allowance(rounding, quantum),
                    ),
                },
                Opt::None => Opt::None,
            }
        }
        FeeSchedule::QuadraticAccumulator { rate, .. } => {
            raw_quadratic_fee(rate, &Q::one(), price, full_payout)
        }
        FeeSchedule::TieredNotional {
            tiers,
            rounding,
            quantum,
        } => {
            if tiers.is_empty() {
                return Opt::None;
            }
            let mut least = tiers[0].rate.clone();
            let mut i = 1usize;
            while i < tiers.len() {
                if !le_q(&least, &tiers[i].rate) {
                    least = tiers[i].rate.clone();
                }
                i += 1;
            }
            Opt::Some {
                value: floored_rate(&least.mul(price), &rounding_allowance(rounding, quantum)),
            }
        }
        FeeSchedule::CarryFinancing {
            rate_per_period,
            periods,
            rounding,
            quantum,
        } => Opt::Some {
            value: floored_rate(
                &rate_per_period.mul(periods).mul(price),
                &rounding_allowance(rounding, quantum),
            ),
        },
        FeeSchedule::Composite { parts, rounding } => {
            if parts.is_empty() {
                return Opt::None;
            }
            let mut total = Q::zero();
            let mut i: usize = 0;
            while i < parts.len() {
                match component_fee_floor_per_unit(&parts[i], price, full_payout) {
                    Opt::None => return Opt::None,
                    Opt::Some { value } => total = total.add(&value),
                }
                i += 1;
            }
            match rounding {
                Opt::None => Opt::Some { value: total },
                Opt::Some { value: fr } => Opt::Some {
                    value: floored_rate(&total, &rounding_allowance(&fr.rounding, &fr.quantum)),
                },
            }
        }
    }
}

fn pick_first_rate(cur: Opt<Q>, cond: bool, rate: &Q) -> Opt<Q> {
    match cur {
        Opt::Some { value } => Opt::Some { value },
        Opt::None => {
            if cond {
                Opt::Some {
                    value: rate.clone(),
                }
            } else {
                Opt::None
            }
        }
    }
}

fn next_upper(prev: Q, upper: &Opt<Q>) -> Q {
    match upper {
        Opt::Some { value } => value.clone(),
        Opt::None => prev,
    }
}

fn tiered_rate_for_notional(tiers: &[FeeTier], notional: &Q) -> Opt<Q> {
    if tiers.is_empty() {
        return Opt::None;
    }
    let mut prev_upper = Q::zero();
    let mut selected: Opt<Q> = Opt::None;
    let mut i: usize = 0;
    while i < tiers.len() {
        let t = &tiers[i];
        if t.rate.is_negative() {
            return Opt::None;
        }
        match &t.upper_notional {
            Opt::Some { value: up } => {
                if !le_q(&prev_upper, up) || !up.is_positive() {
                    return Opt::None;
                }
                selected = pick_first_rate(selected, le_q(notional, up), &t.rate);
            }
            Opt::None => {
                if i + 1 != tiers.len() {
                    return Opt::None;
                }
                selected = pick_first_rate(selected, true, &t.rate);
            }
        }
        prev_upper = next_upper(prev_upper, &t.upper_notional);
        i += 1;
    }
    selected
}

/// Maximum rate across all tiers in a validated `TieredNotional` schedule (used for conservative
/// upper-bound fee reserves).
pub fn max_tiered_rate(tiers: &[FeeTier]) -> Opt<Q> {
    if tiers.is_empty() {
        return Opt::None;
    }
    let mut prev_upper = Q::zero();
    let mut best = Q::zero();
    let mut i: usize = 0;
    while i < tiers.len() {
        let t = &tiers[i];
        if t.rate.is_negative() {
            return Opt::None;
        }
        match &t.upper_notional {
            Opt::Some { value: up } => {
                if !le_q(&prev_upper, up) || !up.is_positive() {
                    return Opt::None;
                }
            }
            Opt::None => {
                if i + 1 != tiers.len() {
                    return Opt::None;
                }
            }
        }
        prev_upper = next_upper(prev_upper, &t.upper_notional);
        best = best.max(&t.rate);
        i += 1;
    }
    Opt::Some { value: best }
}

/// Exact charge on a single fill of `qty` at `price` for one elementary [`FeeComponent`].
pub fn component_fill_fee(part: &FeeComponent, qty: &Q, price: &Q, full_payout: &Q) -> Opt<Q> {
    if qty.is_negative() || !full_payout.is_positive() {
        return Opt::None;
    }
    match part {
        FeeComponent::Zero => Opt::Some { value: Q::zero() },
        FeeComponent::PerContract {
            rate,
            rounding,
            quantum,
        } => {
            if rate.is_negative() {
                return Opt::None;
            }
            let raw = rate.mul(qty);
            Opt::Some {
                value: rounding.apply(quantum, &raw),
            }
        }
        FeeComponent::Notional {
            rate,
            rounding,
            quantum,
        } => {
            if rate.is_negative() || price.is_negative() {
                return Opt::None;
            }
            let raw = rate.mul(qty).mul(price);
            Opt::Some {
                value: rounding.apply(quantum, &raw),
            }
        }
        FeeComponent::Quadratic {
            rate,
            rounding,
            quantum,
        } => match raw_quadratic_fee(rate, qty, price, full_payout) {
            Opt::None => Opt::None,
            Opt::Some { value: raw } => Opt::Some {
                value: rounding.apply(quantum, &raw),
            },
        },
        FeeComponent::FlatTicket { fee } => {
            if fee.is_negative() {
                return Opt::None;
            }
            if qty.is_zero() {
                Opt::Some { value: Q::zero() }
            } else {
                Opt::Some { value: fee.clone() }
            }
        }
        FeeComponent::MinTicketPerContract {
            rate,
            min_fee,
            rounding,
            quantum,
        } => {
            if rate.is_negative() || min_fee.is_negative() {
                return Opt::None;
            }
            if qty.is_zero() {
                return Opt::Some { value: Q::zero() };
            }
            let rounded = rounding.apply(quantum, &rate.mul(qty));
            Opt::Some {
                value: rounded.max(min_fee),
            }
        }
        FeeComponent::MinTicketNotional {
            rate,
            min_fee,
            rounding,
            quantum,
        } => {
            if rate.is_negative() || min_fee.is_negative() || price.is_negative() {
                return Opt::None;
            }
            if qty.is_zero() {
                return Opt::Some { value: Q::zero() };
            }
            let rounded = rounding.apply(quantum, &rate.mul(qty).mul(price));
            Opt::Some {
                value: rounded.max(min_fee),
            }
        }
        FeeComponent::TieredNotional {
            tiers,
            rounding,
            quantum,
        } => {
            if price.is_negative() {
                return Opt::None;
            }
            let notional = qty.mul(price);
            match tiered_rate_for_notional(tiers, &notional) {
                Opt::None => Opt::None,
                Opt::Some { value: rate } => Opt::Some {
                    value: rounding.apply(quantum, &rate.mul(&notional)),
                },
            }
        }
        FeeComponent::CarryFinancing {
            rate_per_period,
            periods,
            rounding,
            quantum,
        } => {
            if rate_per_period.is_negative() || periods.is_negative() || price.is_negative() {
                return Opt::None;
            }
            let raw = rate_per_period.mul(periods).mul(qty).mul(price);
            Opt::Some {
                value: rounding.apply(quantum, &raw),
            }
        }
    }
}

/// Exact charge on a single fill of `qty` contracts at price `price` under `schedule` for a
/// contract with `full_payout > 0`. Returns `Opt::None` when any schedule or domain precondition
/// fails (negative quantity, negative rate, `rate > 1` on quadratic, out-of-range price, or
/// non-positive `full_payout`).
pub fn fill_fee(schedule: &FeeSchedule, qty: &Q, price: &Q, full_payout: &Q) -> Opt<Q> {
    if qty.is_negative() || !full_payout.is_positive() {
        return Opt::None;
    }
    match schedule {
        FeeSchedule::Zero => Opt::Some { value: Q::zero() },
        FeeSchedule::PerContract {
            rate,
            rounding,
            quantum,
        } => {
            if rate.is_negative() {
                return Opt::None;
            }
            let raw = rate.mul(qty);
            Opt::Some {
                value: rounding.apply(quantum, &raw),
            }
        }
        FeeSchedule::Notional {
            rate,
            rounding,
            quantum,
        } => {
            if rate.is_negative() || price.is_negative() {
                return Opt::None;
            }
            let raw = rate.mul(qty).mul(price);
            Opt::Some {
                value: rounding.apply(quantum, &raw),
            }
        }
        FeeSchedule::Quadratic {
            rate,
            rounding,
            quantum,
        } => match raw_quadratic_fee(rate, qty, price, full_payout) {
            Opt::None => Opt::None,
            Opt::Some { value: raw } => Opt::Some {
                value: rounding.apply(quantum, &raw),
            },
        },
        FeeSchedule::QuadraticCumulative {
            rate,
            rounding,
            quantum,
            rebate_rate,
        } => {
            if rebate_rate.is_negative() || !le_q(rebate_rate, &Q::one()) {
                return Opt::None;
            }
            match raw_quadratic_fee(rate, qty, price, full_payout) {
                Opt::None => Opt::None,
                Opt::Some { value: raw } => Opt::Some {
                    value: rounding.apply(quantum, &raw),
                },
            }
        }
        FeeSchedule::QuadraticAccumulator {
            rate,
            trade_quantum,
            balance_precision,
        } => match raw_quadratic_fee(rate, qty, price, full_payout) {
            Opt::None => Opt::None,
            Opt::Some { value: raw } => {
                let trade_fee = Rounding::Up.apply(trade_quantum, &raw);
                Opt::Some {
                    value: Rounding::Up.apply(balance_precision, &trade_fee),
                }
            }
        },
        FeeSchedule::FlatTicket { fee } => {
            if fee.is_negative() {
                return Opt::None;
            }
            if qty.is_zero() {
                Opt::Some { value: Q::zero() }
            } else {
                Opt::Some { value: fee.clone() }
            }
        }
        FeeSchedule::MinTicketPerContract {
            rate,
            min_fee,
            rounding,
            quantum,
        } => {
            if rate.is_negative() || min_fee.is_negative() {
                return Opt::None;
            }
            if qty.is_zero() {
                return Opt::Some { value: Q::zero() };
            }
            let rounded = rounding.apply(quantum, &rate.mul(qty));
            Opt::Some {
                value: rounded.max(min_fee),
            }
        }
        FeeSchedule::MinTicketNotional {
            rate,
            min_fee,
            rounding,
            quantum,
        } => {
            if rate.is_negative() || min_fee.is_negative() || price.is_negative() {
                return Opt::None;
            }
            if qty.is_zero() {
                return Opt::Some { value: Q::zero() };
            }
            let rounded = rounding.apply(quantum, &rate.mul(qty).mul(price));
            Opt::Some {
                value: rounded.max(min_fee),
            }
        }
        FeeSchedule::TieredNotional {
            tiers,
            rounding,
            quantum,
        } => {
            if price.is_negative() {
                return Opt::None;
            }
            let notional = qty.mul(price);
            match tiered_rate_for_notional(tiers, &notional) {
                Opt::None => Opt::None,
                Opt::Some { value: rate } => Opt::Some {
                    value: rounding.apply(quantum, &rate.mul(&notional)),
                },
            }
        }
        FeeSchedule::CarryFinancing {
            rate_per_period,
            periods,
            rounding,
            quantum,
        } => {
            if rate_per_period.is_negative() || periods.is_negative() || price.is_negative() {
                return Opt::None;
            }
            let raw = rate_per_period.mul(periods).mul(qty).mul(price);
            Opt::Some {
                value: rounding.apply(quantum, &raw),
            }
        }
        FeeSchedule::Composite { parts, rounding } => {
            if parts.is_empty() {
                return Opt::None;
            }
            let mut total = Q::zero();
            let mut i: usize = 0;
            while i < parts.len() {
                match component_fill_fee(&parts[i], qty, price, full_payout) {
                    Opt::None => return Opt::None,
                    Opt::Some { value } => total = total.add(&value),
                }
                i += 1;
            }
            match rounding {
                Opt::None => Opt::Some { value: total },
                Opt::Some { value: fr } => Opt::Some {
                    value: fr.rounding.apply(&fr.quantum, &total),
                },
            }
        }
    }
}

/// Net economic fee on a single fill after any published arrears rebate (e.g. Polymarket US
/// 70% daily API taker rebate). Pre-trade cash reserves still use gross [`fill_fee`] /
/// `binary_order_debit` because arrears rebates settle the next day.
pub fn net_fill_fee(schedule: &FeeSchedule, qty: &Q, price: &Q, full_payout: &Q) -> Opt<Q> {
    match fill_fee(schedule, qty, price, full_payout) {
        Opt::None => Opt::None,
        Opt::Some { value: gross } => match schedule {
            FeeSchedule::QuadraticCumulative { rebate_rate, .. } => {
                let keep = Q::one().sub(rebate_rate);
                Opt::Some {
                    value: gross.mul(&keep),
                }
            }
            FeeSchedule::Zero
            | FeeSchedule::PerContract { .. }
            | FeeSchedule::Notional { .. }
            | FeeSchedule::Quadratic { .. }
            | FeeSchedule::QuadraticAccumulator { .. }
            | FeeSchedule::FlatTicket { .. }
            | FeeSchedule::MinTicketPerContract { .. }
            | FeeSchedule::MinTicketNotional { .. }
            | FeeSchedule::TieredNotional { .. }
            | FeeSchedule::CarryFinancing { .. }
            | FeeSchedule::Composite { .. } => Opt::Some { value: gross },
        },
    }
}

/// Exact arrears rebate posting: `rounding(quantum, gross_fees * rebate_rate)` (e.g. Polymarket US
/// 70% daily API taker rebate, rounded `HalfEven` to `$0.01`).
pub fn eval_rebate(
    gross_fees: &Q,
    rebate_rate: &Q,
    rounding: Rounding,
    quantum: &PosQ,
) -> Opt<Q> {
    if gross_fees.is_negative() || rebate_rate.is_negative() || !le_q(rebate_rate, &Q::one()) {
        return Opt::None;
    }
    Opt::Some {
        value: rounding.apply(quantum, &gross_fees.mul(rebate_rate)),
    }
}

struct PriceLevelAccum {
    price: Q,
    cum_raw: Q,
    prev_rounded: Q,
}

fn find_price_accum(levels: &[PriceLevelAccum], price: &Q) -> Opt<usize> {
    let mut i: usize = 0;
    while i < levels.len() {
        if levels[i].price.sub(price).is_zero() {
            return Opt::Some { value: i };
        }
        i += 1;
    }
    Opt::None
}

fn step_price_accum(
    levels: &mut Vec<PriceLevelAccum>,
    price: &Q,
    raw: Q,
    rounding: Rounding,
    quantum: &PosQ,
) -> Q {
    match find_price_accum(levels, price) {
        Opt::Some { value: idx } => {
            let next_raw = levels[idx].cum_raw.add(&raw);
            let now_rounded = rounding.apply(quantum, &next_raw);
            let delta = now_rounded.sub(&levels[idx].prev_rounded);
            levels[idx].cum_raw = next_raw;
            levels[idx].prev_rounded = now_rounded;
            delta
        }
        Opt::None => {
            let now_rounded = rounding.apply(quantum, &raw);
            levels.push(PriceLevelAccum {
                price: price.clone(),
                cum_raw: raw,
                prev_rounded: now_rounded.clone(),
            });
            now_rounded
        }
    }
}

fn eval_cumulative_per_price_fees(
    rate: &Q,
    rounding: Rounding,
    quantum: &PosQ,
    fills: &[FillTerm],
    full_payout: &Q,
) -> Opt<Vec<Q>> {
    let mut out: Vec<Q> = Vec::new();
    let mut levels: Vec<PriceLevelAccum> = Vec::new();
    let mut cum_raw = Q::zero();
    let mut cum_collected = Q::zero();
    let mut i: usize = 0;
    while i < fills.len() {
        let f = &fills[i];
        let raw = match raw_quadratic_fee(rate, &f.qty, &f.yes_price, full_payout) {
            Opt::None => return Opt::None,
            Opt::Some { value } => value,
        };
        let next_cum = cum_raw.add(&raw);
        let delta = step_price_accum(&mut levels, &f.yes_price, raw, rounding, quantum);
        let cap_total = rounding.apply(quantum, &next_cum);
        let room = Q::zero().max(&cap_total.sub(&cum_collected));
        let posted = delta.min(&room);
        cum_raw = next_cum;
        cum_collected = cum_collected.add(&posted);
        out.push(posted);
        i += 1;
    }
    Opt::Some { value: out }
}

/// One balance update for a published order-wide cap. A role change
/// changes the raw fee, never the accumulated charge or rounding room.
pub fn cumulative_step(
    cum_raw: &Q,
    collected: &Q,
    raw: &Q,
    rounding: Rounding,
    quantum: &PosQ,
) -> (Q, Q, Q) {
    let next = cum_raw.add(raw);
    let per_fill = rounding.apply(quantum, raw);
    let cap = rounding.apply(quantum, &next);
    let room = Q::zero().max(&cap.sub(collected));
    let posted = per_fill.min(&room);
    (next, collected.add(&posted), posted)
}

fn eval_cumulative_capped_fees(
    rate: &Q,
    rounding: Rounding,
    quantum: &PosQ,
    fills: &[FillTerm],
    full_payout: &Q,
) -> Opt<Vec<Q>> {
    let mut out: Vec<Q> = Vec::new();
    let mut cum_raw = Q::zero();
    let mut cum_collected = Q::zero();
    let mut i: usize = 0;
    while i < fills.len() {
        let f = &fills[i];
        let raw = match raw_quadratic_fee(rate, &f.qty, &f.yes_price, full_payout) {
            Opt::None => return Opt::None,
            Opt::Some { value } => value,
        };
        let (next_cum, next_collected, posted) =
            cumulative_step(&cum_raw, &cum_collected, &raw, rounding, quantum);
        cum_raw = next_cum;
        cum_collected = next_collected;
        out.push(posted);
        i += 1;
    }
    Opt::Some { value: out }
}

/// Exact per-fill quadratic fee evaluation under an order-level cumulative-cap fold parameterized
/// strictly by venue-declared data (`rate`, `rounding`, `quantum`, `per_price_level_accum`):
/// - When `per_price_level_accum == false` (literal per-fill cap): each fill posts
///   `min(rounding(quantum, raw_i), max(0, rounding(quantum, sum raw) - cum_collected))`.
/// - When `per_price_level_accum == true` (per-price accumulation under the global order cap):
///   fills at the same price accumulate `raw` (preserving per-price `cum_raw`/`prev_rounded`)
///   and post `min(delta_price, max(0, rounding(quantum, sum raw) - cum_collected))`, guaranteeing
///   the published global cumulative prefix cap `cum_collected <= rounding(quantum, cum_raw)` at
///   every prefix.
pub fn eval_cumulative_cap_order_fees(
    rate: &Q,
    rounding: Rounding,
    quantum: &PosQ,
    per_price_level_accum: bool,
    fills: &[FillTerm],
    full_payout: &Q,
) -> Opt<Vec<Q>> {
    if rate.is_negative() || !le_q(rate, &Q::one()) || !full_payout.is_positive() {
        return Opt::None;
    }
    if per_price_level_accum {
        eval_cumulative_per_price_fees(rate, rounding, quantum, fills, full_payout)
    } else {
        eval_cumulative_capped_fees(rate, rounding, quantum, fills, full_payout)
    }
}

/// One fill, after its own role's trade rounding. Return the order-wide
/// carry and this fill's signed charge together.
pub fn accumulator_step(
    accum: &Q,
    fill: &FillTerm,
    trade_fee: &Q,
    balance_precision: &PosQ,
) -> (Q, Q) {
    let gross_outlay = fill.qty.mul(&fill.outlay_price).add(trade_fee);
    let aligned_outlay = Rounding::Up.apply(balance_precision, &gross_outlay);
    let rounding_fee = aligned_outlay.sub(&gross_outlay);
    let next_accum = accum.add(&rounding_fee);
    let gross_fee = trade_fee.add(&rounding_fee);
    let avail_rebate = Rounding::Down.apply(balance_precision, &next_accum);
    let max_rebate = Rounding::Down.apply(balance_precision, &gross_fee);
    let rebate = avail_rebate.min(&max_rebate);
    (next_accum.sub(&rebate), gross_fee.sub(&rebate))
}

/// Exact per-fill quadratic fee evaluation under an order-level balance-precision fee accumulator
/// parameterized strictly by venue-declared data (`rate`, `trade_rounding`, `trade_quantum`,
/// `balance_precision`):
/// 1. `trade_fee = trade_rounding(trade_quantum, raw)`,
/// 2. `aligned_outlay = ceil(balance_precision, qty * outlay_price + trade_fee)`,
/// 3. `rounding_fee = aligned_outlay - (qty * outlay_price + trade_fee)`,
/// 4. `accum += rounding_fee`,
/// 5. `rebate = min(floor_precision(accum), floor_precision(trade_fee + rounding_fee))`,
///    `accum -= rebate`, `net_fee = trade_fee + rounding_fee - rebate`.
pub fn eval_accumulator_order_fees(
    rate: &Q,
    trade_rounding: Rounding,
    trade_quantum: &PosQ,
    balance_precision: &PosQ,
    fills: &[FillTerm],
    full_payout: &Q,
) -> Opt<Vec<Q>> {
    if rate.is_negative() || !le_q(rate, &Q::one()) || !full_payout.is_positive() {
        return Opt::None;
    }
    let mut out: Vec<Q> = Vec::new();
    let mut accum = Q::zero();
    let mut i: usize = 0;
    while i < fills.len() {
        let f = &fills[i];
        if f.outlay_price.is_negative() {
            return Opt::None;
        }
        let raw = match raw_quadratic_fee(rate, &f.qty, &f.yes_price, full_payout) {
            Opt::None => return Opt::None,
            Opt::Some { value } => value,
        };
        let trade_fee = trade_rounding.apply(trade_quantum, &raw);
        let (next, charge) = accumulator_step(&accum, f, &trade_fee, balance_precision);
        accum = next;
        out.push(charge);
        i += 1;
    }
    Opt::Some { value: out }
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

fn merge_worst(acc: Opt<Q>, next: Opt<Q>, first: bool) -> Opt<Q> {
    match next {
        Opt::None => Opt::None,
        Opt::Some { value: charge } => {
            if first {
                Opt::Some { value: charge }
            } else {
                match acc {
                    Opt::None => Opt::None,
                    Opt::Some { value: cur } => Opt::Some {
                        value: cur.max(&charge),
                    },
                }
            }
        }
    }
}

/// Worst-case fill fee across a non-empty slice of admissible liquidity-role schedules (e.g. maker
/// and taker). Returns `Opt::None` when `schedules` is empty ("unsaid is not zero") or when any
/// schedule violates its domain preconditions.
pub fn worst_fill_fee(
    schedules: &[FeeSchedule],
    qty: &Q,
    price: &Q,
    full_payout: &Q,
) -> Opt<Q> {
    if schedules.is_empty() {
        return Opt::None;
    }
    let mut worst = Opt::Some { value: Q::zero() };
    let mut i: usize = 0;
    while i < schedules.len() {
        let charge = fill_fee(&schedules[i], qty, price, full_payout);
        worst = merge_worst(worst, charge, i == 0);
        i += 1;
    }
    worst
}

#[cfg(test)]
mod tests {
    use super::{
        accumulated_order_fee, fill_fee, worst_fill_fee, FeeComponent, FeeRounding, FeeSchedule,
    };
    use crate::amount::Rounding;
    use crate::num::{PosMag, PosQ, Sign, Q};
    use crate::opt::Opt;

    fn ratio(numer: u64, denom: u64) -> Q {
        Q::from_u64_ratio(Sign::Pos, numer, PosMag::from_u64(denom).expect("not zero"))
    }

    fn quantum(denom: u64) -> PosQ {
        PosQ::unit_fraction(PosMag::from_u64(denom).expect("not zero"))
    }

    fn some(value: Q) -> Opt<Q> {
        Opt::Some { value }
    }

    #[test]
    fn kalshi_quadratic_taker_fee_matches_exact_schedule() {
        let sched = FeeSchedule::Quadratic {
            rate: ratio(7, 100),
            rounding: Rounding::Up,
            quantum: quantum(1_000_000),
        };
        // 10 contracts at $0.50 on $1 payout -> 0.07 * 10 * 0.25 = 0.175
        let fee = fill_fee(&sched, &Q::from_u64(10), &ratio(50, 100), &Q::one());
        assert!(fee == some(ratio(175, 1000)));
        // Dimensional scaling: $10 full payout at $5 -> 0.07 * 10 * 5 * 5 / 10 = 1.75
        let scaled = fill_fee(&sched, &Q::from_u64(10), &Q::from_u64(5), &Q::from_u64(10));
        assert!(scaled == some(ratio(175, 100)));
    }

    #[test]
    fn forecastex_cme_and_coinbase_fees_are_exact() {
        let fx = FeeSchedule::PerContract {
            rate: ratio(1, 100),
            rounding: Rounding::Up,
            quantum: quantum(100),
        };
        let cme = FeeSchedule::PerContract {
            rate: ratio(2, 100),
            rounding: Rounding::Up,
            quantum: quantum(100),
        };
        let cb = FeeSchedule::Notional {
            rate: ratio(6, 1000),
            rounding: Rounding::Up,
            quantum: quantum(1_000_000),
        };
        assert!(fill_fee(&fx, &Q::from_u64(7), &ratio(42, 100), &Q::one()) == some(ratio(7, 100)));
        assert!(
            fill_fee(&cme, &Q::from_u64(7), &ratio(42, 100), &Q::one()) == some(ratio(14, 100))
        );
        // 2 units at $100 * 60 bps = $1.20
        assert!(
            fill_fee(&cb, &Q::from_u64(2), &Q::from_u64(100), &Q::from_u64(1000))
                == some(ratio(120, 100))
        );
    }

    #[test]
    fn worst_fill_fee_refuses_empty_and_invalid_schedules() {
        let empty: [FeeSchedule; 0] = [];
        assert!(worst_fill_fee(&empty, &Q::from_u64(10), &ratio(50, 100), &Q::one()) == Opt::None);
        let schedules = [
            FeeSchedule::Zero,
            FeeSchedule::Quadratic {
                rate: ratio(7, 100),
                rounding: Rounding::Up,
                quantum: quantum(1_000_000),
            },
        ];
        assert!(
            worst_fill_fee(&schedules, &Q::from_u64(10), &ratio(50, 100), &Q::one())
                == some(ratio(175, 1000))
        );
        // Out-of-range price > full_payout rejected
        assert!(
            worst_fill_fee(&schedules, &Q::from_u64(10), &ratio(101, 100), &Q::one()) == Opt::None
        );
        // rate > 1 rejected on quadratic
        let bad_rate = [FeeSchedule::Quadratic {
            rate: ratio(101, 100),
            rounding: Rounding::Up,
            quantum: quantum(100),
        }];
        assert!(
            worst_fill_fee(&bad_rate, &Q::from_u64(1), &ratio(50, 100), &Q::one()) == Opt::None
        );
    }

    #[test]
    fn order_accumulator_rounds_sum_once() {
        let charges = [ratio(1, 30_000), ratio(1, 30_000), ratio(1, 30_000)];
        let got = accumulated_order_fee(&charges, &quantum(10_000));
        assert!(got == ratio(1, 10_000));
    }

    #[test]
    fn pmus_per_price_evaluator_enforces_global_cumulative_cap_and_matches_archival_orders() {
        use super::{eval_cumulative_cap_order_fees, FillTerm};
        let rate = ratio(695, 10_000);
        let cent = quantum(100);
        // Constructed two-price control: 0.30 @ $0.45 + 0.30 @ $0.44
        // Raw fees = 0.005160375 + 0.005137440 = 0.010297815 -> HalfEven($0.01) = $0.01.
        // Uncapped per-price would post [$0.01, $0.01] ($0.2870 > $0.2854 bound);
        // globally capped per-price MUST post [$0.01, $0.00] ($0.2770 <= $0.2854).
        let two_price = [
            FillTerm {
                qty: ratio(30, 100),
                yes_price: ratio(45, 100),
                outlay_price: ratio(45, 100),
            },
            FillTerm {
                qty: ratio(30, 100),
                yes_price: ratio(44, 100),
                outlay_price: ratio(44, 100),
            },
        ];
        let Opt::Some { value: fees } = eval_cumulative_cap_order_fees(
            &rate,
            Rounding::HalfEven,
            &cent,
            true,
            &two_price,
            &Q::one(),
        ) else {
            panic!("expected fees");
        };
        assert!(fees.len() == 2);
        assert!(fees[0] == ratio(1, 100));
        assert!(fees[1] == Q::zero());

        // Real PMUS archival multi-fill orders that distinguish per-price vs literal per-fill:
        // E3KDFGY015P1: 5 @ 0.61 + 5 @ 0.61 -> [$0.08, $0.09] (total $0.17)
        let e3kdf = [
            FillTerm {
                qty: Q::from_u64(5),
                yes_price: ratio(61, 100),
                outlay_price: ratio(61, 100),
            },
            FillTerm {
                qty: Q::from_u64(5),
                yes_price: ratio(61, 100),
                outlay_price: ratio(61, 100),
            },
        ];
        let Opt::Some { value: f_e3kdf } = eval_cumulative_cap_order_fees(
            &rate,
            Rounding::HalfEven,
            &cent,
            true,
            &e3kdf,
            &Q::one(),
        ) else {
            panic!("expected E3KDFGY015P1 fees");
        };
        assert!(f_e3kdf == alloc::vec![ratio(8, 100), ratio(9, 100)]);

        // E3HJ6Z3G15P9: 13 @ 0.62, 2 @ 0.62, 7 @ 0.63 -> [$0.21, $0.04, $0.11] (total $0.36)
        let e3hj6 = [
            FillTerm {
                qty: Q::from_u64(13),
                yes_price: ratio(62, 100),
                outlay_price: ratio(62, 100),
            },
            FillTerm {
                qty: Q::from_u64(2),
                yes_price: ratio(62, 100),
                outlay_price: ratio(62, 100),
            },
            FillTerm {
                qty: Q::from_u64(7),
                yes_price: ratio(63, 100),
                outlay_price: ratio(63, 100),
            },
        ];
        let Opt::Some { value: f_e3hj6 } = eval_cumulative_cap_order_fees(
            &rate,
            Rounding::HalfEven,
            &cent,
            true,
            &e3hj6,
            &Q::one(),
        ) else {
            panic!("expected E3HJ6Z3G15P9 fees");
        };
        assert!(f_e3hj6 == alloc::vec![ratio(21, 100), ratio(4, 100), ratio(11, 100)]);
    }

    #[test]
    fn composite_fee_sums_components_with_per_contract_and_notional_units_and_enforces_bounds() {
        use crate::funding::{spot_fill_fee, spot_reserve, OrderSpec};
        use crate::schema::Side;

        let cent = quantum(100);
        let bp = quantum(10_000);
        // Cost-plus futures schedule: 0.1% notional + $0.10/ct venue + $0.01/ct clearing.
        let parts = alloc::vec![
            FeeComponent::Notional {
                rate: ratio(1, 1_000),
                rounding: Rounding::Up,
                quantum: bp.clone(),
            },
            FeeComponent::PerContract {
                rate: ratio(10, 100),
                rounding: Rounding::Up,
                quantum: cent.clone(),
            },
            FeeComponent::PerContract {
                rate: ratio(1, 100),
                rounding: Rounding::Up,
                quantum: cent.clone(),
            },
        ];
        let unrounded = FeeSchedule::Composite {
            parts: parts.clone(),
            rounding: Opt::None,
        };
        let rounded_half_even = FeeSchedule::Composite {
            parts: parts.clone(),
            rounding: Opt::Some {
                value: FeeRounding {
                    rounding: Rounding::HalfEven,
                    quantum: cent.clone(),
                },
            },
        };

        // 1 contract, contract_size=10000, price=$0.00321 ($32.10 notional):
        // $0.0321 + $0.10 + $0.01 = $0.1421 (exact), $0.14 (HalfEven $0.01).
        let units = Q::from_u64(10_000);
        let price = ratio(321, 100_000);
        let Opt::Some { value: f_exact } =
            spot_fill_fee(&unrounded, &Q::one(), &units, &price)
        else {
            panic!("unrounded composite spot_fill_fee");
        };
        assert!(f_exact == ratio(1421, 10_000));

        let Opt::Some { value: f_rounded } =
            spot_fill_fee(&rounded_half_even, &Q::one(), &units, &price)
        else {
            panic!("rounded composite spot_fill_fee");
        };
        assert!(f_rounded == ratio(14, 100));

        // 3 contracts: 3*$32.10*0.001 = $0.0963 + $0.30 + $0.03 = $0.4263 -> $0.43 HalfEven.
        let Opt::Some { value: f3 } =
            spot_fill_fee(&rounded_half_even, &Q::from_u64(3), &units, &price)
        else {
            panic!("3-contract composite spot_fill_fee");
        };
        assert!(f3 == ratio(43, 100));

        // Adversarial 1: empty parts refused everywhere.
        let empty = FeeSchedule::Composite {
            parts: alloc::vec![],
            rounding: Opt::None,
        };
        assert!(matches!(
            spot_fill_fee(&empty, &Q::one(), &units, &price),
            Opt::None
        ));
        assert!(matches!(
            fill_fee(&empty, &Q::one(), &price, &Q::one()),
            Opt::None
        ));

        // Adversarial 2: netted sell with combined notional slope > 1 (0.6 + 0.6 = 1.2) and no
        // max_fill_price MUST be refused by spot_reserve!
        let bad_sell = FeeSchedule::Composite {
            parts: alloc::vec![
                FeeComponent::Notional {
                    rate: ratio(6, 10),
                    rounding: Rounding::Up,
                    quantum: cent.clone(),
                },
                FeeComponent::Notional {
                    rate: ratio(6, 10),
                    rounding: Rounding::Up,
                    quantum: cent.clone(),
                },
            ],
            rounding: Opt::None,
        };
        let sell_order = OrderSpec {
            side: Side::Sell,
            quantity: Q::one(),
            limit: ratio(10, 1),
            least_fill: quantum(1),
            price_tick: cent.clone(),
        };
        assert!(matches!(
            spot_reserve(&sell_order, &Q::one(), &[bad_sell], &cent, &Opt::None, true),
            Opt::None
        ));

        // Positive netted sell with combined slope <= 1 (0.001) admits cleanly.
        assert!(matches!(
            spot_reserve(
                &sell_order,
                &Q::one(),
                &[rounded_half_even],
                &cent,
                &Opt::None,
                true
            ),
            Opt::Some { .. }
        ));
    }
}
