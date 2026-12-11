//! Exact fee schedules and cash conservation laws.
//!
//! Every calculation is exact over `Q` (`crate::num::Q`) with explicit rounding modes and quanta
//! (`crate::amount::Rounding`). Zero floating-point arithmetic, zero silent defaults.

use alloc::vec::Vec;

use crate::amount::Rounding;
use crate::num::{Cmp, PosQ, Sign, Q};
use crate::opt::Opt;

/// One executed fill term for exact multi-fill venue fee settlement evaluation.
#[derive(Clone, PartialEq, Eq)]
pub struct FillTerm {
    pub qty: Q,
    pub yes_price: Q,
    pub outlay_price: Q,
}

/// One execution's source-declared trade fee, sharing its order's balance-precision accumulator.
/// A maker execution uses its own declared rate, including zero when the source grants zero fees.
#[derive(Clone, PartialEq, Eq)]
pub struct AccumulatorFillTerm {
    pub fill: FillTerm,
    pub rate: Q,
    pub trade_rounding: Rounding,
    pub trade_quantum: PosQ,
}

/// One progressive notional volume tier in [`FeeSchedule::TieredNotional`].
/// `upper_notional = Opt::None` denotes the open-ended top tier.
#[derive(Clone, PartialEq, Eq)]
pub struct FeeTier {
    pub upper_notional: Opt<Q>,
    pub rate: Q,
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
    /// Per-contract fee with an explicitly per-execution minimum:
    /// `max(min_fee, round(rate * qty))`. An order- or trading-day minimum requires its native
    /// assessment group and must not be represented as a minimum charged on every execution.
    MinTicketPerContract {
        rate: Q,
        min_fee: Q,
        rounding: Rounding,
        quantum: PosQ,
    },
    /// Notional fee with an explicitly per-execution minimum:
    /// `max(min_fee, round(rate * qty * price))`.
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
            | FeeSchedule::CarryFinancing { .. } => Opt::Some { value: gross },
        },
    }
}

/// Exact arrears rebate posting: `rounding(quantum, gross_fees * rebate_rate)` (e.g. Polymarket US
/// 70% daily API taker rebate, rounded `HalfEven` to `$0.01`).
pub fn eval_rebate(gross_fees: &Q, rebate_rate: &Q, rounding: Rounding, quantum: &PosQ) -> Opt<Q> {
    if gross_fees.is_negative() || rebate_rate.is_negative() || !le_q(rebate_rate, &Q::one()) {
        return Opt::None;
    }
    Opt::Some {
        value: rounding.apply(quantum, &gross_fees.mul(rebate_rate)),
    }
}

#[derive(Clone, PartialEq, Eq)]
pub struct PriceLevelAccum {
    pub price: Q,
    pub cum_raw: Q,
    pub prev_rounded: Q,
}

pub fn find_price_accum(levels: &[PriceLevelAccum], price: &Q) -> Opt<usize> {
    let mut i: usize = 0;
    while i < levels.len() {
        if levels[i].price.sub(price).is_zero() {
            return Opt::Some { value: i };
        }
        i += 1;
    }
    Opt::None
}

pub fn step_price_accum(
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
        let next_cum = cum_raw.add(&raw);
        let per_fill = rounding.apply(quantum, &raw);
        let cap_total = rounding.apply(quantum, &next_cum);
        let room = Q::zero().max(&cap_total.sub(&cum_collected));
        let posted = per_fill.min(&room);
        cum_raw = next_cum;
        cum_collected = cum_collected.add(&posted);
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

/// Source-derived trade and balance-alignment components before any order carry or rebate:
/// 1. `trade_fee = trade_rounding(trade_quantum, raw)`,
/// 2. `aligned_outlay = ceil(balance_precision, qty * outlay_price + trade_fee)`,
/// 3. `rounding_fee = aligned_outlay - (qty * outlay_price + trade_fee)`.
///
/// The order step and order-invariant aggregate certificate both consume these same values.
pub fn accumulator_fill_components(
    term: &AccumulatorFillTerm,
    balance_precision: &PosQ,
    full_payout: &Q,
) -> Opt<(Q, Q)> {
    let fill = &term.fill;
    if fill.outlay_price.is_negative() {
        return Opt::None;
    }
    let raw = match raw_quadratic_fee(&term.rate, &fill.qty, &fill.yes_price, full_payout) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let trade_fee = term.trade_rounding.apply(&term.trade_quantum, &raw);
    let gross_outlay = fill.qty.mul(&fill.outlay_price).add(&trade_fee);
    let aligned_outlay = Rounding::Up.apply(balance_precision, &gross_outlay);
    let rounding_fee = aligned_outlay.sub(&gross_outlay);
    Opt::Some {
        value: (trade_fee, rounding_fee),
    }
}

/// Apply the source-derived fee components to the order's existing carry.
pub fn accumulator_fill_step(
    term: &AccumulatorFillTerm,
    balance_precision: &PosQ,
    full_payout: &Q,
    accumulated: &Q,
) -> Opt<(Q, Q)> {
    let (trade_fee, rounding_fee) =
        match accumulator_fill_components(term, balance_precision, full_payout) {
            Opt::None => return Opt::None,
            Opt::Some { value } => value,
        };
    let next_accumulated = accumulated.add(&rounding_fee);
    let gross_fee = trade_fee.add(&rounding_fee);
    let available_rebate = Rounding::Down.apply(balance_precision, &next_accumulated);
    let maximum_rebate = Rounding::Down.apply(balance_precision, &gross_fee);
    let rebate = available_rebate.min(&maximum_rebate);
    Opt::Some {
        value: (next_accumulated.sub(&rebate), gross_fee.sub(&rebate)),
    }
}

/// Evaluate native executions in order through one shared cash-rounding accumulator. Changing
/// trade terms or liquidity role never restarts the order's accumulated rounding balance.
pub fn eval_accumulator_fill_fees(
    fills: &[AccumulatorFillTerm],
    balance_precision: &PosQ,
    full_payout: &Q,
) -> Opt<Vec<Q>> {
    if !full_payout.is_positive() {
        return Opt::None;
    }
    let mut out: Vec<Q> = Vec::new();
    let mut accumulated = Q::zero();
    let mut i: usize = 0;
    while i < fills.len() {
        let (next_accumulated, charge) =
            match accumulator_fill_step(&fills[i], balance_precision, full_payout, &accumulated) {
                Opt::None => return Opt::None,
                Opt::Some { value } => value,
            };
        accumulated = next_accumulated;
        out.push(charge);
        i += 1;
    }
    Opt::Some { value: out }
}

/// Uniform source terms use the same per-execution recurrence as mixed-role orders.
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
    let mut terms = Vec::new();
    let mut i: usize = 0;
    while i < fills.len() {
        terms.push(AccumulatorFillTerm {
            fill: fills[i].clone(),
            rate: rate.clone(),
            trade_rounding,
            trade_quantum: trade_quantum.clone(),
        });
        i += 1;
    }
    eval_accumulator_fill_fees(&terms, balance_precision, full_payout)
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

/// Result of comparing an account's witnessed opening balance plus all cash postings in the
/// reconciliation window against the keeper's attested balance.
#[derive(Clone, PartialEq, Eq)]
pub enum CashCheck {
    /// Reconciliation window is not yet established (missing witnessed opening/complete history
    /// or missing keeper attestation). Never defaults opening to zero.
    Unestablished { attested: Opt<Q>, postings: usize },
    /// Opening balance plus every posting in the window equals the keeper's attested balance.
    Reconciled { balance: Q, postings: usize },
    /// Opening balance plus postings in the established window differs from the keeper's attested
    /// balance by `residual` (`computed - attested`).
    Residual {
        computed: Q,
        attested: Q,
        residual: Q,
        postings: usize,
    },
}

/// Exact cash conservation check over an account's witnessed opening balance and signed cash
/// postings. Returns `CashCheck::Unestablished` whenever `opening` or `attested` is absent.
pub fn reconcile_cash(opening: &Opt<Q>, postings: &[Q], attested: &Opt<Q>) -> CashCheck {
    match opening {
        Opt::None => CashCheck::Unestablished {
            attested: attested.clone(),
            postings: postings.len(),
        },
        Opt::Some { value: open } => match attested {
            Opt::None => CashCheck::Unestablished {
                attested: Opt::None,
                postings: postings.len(),
            },
            Opt::Some { value: att } => {
                let computed = open.add(&crate::conservation::sum_postings(postings));
                let residual = computed.sub(att);
                if residual.is_zero() {
                    CashCheck::Reconciled {
                        balance: computed,
                        postings: postings.len(),
                    }
                } else {
                    CashCheck::Residual {
                        computed,
                        attested: att.clone(),
                        residual,
                        postings: postings.len(),
                    }
                }
            }
        },
    }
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
pub fn worst_fill_fee(schedules: &[FeeSchedule], qty: &Q, price: &Q, full_payout: &Q) -> Opt<Q> {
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
        accumulated_order_fee, fill_fee, reconcile_cash, worst_fill_fee, CashCheck, FeeSchedule,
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
    fn cash_reconciliation_requires_established_window() {
        let open = ratio(10031, 100);
        let posts = [ratio(500, 100).neg(), ratio(125, 100)];
        let expected = ratio(9656, 100);
        assert!(
            reconcile_cash(&Opt::None, &posts, &some(expected.clone()))
                == CashCheck::Unestablished {
                    attested: some(expected.clone()),
                    postings: 2
                }
        );
        assert!(
            reconcile_cash(&some(open.clone()), &posts, &Opt::None)
                == CashCheck::Unestablished {
                    attested: Opt::None,
                    postings: 2
                }
        );
        assert!(
            reconcile_cash(&some(open.clone()), &posts, &some(expected.clone()))
                == CashCheck::Reconciled {
                    balance: expected.clone(),
                    postings: 2
                }
        );
        let off = ratio(9655, 100);
        assert!(
            reconcile_cash(&some(open), &posts, &some(off.clone()))
                == CashCheck::Residual {
                    computed: expected,
                    attested: off,
                    residual: ratio(1, 100),
                    postings: 2
                }
        );
    }
}
