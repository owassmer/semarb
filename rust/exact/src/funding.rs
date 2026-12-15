//! What an account can fund and what loss room an authorization bound leaves.
//!
//! The debit an order may cause is bounded by Lean's `KeeperPostingLaw`
//! (`lean/SemArb/World/Amount.lean`, section 6). A fill of `q` contracts at unit outlay `u` posts
//! `ceil_align(q * u + charge)`, the charge being the venue's fee on the fill as its terms round
//! it. Every partition of an order of `N` least fills into fills posts at most `N` times one least
//! fill's debit (`partition_debit_sum_le`).
//!
//! Under price improvement (`p' <= limit` for Buy, `p' >= limit` for Sell):
//! - Whenever `least_fill * price_tick` is a whole multiple of `fee_quantum` (`hgrid`), Lean's
//!   `buy_fillAlignedDebit_mono_on_grid` / `sell_fillAlignedDebit_anti_on_grid` proves the exact
//!   debit at `limit` bounds every price-improving fill.
//! - Whenever `hgrid` does NOT hold (e.g. PMUS `$0.001` tick with `$0.01` fee quantum), the
//!   universal grid-free Lipschitz bound `q * u(p') + ceil_Q(raw(p')) <= q * u(limit) + raw(limit) + Q`
//!   holds for all `0 <= rate <= 1`, covering every price-improving fill and every multi-fill
//!   partition without grid assumptions.
//!
//! The law enforces every Lean precondition positively: non-empty schedules, `Rounding::Up`,
//! `0 <= limit <= full_payout`, `full_payout > 0`, and non-negative reserves, debits, and losses.

use crate::amount::Rounding;
use crate::certificate::{RejectReason, Verdict};
use crate::conservation::{funded_binary_claim, long_claim, ClaimPosition};
use crate::fees::{max_tiered_rate, raw_quadratic_fee, FeeComponent, FeeSchedule};
use crate::num::{Cmp, Part, PosQ, Sign, Q};
use crate::opt::Opt;
use crate::schema::Side;

mod spot;
pub mod transfer;
pub use spot::{
    spot_exchange, spot_fill_fee, spot_loss, spot_partition, spot_reserve, SpotExchange, SpotPartition,
    SpotReserve,
};

/// A nonnegative cash award bought outright has no subsequent funding
/// liability. Its premium trades in quote points per contract, and every
/// permissible partial fill must be covered at the same quote multiplier.
/// An opening sale requires a different collateral or inventory proof.
pub fn paid_award_debit(
    order: &OrderSpec,
    multiplier: &Q,
    schedules: &[FeeSchedule],
    grid: &PosQ,
) -> Opt<Q> {
    match order.side {
        Side::Sell => Opt::None,
        Side::Buy => match spot_reserve(order, multiplier, schedules, grid, &Opt::None, false) {
            Opt::Some { value } => Opt::Some { value: value.quote },
            Opt::None => Opt::None,
        },
    }
}

/// Terms of a funded cash acquisition. A complementary sale acquires
/// the opposite right for the remaining collateral. A premium paid in
/// points acquires one award per lot, regardless of the point value.
#[derive(Clone, PartialEq, Eq)]
pub enum AwardFunding {
    Complement { full: Q },
    Premium { multiplier: Q },
}

impl AwardFunding {
    pub fn position(&self, side: Side, quantity: &Q) -> Verdict<ClaimPosition> {
        match self {
            Self::Complement { full } => funded_binary_claim(side, quantity, full),
            Self::Premium { multiplier } => {
                if !multiplier.is_positive() || side == Side::Sell {
                    return Verdict::Rejected {
                        reason: RejectReason::InvalidBasis,
                    };
                }
                long_claim(quantity)
            }
        }
    }

    pub fn outlay(&self, side: Side, price: &Q) -> Opt<Q> {
        match self {
            Self::Complement { full } => binary_unit_outlay(side, price, full),
            Self::Premium { multiplier } => {
                if !multiplier.is_positive() || price.is_negative() || side == Side::Sell {
                    return Opt::None;
                }
                Opt::Some { value: price.mul(multiplier) }
            }
        }
    }

    pub fn debit(&self, order: &OrderSpec, schedules: &[FeeSchedule], grid: &PosQ) -> Opt<Q> {
        match self {
            Self::Complement { full } => binary_order_debit(order, full, schedules, grid),
            Self::Premium { multiplier } => paid_award_debit(order, multiplier, schedules, grid),
        }
    }
}

/// Parameters of an order relevant to worst-case funding admission.
#[derive(Clone, PartialEq, Eq)]
pub struct OrderSpec {
    pub side: Side,
    pub quantity: Q,
    pub limit: Q,
    pub least_fill: PosQ,
    pub price_tick: PosQ,
}

/// Native principal used to size a bilateral maker order. The issuer may
/// state a fixed quantity, a cap on the counterparty's spend, or a cash
/// notional divided by the price on the listing's own axis.
#[derive(Clone, PartialEq, Eq)]
pub enum QuoteSize {
    Contracts { quantity: Q },
    SpendCap { cash: Q },
    LimitNotional { cash: Q },
}

/// A bid pays for one polarity of a binary claim. The counterparty pays
/// the complement. A target stated inclusive of nonnegative counterparty
/// fees cannot buy more than the principal-only target. Round up once on
/// the execution grid for the reservation, never for a realized fill.
pub fn quote_order(
    side: Side,
    bid: &Q,
    stated: &QuoteSize,
    payout: &Q,
    least_fill: &PosQ,
    price_tick: &PosQ,
) -> Opt<OrderSpec> {
    if !bid.is_positive() {
        return Opt::None;
    }
    let complement = payout.sub(bid);
    let Q::Of { sign: Sign::Pos, size } = &complement else {
        return Opt::None;
    };
    let limit = match side {
        Side::Buy => bid.clone(),
        Side::Sell => complement.clone(),
    };
    let contracts = match stated {
        QuoteSize::Contracts { quantity } => quantity.clone(),
        QuoteSize::SpendCap { cash } => Rounding::Up.apply(least_fill, &cash.over(Sign::Pos, size)),
        QuoteSize::LimitNotional { cash } => {
            let Q::Of { sign: Sign::Pos, size: price } = &limit else {
                return Opt::None;
            };
            Rounding::Down.apply(least_fill, &cash.over(Sign::Pos, price))
        }
    };
    if !contracts.is_positive()
        || !matches!(Rounding::Up.apply(least_fill, &contracts).compare(&contracts), Cmp::Equal)
    {
        return Opt::None;
    }
    Opt::Some {
        value: OrderSpec {
            side,
            quantity: contracts,
            limit,
            least_fill: least_fill.clone(),
            price_tick: price_tick.clone(),
        },
    }
}

/// Bounds on a submitted order. A legal order may trade in smaller
/// partial fills, so these cannot be folded into the execution lot.
#[derive(Clone, PartialEq, Eq)]
pub struct SizeLimits {
    pub base_minimum: Q,
    pub quote_minimum: Q,
    pub base_maximum: Opt<Q>,
    pub quote_maximum: Opt<Q>,
}

/// Inclusive endpoints in counts of least fills. Empty iff first > last.
#[derive(Clone, PartialEq, Eq)]
pub struct LotRange {
    pub first: Q,
    pub last: Q,
}

impl LotRange {
    pub fn count(&self) -> Q {
        self.last.sub(&self.first).add(&Q::one()).max(&Q::zero())
    }

    pub fn contains(&self, lots: &Q) -> bool {
        le_q(&self.first, lots) && le_q(lots, &self.last) && on_whole(lots.floored().part)
    }
}

impl SizeLimits {
    pub fn quote_allowed(&self, quote: &Q) -> bool {
        let within = match &self.quote_maximum {
            Opt::Some { value } => le_q(quote, value),
            Opt::None => true,
        };
        quote.is_positive() && within && le_q(&self.quote_minimum, quote)
    }
}

fn cap_lots(lots: &Q, max: &Opt<Q>, unit: &PosQ) -> Q {
    match max {
        Opt::None => lots.clone(),
        Opt::Some { value } => lots.min(&value.over(Sign::Pos, unit)),
    }
}

/// Base size and depth are in the same native order quantity as the
/// lot. Only the quote notional includes the contract multiplier.
pub fn order_lots(
    sizes: &SizeLimits,
    lot: &PosQ,
    units: &PosQ,
    limit: &PosQ,
    depth: &Q,
) -> LotRange {
    let quote = lot.times(units).times(limit);
    let first = Q::one()
        .max(&sizes.base_minimum.over(Sign::Pos, lot))
        .max(&sizes.quote_minimum.over(Sign::Pos, &quote));
    let lots = depth.over(Sign::Pos, lot);
    let available = cap_lots(&lots, &sizes.base_maximum, lot);
    let last = cap_lots(&available, &sizes.quote_maximum, &quote);
    LotRange {
        first: Rounding::Up.apply(&PosQ::one(), &first),
        last: Rounding::Down.apply(&PosQ::one(), &last),
    }
}

/// Exact worst-case cash debit and worst-case loss derived inside `#![no_std]` `exact::funding`.
#[derive(Clone, PartialEq, Eq)]
pub struct OrderBounds {
    pub worst_debit: Q,
    pub worst_loss: Q,
}

/// Positive typed reason why a funding admission input was invalid (zero `Unshown` variants).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum FundingInvalid {
    /// The account lacks a complete, consistent conservation proof.
    ConservationRefused,
    BalanceMissing,
    ReserveMissing,
    ReserveNegative,
    DebitMissing,
    DebitNegative,
}

/// Whether an account can fund an act (positive MECE verdict; zero pipeline-ignorance `Unshown`).
#[derive(Clone, PartialEq, Eq)]
pub enum Funded {
    /// The balance covers every reserve and the act's debit, with this left over.
    Admits { left: Q },
    /// It does not: the act's debit and the reserves exceed the balance by this much.
    Short { by: Q },
    /// The admission request itself was malformed or lacked a valid balance/reserve/debit input.
    Invalid { reason: FundingInvalid },
}

fn both(left: bool, right: bool) -> bool {
    if left {
        right
    } else {
        false
    }
}

fn le_q(a: &Q, b: &Q) -> bool {
    match a.compare(b) {
        Cmp::Less | Cmp::Equal => true,
        Cmp::Greater => false,
    }
}

/// Whether a number stands on a whole number.
fn on_whole(part: Part) -> bool {
    match part {
        Part::Whole => true,
        Part::UnderHalf | Part::Half | Part::OverHalf => false,
    }
}

fn is_round_up(rounding: Rounding) -> bool {
    match rounding {
        Rounding::Up => true,
        Rounding::Down | Rounding::HalfUp | Rounding::HalfEven => false,
    }
}

/// The count, where it is whole and not negative.
fn whole_count(whole: bool, negative: bool, count: Q) -> Opt<Q> {
    if both(whole, !negative) {
        Opt::Some { value: count }
    } else {
        Opt::None
    }
}

/// How many least fills make a quantity, where it is a whole number of them and not negative.
pub fn least_fills(qty: &Q, least_fill: &PosQ) -> Opt<Q> {
    let count = qty.over(Sign::Pos, least_fill);
    let whole = on_whole(count.floored().part);
    let negative = count.is_negative();
    whole_count(whole, negative, count)
}

/// What one fill posts: its quantity at its unit outlay, and the charge its terms put on it,
/// rounded up to the account's balance grid. `KeeperPostingLaw.fillAlignedDebit`.
pub fn fill_debit(qty: &Q, outlay: &Q, charge: &Q, grid: &PosQ) -> Q {
    Rounding::Up.apply(grid, &qty.mul(outlay).add(charge))
}

/// The most an order may post however it fills: the number of its least fills times what one
/// least fill posts at the order's limit. `KeeperPostingLaw.worstPartitionDebit`. Shown only where
/// the order's quantity is a whole number of least fills and `least_fill_debit >= 0`.
pub fn worst_debit(qty: &Q, least_fill: &PosQ, least_fill_debit: &Q) -> Opt<Q> {
    if least_fill_debit.is_negative() {
        return Opt::None;
    }
    match least_fills(qty, least_fill) {
        Opt::None => Opt::None,
        Opt::Some { value } => Opt::Some {
            value: value.mul(least_fill_debit),
        },
    }
}

/// What one least fill posts: its principal draw and its fee charge, rounded up to the account's
/// balance grid.
pub fn least_fill_debit(drawn: &Q, charge: &Q, grid: &PosQ) -> Q {
    Rounding::Up.apply(grid, &drawn.add(charge))
}

/// Unit principal outlay of a binary contract whose full collateral is `full_payout > 0`:
/// `limit` on a buy and `full_payout - limit` on a sell. Returns `Opt::None` if `full_payout <= 0`
/// or `limit` lies outside `[0, full_payout]`.
pub fn binary_unit_outlay(side: Side, limit: &Q, full_payout: &Q) -> Opt<Q> {
    if !full_payout.is_positive() || limit.is_negative() || !le_q(limit, full_payout) {
        return Opt::None;
    }
    let outlay = match side {
        Side::Buy => limit.clone(),
        Side::Sell => full_payout.sub(limit),
    };
    Opt::Some { value: outlay }
}

/// Whether `order.limit` stands on `price_tick` AND `least_fill * price_tick` is a whole multiple
/// of `fee_quantum` (`hgrid` in Lean: guarantees `q * |p - p'| = k * fee_quantum` for all on-tick
/// price-improving fills `p'`).
fn on_fee_grid(limit: &Q, least_fill: &PosQ, price_tick: &PosQ, fee_quantum: &PosQ) -> bool {
    let limit_on_tick = on_whole(limit.over(Sign::Pos, price_tick).floored().part);
    let step = least_fill.to_q().mul(&price_tick.to_q());
    let ratio = step.over(Sign::Pos, fee_quantum);
    both(limit_on_tick, on_whole(ratio.floored().part))
}

/// Grid-aware fee charge upper bound for a Lipschitz fee (`0 <= rate <= 1`):
/// uses exact `Rounding::Up` ONLY when `order.limit` is on `price_tick` AND `least_fill *
/// price_tick` divides `quantum` (`hgrid` in Lean), and the proved grid-free Lipschitz bound
/// `raw + quantum` otherwise (never under-reserving off-tick orders under price improvement).
fn lipschitz_charge(
    limit: &Q,
    raw: &Q,
    least_fill: &PosQ,
    price_tick: &PosQ,
    quantum: &PosQ,
) -> Q {
    if on_fee_grid(limit, least_fill, price_tick, quantum) {
        Rounding::Up.apply(quantum, raw)
    } else {
        raw.add(&quantum.to_q())
    }
}

fn merge_debit(acc: Opt<Q>, next: Opt<Q>, first: bool) -> Opt<Q> {
    match next {
        Opt::None => Opt::None,
        Opt::Some { value } => {
            if first {
                Opt::Some { value }
            } else {
                match acc {
                    Opt::None => Opt::None,
                    Opt::Some { value: cur } => Opt::Some {
                        value: cur.max(&value),
                    },
                }
            }
        }
    }
}

/// Upper bound on one least fill's balance-aligned debit across all price-improving fills under
/// one `FeeSchedule`. Returns `Opt::None` whenever a Lean subadditivity or Lipschitz precondition
/// fails (non-`Rounding::Up`, negative rate, `rate > 1` on quadratic/sell-notional, invalid price).
fn schedule_atomic_debit(
    schedule: &FeeSchedule,
    order: &OrderSpec,
    unit_outlay: &Q,
    full_payout: &Q,
    grid: &PosQ,
) -> Opt<Q> {
    let least_q = order.least_fill.to_q();
    let drawn = least_q.mul(unit_outlay);
    match schedule {
        FeeSchedule::Zero => Opt::Some {
            value: Rounding::Up.apply(grid, &drawn),
        },
        FeeSchedule::PerContract {
            rate,
            rounding,
            quantum,
        } => {
            if rate.is_negative() || !is_round_up(*rounding) {
                return Opt::None;
            }
            let charge = Rounding::Up.apply(quantum, &rate.mul(&least_q));
            Opt::Some {
                value: least_fill_debit(&drawn, &charge, grid),
            }
        }
        FeeSchedule::Notional {
            rate,
            rounding,
            quantum,
        } => {
            if rate.is_negative() || !is_round_up(*rounding) {
                return Opt::None;
            }
            let raw = rate.mul(&least_q).mul(&order.limit);
            let charge = match order.side {
                // Buy price improvement p' <= limit decreases both principal and notional fee.
                Side::Buy => Rounding::Up.apply(quantum, &raw),
                // Sell price improvement p' >= limit increases notional fee by rate*q*(p'-p);
                // Lipschitz requires rate <= 1.
                Side::Sell => {
                    if !le_q(rate, &Q::one()) {
                        return Opt::None;
                    }
                    lipschitz_charge(
                        &order.limit,
                        &raw,
                        &order.least_fill,
                        &order.price_tick,
                        quantum,
                    )
                }
            };
            Opt::Some {
                value: least_fill_debit(&drawn, &charge, grid),
            }
        }
        FeeSchedule::Quadratic {
            rate,
            rounding,
            quantum,
        } => {
            if !is_round_up(*rounding) {
                return Opt::None;
            }
            match raw_quadratic_fee(rate, &least_q, &order.limit, full_payout) {
                Opt::None => Opt::None,
                Opt::Some { value: raw } => {
                    let charge = lipschitz_charge(
                        &order.limit,
                        &raw,
                        &order.least_fill,
                        &order.price_tick,
                        quantum,
                    );
                    Opt::Some {
                        value: least_fill_debit(&drawn, &charge, grid),
                    }
                }
            }
        }
        FeeSchedule::FlatTicket { .. }
        | FeeSchedule::QuadraticCumulative { .. }
        | FeeSchedule::QuadraticAccumulator { .. }
        | FeeSchedule::Composite { .. } => Opt::None,
        FeeSchedule::MinTicketPerContract {
            rate,
            min_fee,
            rounding,
            quantum,
        } => {
            if rate.is_negative() || min_fee.is_negative() || !is_round_up(*rounding) {
                return Opt::None;
            }
            let charge = Rounding::Up.apply(quantum, &rate.mul(&least_q)).max(min_fee);
            Opt::Some {
                value: least_fill_debit(&drawn, &charge, grid),
            }
        }
        FeeSchedule::MinTicketNotional {
            rate,
            min_fee,
            rounding,
            quantum,
        } => {
            if rate.is_negative() || min_fee.is_negative() || !is_round_up(*rounding) {
                return Opt::None;
            }
            let raw = rate.mul(&least_q).mul(&order.limit);
            let var_charge = match order.side {
                Side::Buy => Rounding::Up.apply(quantum, &raw),
                Side::Sell => {
                    if !le_q(rate, &Q::one()) {
                        return Opt::None;
                    }
                    lipschitz_charge(
                        &order.limit,
                        &raw,
                        &order.least_fill,
                        &order.price_tick,
                        quantum,
                    )
                }
            };
            let charge = var_charge.max(min_fee);
            Opt::Some {
                value: least_fill_debit(&drawn, &charge, grid),
            }
        }
        FeeSchedule::TieredNotional {
            tiers,
            rounding,
            quantum,
        } => {
            if !is_round_up(*rounding) {
                return Opt::None;
            }
            match max_tiered_rate(tiers) {
                Opt::None => Opt::None,
                Opt::Some { value: rate } => {
                    let raw = rate.mul(&least_q).mul(&order.limit);
                    let charge = match order.side {
                        Side::Buy => Rounding::Up.apply(quantum, &raw),
                        Side::Sell => {
                            if !le_q(&rate, &Q::one()) {
                                return Opt::None;
                            }
                            lipschitz_charge(
                                &order.limit,
                                &raw,
                                &order.least_fill,
                                &order.price_tick,
                                quantum,
                            )
                        }
                    };
                    Opt::Some {
                        value: least_fill_debit(&drawn, &charge, grid),
                    }
                }
            }
        }
        FeeSchedule::CarryFinancing {
            rate_per_period,
            periods,
            rounding,
            quantum,
        } => {
            if rate_per_period.is_negative() || periods.is_negative() || !is_round_up(*rounding) {
                return Opt::None;
            }
            let eff_rate = rate_per_period.mul(periods);
            let raw = eff_rate.mul(&least_q).mul(&order.limit);
            let charge = match order.side {
                Side::Buy => Rounding::Up.apply(quantum, &raw),
                Side::Sell => {
                    if !le_q(&eff_rate, &Q::one()) {
                        return Opt::None;
                    }
                    lipschitz_charge(
                        &order.limit,
                        &raw,
                        &order.least_fill,
                        &order.price_tick,
                        quantum,
                    )
                }
            };
            Opt::Some {
                value: least_fill_debit(&drawn, &charge, grid),
            }
        }
    }
}

pub(super) fn component_spot_fee(part: &FeeComponent, qty: &Q, fee_price: &Q) -> Opt<Q> {
    match part {
        FeeComponent::Zero => Opt::Some { value: Q::zero() },
        FeeComponent::PerContract {
            rate,
            rounding,
            quantum,
        } => {
            let _ = rounding;
            if rate.is_negative() {
                return Opt::None;
            }
            Opt::Some {
                value: Rounding::Up.apply(quantum, &rate.mul(qty)),
            }
        }
        FeeComponent::Notional {
            rate,
            rounding,
            quantum,
        } => {
            let _ = rounding;
            if rate.is_negative() {
                return Opt::None;
            }
            Opt::Some {
                value: Rounding::Up.apply(quantum, &rate.mul(qty).mul(fee_price)),
            }
        }
        FeeComponent::Quadratic { .. } => Opt::None,
        FeeComponent::FlatTicket { fee } => {
            if fee.is_negative() {
                return Opt::None;
            }
            Opt::Some { value: fee.clone() }
        }
        FeeComponent::MinTicketPerContract {
            rate,
            min_fee,
            rounding,
            quantum,
        } => {
            let _ = rounding;
            if rate.is_negative() || min_fee.is_negative() {
                return Opt::None;
            }
            Opt::Some {
                value: Rounding::Up.apply(quantum, &rate.mul(qty)).max(min_fee),
            }
        }
        FeeComponent::MinTicketNotional {
            rate,
            min_fee,
            rounding,
            quantum,
        } => {
            let _ = rounding;
            if rate.is_negative() || min_fee.is_negative() {
                return Opt::None;
            }
            Opt::Some {
                value: Rounding::Up
                    .apply(quantum, &rate.mul(qty).mul(fee_price))
                    .max(min_fee),
            }
        }
        FeeComponent::TieredNotional {
            tiers,
            rounding,
            quantum,
        } => {
            let _ = rounding;
            match max_tiered_rate(tiers) {
                Opt::None => Opt::None,
                Opt::Some { value: rate } => Opt::Some {
                    value: Rounding::Up.apply(quantum, &rate.mul(qty).mul(fee_price)),
                },
            }
        }
        FeeComponent::CarryFinancing {
            rate_per_period,
            periods,
            rounding,
            quantum,
        } => {
            let _ = rounding;
            if rate_per_period.is_negative() || periods.is_negative() {
                return Opt::None;
            }
            Opt::Some {
                value: Rounding::Up.apply(
                    quantum,
                    &rate_per_period.mul(periods).mul(qty).mul(fee_price),
                ),
            }
        }
    }
}

/// Worst-case fee upper bound for a spot/linear order of `qty` at limit `limit` (using
/// `max_fill_price` on `Side::Sell` to cover price-improving fills where notional fees grow).
fn spot_schedule_fee(
    schedule: &FeeSchedule,
    side: Side,
    qty: &Q,
    limit: &Q,
    max_fill_price: &Opt<Q>,
) -> Opt<Q> {
    let fee_price = match side {
        Side::Buy => limit.clone(),
        Side::Sell => match max_fill_price {
            Opt::Some { value: hi } => {
                if !le_q(limit, hi) {
                    return Opt::None;
                }
                hi.clone()
            }
            Opt::None => return Opt::None,
        },
    };
    match schedule {
        FeeSchedule::Zero => Opt::Some { value: Q::zero() },
        FeeSchedule::PerContract {
            rate,
            rounding,
            quantum,
        } => {
            let _ = rounding;
            if rate.is_negative() {
                return Opt::None;
            }
            Opt::Some {
                value: Rounding::Up.apply(quantum, &rate.mul(qty)),
            }
        }
        FeeSchedule::Notional {
            rate,
            rounding,
            quantum,
        } => {
            let _ = rounding;
            if rate.is_negative() {
                return Opt::None;
            }
            Opt::Some {
                value: Rounding::Up.apply(quantum, &rate.mul(qty).mul(&fee_price)),
            }
        }
        FeeSchedule::Quadratic { .. }
        | FeeSchedule::QuadraticCumulative { .. }
        | FeeSchedule::QuadraticAccumulator { .. } => Opt::None,
        FeeSchedule::FlatTicket { fee } => {
            if fee.is_negative() {
                return Opt::None;
            }
            Opt::Some { value: fee.clone() }
        }
        FeeSchedule::MinTicketPerContract {
            rate,
            min_fee,
            rounding,
            quantum,
        } => {
            let _ = rounding;
            if rate.is_negative() || min_fee.is_negative() {
                return Opt::None;
            }
            Opt::Some {
                value: Rounding::Up.apply(quantum, &rate.mul(qty)).max(min_fee),
            }
        }
        FeeSchedule::MinTicketNotional {
            rate,
            min_fee,
            rounding,
            quantum,
        } => {
            let _ = rounding;
            if rate.is_negative() || min_fee.is_negative() {
                return Opt::None;
            }
            Opt::Some {
                value: Rounding::Up
                    .apply(quantum, &rate.mul(qty).mul(&fee_price))
                    .max(min_fee),
            }
        }
        FeeSchedule::TieredNotional {
            tiers,
            rounding,
            quantum,
        } => {
            let _ = rounding;
            match max_tiered_rate(tiers) {
                Opt::None => Opt::None,
                Opt::Some { value: rate } => Opt::Some {
                    value: Rounding::Up.apply(quantum, &rate.mul(qty).mul(&fee_price)),
                },
            }
        }
        FeeSchedule::CarryFinancing {
            rate_per_period,
            periods,
            rounding,
            quantum,
        } => {
            let _ = rounding;
            if rate_per_period.is_negative() || periods.is_negative() {
                return Opt::None;
            }
            Opt::Some {
                value: Rounding::Up.apply(
                    quantum,
                    &rate_per_period.mul(periods).mul(qty).mul(&fee_price),
                ),
            }
        }
        FeeSchedule::Composite { parts, rounding } => {
            if parts.is_empty() {
                return Opt::None;
            }
            let mut total = Q::zero();
            let mut i: usize = 0;
            while i < parts.len() {
                match component_spot_fee(&parts[i], qty, &fee_price) {
                    Opt::None => return Opt::None,
                    Opt::Some { value } => total = total.add(&value),
                }
                i += 1;
            }
            match rounding {
                Opt::None => Opt::Some { value: total },
                Opt::Some { value: fr } => Opt::Some {
                    value: Rounding::Up.apply(&fr.quantum, &total),
                },
            }
        }
    }
}

/// Exact worst-case cash debit and worst-case loss for a non-binary spot or capped-linear order
/// across ALL multi-fill partitions on `least_fill` (`qty = n_fills * least_fill`), computed
/// strictly inside `#![no_std]` `exact::funding`.
///
/// - Verifies `qty` is a positive whole multiple `n_fills` of `least_fill` and sums worst-case
///   per-fill fees across `n_fills` atomic fills (`n_fills * spot_schedule_fee(least_fill)`),
///   strictly covering per-fill rounding and per-fill `MinTicket*`/`FlatTicket` floors under any
///   venue split.
/// - On `Side::Buy`: worst cash debit and worst loss are `ceil_grid(qty * limit + worst_total_fee)`.
/// - On `Side::Sell`: requires an explicit `max_fill_price >= limit` (for price-improvement fee
///   growth) AND for short/margin sales (`is_short_liability == true`) requires an explicit
///   `declared_hard_loss_cap >= 0` (never silently capping unbounded short derivatives at `qty * limit`).
#[allow(clippy::too_many_arguments)]
pub fn linear_order_bounds(
    side: Side,
    qty: &Q,
    least_fill: &PosQ,
    limit: &Q,
    max_fill_price: &Opt<Q>,
    is_short_liability: bool,
    declared_hard_loss_cap: &Opt<Q>,
    schedules: &[FeeSchedule],
    grid: &PosQ,
) -> Opt<OrderBounds> {
    if !qty.is_positive() || !limit.is_positive() || schedules.is_empty() {
        return Opt::None;
    }
    let n_fills = match least_fills(qty, least_fill) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let atomic_qty = least_fill.to_q();
    let mut worst_fee_one = Opt::Some { value: Q::zero() };
    let mut i: usize = 0;
    while i < schedules.len() {
        let f = spot_schedule_fee(&schedules[i], side, &atomic_qty, limit, max_fill_price);
        worst_fee_one = merge_debit(worst_fee_one, f, i == 0);
        i += 1;
    }
    let fee_one = match worst_fee_one {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let fee = n_fills.mul(&fee_one);
    let notional = qty.mul(limit);
    match side {
        Side::Buy => {
            let debit = Rounding::Up.apply(grid, &notional.add(&fee));
            Opt::Some {
                value: OrderBounds {
                    worst_debit: debit.clone(),
                    worst_loss: debit,
                },
            }
        }
        Side::Sell => {
            if is_short_liability {
                match declared_hard_loss_cap {
                    Opt::None => Opt::None,
                    Opt::Some { value: cap } => {
                        if cap.is_negative() {
                            return Opt::None;
                        }
                        let total = Rounding::Up.apply(grid, &cap.add(&fee));
                        Opt::Some {
                            value: OrderBounds {
                                worst_debit: total.clone(),
                                worst_loss: total,
                            },
                        }
                    }
                }
            } else {
                // Fully owned spot sale: cash outlay is at most fee (proceeds are non-negative),
                // and conservative reserve covers notional exposure if custody tracks quote basis.
                let debit = Rounding::Up.apply(grid, &notional.add(&fee));
                Opt::Some {
                    value: OrderBounds {
                        worst_debit: debit.clone(),
                        worst_loss: debit,
                    },
                }
            }
        }
    }
}

/// Exact worst-case cash debit and worst-case loss for a quote-denominated spot buy order
/// (`quote_size > 0`) across ALL multi-fill partitions on `least_quote_fill`, strictly inside
/// `#![no_std]` `exact::funding`.
pub fn quote_buy_order_bounds(
    quote_size: &Q,
    least_quote_fill: &PosQ,
    schedules: &[FeeSchedule],
    grid: &PosQ,
) -> Opt<OrderBounds> {
    if !quote_size.is_positive() || schedules.is_empty() {
        return Opt::None;
    }
    let n_fills = match least_fills(quote_size, least_quote_fill) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let one_quote = least_quote_fill.to_q();
    let max_px = Opt::Some {
        value: one_quote.clone(),
    };
    let mut worst_fee_one = Opt::Some { value: Q::zero() };
    let mut i: usize = 0;
    while i < schedules.len() {
        let f = spot_schedule_fee(&schedules[i], Side::Buy, &Q::one(), &one_quote, &max_px);
        worst_fee_one = merge_debit(worst_fee_one, f, i == 0);
        i += 1;
    }
    let fee_one = match worst_fee_one {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let total_fee = n_fills.mul(&fee_one);
    let debit = Rounding::Up.apply(grid, &quote_size.add(&total_fee));
    Opt::Some {
        value: OrderBounds {
            worst_debit: debit.clone(),
            worst_loss: debit,
        },
    }
}

fn half_quantum(quantum: &PosQ) -> Q {
    let two = Q::from_u64(2);
    match two {
        Q::Zero => Q::zero(),
        Q::Of { sign: _, size } => quantum.to_q().over(Sign::Pos, &size),
    }
}

fn cumulative_rounding_slack(rounding: Rounding, quantum: &PosQ) -> Q {
    match rounding {
        Rounding::HalfEven | Rounding::HalfUp => half_quantum(quantum),
        Rounding::Up => quantum.to_q(),
        Rounding::Down => Q::zero(),
    }
}

fn cumulative_order_slack(
    all_on_grid: bool,
    n_fills: &Q,
    rounding: Rounding,
    quantum: &PosQ,
    grid: &PosQ,
) -> Q {
    let base = cumulative_rounding_slack(rounding, quantum);
    if all_on_grid {
        base
    } else {
        base.add(&n_fills.mul(&grid.to_q()))
    }
}

fn accumulator_slack(
    step_and_payout_on_prec: bool,
    n_fills: &Q,
    trade_quantum: &PosQ,
    balance_precision: &PosQ,
) -> Q {
    if step_and_payout_on_prec {
        n_fills
            .mul(&trade_quantum.to_q())
            .add(&balance_precision.to_q())
    } else {
        n_fills.mul(&trade_quantum.to_q().add(&balance_precision.to_q()))
    }
}

fn flat_ticket_order_slack(all_on_grid: bool, n_fills: &Q, grid: &PosQ) -> Q {
    if all_on_grid {
        Q::zero()
    } else {
        n_fills.mul(&grid.to_q())
    }
}

/// Exact worst-case order debit for ONE `FeeSchedule`:
/// - For order-level schedules (`FlatTicket`, `QuadraticCumulative`, `QuadraticAccumulator`),
///   computes the tight order-level upper bound directly across ALL fill partitions and ALL price
///   improvements (charging `FlatTicket` ONCE per non-empty order and `$0` for zero quantity, with
///   zero `on_fee_grid` or `whole_contracts` narrowing and zero `N_fills * ticket` blowup).
/// - For per-fill schedules (`Zero`, `PerContract`, `Notional`, `Quadratic`, `MinTicket*`,
///   `TieredNotional`, `CarryFinancing`), multiplies one `least_fill` atomic debit by `n_fills`.
fn schedule_order_debit(
    schedule: &FeeSchedule,
    order: &OrderSpec,
    n_fills: &Q,
    unit_outlay: &Q,
    full_payout: &Q,
    grid: &PosQ,
) -> Opt<Q> {
    match schedule {
        FeeSchedule::FlatTicket { fee } => {
            if fee.is_negative() {
                return Opt::None;
            }
            if order.quantity.is_zero() {
                return Opt::Some { value: Q::zero() };
            }
            let principal = order.quantity.mul(unit_outlay);
            let step = order.least_fill.to_q().mul(&order.price_tick.to_q());
            let step_on_grid = on_whole(step.over(Sign::Pos, grid).floored().part);
            let payout_step = order.least_fill.to_q().mul(full_payout);
            let payout_on_grid = on_whole(payout_step.over(Sign::Pos, grid).floored().part);
            let fee_on_grid = on_whole(fee.over(Sign::Pos, grid).floored().part);
            let slack = flat_ticket_order_slack(
                both(both(step_on_grid, payout_on_grid), fee_on_grid),
                n_fills,
                grid,
            );
            Opt::Some {
                value: Rounding::Up.apply(grid, &principal.add(fee).add(&slack)),
            }
        }
        FeeSchedule::QuadraticCumulative {
            rate,
            rounding,
            quantum,
            rebate_rate,
        } => {
            if rebate_rate.is_negative() || !le_q(rebate_rate, &Q::one()) {
                return Opt::None;
            }
            match raw_quadratic_fee(rate, &order.quantity, &order.limit, full_payout) {
                Opt::None => Opt::None,
                Opt::Some { value: raw } => {
                    let principal = order.quantity.mul(unit_outlay);
                    let step = order.least_fill.to_q().mul(&order.price_tick.to_q());
                    let step_on_grid = on_whole(step.over(Sign::Pos, grid).floored().part);
                    let payout_step = order.least_fill.to_q().mul(full_payout);
                    let payout_on_grid = on_whole(payout_step.over(Sign::Pos, grid).floored().part);
                    let quantum_on_grid =
                        on_whole(quantum.to_q().over(Sign::Pos, grid).floored().part);
                    let slack = cumulative_order_slack(
                        both(both(step_on_grid, payout_on_grid), quantum_on_grid),
                        n_fills,
                        *rounding,
                        quantum,
                        grid,
                    );
                    Opt::Some {
                        value: Rounding::Up.apply(grid, &principal.add(&raw).add(&slack)),
                    }
                }
            }
        }
        FeeSchedule::QuadraticAccumulator {
            rate,
            trade_quantum,
            balance_precision,
        } => match raw_quadratic_fee(rate, &order.quantity, &order.limit, full_payout) {
            Opt::None => Opt::None,
            Opt::Some { value: raw } => {
                let principal = order.quantity.mul(unit_outlay);
                let step = order.least_fill.to_q().mul(&order.price_tick.to_q());
                let step_on_prec = on_whole(
                    step.over(Sign::Pos, balance_precision).floored().part,
                );
                let payout_step = order.least_fill.to_q().mul(full_payout);
                let payout_on_prec = on_whole(
                    payout_step.over(Sign::Pos, balance_precision).floored().part,
                );
                let slack = accumulator_slack(
                    both(step_on_prec, payout_on_prec),
                    n_fills,
                    trade_quantum,
                    balance_precision,
                );
                Opt::Some {
                    value: Rounding::Up.apply(grid, &principal.add(&raw).add(&slack)),
                }
            }
        },
        FeeSchedule::Composite { .. } => Opt::None,
        FeeSchedule::Zero
        | FeeSchedule::PerContract { .. }
        | FeeSchedule::Notional { .. }
        | FeeSchedule::Quadratic { .. }
        | FeeSchedule::MinTicketPerContract { .. }
        | FeeSchedule::MinTicketNotional { .. }
        | FeeSchedule::TieredNotional { .. }
        | FeeSchedule::CarryFinancing { .. } => {
            match schedule_atomic_debit(schedule, order, unit_outlay, full_payout, grid) {
                Opt::None => Opt::None,
                Opt::Some { value: one } => worst_debit(&order.quantity, &order.least_fill, &one),
            }
        }
    }
}

/// Envelope for a single role and for interleavings of per-fill
/// roles. Order-wide charges must also cover changes of role.
fn role_debit(
    order: &OrderSpec,
    full_payout: &Q,
    schedules: &[FeeSchedule],
    grid: &PosQ,
) -> Opt<Q> {
    if schedules.is_empty() {
        return Opt::None;
    }
    let n_fills = match least_fills(&order.quantity, &order.least_fill) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let unit_outlay = match binary_unit_outlay(order.side, &order.limit, full_payout) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let mut worst_total = Opt::Some { value: Q::zero() };
    let mut i: usize = 0;
    while i < schedules.len() {
        let item = schedule_order_debit(
            &schedules[i],
            order,
            &n_fills,
            &unit_outlay,
            full_payout,
            grid,
        );
        worst_total = merge_debit(worst_total, item, i == 0);
        i += 1;
    }
    worst_total
}

/// A fixed ticket can coexist with independently charged fills of
/// another role. Split out one least fill bearing the ticket (wherever
/// it occurs) and cover every other least fill at the largest recurring
/// debit. For a ticket-only fragment of k lots, upward-aligned principal
/// for k - 1 lots plus the single ticket lot covers its aligned posting.
fn ticket_tail(
    order: &OrderSpec,
    full_payout: &Q,
    schedules: &[FeeSchedule],
    grid: &PosQ,
    ticket: &Q,
    total: &Q,
) -> Opt<Q> {
    let unit = match binary_unit_outlay(order.side, &order.limit, full_payout) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let n = match least_fills(&order.quantity, &order.least_fill) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let lot = order.least_fill.to_q();
    let first = fill_debit(&lot, &unit, ticket, grid);
    let one = OrderSpec {
        quantity: lot.clone(),
        side: order.side,
        limit: order.limit.clone(),
        least_fill: order.least_fill.clone(),
        price_tick: order.price_tick.clone(),
    };
    let mut repeat = fill_debit(&lot, &unit, &Q::zero(), grid);
    let mut i = 0;
    while i < schedules.len() {
        let s = &schedules[i];
        if !matches!(s, FeeSchedule::FlatTicket { .. }) {
            match schedule_order_debit(s, &one, &Q::one(), &unit, full_payout, grid) {
                Opt::Some { value } => repeat = repeat.max(&value),
                Opt::None => return Opt::None,
            }
        }
        i += 1;
    }
    let mixed = if le_q(&first, &repeat) {
        n.mul(&repeat)
    } else {
        first.add(&n.sub(&Q::one()).mul(&repeat))
    };
    Opt::Some {
        value: total.max(&mixed),
    }
}

/// Worst-case total debit across all least-fill partitions, improving
/// prices and reachable roles. A per-order ticket is charged once.
pub fn binary_order_debit(
    order: &OrderSpec,
    full_payout: &Q,
    schedules: &[FeeSchedule],
    grid: &PosQ,
) -> Opt<Q> {
    let total = match role_debit(order, full_payout, schedules, grid) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    if schedules.len() > 1 && !le_q(&order.quantity, &order.least_fill.to_q()) {
        let mut ticket = Q::zero();
        let mut i = 0;
        while i < schedules.len() {
            if let FeeSchedule::FlatTicket { fee } = &schedules[i] {
                ticket = ticket.max(fee);
            }
            i += 1;
        }
        if ticket.is_positive() {
            return ticket_tail(order, full_payout, schedules, grid, &ticket, &total);
        }
    }
    Opt::Some { value: total }
}

/// A linear minorant of the gross reservation across smaller positive
/// grid quantities, expressed at the reference count. Each role cap is
/// an upward-aligned affine charge with nonnegative intercept, or the
/// product of a whole count and a least-fill debit. Remove at most one
/// final grid increment before prorating. When the full reservation
/// saturates the subadditive single-lot bound, all prefixes do as well.
pub fn scalable_debit(count: &Q, single: &Q, principal: &Q, reserve: &Q, grid: &PosQ) -> Q {
    if le_q(&count.mul(single), reserve) {
        reserve.clone()
    } else {
        principal.max(&reserve.sub(&grid.to_q()))
    }
}

/// The reserves summed so far, and any positive invalid reason if a reserve was missing/negative.
struct Summed {
    total: Q,
    invalid: Opt<FundingInvalid>,
}

fn with_reserve(so_far: Summed, reserve: &Opt<Q>) -> Summed {
    match so_far.invalid {
        Opt::Some { value } => Summed {
            total: so_far.total,
            invalid: Opt::Some { value },
        },
        Opt::None => match reserve {
            Opt::Some { value } => {
                if value.is_negative() {
                    Summed {
                        total: so_far.total,
                        invalid: Opt::Some {
                            value: FundingInvalid::ReserveNegative,
                        },
                    }
                } else {
                    Summed {
                        total: so_far.total.add(value),
                        invalid: Opt::None,
                    }
                }
            }
            Opt::None => Summed {
                total: so_far.total,
                invalid: Opt::Some {
                    value: FundingInvalid::ReserveMissing,
                },
            },
        },
    }
}

fn summed(reserves: &[Opt<Q>]) -> Summed {
    let mut so_far = Summed {
        total: Q::zero(),
        invalid: Opt::None,
    };
    let mut i: usize = 0;
    while i < reserves.len() {
        so_far = with_reserve(so_far, &reserves[i]);
        i += 1;
    }
    so_far
}

/// What is left of a balance once it covers an amount: admitted where nothing is short.
fn left_over(balance: &Q, covered: &Q) -> Funded {
    let left = balance.sub(covered);
    let short = left.is_negative();
    if short {
        Funded::Short { by: left.neg() }
    } else {
        Funded::Admits { left }
    }
}

/// The balance an act is funded from: the lesser of the newest balance the conservation law
/// established and the keeper's latest statement of it. A later statement that is lower says
/// something debited the account after the established one; one that is higher is not yet
/// explained by any posting. Both are the keeper's own statements, and where either is missing
/// the balance is missing.
pub fn established_or_lower(established: &Opt<Q>, latest: &Opt<Q>) -> Opt<Q> {
    match established {
        Opt::None => Opt::None,
        Opt::Some { value: held } => match latest {
            Opt::None => Opt::None,
            Opt::Some { value: stated } => Opt::Some {
                value: held.min(stated),
            },
        },
    }
}

/// The sum of the debits (the negative amounts) among signed postings.
fn sum_debits(postings: &[Q]) -> Q {
    let mut debits = Q::zero();
    let mut i = 0;
    while i < postings.len() {
        if postings[i].is_negative() {
            debits = debits.add(&postings[i]);
        }
        i += 1;
    }
    debits
}

/// A balance less every debit among postings it may not yet reflect: the most it can still be
/// after them. A credit is not counted until a balance states it; a debit the balance already
/// reflects is counted twice, which can only lower the figure.
pub fn less_debits(balance: &Opt<Q>, postings: &[Q]) -> Opt<Q> {
    match balance {
        Opt::None => Opt::None,
        Opt::Some { value } => Opt::Some {
            value: value.add(&sum_debits(postings)),
        },
    }
}

/// The funding law: the keeper's attested balance, every non-negative active reserve, and the
/// act's non-negative debit — returning a positive MECE `Funded` verdict (zero `Unshown` states).
pub fn funded(attested: &Opt<Q>, reserves: &[Opt<Q>], debit: &Opt<Q>) -> Funded {
    let all = summed(reserves);
    match attested {
        Opt::None => Funded::Invalid {
            reason: FundingInvalid::BalanceMissing,
        },
        Opt::Some { value: balance } => match debit {
            Opt::None => Funded::Invalid {
                reason: FundingInvalid::DebitMissing,
            },
            Opt::Some { value: own } => {
                if own.is_negative() {
                    Funded::Invalid {
                        reason: FundingInvalid::DebitNegative,
                    }
                } else {
                    match all.invalid {
                        Opt::Some { value: reason } => Funded::Invalid { reason },
                        Opt::None => left_over(balance, &all.total.add(own)),
                    }
                }
            }
        },
    }
}

#[cfg(test)]
mod tests {
    use super::{
        binary_order_debit, fill_debit, funded, least_fills, scalable_debit, worst_debit, Funded,
        FundingInvalid, OrderSpec,
    };
    use crate::amount::Rounding;
    use crate::fees::{fill_fee, FeeSchedule};
    use crate::num::{Cmp, PosMag, PosQ, Sign, Q};
    use crate::opt::Opt;
    use crate::schema::Side;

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
    fn native_quantity_and_limit_notional_use_distinct_units() {
        use super::{order_lots, SizeLimits};
        // rows/evidence/fixtures/coinbase/rest_product_cde_future.json
        let mut limits = SizeLimits {
            base_minimum: Q::one(),
            base_maximum: some(Q::from_u64(5_000)),
            quote_minimum: Q::zero(),
            quote_maximum: some(Q::from_u64(100_000_000)),
        };
        let price = PosQ::whole(PosMag::from_u64(100_000).expect("positive"));
        let range = |sizes: &SizeLimits, depth| {
            order_lots(sizes, &PosQ::one(), &quantum(100), &price, &Q::from_u64(depth))
        };
        let bids = range(&limits, 500_000);
        assert!(bids.contains(&Q::one()));
        assert!(bids.contains(&Q::from_u64(5_000)));
        assert!(!bids.contains(&Q::from_u64(5_001)));
        assert!(!bids.contains(&ratio(3, 2)));
        assert!(range(&limits, 1).count() == Q::one());
        limits.quote_minimum = Q::from_u64(1_001);
        limits.quote_maximum = some(Q::from_u64(4_999_999));
        let constrained = range(&limits, 5_000);
        assert!(constrained.first == Q::from_u64(2));
        assert!(constrained.last == Q::from_u64(4_999));
        assert!(range(&limits, 1).count().is_zero());
    }

    #[test]
    fn opposite_quote_bids_share_a_price_axis_and_size_against_the_other_side() {
        use super::{quote_order, QuoteSize};
        let grid = quantum(100);
        let target = QuoteSize::SpendCap { cash: Q::from_u64(10) };
        let integer = quantum(1);
        let no = quote_order(Side::Sell, &ratio(9, 10), &target, &Q::one(), &integer, &grid);
        let Opt::Some { value: sale } = no else { panic!("NO quote") };
        assert!(sale.limit == ratio(1, 10));
        assert!(sale.quantity == Q::from_u64(100));
        let debit = binary_order_debit(&sale, &Q::one(), &[FeeSchedule::Zero], &grid);
        assert!(debit == Opt::Some { value: Q::from_u64(90) });
        let yes = quote_order(Side::Buy, &ratio(55, 100), &target, &Q::one(), &grid, &grid);
        let Opt::Some { value: buy } = yes else { panic!("YES quote") };
        assert!(buy.limit == ratio(55, 100));
        assert!(buy.quantity == ratio(2_223, 100));
        let cash = QuoteSize::LimitNotional { cash: Q::from_u64(10) };
        let price = ratio(55, 100);
        let buy = quote_order(Side::Buy, &price, &cash, &Q::one(), &grid, &grid);
        let sell = quote_order(Side::Sell, &price, &cash, &Q::one(), &grid, &grid);
        let Opt::Some { value: long } = buy else { panic!("cash YES") };
        let Opt::Some { value: short } = sell else { panic!("cash NO") };
        assert!(long.quantity == ratio(1818, 100));
        assert!(short.quantity == ratio(2222, 100));
        assert!(matches!(
            quote_order(Side::Sell, &Q::one(), &target, &Q::one(), &grid, &grid),
            Opt::None
        ));
    }

    #[test]
    fn delivery_reserves_both_assets_and_charges_each_ticket_once() {
        use super::{spot_exchange, spot_loss, spot_partition};
        let mut order = OrderSpec {
            side: Side::Sell,
            limit: ratio(123, 100),
            quantity: Q::from_u64(3),
            least_fill: quantum(1),
            price_tick: quantum(100),
        };
        let lot = Q::from_u64(2);
        let grid = quantum(100);
        let fees = [FeeSchedule::Zero, FeeSchedule::FlatTicket { fee: ratio(301, 100) }];
        let settled = |o: &OrderSpec, net| {
            let Opt::Some { value } = spot_partition(o, &lot, &fees, &grid, &Opt::None, net)
                else { panic!("bounded flat ticket") };
            value
        };
        let sale = settled(&order, true);
        assert!(sale.reserve.base == Q::from_u64(6));
        // First receipt 2.46 pays the 3.01 ticket. The next two are free.
        assert!(sale.reserve.quote == ratio(55, 100));
        assert!(sale.recovered_quote == ratio(492, 100));
        assert!(spot_loss(&sale.reserve, &Opt::None) == Opt::None);
        assert!(spot_loss(&sale.reserve, &some(Q::from_u64(4))) == some(ratio(455, 100)));
        let gross = settled(&order, false);
        assert!(gross.reserve.quote == ratio(301, 100));
        assert!(gross.recovered_quote == ratio(738, 100));
        assert!(gross.recovered_quote.sub(&gross.reserve.quote)
            == sale.recovered_quote.sub(&sale.reserve.quote));
        let Opt::Some { value } = spot_exchange(order.side, &order.quantity, &lot, &order.limit)
            else { panic!("physical trade") };
        assert!(value.base == sale.reserve.base.neg());
        assert!(value.quote == gross.recovered_quote);
        order.side = Side::Buy;
        let buy = settled(&order, false);
        assert!(buy.reserve.base.is_zero() && buy.recovered_quote.is_zero());
        assert!(buy.reserve.quote == ratio(1039, 100));
        assert!(spot_loss(&buy.reserve, &Opt::None) == some(buy.reserve.quote.clone()));
        assert!(spot_loss(&buy.reserve, &some(Q::zero())) == Opt::None);
        let per = FeeSchedule::PerContract {
            rate: ratio(1, 10), rounding: Rounding::Up, quantum: grid.clone(),
        };
        let mut mixed = [per, fees[1].clone()];
        for _ in 0..2 {
            let Opt::Some { value } = spot_partition(&order, &lot, &mixed, &grid, &Opt::None, false)
                else { panic!("mixed ticket") };
            // 3 * 2.46 principal + one 3.01 ticket + two 0.10 fills.
            assert!(value.reserve.quote == ratio(1059, 100));
            mixed.reverse();
        }
    }

    #[test]
    fn conversion_thresholds_distinguish_exact_and_strict_coverage() {
        use super::{transfer::Conversion, LotRange};
        // SOL-INR at 334424 and the taker fraction in the captured
        // transaction_summary. This exercises the rate as a counterfactual.
        let raw = Conversion {
            spend: PosQ::of(PosMag::from_u64(587443).unwrap(), PosMag::from_u64(100000).unwrap()),
            receive: quantum(1000),
            lots: LotRange { first: Q::from_u64(2), last: Q::from_u64(42) },
        };
        let rate = ratio(9,1000);
        let Opt::Some { value: ask } = raw.charged(Side::Buy, &rate) else { panic!("buy") };
        let Opt::Some { value: last } = ask.at(&Q::from_u64(42)) else { panic!("lot") };
        assert!(last.paid == ratio(587443 * 42 * 1009,100000000));
        assert!(last.delivered == ratio(42,1000));
        assert!(ask.through(&last.paid) == ask.require(&last.delivered));
        assert!(ask.above(&last.delivered) == Opt::None);
        assert!(ask.below(&last.paid) == ask.at(&Q::from_u64(41)));
        assert!(ask.above(&ratio(411,10000)) == ask.at(&Q::from_u64(42)));
        let sold = Conversion { spend: raw.receive, receive: raw.spend, lots: raw.lots };
        let Opt::Some { value: bid } = sold.charged(Side::Sell, &rate) else { panic!("sell") };
        assert!(bid.receive.to_q() == ratio(587443 * 991,100000000));
        assert!(sold.charged(Side::Sell, &Q::one()) == Opt::None);
        assert!(sold.charged(Side::Sell, &rate.neg()) == Opt::None);
    }

    #[test]
    fn sale_price_improvement_needs_same_fill_netting_or_a_hard_fee_cap() {
        use super::spot_partition;
        let mut order = OrderSpec {
            side: Side::Sell, limit: Q::from_u64(2), quantity: Q::from_u64(4),
            least_fill: quantum(1), price_tick: quantum(100),
        };
        let grid = quantum(100);
        let fees = [FeeSchedule::Notional {
            rate: ratio(1, 100), rounding: Rounding::Up, quantum: grid.clone()
        }];
        let evaluate = |o: &OrderSpec, high, net| {
            spot_partition(o, &Q::one(), &fees, &grid, &high, net)
        };
        assert!(evaluate(&order, Opt::None, false) == Opt::None);
        assert!(evaluate(&order, some(Q::one()), false) == Opt::None);
        let Opt::Some { value } = evaluate(&order, some(Q::from_u64(5)), false)
            else { panic!("capped sale") };
        assert!(value.reserve.quote == ratio(20, 100));
        assert!(value.recovered_quote == Q::from_u64(8));
        let Opt::Some { value } = evaluate(&order, Opt::None, true)
            else { panic!("netted sale") };
        assert!(value.reserve.quote.is_zero());
        for ticks in [200, 201, 202, 295, 300, 51001] {
            let price = ratio(ticks,100);
            let Opt::Some { value: fee } = fill_fee(&fees[0], &Q::one(), &price, &Q::one())
                else { panic!("notional") };
            assert!(!price.sub(&fee).mul(&order.quantity).sub(&value.recovered_quote).is_negative());
        }
        order.quantity = ratio(1,2);
        assert!(evaluate(&order, Opt::None, true) == Opt::None);
        order.quantity = Q::one();
        order.limit = ratio(2001,1000);
        assert!(evaluate(&order, Opt::None, true) == Opt::None);
    }

    #[test]
    fn paid_award_scales_the_quote_once_and_cannot_write_an_uncovered_right() {
        use super::AwardFunding;
        use crate::certificate::Verdict;
        use crate::conservation::claim_value;

        let law = AwardFunding::Premium { multiplier: Q::from_u64(100) };
        let mut order = OrderSpec {
            side: Side::Buy,
            quantity: Q::from_u64(3),
            limit: ratio(17, 100),
            least_fill: quantum(1),
            price_tick: quantum(100),
        };
        let fees = [FeeSchedule::Zero, FeeSchedule::PerContract {
            rate: ratio(65, 100),
            rounding: Rounding::Up,
            quantum: quantum(100),
        }];
        let grid = quantum(100);
        assert!(law.debit(&order, &fees, &grid) == some(ratio(5295, 100)));
        assert!(law.outlay(order.side, &order.limit) == some(Q::from_u64(17)));
        let Verdict::Established { checked } = law.position(order.side, &order.quantity)
        else { panic!("cash acquisition") };
        assert!(claim_value(&checked, &Q::zero()).is_zero());
        assert!(claim_value(&checked, &ratio(10003, 3)) == Q::from_u64(10003));
        order.side = Side::Sell;
        assert!(law.debit(&order, &fees, &grid) == Opt::None);
        assert!(law.outlay(order.side, &order.limit) == Opt::None);
        assert!(matches!(law.position(order.side, &order.quantity), Verdict::Rejected { .. }));
    }

    fn kalshi_least_fill(price: &Q) -> Q {
        let least = ratio(1, 100);
        let raw = ratio(7, 100)
            .mul(&least)
            .mul(price)
            .mul(&Q::one().sub(price));
        let charge = Rounding::Up.apply(&quantum(1_000_000), &raw);
        fill_debit(&least, price, &charge, &quantum(10_000))
    }

    /// Lean's `kalshi_balance_aligned_posting_exact`: two contracts bought at $0.47 in 200 fills
    /// of 0.01 post at most exactly $0.98, and at $0.981 exactly $1.98.
    #[test]
    fn the_worst_partition_is_lean_s_value() {
        let least = quantum(100);
        let at_47 = worst_debit(&Q::from_u64(2), &least, &kalshi_least_fill(&ratio(47, 100)));
        assert!(at_47 == some(ratio(98, 100)), "$0.98, as Lean proves");
        let at_981 = worst_debit(
            &Q::from_u64(2),
            &least,
            &kalshi_least_fill(&ratio(981, 1000)),
        );
        assert!(at_981 == some(ratio(198, 100)), "$1.98, as Lean proves");
    }

    #[test]
    fn binary_order_debit_matches_buy_and_sell_symmetry() {
        let schedules = [
            FeeSchedule::Zero,
            FeeSchedule::Quadratic {
                rate: ratio(7, 100),
                rounding: Rounding::Up,
                quantum: quantum(1_000_000),
            },
        ];
        let grid = quantum(10_000);
        let buy = OrderSpec {
            side: Side::Buy,
            quantity: Q::from_u64(2),
            limit: ratio(47, 100),
            least_fill: quantum(100),
            price_tick: quantum(100),
        };
        let sell = OrderSpec {
            side: Side::Sell,
            quantity: Q::from_u64(2),
            limit: ratio(53, 100),
            least_fill: quantum(100),
            price_tick: quantum(100),
        };
        assert!(binary_order_debit(&buy, &Q::one(), &schedules, &grid) == some(ratio(98, 100)));
        assert!(binary_order_debit(&sell, &Q::one(), &schedules, &grid) == some(ratio(98, 100)));
    }

    /// Regression control for the PMUS price-improvement fee-ceiling jump:
    /// `rate = 0.0695`, `quantum = $0.01`, `tick = $0.001`, `least_fill = 1`:
    /// Buy at `limit = 0.826` filled at better price `p' = 0.825` posts `$0.85`, so the bound
    /// must be `>= $0.85` (and symmetrically for Sell at `limit = 0.174` filled at `p' = 0.175`).
    #[test]
    fn pmus_off_grid_price_improvement_never_under_reserves() {
        let pmus = FeeSchedule::Quadratic {
            rate: ratio(695, 10_000),
            rounding: Rounding::Up,
            quantum: quantum(100),
        };
        let grid = quantum(100);
        let buy = OrderSpec {
            side: Side::Buy,
            quantity: Q::one(),
            limit: ratio(826, 1000),
            least_fill: PosQ::one(),
            price_tick: quantum(1000),
        };
        let Opt::Some { value: bound_buy } =
            binary_order_debit(&buy, &Q::one(), core::slice::from_ref(&pmus), &grid)
        else {
            panic!("expected bound");
        };
        let Opt::Some { value: better_fee } =
            fill_fee(&pmus, &Q::one(), &ratio(825, 1000), &Q::one())
        else {
            panic!("expected fee");
        };
        let actual_better = fill_debit(&Q::one(), &ratio(825, 1000), &better_fee, &grid);
        assert!(actual_better == ratio(85, 100));
        assert!(bound_buy == ratio(85, 100));
        assert!(matches!(
            bound_buy.compare(&actual_better),
            Cmp::Greater | Cmp::Equal
        ));

        let sell = OrderSpec {
            side: Side::Sell,
            quantity: Q::one(),
            limit: ratio(174, 1000),
            least_fill: PosQ::one(),
            price_tick: quantum(1000),
        };
        let Opt::Some { value: bound_sell } =
            binary_order_debit(&sell, &Q::one(), core::slice::from_ref(&pmus), &grid)
        else {
            panic!("expected bound");
        };
        let Opt::Some {
            value: better_sell_fee,
        } = fill_fee(&pmus, &Q::one(), &ratio(175, 1000), &Q::one())
        else {
            panic!("expected fee");
        };
        let actual_sell = fill_debit(&Q::one(), &ratio(825, 1000), &better_sell_fee, &grid);
        assert!(bound_sell == ratio(85, 100));
        assert!(matches!(
            bound_sell.compare(&actual_sell),
            Cmp::Greater | Cmp::Equal
        ));
    }

    #[test]
    fn binary_order_debit_rejects_non_up_empty_and_out_of_range() {
        let grid = quantum(100);
        let base = OrderSpec {
            side: Side::Buy,
            quantity: Q::one(),
            limit: ratio(50, 100),
            least_fill: PosQ::one(),
            price_tick: quantum(100),
        };
        // Empty schedules -> Opt::None
        assert!(binary_order_debit(&base, &Q::one(), &[], &grid) == Opt::None);
        // HalfEven / Down rounding -> Opt::None
        let half_even = [FeeSchedule::Quadratic {
            rate: ratio(7, 100),
            rounding: Rounding::HalfEven,
            quantum: quantum(100),
        }];
        assert!(binary_order_debit(&base, &Q::one(), &half_even, &grid) == Opt::None);
        let down = [FeeSchedule::PerContract {
            rate: ratio(1, 100),
            rounding: Rounding::Down,
            quantum: quantum(100),
        }];
        assert!(binary_order_debit(&base, &Q::one(), &down, &grid) == Opt::None);
        // Out-of-range limit (< 0 or > full_payout) -> Opt::None
        let valid = [FeeSchedule::Zero];
        let neg_lim = OrderSpec {
            limit: ratio(1, 100).neg(),
            ..base.clone()
        };
        let over_lim = OrderSpec {
            limit: ratio(101, 100),
            ..base
        };
        assert!(binary_order_debit(&neg_lim, &Q::one(), &valid, &grid) == Opt::None);
        assert!(binary_order_debit(&over_lim, &Q::one(), &valid, &grid) == Opt::None);
    }

    #[test]
    fn a_quantity_off_the_grid_of_least_fills_shows_no_bound() {
        let least = quantum(100);
        assert!(least_fills(&ratio(1037, 100), &least) == some(Q::from_u64(1037)));
        assert!(least_fills(&ratio(10_375, 1000), &least) == Opt::None);
        assert!(least_fills(&Q::from_u64(1).neg(), &least) == Opt::None);
    }

    #[test]
    fn funded_enforces_the_balance_and_rejects_negatives_and_missing_inputs() {
        assert!(
            funded(
                &some(Q::from_u64(10)),
                &[some(Q::from_u64(3)), some(Q::from_u64(3))],
                &some(Q::from_u64(4)),
            ) == Funded::Admits { left: Q::zero() }
        );
        assert!(
            funded(
                &some(Q::from_u64(10)),
                &[some(Q::from_u64(3))],
                &some(Q::from_u64(8)),
            ) == Funded::Short { by: Q::from_u64(1) }
        );
        // Missing balance, missing reserve, missing debit -> positive typed Invalid reason
        assert!(
            funded(&Opt::None, &[], &some(Q::from_u64(1)))
                == Funded::Invalid {
                    reason: FundingInvalid::BalanceMissing
                }
        );
        assert!(
            funded(&some(Q::from_u64(10)), &[Opt::None], &some(Q::from_u64(1)))
                == Funded::Invalid {
                    reason: FundingInvalid::ReserveMissing
                }
        );
        assert!(
            funded(&some(Q::from_u64(10)), &[], &Opt::None)
                == Funded::Invalid {
                    reason: FundingInvalid::DebitMissing
                }
        );
        // Negative reserve or negative own debit refused positively
        assert!(
            funded(
                &some(Q::from_u64(10)),
                &[some(Q::from_u64(1).neg())],
                &some(Q::from_u64(1)),
            ) == Funded::Invalid {
                reason: FundingInvalid::ReserveNegative
            }
        );
        assert!(
            funded(&some(Q::from_u64(10)), &[], &some(Q::from_u64(1).neg()))
                == Funded::Invalid {
                    reason: FundingInvalid::DebitNegative
                }
        );

    }

    /// Regression control for off-tick limit price on a nominally aligned fee grid:
    /// `Side::Sell`, `limit = 0.199`, `price_tick = 0.01`, `least_fill = 1`, `quantum = 0.01`,
    /// `Notional { rate = 100/199 }`. An on-tick price-improving fill at `p' = 0.20` posts
    /// `0.80 + ceil_0.01(20/199) = $0.9100`, so `binary_order_debit` MUST bound `>= $0.9100`.
    #[test]
    fn off_tick_limit_uses_lipschitz_bound_and_never_under_reserves() {
        let sched = FeeSchedule::Notional {
            rate: ratio(100, 199),
            rounding: Rounding::Up,
            quantum: quantum(100),
        };
        let grid = quantum(10_000);
        let sell = OrderSpec {
            side: Side::Sell,
            quantity: Q::one(),
            limit: ratio(199, 1000),
            least_fill: PosQ::one(),
            price_tick: quantum(100),
        };
        let Opt::Some { value: bound } =
            binary_order_debit(&sell, &Q::one(), core::slice::from_ref(&sched), &grid)
        else {
            panic!("expected bound");
        };
        let Opt::Some { value: better_fee } =
            fill_fee(&sched, &Q::one(), &ratio(20, 100), &Q::one())
        else {
            panic!("expected fee");
        };
        let actual = fill_debit(&Q::one(), &ratio(80, 100), &better_fee, &grid);
        assert!(actual == ratio(91, 100));
        assert!(matches!(bound.compare(&actual), Cmp::Greater | Cmp::Equal));
    }

    #[test]
    fn binary_ticket_and_fill_roles_share_one_reservation() {
        let grid = quantum(100);
        let ticket = FeeSchedule::FlatTicket { fee: Q::one() };
        let unit = FeeSchedule::PerContract {
            rate: ratio(1, 100),
            rounding: Rounding::Up,
            quantum: grid.clone(),
        };
        let mut order = OrderSpec {
            side: Side::Buy,
            quantity: Q::from_u64(10),
            limit: ratio(43, 100),
            least_fill: PosQ::one(),
            price_tick: grid.clone(),
        };
        // Nine independent 44-cent fills and one $1.43 ticket. Either
        // role alone costs less ($4.40 or $5.30).
        for roles in [
            [ticket.clone(), unit.clone()],
            [unit.clone(), ticket.clone()],
        ] {
            for n in 1..=10 {
                order.quantity = Q::from_u64(n);
                let mixed = ratio(99 + 44 * n, 100);
                assert!(binary_order_debit(&order, &Q::one(), &roles, &grid) == some(mixed));
            }
        }
        let flat = binary_order_debit(&order, &Q::one(), &[ticket.clone(), ticket], &grid);
        assert!(flat == some(ratio(530, 100)));
        let proportional = scalable_debit(
            &order.quantity,
            &ratio(44, 100),
            &ratio(43, 10),
            &ratio(44, 10),
            &grid,
        );
        assert!(proportional == ratio(44, 10));
        let mixed = scalable_debit(
            &order.quantity,
            &ratio(143, 100),
            &ratio(43, 10),
            &ratio(539, 100),
            &grid,
        );
        assert!(mixed == ratio(538, 100));
    }

    #[test]
    fn flat_ticket_charges_once_per_nonempty_order_and_zero_on_empty() {
        let grid = quantum(100);
        let sched = [FeeSchedule::FlatTicket { fee: Q::one() }];
        // 10 @ $0.50 with $1.00 per-order ticket -> exact $6.00 (NOT $15.00!).
        let ten = OrderSpec {
            side: Side::Buy,
            quantity: Q::from_u64(10),
            limit: ratio(50, 100),
            least_fill: PosQ::one(),
            price_tick: quantum(100),
        };
        assert!(binary_order_debit(&ten, &Q::one(), &sched, &grid) == some(Q::from_u64(6)));

        // Zero quantity -> $0.00 (no positive fill can trigger the ticket).
        let zero = OrderSpec {
            quantity: Q::zero(),
            ..ten.clone()
        };
        assert!(binary_order_debit(&zero, &Q::one(), &sched, &grid) == some(Q::zero()));

        // Negative ticket fee -> refused (Opt::None).
        let neg = [FeeSchedule::FlatTicket {
            fee: Q::one().neg(),
        }];
        assert!(binary_order_debit(&ten, &Q::one(), &neg, &grid) == Opt::None);

        // Off-grid step (`least_fill=0.01`, `price_tick=0.01`, `grid=0.01`): adds `n_fills * grid`
        // to cover per-fill balance-grid rounding across up to `n_fills` fills.
        let off = OrderSpec {
            side: Side::Buy,
            quantity: Q::from_u64(1),
            limit: ratio(50, 100),
            least_fill: quantum(100),
            price_tick: quantum(100),
        };
        // principal = 0.50, fee = 1.00, n_fills = 100, slack = 100 * 0.01 = 1.00 -> 2.50
        assert!(binary_order_debit(&off, &Q::one(), &sched, &grid) == some(ratio(250, 100)));
    }
}

#[cfg(test)]
mod established_tests {
    use super::{established_or_lower, funded, less_debits, Funded, FundingInvalid};
    use crate::num::{PosMag, Sign, Q};
    use crate::opt::Opt;

    fn cents(n: u64) -> Opt<Q> {
        Opt::Some {
            value: Q::from_u64_ratio(Sign::Pos, n, PosMag::from_u64(100).expect("not zero")),
        }
    }

    /// The latest statement below the established balance binds; above it, the established one
    /// does; either missing leaves no balance to fund from.
    #[test]
    fn the_lesser_of_the_established_and_the_latest_balance_funds() {
        assert!(established_or_lower(&cents(2500), &cents(2463)) == cents(2463));
        assert!(established_or_lower(&cents(2463), &cents(2500)) == cents(2463));
        assert!(established_or_lower(&cents(2500), &Opt::None) == Opt::None);
        assert!(established_or_lower(&Opt::None, &cents(2500)) == Opt::None);
        // A fee the venue took after the established balance shows in the latest one, and an
        // order that would have fit the established balance no longer does.
        let balance = established_or_lower(&cents(2500), &cents(2490));
        assert!(matches!(
            funded(&balance, &[cents(1000)], &cents(1495)),
            Funded::Short { .. }
        ));
        assert!(matches!(
            funded(&balance, &[cents(1000)], &cents(1490)),
            Funded::Admits { .. }
        ));
        assert!(matches!(
            funded(
                &established_or_lower(&Opt::None, &cents(2490)),
                &[],
                &cents(1)
            ),
            Funded::Invalid {
                reason: FundingInvalid::BalanceMissing
            }
        ));
    }

    /// A fill's debit received after the established balance lowers what it funds; a credit
    /// received after it does not raise it.
    #[test]
    fn debits_since_the_established_balance_lower_it_and_credits_do_not_raise_it() {
        let fill = Q::from_u64_ratio(Sign::Neg, 37, PosMag::from_u64(100).expect("not zero"));
        let credit = Q::from_u64_ratio(Sign::Pos, 500, PosMag::from_u64(100).expect("not zero"));
        assert!(less_debits(&cents(2500), &[fill.clone(), credit]) == cents(2463));
        assert!(less_debits(&cents(2500), &[]) == cents(2500));
        assert!(less_debits(&Opt::None, &[fill]) == Opt::None);
    }
}
