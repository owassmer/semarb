//! Physical delivery against quote cash. Both reserves are simultaneous;
//! no quote mark discharges base inventory. Fees here are always in quote.
use super::{component_spot_fee, least_fills, le_q, merge_debit, on_whole, spot_schedule_fee, OrderSpec};
use crate::amount::Rounding;
use crate::fees::{component_fill_fee, fill_fee, max_tiered_rate, FeeComponent, FeeSchedule};
use crate::num::{PosQ, Sign, Q};
use crate::opt::Opt;
use crate::schema::Side;

#[derive(Clone, PartialEq, Eq)]
pub struct SpotReserve {
    pub base: Q,
    pub quote: Q,
}

/// Guaranteed quote returned from a fully executed, settled partition,
/// including unspent quote reserve. The delivered base remains separate.
#[derive(Clone, PartialEq, Eq)]
pub struct SpotPartition {
    pub reserve: SpotReserve,
    pub recovered_quote: Q,
}

/// Signed principal postings before fees and balance rounding. An
/// exchange consumes exactly one asset and delivers the other.
#[derive(Clone, PartialEq, Eq)]
pub struct SpotExchange {
    pub base: Q,
    pub quote: Q,
}

pub fn spot_exchange(side: Side, quantity: &Q, units: &Q, price: &Q) -> Opt<SpotExchange> {
    if !quantity.is_positive() || !units.is_positive() || !price.is_positive() {
        return Opt::None;
    }
    let lot = quantity.mul(units);
    let base = match side {
        Side::Buy => lot,
        Side::Sell => lot.neg(),
    };
    let quote = base.mul(price).neg();
    Opt::Some { value: SpotExchange { base, quote } }
}

// A notional charge can grow without a price ceiling on a sale. If the
// *same posting* nets proceeds, a rate at most one makes the unrounded
// debit nonincreasing. One fee quantum covers the rounding jump (no
// price-grid assumption). Zero slopes need neither premise.
fn sale_fee_price(rate: &Q, quantum: &PosQ, limit: &Q, high: &Opt<Q>, net: bool) -> Opt<(Q, Q)> {
    if rate.is_zero() {
        return Opt::Some {
            value: (limit.clone(), Q::zero()),
        };
    }
    if net && le_q(rate, &Q::one()) {
        return Opt::Some {
            value: (limit.clone(), quantum.to_q()),
        };
    }
    match high {
        Opt::Some { value } => Opt::Some {
            value: (value.clone(), Q::zero()),
        },
        Opt::None => Opt::None,
    }
}

fn fee_price(s: &FeeSchedule, o: &OrderSpec, high: &Opt<Q>, net: bool) -> Opt<(Q, Q)> {
    let limit = &o.limit;
    if matches!(o.side, Side::Buy) {
        return Opt::Some {
            value: (limit.clone(), Q::zero()),
        };
    }
    match s {
        FeeSchedule::Zero
        | FeeSchedule::PerContract { .. }
        | FeeSchedule::MinTicketPerContract { .. }
        | FeeSchedule::FlatTicket { .. } => Opt::Some {
            value: (limit.clone(), Q::zero()),
        },
        FeeSchedule::Notional { rate, quantum, .. }
        | FeeSchedule::MinTicketNotional { rate, quantum, .. } => {
            sale_fee_price(rate, quantum, limit, high, net)
        }
        FeeSchedule::TieredNotional { tiers, quantum, .. } => match max_tiered_rate(tiers) {
            Opt::None => Opt::None,
            Opt::Some { value } => sale_fee_price(&value, quantum, limit, high, net),
        },
        FeeSchedule::CarryFinancing {
            rate_per_period,
            periods,
            quantum,
            ..
        } => sale_fee_price(&rate_per_period.mul(periods), quantum, limit, high, net),
        FeeSchedule::Quadratic { .. }
        | FeeSchedule::QuadraticCumulative { .. }
        | FeeSchedule::QuadraticAccumulator { .. }
        | FeeSchedule::Composite { .. } => Opt::None,
    }
}

/// Per-contract components consume listing quantity; notional components consume delivered
/// quantity (`quantity * units`), including the contract multiplier.
fn component_charge_quantity(part: &FeeComponent, quantity: &Q, base: &Q) -> Opt<Q> {
    match part {
        FeeComponent::PerContract { .. } | FeeComponent::MinTicketPerContract { .. } => {
            Opt::Some { value: quantity.clone() }
        }
        FeeComponent::Zero
        | FeeComponent::FlatTicket { .. }
        | FeeComponent::Notional { .. }
        | FeeComponent::MinTicketNotional { .. }
        | FeeComponent::TieredNotional { .. }
        | FeeComponent::CarryFinancing { .. } => Opt::Some { value: base.clone() },
        FeeComponent::Quadratic { .. } => Opt::None,
    }
}

fn component_sell_slope(part: &FeeComponent) -> Opt<Q> {
    match part {
        FeeComponent::Zero
        | FeeComponent::PerContract { .. }
        | FeeComponent::MinTicketPerContract { .. }
        | FeeComponent::FlatTicket { .. } => Opt::Some { value: Q::zero() },
        FeeComponent::Notional { rate, .. } | FeeComponent::MinTicketNotional { rate, .. } => {
            if rate.is_negative() {
                Opt::None
            } else {
                Opt::Some { value: rate.clone() }
            }
        }
        FeeComponent::TieredNotional { tiers, .. } => max_tiered_rate(tiers),
        FeeComponent::CarryFinancing {
            rate_per_period,
            periods,
            ..
        } => {
            if rate_per_period.is_negative() || periods.is_negative() {
                Opt::None
            } else {
                Opt::Some {
                    value: rate_per_period.mul(periods),
                }
            }
        }
        FeeComponent::Quadratic { .. } => Opt::None,
    }
}

fn component_is_notional(part: &FeeComponent) -> bool {
    matches!(
        part,
        FeeComponent::Notional { .. }
            | FeeComponent::MinTicketNotional { .. }
            | FeeComponent::TieredNotional { .. }
            | FeeComponent::CarryFinancing { .. }
    )
}

fn component_sell_quantum(part: &FeeComponent) -> Q {
    match part {
        FeeComponent::Notional { rate, quantum, .. }
        | FeeComponent::MinTicketNotional { rate, quantum, .. } => {
            if rate.is_zero() {
                Q::zero()
            } else {
                quantum.to_q()
            }
        }
        FeeComponent::TieredNotional { quantum, .. }
        | FeeComponent::CarryFinancing { quantum, .. } => quantum.to_q(),
        FeeComponent::Zero
        | FeeComponent::PerContract { .. }
        | FeeComponent::MinTicketPerContract { .. }
        | FeeComponent::FlatTicket { .. }
        | FeeComponent::Quadratic { .. } => Q::zero(),
    }
}

/// Per-contract charges consume listing quantity. Notional charges
/// consume delivered quantity, including the contract multiplier.
fn charge_quantity(s: &FeeSchedule, quantity: &Q, base: &Q) -> Opt<Q> {
    match s {
        FeeSchedule::PerContract { .. } | FeeSchedule::MinTicketPerContract { .. } => {
            Opt::Some { value: quantity.clone() }
        }
        FeeSchedule::Zero
        | FeeSchedule::FlatTicket { .. }
        | FeeSchedule::Notional { .. }
        | FeeSchedule::MinTicketNotional { .. }
        | FeeSchedule::TieredNotional { .. }
        | FeeSchedule::CarryFinancing { .. } => Opt::Some { value: base.clone() },
        FeeSchedule::Quadratic { .. }
        | FeeSchedule::QuadraticCumulative { .. }
        | FeeSchedule::QuadraticAccumulator { .. }
        | FeeSchedule::Composite { .. } => Opt::None,
    }
}

fn composite_spot_fill_fee_sum(
    parts: &[FeeComponent],
    quantity: &Q,
    units: &Q,
    base: &Q,
    price: &Q,
) -> Opt<Q> {
    let mut total = Q::zero();
    let mut i: usize = 0;
    while i < parts.len() {
        let part_qty = match component_charge_quantity(&parts[i], quantity, base) {
            Opt::None => return Opt::None,
            Opt::Some { value } => value,
        };
        match component_fill_fee(&parts[i], &part_qty, price, units) {
            Opt::None => return Opt::None,
            Opt::Some { value } => total = total.add(&value),
        }
        i += 1;
    }
    Opt::Some { value: total }
}

pub fn spot_fill_fee(s: &FeeSchedule, quantity: &Q, units: &Q, price: &Q) -> Opt<Q> {
    if !quantity.is_positive() || !units.is_positive() || !price.is_positive() {
        return Opt::None;
    }
    let base = quantity.mul(units);
    match s {
        FeeSchedule::Composite { parts, rounding } => {
            if parts.is_empty() {
                return Opt::None;
            }
            let total = match composite_spot_fill_fee_sum(parts, quantity, units, &base, price) {
                Opt::None => return Opt::None,
                Opt::Some { value } => value,
            };
            match rounding {
                Opt::None => Opt::Some { value: total },
                Opt::Some { value: fr } => Opt::Some {
                    value: fr.rounding.apply(&fr.quantum, &total),
                },
            }
        }
        FeeSchedule::Zero
        | FeeSchedule::PerContract { .. }
        | FeeSchedule::Notional { .. }
        | FeeSchedule::Quadratic { .. }
        | FeeSchedule::QuadraticCumulative { .. }
        | FeeSchedule::QuadraticAccumulator { .. }
        | FeeSchedule::FlatTicket { .. }
        | FeeSchedule::MinTicketPerContract { .. }
        | FeeSchedule::MinTicketNotional { .. }
        | FeeSchedule::TieredNotional { .. }
        | FeeSchedule::CarryFinancing { .. } => match charge_quantity(s, quantity, &base) {
            Opt::None => Opt::None,
            // The binary payoff-dependent laws are excluded by charge_quantity.
            Opt::Some { value } => fill_fee(s, &value, price, units),
        },
    }
}

fn composite_sell_slope(parts: &[FeeComponent]) -> Opt<Q> {
    let mut total_slope = Q::zero();
    let mut i: usize = 0;
    while i < parts.len() {
        match component_sell_slope(&parts[i]) {
            Opt::None => return Opt::None,
            Opt::Some { value } => total_slope = total_slope.add(&value),
        }
        i += 1;
    }
    Opt::Some { value: total_slope }
}

#[allow(clippy::too_many_arguments)]
fn composite_part_sum(
    parts: &[FeeComponent],
    least_q: &Q,
    base: &Q,
    limit: &Q,
    high_price: &Q,
    use_high: bool,
    net_slope_slack: bool,
) -> Opt<Q> {
    let mut total = Q::zero();
    let mut j: usize = 0;
    while j < parts.len() {
        let part = &parts[j];
        let part_qty = match component_charge_quantity(part, least_q, base) {
            Opt::None => return Opt::None,
            Opt::Some { value } => value,
        };
        let part_price = if use_high && component_is_notional(part) {
            high_price
        } else {
            limit
        };
        let part_fee = match component_spot_fee(part, &part_qty, part_price) {
            Opt::None => return Opt::None,
            Opt::Some { value } => value,
        };
        total = total.add(&part_fee);
        if net_slope_slack {
            total = total.add(&component_sell_quantum(part));
        }
        j += 1;
    }
    Opt::Some { value: total }
}

fn composite_atomic_charge(
    parts: &[FeeComponent],
    rounding: &Opt<crate::fees::FeeRounding>,
    o: &OrderSpec,
    base: &Q,
    high: &Opt<Q>,
    net: bool,
) -> Opt<Q> {
    if parts.is_empty() {
        return Opt::None;
    }
    let total_slope = match composite_sell_slope(parts) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let (use_high, net_slope_slack, high_price) = match o.side {
        Side::Buy => (false, false, o.limit.clone()),
        Side::Sell => {
            if total_slope.is_zero() {
                (false, false, o.limit.clone())
            } else if net && le_q(&total_slope, &Q::one()) {
                (false, true, o.limit.clone())
            } else {
                match high {
                    Opt::Some { value } => (true, false, value.clone()),
                    Opt::None => return Opt::None,
                }
            }
        }
    };
    let least_q = o.least_fill.to_q();
    let total = match composite_part_sum(
        parts,
        &least_q,
        base,
        &o.limit,
        &high_price,
        use_high,
        net_slope_slack,
    ) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    match rounding {
        Opt::None => Opt::Some { value: total },
        Opt::Some { value: fr } => {
            let rounded = Rounding::Up.apply(&fr.quantum, &total);
            if net_slope_slack {
                Opt::Some {
                    value: rounded.add(&fr.quantum.to_q()),
                }
            } else {
                Opt::Some { value: rounded }
            }
        }
    }
}

fn atomic(
    s: &FeeSchedule,
    o: &OrderSpec,
    base: &Q,
    grid: &PosQ,
    high: &Opt<Q>,
    net: bool,
) -> Opt<Q> {
    let charge = match s {
        FeeSchedule::Composite { parts, rounding } => {
            match composite_atomic_charge(parts, rounding, o, base, high, net) {
                Opt::None => return Opt::None,
                Opt::Some { value } => value,
            }
        }
        FeeSchedule::Zero
        | FeeSchedule::PerContract { .. }
        | FeeSchedule::Notional { .. }
        | FeeSchedule::Quadratic { .. }
        | FeeSchedule::QuadraticCumulative { .. }
        | FeeSchedule::QuadraticAccumulator { .. }
        | FeeSchedule::FlatTicket { .. }
        | FeeSchedule::MinTicketPerContract { .. }
        | FeeSchedule::MinTicketNotional { .. }
        | FeeSchedule::TieredNotional { .. }
        | FeeSchedule::CarryFinancing { .. } => {
            let (price, slack) = match fee_price(s, o, high, net) {
                Opt::Some { value } => value,
                Opt::None => return Opt::None,
            };
            let qty = match charge_quantity(s, &o.least_fill.to_q(), base) {
                Opt::Some { value } => value,
                Opt::None => return Opt::None,
            };
            match spot_schedule_fee(s, Side::Buy, &qty, &price, &Opt::None) {
                Opt::None => return Opt::None,
                Opt::Some { value } => value.add(&slack),
            }
        }
    };
    let principal = base.mul(&o.limit);
    let round = Rounding::Up;
    // The net debit can be negative. Preserve that sign until every role
    // is covered. Otherwise a sale could never recover any spendable cash.
    let debit = match o.side {
        Side::Buy => round
            .apply(grid, &principal)
            .add(&round.apply(grid, &charge)),
        Side::Sell => {
            if net {
                round.apply(grid, &charge.sub(&principal))
            } else {
                round.apply(grid, &charge)
            }
        }
    };
    Opt::Some { value: debit }
}

/// Reserve all partial-fill prefixes, across every fee role. The caller
/// binds units of delivered base per listing unit, quote fee denomination,
/// and any gross sale price ceiling or same-fill netting to actual terms.
/// This covers paid-in-full exchanges, never borrowing or naked shorts.
pub fn spot_partition(
    order: &OrderSpec,
    units: &Q,
    schedules: &[FeeSchedule],
    quote_grid: &PosQ,
    max_fill_price: &Opt<Q>,
    fee_netted: bool,
) -> Opt<SpotPartition> {
    if !units.is_positive()
        || !order.quantity.is_positive()
        || !order.limit.is_positive()
        || !on_whole(
            order
                .limit
                .over(Sign::Pos, &order.price_tick)
                .floored()
                .part,
        )
    {
        return Opt::None;
    }
    if let Opt::Some { value } = max_fill_price {
        if !le_q(&order.limit, value) {
            return Opt::None;
        }
    }
    let count = match least_fills(&order.quantity, &order.least_fill) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let lot = order.least_fill.to_q().mul(units);
    let mut initial = Opt::None;
    let mut continuing = Opt::None;
    let mut i = 0;
    while i < schedules.len() {
        let role = &schedules[i];
        let debit = atomic(role, order, &lot, quote_grid, max_fill_price, fee_netted);
        // At most one fragment can incur the order ticket. Designate
        // that fragment as the first, wherever it actually occurs. Every
        // other fragment may still take any independently charged role.
        let later = if matches!(role, FeeSchedule::FlatTicket { .. }) {
            atomic(&FeeSchedule::Zero, order, &lot, quote_grid, max_fill_price, fee_netted)
        } else {
            debit.clone()
        };
        initial = merge_debit(initial, debit, i == 0);
        continuing = merge_debit(continuing, later, i == 0);
        i += 1;
    }
    let first = match initial {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let rest = match continuing {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    Opt::Some { value: settlement(order, units, &count, &lot, quote_grid, fee_netted, &(first, rest)) }
}

/// Reserve positive debits before crediting a single sale. Complete
/// recovery can credit net proceeds only after the exchange settles.
fn settlement(
    order: &OrderSpec,
    units: &Q,
    count: &Q,
    lot: &Q,
    quote_grid: &PosQ,
    fee_netted: bool,
    debits: &(Q, Q),
) -> SpotPartition {
    let (first, rest) = debits;
    let tail = count.sub(&Q::one());
    let quote = first.max(&Q::zero()).add(&tail.mul(&rest.max(&Q::zero())));
    let (base, recovered_quote) = match order.side {
        Side::Buy => (Q::zero(), Q::zero()),
        Side::Sell => {
            let recovered = if fee_netted {
                quote.sub(&first.add(&tail.mul(rest)))
            } else {
                count.mul(&Rounding::Down.apply(quote_grid, &lot.mul(&order.limit)))
            };
            (order.quantity.mul(units), recovered)
        }
    };
    SpotPartition { reserve: SpotReserve { base, quote }, recovered_quote }
}

pub fn spot_reserve(
    order: &OrderSpec,
    units: &Q,
    schedules: &[FeeSchedule],
    quote_grid: &PosQ,
    max_fill_price: &Opt<Q>,
    fee_netted: bool,
) -> Opt<SpotReserve> {
    match spot_partition(order, units, schedules, quote_grid, max_fill_price, fee_netted) {
        Opt::None => Opt::None,
        Opt::Some { value } => Opt::Some { value: value.reserve },
    }
}

/// Quote loss if every purchased unit becomes worthless and none of the
/// sale proceeds is recovered. A sale needs the historical, fee-inclusive
/// basis of all units disposed of. Never value a disposal at its limit.
pub fn spot_loss(reserve: &SpotReserve, disposed_basis: &Opt<Q>) -> Opt<Q> {
    if reserve.base.is_negative() || reserve.quote.is_negative() {
        return Opt::None;
    }
    if reserve.base.is_zero() {
        return match disposed_basis {
            Opt::None => Opt::Some {
                value: reserve.quote.clone(),
            },
            Opt::Some { .. } => Opt::None,
        };
    }
    match disposed_basis {
        Opt::None => Opt::None,
        Opt::Some { value } => {
            if value.is_negative() {
                Opt::None
            } else {
                Opt::Some {
                    value: reserve.quote.add(value),
                }
            }
        }
    }
}
