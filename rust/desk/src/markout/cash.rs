//! What an execution posts in cash under the venue's own terms: principal at
//! each executed price, the venue's fee fold over the whole order, and the
//! account's balance grid. The same exact-core functions fund the selector's
//! orders, so a label and a funded decision cannot price one fill two ways.
use exact::{
    amount::Rounding,
    fees::{accumulator_step, cumulative_step, raw_quadratic_fee, FeeSchedule, FillTerm},
    funding::{binary_unit_outlay as binary_outlay, fill_debit, spot_exchange, AwardFunding},
    num::Q,
    opt::Opt,
    schema::{BookLevel, Side},
};
use view::{AssetExchange, OrderFeeFoldSpec, ResolvedVenueTerms, TermRole};

fn some<T>(value: Opt<T>, why: &str) -> Result<T, String> {
    match value {
        Opt::Some { value } => Ok(value),
        Opt::None => Err(why.into()),
    }
}

/// A change of liquidity role selects a new rate, never a new order.
/// Keep one ticket, cumulative cap and rounding account in execution order.
fn role_fees(
    terms: &ResolvedVenueTerms,
    fills: &[FillTerm],
    roles: impl ExactSizeIterator<Item = TermRole>,
) -> Result<Vec<Q>, String> {
    if roles.len() != fills.len() {
        return Err("fee fold did not cover execution path".into());
    }
    let mut ticket = false;
    let mut carry = Q::zero();
    let mut charged = Q::zero();
    let mut fees = Vec::with_capacity(fills.len());
    for (fill, role) in fills.iter().zip(roles) {
        let (schedule, trade) = match role {
            TermRole::Taker => (
                terms.taker_fee.as_ref().map_err(|&reason| reason)?,
                &terms.taker_trade_rounding,
            ),
            TermRole::Maker => (
                terms.maker_fee.as_ref().ok_or("missing maker fee schedule")?,
                &terms.maker_trade_rounding,
            ),
        };
        let raw = |rate: &Q| {
            some(
                raw_quadratic_fee(rate, &fill.qty, &fill.yes_price, terms.binary_unit()?),
                "invalid quadratic order fee",
            )
        };
        let fee = match &terms.order_fold {
            OrderFeeFoldSpec::CumulativeCap { rounding, quantum, .. } => {
                let amount = if let FeeSchedule::QuadraticCumulative { rate, .. } = schedule {
                    raw(rate)?
                } else if matches!(schedule, FeeSchedule::Zero) {
                    Q::zero()
                } else {
                    return Err("incompatible cumulative fee law".into());
                };
                let (next, collected, fee) =
                    cumulative_step(&carry, &charged, &amount, *rounding, quantum);
                carry = next;
                charged = collected;
                fee
            }
            OrderFeeFoldSpec::FeeAccumulator => {
                if fill.outlay_price.is_negative() {
                    return Err("negative accumulator principal".into());
                }
                let amount = if let FeeSchedule::QuadraticAccumulator { rate, .. } = schedule {
                    let (rounding, quantum) = trade.as_ref().ok_or("missing trade rounding")?;
                    rounding.apply(quantum, &raw(rate)?)
                } else if matches!(schedule, FeeSchedule::Zero) {
                    Q::zero()
                } else {
                    return Err("incompatible accumulator fee law".into());
                };
                let (next, fee) = accumulator_step(&carry, fill, &amount, &terms.balance_grid);
                carry = next;
                fee
            }
            OrderFeeFoldSpec::PerFill | OrderFeeFoldSpec::PerFillNetted => {
                if let FeeSchedule::FlatTicket { fee } = schedule {
                    if ticket {
                        Q::zero()
                    } else {
                        ticket = true;
                        fee.clone()
                    }
                } else {
                    some(terms.fill_fee(schedule, &fill.qty, &fill.yes_price), "source fill fee failed")?
                }
            }
        };
        fees.push(fee);
    }
    Ok(fees)
}


pub fn opposite(side: Side) -> Side {
    match side {
        Side::Buy => Side::Sell,
        Side::Sell => Side::Buy,
    }
}

/// The terms one listing trades and settles under at a cut.
#[derive(PartialEq, Eq)]
pub enum Venue {
    /// A claim on a cash award.
    Claim(ResolvedVenueTerms),
    /// An exchange of one asset for another.
    Delivery(ResolvedVenueTerms, AssetExchange),
}

impl Venue {
    pub fn terms(&self) -> &ResolvedVenueTerms {
        match self {
            Self::Claim(terms) | Self::Delivery(terms, _) => terms,
        }
    }

    /// Signed cash, in the listing's quote asset, of one order executing
    /// `slices` in order: negative is paid. `closing` says the order disposes
    /// of a position the opposite order opened, so the venue returns that
    /// position's collateral with the execution.
    pub fn execution(
        &self,
        side: Side,
        role: TermRole,
        slices: &[BookLevel],
        closing: bool,
    ) -> Result<Q, String> {
        if slices.is_empty() {
            return Ok(Q::zero());
        }
        let terms = self.terms();
        let mut fills = Vec::with_capacity(slices.len());
        let complement_full = match self {
            Self::Claim(_) => match terms.award_funding()? {
                AwardFunding::Complement { full } => {
                    for slice in slices {
                        fills.push(FillTerm {
                            qty: slice.qty.clone(),
                            yes_price: slice.price.clone(),
                            outlay_price: some(
                                binary_outlay(side, &slice.price, &full),
                                "price outside native payout range",
                            )?,
                        });
                    }
                    Some(full)
                }
                AwardFunding::Premium { multiplier } => {
                    let expected_side = if closing { Side::Sell } else { Side::Buy };
                    if side != expected_side {
                        return Err("paid-premium claims open on buy and close on sell".into());
                    }
                    let funding = AwardFunding::Premium { multiplier };
                    for slice in slices {
                        fills.push(FillTerm {
                            qty: slice.qty.clone(),
                            yes_price: slice.price.clone(),
                            outlay_price: some(
                                funding.outlay(Side::Buy, &slice.price),
                                "price outside native payout range",
                            )?,
                        });
                    }
                    None
                }
            },
            Self::Delivery(_, exchange) => {
                if exchange.fee_asset != exchange.quote {
                    return Err("charge asset differs from the quote asset".into());
                }
                for slice in slices {
                    fills.push(FillTerm {
                        qty: slice.qty.clone(),
                        yes_price: slice.price.clone(),
                        outlay_price: match side {
                            Side::Buy => slice.price.clone(),
                            Side::Sell => slice.price.neg(),
                        },
                    });
                }
                None
            }
        };
        let fees = role_fees(terms, &fills, std::iter::repeat_n(role, fills.len()))?;
        let grid = &terms.balance_grid;
        let mut cash = Q::zero();
        for (fill, fee) in fills.iter().zip(&fees) {
            match self {
                Self::Claim(_) => {
                    let unit = match (&complement_full, closing) {
                        (Some(full), true) => fill.outlay_price.sub(full),
                        (None, true) => fill.outlay_price.neg(),
                        (_, false) => fill.outlay_price.clone(),
                    };
                    cash = cash.sub(&fill_debit(&fill.qty, &unit, fee, grid));
                }
                Self::Delivery(..) => {
                    let exchanged = some(
                        spot_exchange(side, &fill.qty, &terms.contract_size, &fill.yes_price),
                        "invalid delivery quantity or price",
                    )?;
                    cash = cash
                        .sub(&Rounding::Up.apply(grid, &exchanged.quote.neg()))
                        .sub(&Rounding::Up.apply(grid, fee));
                }
            }
        }
        Ok(cash)
    }

    /// Signed cash from closing `filled` of a position opened on `side`
    /// against the opposite displayed levels, best first. `None` when the
    /// displayed depth does not cover the quantity.
    pub fn close(
        &self,
        side: Side,
        filled: &Q,
        levels: &[BookLevel],
    ) -> Result<Option<Q>, String> {
        if !filled.is_positive() {
            return Ok(None);
        }
        let mut left = filled.clone();
        let mut slices = Vec::new();
        for level in levels {
            let take = level.qty.min(&left);
            if take.is_positive() {
                left = left.sub(&take);
                slices.push(BookLevel {
                    price: level.price.clone(),
                    qty: take,
                });
            }
            if left.is_zero() {
                return self
                    .execution(opposite(side), TermRole::Taker, &slices, true)
                    .map(Some);
            }
        }
        Ok(None)
    }

}
