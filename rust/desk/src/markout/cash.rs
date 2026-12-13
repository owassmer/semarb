//! What an execution posts in cash under the venue's own terms: principal at
//! each executed price, the venue's fee fold over the whole order, and the
//! account's balance grid. The same exact-core functions fund the selector's
//! orders, so a label and a funded decision cannot price one fill two ways.
use exact::{
    amount::Rounding,
    fees::FillTerm,
    funding::{fill_debit, spot_exchange, AwardFunding},
    num::{Cmp, Q},
    opt::Opt,
    schema::{BookLevel, Side},
};
use view::{AssetExchange, ResolvedVenueTerms, TermRole};

fn some<T>(value: Opt<T>, why: &str) -> Result<T, String> {
    match value {
        Opt::Some { value } => Ok(value),
        Opt::None => Err(why.into()),
    }
}

pub fn opposite(side: Side) -> Side {
    match side {
        Side::Buy => Side::Sell,
        Side::Sell => Side::Buy,
    }
}

/// The terms one listing trades and settles under at a cut.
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
        match self {
            Self::Claim(_) => {
                let funding = terms.award_funding()?;
                if closing && !matches!(funding, AwardFunding::Complement { .. }) {
                    return Err("closing order needs a returned collateral".into());
                }
                for slice in slices {
                    fills.push(FillTerm {
                        qty: slice.qty.clone(),
                        yes_price: slice.price.clone(),
                        outlay_price: some(
                            funding.outlay(side, &slice.price),
                            "price outside native payout range",
                        )?,
                    });
                }
            }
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
            }
        }
        let fees = crate::economic::role_fees(terms, &fills, std::iter::repeat_n(role, fills.len()))?;
        let grid = &terms.balance_grid;
        let mut cash = Q::zero();
        for (fill, fee) in fills.iter().zip(&fees) {
            match self {
                Self::Claim(_) => {
                    let unit = if closing {
                        fill.outlay_price.sub(terms.binary_unit()?)
                    } else {
                        fill.outlay_price.clone()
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

    /// What one unit pays a holder of the short side when a unit of the long
    /// side is awarded `long`. Only a claim with a fixed full payout has one.
    pub fn short_pay(&self, long: &Q) -> Option<Q> {
        let Self::Claim(terms) = self else {
            return None;
        };
        let Ok(full) = terms.binary_unit() else {
            return None;
        };
        let short = full.sub(long);
        (short.compare(&Q::zero()) != Cmp::Less).then_some(short)
    }
}
