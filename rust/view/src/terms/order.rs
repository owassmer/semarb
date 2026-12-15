//! Native order-entry restrictions. The product can limit submitted
//! quantity or notional independently of the grid for each partial fill.
use crate::Listing;
use exact::amount::Rounding;
use exact::funding::{least_fills, order_lots, LotRange, SizeLimits};
use exact::num::{PosQ, Sign, Q};
use exact::opt::Opt;
use exact::schema::ParamValue;

#[derive(Clone, Default, PartialEq, Eq)]
pub struct OrderConditions {
    sizes: Option<Box<(SizeLimits, PosQ)>>,
    disabled: bool,
    limit_only: bool,
    post_only: bool,
    auction: bool,
}

fn field<'a>(listing: &'a Listing, name: &[u8]) -> Result<Option<&'a ParamValue>, &'static str> {
    let mut fields = listing
        .params
        .iter()
        .filter(|p| p.quantity.id().registry() == b"term" && p.quantity.id().code() == name)
        .map(|p| &p.value);
    let first = fields.next();
    if fields.any(|v| Some(v) != first) {
        return Err("conflicting_order_conditions");
    }
    Ok(first)
}

fn amount(listing: &Listing, key: &[u8]) -> Result<Opt<Q>, &'static str> {
    let Some(raw) = field(listing, key)? else {
        return Ok(Opt::None);
    };
    let ParamValue::Scalar { value } = raw else {
        return Err("invalid_order_size");
    };
    if value.is_negative() {
        return Err("negative_order_size");
    }
    Ok(Opt::Some {
        value: value.clone(),
    })
}

fn positive(q: &Q) -> Result<&PosQ, &'static str> {
    let Q::Of {
        sign: Sign::Pos,
        size,
    } = q
    else {
        return Err("nonpositive_order_unit");
    };
    Ok(size)
}

impl OrderConditions {
    pub fn read(listing: &Listing, units: &Q) -> Result<Self, &'static str> {
        let flag = |key: &[u8]| {
            let Some(entry) = field(listing, key)? else {
                return Ok(false);
            };
            let ParamValue::Flag { value } = entry else {
                return Err("invalid_order_mode");
            };
            Ok(*value)
        };
        let minimum = |key: &[u8]| -> Result<Q, &'static str> {
            Ok(match amount(listing, key)? {
                Opt::Some { value } => value,
                Opt::None => Q::zero(),
            })
        };
        let sizes = SizeLimits {
            base_minimum: minimum(b"base_min_size")?,
            base_maximum: amount(listing, b"base_max_size")?,
            quote_minimum: minimum(b"quote_min_size")?.max(&minimum(b"min_market_funds")?),
            quote_maximum: amount(listing, b"quote_max_size")?,
        };
        let sizes = if sizes.base_minimum.is_zero()
            && sizes.quote_minimum.is_zero()
            && sizes.base_maximum == Opt::None
            && sizes.quote_maximum == Opt::None
        {
            None
        } else {
            Some(Box::new((sizes, positive(units)?.clone())))
        };
        Ok(Self {
            sizes,
            disabled: flag(b"trading_disabled")?
                || flag(b"is_disabled")?
                || flag(b"view_only")?
                || flag(b"cancel_only")?,
            limit_only: flag(b"limit_only")?,
            post_only: flag(b"post_only")?,
            auction: flag(b"auction_mode")?,
        })
    }

    pub fn quote_buy(&self, quantity: &Q) -> Result<(), &'static str> {
        if self.disabled || self.limit_only || self.post_only || self.auction {
            return Err("market_order_prohibited");
        }
        if !quantity.is_positive()
            || self
                .sizes
                .as_ref()
                .is_some_and(|b| !b.0.quote_allowed(quantity))
        {
            return Err("outside_quote_size");
        }
        Ok(())
    }

    /// Select the same execution mode for RFQ pricing and native submission.
    pub fn quote_post_only(&self, form: &crate::QuoteForm) -> Result<bool, &'static str> {
        let post_only = self.post_only || form.requires_post_only;
        self.limit_mode(post_only, false)?;
        Ok(post_only)
    }

    pub fn limit_mode(&self, post_only: bool, immediate: bool) -> Result<(), &'static str> {
        if self.disabled || (self.post_only && !post_only) {
            return Err("order_entry_prohibited");
        }
        if (self.auction && (immediate || post_only)) || (immediate && post_only) {
            return Err("incompatible_execution_mode");
        }
        Ok(())
    }

    pub fn lots(&self, lot: &PosQ, limit: &Q, available: &Q) -> Result<LotRange, &'static str> {
        let Some(bounds) = &self.sizes else {
            return Ok(LotRange {
                first: Q::one(),
                last: Rounding::Down.apply(&PosQ::one(), &available.over(Sign::Pos, lot)),
            });
        };
        Ok(order_lots(
            &bounds.0,
            lot,
            &bounds.1,
            positive(limit)?,
            available,
        ))
    }

    pub fn check_limit(&self, lot: &PosQ, limit: &Q, quantity: &Q) -> Result<(), &'static str> {
        let Opt::Some { value: count } = least_fills(quantity, lot) else {
            return Err("off_grid_order_size");
        };
        if !self.lots(lot, limit, quantity)?.contains(&count) {
            return Err("outside_order_size");
        }
        Ok(())
    }
}
