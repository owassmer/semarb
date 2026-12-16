//! One invitation consumes one right to quote. Its maker sides are alternative
//! exercises of the same submission, each sized on its own native price axis.
use super::{
    menu::{BookIndex, ActKind, Alternative},
    Leg, Order,
};
use crate::markout::cash::Venue;
use exact::{
    funding::{quote_order, QuoteSize},
    num::Q,
    opt::Opt,
    schema::Side,
};
use intake::admission::LimitMode;
use reading::outcome::Settlement;
use std::sync::Arc;
use view::{scoped_key, Act, GuardSource, QuoteGuard, RfqRecord, Stamp};

#[derive(Clone)]
pub struct QuotePlan {
    pub rfq_id: String,
    pub rfq_cut: u64,
    pub observed: Stamp,
    pub oldest_input_ns: u64,
    pub guards: Vec<QuoteGuard>,
    pub yes_bid: Q,
    pub no_bid: Q,
}

impl QuotePlan {
    pub fn action(&self, listing: exact::name::Agreement) -> Act {
        Act::RfqQuote {
            rfq_id: self.rfq_id.clone(),
            rfq_cut: self.rfq_cut,
            observed: self.observed,
            listing,
            yes_bid: self.yes_bid.clone(),
            no_bid: self.no_bid.clone(),
            rest_remainder: false,
        }
    }
}

/// The child touches are proposal inputs, not probabilities. The common
/// settlement worlds and conditional fill laws determine whether to act.
pub(super) fn price(
    rfq: &RfqRecord,
    form: &view::QuoteForm,
    index: &BookIndex,
) -> Result<QuotePlan, &'static str> {
    let mut guards = Vec::new();
    let mut oldest_input_ns = rfq.stamp.monotonic_ns;
    let mut touch = |listing: &exact::name::Agreement| {
        let cell = index.cell(&(rfq.origin.clone(), view::scoped_key(listing.id())))
            .ok_or("missing underlying book")?;
        let (bids, asks) = match (&cell.book, &cell.top) {
            (Some(book), _) => (&book.bids, &book.asks),
            (None, Some(top)) => (&top.bids, &top.asks),
            (None, None) => return Err("missing underlying book"),
        };
        let low = bids.first().ok_or("missing underlying bid")?.price;
        let high = asks.first().ok_or("missing underlying ask")?.price;
        if low.is_negative() || high.sub(&Q::one()).is_positive() || low.sub(&high).is_positive() {
            return Err("invalid binary touch");
        }
        let observed_ns = index.observed(&(rfq.origin.clone(), view::scoped_key(listing.id())))
            .ok_or("missing underlying book")?;
        oldest_input_ns = oldest_input_ns.min(observed_ns);
        guards.push(QuoteGuard {
            source: GuardSource::Book { origin: rfq.origin.clone(), listing: listing.clone() },
            low: Some(low.clone()),
            high: Some(high.clone()),
        });
        Ok((low, high))
    };
    let (yes_bid, no_bid) = if rfq.details.legs.is_empty() {
        let (bid, ask) = touch(&rfq.listing)?;
        (bid, Q::one().sub(&ask))
    } else {
        let mut miss_cost = Q::zero();
        let mut success_cost = Q::zero();
        let mut weakest = Q::one();
        for child in &rfq.details.legs {
            let (bid, ask) = match &child.yes_settlement_value {
                Some(value) => (value.clone(), value.clone()),
                None => touch(child.listing.as_ref().ok_or("missing child identity")?)?,
            };
            let (lo, hi) = match child.side.ok_or("missing child polarity")? {
                Side::Buy => (bid, ask),
                Side::Sell => (Q::one().sub(&ask), Q::one().sub(&bid)),
            };
            miss_cost = miss_cost.add(&Q::one().sub(&lo));
            success_cost = success_cost.add(&hi);
            weakest = weakest.min(&hi);
        }
        // At least k+1 misses defeat a ticket allowing k misses. At least
        // n-k successes are needed to pay it. Neither bound assumes independence.
        let n = u64::try_from(rfq.details.legs.len()).map_err(|_| "leg count")?;
        let k = match (&form.leg_misses, rfq.details.allowed_leg_misses) {
            (Some(_), Some(k)) => u64::from(k),
            (Some(_), None) => return Err("missing selected-leg threshold"),
            (None, None | Some(0)) => 0,
            (None, Some(_)) => return Err("unrepresentable leg allowance"),
        };
        if k >= n { return Err("invalid leg allowance"); }
        let divided = |q: &Q, d| {
            let size = exact::num::PosMag::from_u64(d).ok_or("zero threshold")?;
            Ok::<_, &'static str>(q.over(exact::num::Sign::Pos, &exact::num::PosQ::whole(size)))
        };
        let lower = Q::one().sub(&divided(&miss_cost, k + 1)?);
        let upper = if k == 0 { weakest } else { divided(&success_cost, n - k)? };
        (lower.max(&Q::zero()), Q::one().sub(&upper).max(&Q::zero()))
    };
    Ok(QuotePlan {
        rfq_id: rfq.rfq_id.clone(), rfq_cut: rfq.cut, observed: rfq.stamp,
        guards, oldest_input_ns, yes_bid, no_bid,
    })
}

pub(super) fn bind(
    rfq: &RfqRecord,
    account: &str,
    venue: &Arc<Venue>,
    settlement: &Arc<Settlement>,
    form: &view::QuoteForm,
    mut plan: QuotePlan,
) -> Result<Alternative, String> {
    use exact::amount::Rounding;
    let terms = venue.terms();
    let payout = terms.binary_unit()?;
    if payout != &Q::one() { return Err("quote price scale differs from binary book".into()); }
    let size = match (&rfq.qty, &rfq.details.target_cost) {
        (Some(quantity), None) => QuoteSize::Contracts { quantity: quantity.clone() },
        (None, Some(cash)) if form.cash_at_limit => QuoteSize::LimitNotional { cash: cash.clone() },
        (None, Some(cash)) => QuoteSize::SpendCap { cash: cash.clone() },
        _ => return Err("ambiguous RFQ quantity".into()),
    };
    let mode = if terms.conditions.quote_post_only(form)? {
        LimitMode::POST_ONLY
    } else {
        LimitMode::GTC
    };
    terms.require_fees(mode.immediate(), mode.post_only)?;
    let mut legs = Vec::new();
    for (side, bid) in [(Side::Buy, &mut plan.yes_bid), (Side::Sell, &mut plan.no_bid)] {
        if side == Side::Sell && !terms.admits_sell { *bid = Q::zero(); }
        if !bid.is_positive() { continue; }
        let limit = if side == Side::Buy { bid.clone() } else { payout.sub(bid) };
        let tick = terms.tick_at(&limit).ok_or("missing price band")?;
        *bid = Rounding::Down.apply(&tick, bid);
        if let Some(Q::Of { size, .. }) = &rfq.details.tick_size {
            *bid = Rounding::Down.apply(size, bid);
        }
        if bid.is_zero() { continue; }
        let Opt::Some { value: spec } = quote_order(
            side, bid, &size, payout, &terms.least_fill, &terms.finest_tick(),
        ) else { return Err("unrepresentable RFQ size".into()); };
        terms.conditions.check_limit(&spec.least_fill, &spec.limit, &spec.quantity)?;
        let order = Order {
            origin: rfq.origin.clone(), listing: scoped_key(rfq.listing.id()),
            side, mode, limit: spec.limit, quantity: spec.quantity, closing: false,
        };
        legs.push(Leg::claim(order, venue.clone(), settlement.clone())?.in_account(account));
    }
    let plan = Arc::new(plan);
    for leg in &mut legs { leg.quote = Some(plan.clone()); }
    let lots = vec![terms.least_fill.clone(); legs.len()];
    Alternative::orders(ActKind::RfqQuote, legs, lots, Vec::new())
}
