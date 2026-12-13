//! Controls on recorded venue data: the BTC-USD book and fee tier recorded
//! from Coinbase, and a Kalshi fifteen-minute ETH market as the venue
//! declared it, under the contract terms the listing cites.
use super::*;
use crate::markout::{
    tests::{coinbase_book, feed},
    Fold,
};
use exact::name::{Agreement, Scoped};
use intake::forecast::number;

fn level(price: &Q, qty: &Q) -> BookLevel {
    BookLevel {
        price: price.clone(),
        qty: qty.clone(),
    }
}
fn taken<'a>(slices: &'a [BookLevel], unit: Option<&'a Q>) -> Course<'a> {
    Course {
        slices,
        role: TermRole::Taker,
        unit,
    }
}
fn sum(outcome: &Outcome) -> Q {
    outcome
        .postings
        .iter()
        .fold(Q::zero(), |total, posting| total.add(&posting.amount))
}

#[test]
fn an_exchange_posts_both_assets_at_execution_and_an_unfilled_order_posts_nothing() {
    let (f, _) = coinbase_book();
    let listing = f
        .view()
        .resolved_listing_by_code("coinbase", "BTC-USD")
        .unwrap()
        .agreement;
    let book = f.view().book("coinbase", &listing).unwrap();
    let ask = book.asks.first().unwrap().clone();
    let bid = book.bids.first().unwrap().clone();
    let (venue, lot, ..) = Fold::venue(f.view(), "coinbase", &listing).unwrap();
    let venue = Arc::new(venue.unwrap());
    let Venue::Delivery(terms, exchange) = &*venue else {
        panic!("BTC-USD is an exchange of assets")
    };
    let quantity = lot.to_q();
    assert!(ask.qty.compare(&quantity) != Cmp::Less && bid.qty.compare(&quantity) != Cmp::Less);
    let order = |side, limit: &Q, closing| Order {
        origin: "coinbase".into(),
        listing: scoped_key(listing.id()),
        side,
        mode: LimitMode::IOC,
        limit: limit.clone(),
        quantity: quantity.clone(),
        closing,
    };
    let delivered = quantity.mul(&terms.contract_size);

    let buy = Leg::delivery(order(Side::Buy, &ask.price, false), venue.clone()).unwrap();
    let at_ask = [level(&ask.price, &quantity)];
    let bought = buy.cash(&taken(&at_ask, None)).unwrap();
    assert!(bought.position == Position::Unchanged);
    let [quote, base] = bought.postings.as_slice() else {
        panic!("an exchange posts its two assets")
    };
    assert!(quote.asset == scoped_key(exchange.quote.id()) && quote.due == Due::Execution);
    assert!(base.asset == scoped_key(exchange.base.id()) && base.due == Due::Execution);
    // The buyer receives exactly the base bought and pays its principal and a fee.
    assert!(base.amount == delivered);
    assert!(quote.amount.add(&delivered.mul(&ask.price)).is_negative());

    let sell = Leg::delivery(order(Side::Sell, &bid.price, false), venue.clone()).unwrap();
    let at_bid = [level(&bid.price, &quantity)];
    let sold = sell.cash(&taken(&at_bid, None)).unwrap();
    let [proceeds, given] = sold.postings.as_slice() else {
        panic!("an exchange posts its two assets")
    };
    assert!(given.amount == delivered.neg());
    assert!(proceeds.amount.is_positive());
    assert!(proceeds.amount.sub(&delivered.mul(&bid.price)).is_negative());
    // Bought and sold back, the base is flat and the quote is down the spread and two fees.
    assert!(base.amount.add(&given.amount).is_zero());
    let spread = delivered.mul(&ask.price.sub(&bid.price));
    assert!(quote.amount.add(&proceeds.amount).add(&spread).is_negative());

    // What does not execute posts nothing and leaves nothing held.
    let unfilled = buy.cash(&taken(&[], None)).unwrap();
    assert!(unfilled.postings.is_empty() && unfilled.position == Position::Unchanged);

    // Not a course of this order: a price beyond its limit, more than it
    // asked for, an empty execution, a determination on an exchange.
    let beyond = [level(&ask.price.add(&Q::one()), &quantity)];
    assert!(buy.cash(&taken(&beyond, None)).is_err());
    let twice = [at_ask[0].clone(), at_ask[0].clone()];
    assert!(buy.cash(&taken(&twice, None)).is_err());
    let empty = [level(&ask.price, &Q::zero())];
    assert!(buy.cash(&taken(&empty, None)).is_err());
    assert!(buy.cash(&taken(&at_ask, Some(&Q::one()))).is_err());
    assert!(Leg::delivery(order(Side::Buy, &ask.price, true), venue.clone()).is_err());
    let mut none = order(Side::Buy, &ask.price, false);
    none.quantity = Q::zero();
    assert!(Leg::delivery(none, venue.clone()).is_err());
}

#[test]
fn a_claim_pays_its_award_at_settlement_and_closing_it_returns_its_collateral() {
    let mut f = intake::Fold::new();
    // Kalshi's own declarations and the governing documents they cite: the
    // fee schedule an order trades under and the contract terms it pays under.
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    for frame in intake::provenance::load_scoped_bundle(&root, |_| false)
        .unwrap()
        .frames
    {
        if frame.origin == "kalshi" || frame.origin == intake::provenance::DOCUMENT_ORIGIN {
            feed(&mut f, frame.origin, frame.channel, frame.payload, 200);
        }
    }
    let rows: Vec<serde_json::Value> =
        serde_json::from_str(include_str!("eth_leg.json")).unwrap();
    let body = rows[0]["body"].as_str().unwrap();
    let declared: serde_json::Value = serde_json::from_str(body).unwrap();
    let market = &declared["markets"][0];
    // The series' fee type selects the fee schedule its markets trade under.
    feed(
        &mut f,
        "kalshi".into(),
        "rest/series".into(),
        serde_json::to_vec(&serde_json::json!({
            "series":{"ticker":"KXETH15M","fee_type":"quadratic","fee_multiplier":1}
        }))
        .unwrap(),
        200,
    );
    // The market as the venue declared it, inside its event: the event
    // names the series, and the fee type reaches the market through it.
    feed(
        &mut f,
        "kalshi".into(),
        "rest/events".into(),
        serde_json::to_vec(&serde_json::json!({"events":[{
            "event_ticker": market["event_ticker"],
            "series_ticker": "KXETH15M",
            "markets": [market],
        }]}))
        .unwrap(),
        200,
    );
    let name = Agreement::of(Scoped::of(
        b"kalshi market",
        market["ticker"].as_str().unwrap().as_bytes(),
    ));
    let listing = f.view().listing(&name).unwrap();
    let (venue, lot, ..) = Fold::venue(f.view(), "kalshi", &name).unwrap();
    let venue = Arc::new(venue.unwrap());
    assert!(matches!(&*venue, Venue::Claim(_)));
    let settlement = Arc::new(
        reading::outcome::Compiler::default()
            .compile(f.view(), &listing)
            .unwrap(),
    );
    let quantity = lot.to_q();
    let ask = number(market["yes_ask_dollars"].as_str().unwrap()).unwrap();
    let bid = number(market["yes_bid_dollars"].as_str().unwrap()).unwrap();
    let order = |side, limit: &Q, closing| Order {
        origin: "kalshi".into(),
        listing: scoped_key(name.id()),
        side,
        mode: LimitMode::IOC,
        limit: limit.clone(),
        quantity: quantity.clone(),
        closing,
    };
    let full = match &settlement.law {
        reading::outcome::Law::Complement { full, .. } => full.clone(),
        reading::outcome::Law::Premium { .. } | reading::outcome::Law::Exchange(_) => {
            panic!("a binary market pays a fixed sum across its two sides")
        }
    };
    let asset = scoped_key(settlement.asset.id());

    let buy = Leg::claim(
        order(Side::Buy, &ask, false),
        venue.clone(),
        settlement.clone(),
    )
    .unwrap();
    let at_ask = [level(&ask, &quantity)];
    // Until its listing is determined the bought claim is held.
    let open = buy.cash(&taken(&at_ask, None)).unwrap();
    let [paid] = open.postings.as_slice() else {
        panic!("an execution posts once")
    };
    assert!(paid.asset == asset && paid.due == Due::Execution);
    // Principal and a positive fee, and the fee is less than the principal.
    let principal = quantity.mul(&ask);
    assert!(paid.amount.add(&principal).is_negative());
    assert!(paid.amount.add(&principal).add(&principal).is_positive());
    assert!(
        open.position
            == Position::Opened(Holding {
                listing: scoped_key(name.id()),
                side: Side::Buy,
                quantity: quantity.clone(),
            })
    );
    // Determined at the full unit it is paid the whole sum, on the terms'
    // payment schedule; determined at nothing it is paid nothing. The
    // execution posted the same either way.
    let won = buy.cash(&taken(&at_ask, Some(&full))).unwrap();
    let lost = buy.cash(&taken(&at_ask, Some(&Q::zero()))).unwrap();
    assert!(won.position == Position::Unchanged && lost.position == Position::Unchanged);
    assert!(won.postings[0] == *paid && lost.postings[0] == *paid);
    assert!(won.postings[1].amount == quantity.mul(&full));
    assert!(won.postings[1].due == Due::Settlement(settlement.schedule.clone()));
    assert!(lost.postings[1].amount.is_zero());
    assert!(sum(&won).is_positive() && sum(&lost) == paid.amount);
    // The other side of the same sum: a sale opened at the bid is paid
    // what the purchase is not.
    let short = Leg::claim(
        order(Side::Sell, &bid, false),
        venue.clone(),
        settlement.clone(),
    )
    .unwrap();
    let at_bid = [level(&bid, &quantity)];
    let short_won = short.cash(&taken(&at_bid, Some(&Q::zero()))).unwrap();
    let short_lost = short.cash(&taken(&at_bid, Some(&full))).unwrap();
    assert!(short_won.postings[1].amount == quantity.mul(&full));
    assert!(short_lost.postings[1].amount.is_zero());

    // Selling the held claim back at the bid closes it: the venue returns
    // its collateral with the execution and no award follows.
    let close = Leg::claim(order(Side::Sell, &bid, true), venue.clone(), settlement.clone())
        .unwrap();
    let closed = close.cash(&taken(&at_bid, Some(&full))).unwrap();
    let [returned] = closed.postings.as_slice() else {
        panic!("a closing execution posts once")
    };
    assert!(returned.amount.is_positive());
    assert!(returned.amount.sub(&quantity.mul(&bid)).is_negative());
    assert!(
        closed.position
            == Position::Closed(Holding {
                listing: scoped_key(name.id()),
                side: Side::Buy,
                quantity: quantity.clone(),
            })
    );
    // Bought at the ask and closed at the bid, the claim is gone and the
    // cash is down the spread and two fees.
    let spread = quantity.mul(&ask.sub(&bid));
    assert!(paid.amount.add(&returned.amount).add(&spread).is_negative());

    // Not a course of this order: an award above the declared sum, and
    // terms cited for another listing or of another kind.
    assert!(buy
        .cash(&taken(&at_ask, Some(&full.add(&Q::one()))))
        .is_err());
    let mut other = order(Side::Buy, &ask, false);
    other.listing = (b"kalshi market".to_vec(), b"another".to_vec());
    assert!(Leg::claim(other, venue.clone(), settlement.clone()).is_err());
    assert!(Leg::delivery(order(Side::Buy, &ask, false), venue).is_err());
}
