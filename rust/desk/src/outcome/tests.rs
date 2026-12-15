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
    let book = f.folded().market.book("coinbase", &listing).unwrap();
    let ask = book.asks.first().unwrap();
    let bid = book.bids.first().unwrap();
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
    assert_eq!(buy.order_intent().unwrap(), OrderIntent::BuyLong);
    assert_eq!(sell.order_intent().unwrap(), OrderIntent::SellLong);
    let reverse = buy.close_leg(&quantity, &bid.price, LimitMode::IOC).unwrap();
    assert_eq!(reverse.order_intent().unwrap(), OrderIntent::SellLong);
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

/// The recorded Kalshi fifteen-minute ETH market under its own fee schedule and contract terms:
/// the fold holding them, the listing's name, its venue and settlement terms, its least fill,
/// and the yes ask and bid it was declared with.
fn eth_market() -> (intake::Fold, Agreement, Arc<Venue>, Arc<reading::outcome::Settlement>, exact::num::PosQ, Q, Q) {
    let mut f = intake::Fold::new();
    // Kalshi's own declarations and the governing documents they cite: the
    // fee schedule an order trades under and the contract terms it pays under.
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    for frame in intake::provenance::load_scoped_bundle(&root, |_| false)
        .unwrap()
        .frames
    {
        // classified(wire_fact): the declaration bundle's frames are stated under their origin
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
    let ask = number(market["yes_ask_dollars"].as_str().unwrap()).unwrap();
    let bid = number(market["yes_bid_dollars"].as_str().unwrap()).unwrap();
    (f, name, venue, settlement, lot, ask, bid)
}

#[test]
fn a_claim_pays_its_award_at_settlement_and_closing_it_returns_its_collateral() {
    let (f, name, venue, settlement, lot, ask, bid) = eth_market();
    let _ = &f;
    let quantity = lot.to_q();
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
    let close_no = short.close_leg(&quantity, &ask, LimitMode::IOC).unwrap();
    for (leg, expected, slices) in [
        (&buy, OrderIntent::BuyLong, &at_ask),
        (&short, OrderIntent::BuyShort, &at_bid),
        (&close, OrderIntent::SellLong, &at_bid),
        (&close_no, OrderIntent::SellShort, &at_ask),
    ] {
        let intent = leg.order_intent().unwrap();
        assert_eq!(intent, expected);
        assert!(intent.yes_side() == leg.side);
        let result = leg.cash(&taken(slices, None)).unwrap();
        assert_eq!(intent.is_buy(), result.postings[0].amount.is_negative());
        let owned = match result.position {
            Position::Opened(lot) if intent.is_buy() => lot,
            Position::Closed(lot) if !intent.is_buy() => lot,
            Position::Opened(_) | Position::Closed(_) | Position::Unchanged => {
                panic!("intent does not produce the priced change of ownership")
            }
        };
        assert_eq!(intent.is_short_leg(), owned.side == Side::Sell);
    }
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

/// The decision on the recorded market: one take of its yes ask against holding, under no
/// evidence, under a conditional read with an edge, and under a rate of capital that its
/// lockup to the latest declared expiration does not repay.
mod decision {
    use super::super::{
        credal::{Accrual, CredalSet, JointRead, Law, OrderRef, Part},
        joint::{after_business_days, assemble, decide, decide_priced, exp_neg, Tier},
        menu::{declared_release, ActKind, Alternative, Menu, Scoped},
        world::{BankrollState, ClaimEntry, PoolAccount, WorldDomain},
    };
    use super::*;
    use exact::{
        instant::UtcInstant,
        logarithm::log_interval,
        num::{PosMag, Sign},
    };
    use std::collections::BTreeMap;
    use view::liquidity::LiquidityInventory;

    fn q(n: u64, d: u64) -> Q {
        Q::from_u64_ratio(Sign::Pos, n, PosMag::from_u64(d).unwrap())
    }

    fn some<T>(o: exact::opt::Opt<T>) -> T {
        match o {
            exact::opt::Opt::Some { value } => value,
            exact::opt::Opt::None => panic!("a value was stated"),
        }
    }

    /// The market's menu: holding, and buying `lots` least fills at its yes ask at once; a
    /// bankroll of $100 in one Kalshi pool; the clock ten minutes before the market's close.
    fn one_take(lots: u64) -> (Scoped, BankrollState, Leg) {
        let (f, name, venue, settlement, lot, ask, _) = eth_market();
        let numeraire = scoped_key(settlement.asset.id());
        let bankroll = BankrollState::new(
            numeraire.clone(),
            vec![PoolAccount {
                origin: "kalshi".into(),
                account: "control".into(),
                asset: numeraire.clone(),
                available_cash: Q::from_u64(100),
                numeraire_rate: Q::one(),
                maintenance_floor: Q::zero(),
            }],
            Vec::new(),
            Vec::new(),
        )
        .unwrap();
        let view::state::ScheduledTradingClose::Declared(close) =
            f.view().scheduled_trading_close(&name)
        else {
            panic!("the recorded market declares its close")
        };
        let ten_minutes = Q::from_u64(600 * 1_000_000_000);
        let now = UtcInstant::on(
            close.clock().clone(),
            close.ticks_ns().to_q().sub(&ten_minutes).floored().floor,
            close.precision().clone(),
        );
        let key = scoped_key(name.id());
        let claim = ClaimEntry {
            origin: "kalshi".into(),
            listing: key.clone(),
            venue: venue.clone(),
            settlement: settlement.clone(),
            admits_void_refund: true,
            close: declared_release(f.view(), &name),
        };
        assert!(claim.close.is_some(), "the market declares its latest expiration");
        let domain = WorldDomain::compile(vec![claim], &[], &[]).unwrap();
        let leg = Leg::claim(
            Order {
                origin: "kalshi".into(),
                listing: key,
                side: Side::Buy,
                mode: LimitMode::IOC,
                limit: ask,
                quantity: lot.to_q().mul(&Q::from_u64(lots)),
                closing: false,
            },
            venue,
            settlement,
        )
        .unwrap();
        let take = Alternative::orders(ActKind::Take, vec![leg.clone()], vec![lot], Vec::new()).unwrap();
        let menu = Menu::build(
            1,
            f.view().last_stamp().unwrap(),
            now.clone(),
            [0; 32],
            numeraire,
            domain,
            Arc::new(LiquidityInventory::at(f.folded(), &now)),
            Arc::new(Vec::new()),
            vec![Alternative::hold(), take],
            Vec::new(),
            Vec::new(),
        )
        .unwrap();
        (
            Scoped {
                cut: 1,
                chain: [0; 32],
                menus: vec![menu],
                refusals: BTreeMap::new(),
                timing: BTreeMap::new(),
            },
            bankroll,
            leg,
        )
    }

    /// A read of the take: filled and paid 0.90, filled and unpaid 0.05, unfilled and paid
    /// 0.03, unfilled and unpaid 0.02, within 1/100 in total variation.
    fn edge(leg: &Leg) -> CredalSet {
        let read = JointRead {
            cut: 1,
            orders: vec![OrderRef::of(leg)],
            cells: vec![
                (vec![(true, true)], q(90, 100)),
                (vec![(true, false)], q(5, 100)),
                (vec![(false, true)], q(3, 100)),
                (vec![(false, false)], q(2, 100)),
            ],
            radius: q(1, 100),
        };
        CredalSet::from_reads(&[read], 1).unwrap()
    }

    /// The market's menu with one more act: resting a bid of `lots` least fills at its yes bid.
    fn one_quote(lots: u64) -> (Scoped, BankrollState, Leg) {
        let (mut scoped, bankroll, take) = one_take(lots);
        let (_, _, venue, settlement, lot, _, bid) = eth_market();
        let leg = Leg::claim(
            Order {
                origin: "kalshi".into(),
                listing: take.listing.clone(),
                side: Side::Buy,
                mode: LimitMode::GTC,
                limit: bid,
                quantity: lot.to_q().mul(&Q::from_u64(lots)),
                closing: false,
            },
            venue,
            settlement,
        )
        .unwrap();
        let quote =
            Alternative::orders(ActKind::PassiveQuote, vec![leg.clone()], vec![lot], Vec::new()).unwrap();
        let menu = &scoped.menus[0];
        let rebuilt = Menu::build(
            menu.cut,
            menu.at,
            menu.now.clone(),
            [0; 32],
            bankroll.numeraire.clone(),
            menu.domain.clone(),
            menu.inventory.clone(),
            menu.reserved_uses.clone(),
            vec![Alternative::hold(), quote],
            Vec::new(),
            Vec::new(),
        )
        .unwrap();
        scoped.menus[0] = rebuilt;
        (scoped, bankroll, leg)
    }

    /// The laws of a resting quote: it fills while it rests at most `fill_most` of the time,
    /// and rests unfilled with `amount` dollars accrued at least `accrued` of the time.
    fn rested(leg: &Leg, fill_most: Q, amount: Q, accrued: Q, numeraire: &Key) -> CredalSet {
        CredalSet {
            laws: vec![
                Law::Event {
                    parts: vec![Part {
                        order: OrderRef::of(leg),
                        filled: Some(true),
                        paid: None,
                    }],
                    lower: Q::zero(),
                    upper: fill_most,
                },
                Law::Accrual(Box::new(Accrual {
                    order: OrderRef::of(leg),
                    asset: numeraire.clone(),
                    amount,
                    release: Some(Q::zero()),
                    lower: accrued,
                })),
            ],
        }
    }

    #[test]
    fn a_resting_quote_beats_holding_by_its_reward_only_while_its_fill_is_bounded() {
        let (scoped, bankroll, leg) = one_quote(10);
        let numeraire = bankroll.numeraire.clone();
        let decide_under = |credal: &CredalSet| {
            let joint = assemble(&scoped, &bankroll, credal, &BTreeMap::new()).unwrap();
            let decision = decide(&joint).unwrap();
            (decision.tier, decision.units.first().is_some_and(Q::is_positive))
        };
        // A dollar accrued nine times in ten, a fill at most once in a hundred: it rests.
        let paid = rested(&leg, q(1, 100), Q::one(), q(9, 10), &numeraire);
        assert!(decide_under(&paid) == (Some(Tier::CredalGrowth), true));
        // The same fill bound with no reward: a fill only ever loses, so it holds.
        let unpaid = CredalSet {
            laws: paid.laws[..1].to_vec(),
        };
        assert!(decide_under(&unpaid) == (None, false));
        // The same reward with the fill left to the adversary: it fills, and pays nothing.
        let unbounded = CredalSet {
            laws: paid.laws[1..].to_vec(),
        };
        assert!(decide_under(&unbounded) == (None, false));
        // A reward of a hundredth of a cent against a fill half the time: it holds.
        let thin = rested(&leg, q(1, 2), q(1, 10_000), q(9, 10), &numeraire);
        assert!(decide_under(&thin) == (None, false));
    }

    #[test]
    fn a_binding_budget_prices_its_pool_and_an_idle_one_locks_for_nothing() {
        // $100 behind a take of ten least fills: the budget is slack, so capital has no rate.
        let (scoped, bankroll, leg) = one_take(10);
        let idle = decide_priced(&scoped, &bankroll, &edge(&leg), &BTreeMap::new()).unwrap();
        assert!(idle.decision.tier == Some(Tier::CredalGrowth));
        assert!(idle.searches == 1 && idle.rates.is_empty());
        // The same take with cash for only some of it: the budget binds, the pool is priced at
        // its shadow price over the lock, and the take that set the price is still the decision.
        // (Most of the bankroll sits in a pool elsewhere, so it is the budget that stops the
        // take and not the wealth it risks.)
        let mut short = bankroll.clone();
        // Cash for three of the ten.
        short.pools[0].available_cash = idle.joint.reserved[0][0].mul(&Q::from_u64(3));
        short.pools.push(PoolAccount {
            origin: "elsewhere".into(),
            account: "control".into(),
            asset: bankroll.numeraire.clone(),
            available_cash: Q::from_u64(1000),
            numeraire_rate: Q::one(),
            maintenance_floor: Q::zero(),
        });
        let bound = decide_priced(&scoped, &short, &edge(&leg), &BTreeMap::new()).unwrap();
        assert!(bound.decision.tier == Some(Tier::CredalGrowth));
        assert!(bound.decision.units[0].is_positive());
        assert!(bound.decision.units[0] == Q::from_u64(3));
        assert!(bound.searches > 1);
        // The decision was certified at the rates before the raise it caused.
        assert!(bound.rates.is_empty());
        let row = bound.joint.pool_rows[0].unwrap();
        assert!(bound.decision.prices[row].is_positive());
    }

    #[test]
    fn a_lone_take_under_no_evidence_never_beats_holding() {
        let (scoped, bankroll, _) = one_take(10);
        let joint = assemble(&scoped, &bankroll, &CredalSet::vacuous(), &BTreeMap::new()).unwrap();
        let decision = decide(&joint).unwrap();
        // The adversary fills the take exactly where it loses: no certificate beats holding.
        assert!(decision.tier.is_none());
        assert!(decision.units == joint.hold);
    }

    #[test]
    fn a_conditional_read_with_an_edge_makes_the_take_beat_holding_certified() {
        let (scoped, bankroll, leg) = one_take(10);
        let joint = assemble(&scoped, &bankroll, &edge(&leg), &BTreeMap::new()).unwrap();
        let decision = decide(&joint).unwrap();
        assert!(decision.tier == Some(Tier::CredalGrowth));
        assert!(decision.units[0].is_positive());
        let (chosen, holding) = (decision.chosen.unwrap(), decision.holding.unwrap());
        assert!(chosen.lower.lower.compare(&holding.upper) == Cmp::Greater);
    }

    #[test]
    fn capital_locked_to_the_latest_expiration_at_a_high_rate_holds_instead() {
        let (scoped, bankroll, leg) = one_take(10);
        // A dollar freed earns 1/100000 a second: a week's lock costs it about e^-6.
        let rates = BTreeMap::from([(bankroll.pools[0].key(), q(1, 100_000))]);
        let joint = assemble(&scoped, &bankroll, &edge(&leg), &rates).unwrap();
        let decision = decide(&joint).unwrap();
        assert!(decision.tier.is_none());
    }

    #[test]
    fn the_exponential_enclosure_holds_its_bracket_and_precision() {
        let precision = q(1, 1_000_000_000);
        for x in [q(0, 1), q(1, 1000), q(1, 2), q(3, 1), q(25, 1)] {
            let (lo, hi) = exp_neg(&x, &precision).unwrap();
            assert!(lo.compare(&hi) != Cmp::Greater);
            if lo.is_positive() {
                // log(lo) <= -x <= log(hi)
                assert!(some(log_interval(&lo, 40)).upper.compare(&x.neg()) != Cmp::Greater);
            }
            assert!(some(log_interval(&hi, 40)).lower.compare(&x.neg()) != Cmp::Less);
            assert!(hi.sub(&lo).compare(&precision.add(&precision)) != Cmp::Greater);
        }
    }

    #[test]
    fn a_business_day_after_a_friday_ends_on_the_monday() {
        // 2026-12-11 was a Friday, day 20798 of the UTC clock; noon on it.
        let per_day = Q::from_u64(86_400 * 1_000_000_000);
        let friday_noon = Q::from_u64(20_798).mul(&per_day).add(&Q::from_u64(43_200 * 1_000_000_000));
        let end = after_business_days(&friday_noon, 1).unwrap();
        // The end of Monday 2026-12-14 is the start of day 20802.
        assert!(end == Q::from_u64(20_802).mul(&per_day));
        assert!(after_business_days(&friday_noon, 0).unwrap() == friday_noon);
    }

    #[test]
    fn wall_clock_search_bound_holds_cleanly_when_budget_expires() {
        let (scoped, bankroll, leg) = one_take(10);
        let credal = edge(&leg);
        let rates = BTreeMap::new();
        // Positive control: unbounded search acts cleanly with `timed_out == false`.
        let normal = super::super::joint::decide_priced_bounded(
            &scoped,
            &bankroll,
            &credal,
            &rates,
            None,
            false,
        )
        .unwrap();
        assert_eq!(normal.decision.tier, Some(Tier::CredalGrowth));
        assert!(!normal.decision.timed_out);
        // Adversarial control: expired budget aborts immediately, holds cleanly, and flags timeout.
        let expired = super::super::joint::decide_priced_bounded(
            &scoped,
            &bankroll,
            &credal,
            &rates,
            Some(std::time::Duration::ZERO),
            false,
        )
        .unwrap();
        assert_eq!(expired.decision.tier, None);
        assert!(expired.decision.timed_out);
        assert!(expired.decision.units == expired.joint.hold);
        assert!(expired
            .decision
            .refusals
            .contains_key("search: wall-clock budget exceeded"));
        // Replay control: `force_budget_hit = true` reproduces the exact timed-out hold deterministically.
        let replayed = super::super::joint::decide_priced_bounded(
            &scoped,
            &bankroll,
            &credal,
            &rates,
            None,
            true,
        )
        .unwrap();
        assert_eq!(replayed.decision.tier, None);
        assert!(replayed.decision.timed_out);
        assert!(replayed.decision.units == replayed.joint.hold);
    }
}

#[test]
fn the_actual_wallet_and_futures_pool_cannot_fund_the_same_trade_twice() {
    let mut fold = intake::Fold::declared().expect("declarations");
    fold.load_default_venue_terms().expect("governing evidence");
    let tape = evidence::read("tape-20261214T0615Z-coinbase/records.bin");
    let mut remaining = tape.as_slice();
    while !remaining.is_empty() {
        let (len, rest) = remaining.split_at(4);
        let size = usize::try_from(u32::from_le_bytes(len.try_into().expect("length"))).expect("size");
        let (body, next) = rest.split_at(size);
        let envelope = tape::record::decode_body(body).expect("record");
        let _ = fold.take(&envelope);
        remaining = next;
    }
    let view = fold.view();
    let usd = (b"asset".to_vec(), b"USD".to_vec());
    let mut compiler = reading::outcome::Compiler::default();
    let state = world::BankrollState::from_view(fold.folded(), &mut compiler, usd.clone())
        .expect("reconciled trading state");
    let listing = view.resolved_listing_by_code("coinbase", "SHP-20DEC30-CDE").expect("future");
    let at = view.current_utc().expect("clock");
    let accounts = state.pools.iter().filter(|p| p.origin == "coinbase").map(|p| p.account.as_str());
    let fcm = match intake::clearing::clearing_account(view, "coinbase", &listing, &at, accounts) {
        Ok(account) => account,
        Err(reason) => panic!("{reason}, pool refusals {:?}", state.refusals),
    };
    let k = state.pool_index("coinbase", Some(fcm), &usd).expect("FCM coordinate");
    let future = &state.pools[k];
    assert!(future.available_cash == Q::from_u64_ratio(
        exact::num::Sign::Pos, 10499, exact::num::PosMag::from_u64(100).expect("denominator")
    ));
    assert!(state.owned_cash(future, &Q::zero()).is_zero());
    assert!(state.pool_index("coinbase", None, &usd).is_err());
    assert!(state.shared.iter().any(|group| group.contains(&k)));
    let counted = state.pools.iter().fold(Q::zero(), |total, p| {
        let ledger = &view.accounts()[&p.key()];
        let cash = ledger.attested_total_cash.as_ref().expect("cash").min(&p.available_cash);
        total.add(&cash.mul(&p.numeraire_rate))
    });
    assert!(state.total_liquid_numeraire().expect("net owned cash").to_q() == counted);
}
