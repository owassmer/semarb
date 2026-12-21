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
pub(super) fn eth_market() -> (intake::Fold, Agreement, Arc<Venue>, Arc<reading::outcome::Settlement>, exact::num::PosQ, Q, Q) {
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
    let sale = close.clone().in_account("owner");
    let sale_read = credal::OrderRef::of(&sale);
    let doubled = sale.with_quantity(quantity.add(&quantity)).unwrap();
    let larger = credal::OrderRef::of(&doubled);
    let validity = credal::OrderRef::validity([(&sale_read, 3), (&larger, 5), (&larger, 7)]);
    assert_eq!(validity(&sale), Some(3));
    assert_eq!(validity(&doubled), Some(5));
    assert_eq!(validity(&short), None);
    assert_eq!(validity(&close), None);
    for reads in [[sale_read.clone(), larger.clone()], [larger.clone(), sale_read.clone()]] {
        let covers = credal::OrderRef::coverage(&reads);
        for leg in [&sale, &doubled, &short, &close, &sale.with_quantity(doubled.quantity.add(&quantity)).unwrap()] {
            assert_eq!(covers(leg), reads.iter().any(|read| read.covers(leg)));
        }
    }
    assert!(sale_read.covers(&sale));
    assert!(!sale_read.covers(&short.clone().in_account("owner")));
    assert!(!sale_read.covers(&close.clone().in_account("other")));
    assert!(!sale_read.covers(&sale.with_quantity(quantity.add(&quantity)).unwrap()));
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
pub(super) mod decision {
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
    pub(in crate::outcome) fn one_take(lots: u64) -> (Scoped, BankrollState, Leg) {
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
            Arc::new(LiquidityInventory::at(f.folded(), &now).into()),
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
    pub(in crate::outcome) fn edge(leg: &Leg) -> CredalSet {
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

    #[test]
    fn zstar_market_agnostic_joint_read_binds_authenticated_legs_and_supersedes_legacy_fill_heuristics() {
        let (mut scoped, mut bankroll, base_leg) = one_take(10);
        let acct = bankroll.pools[0].account.clone();
        let auth_leg = base_leg.clone().in_account(&acct);
        assert_eq!(auth_leg.account.as_deref(), Some(acct.as_str()));

        // Rebuild the menu with the authenticated leg (matching live `Scoped::from_snapshot`).
        let menu = scoped.menus.remove(0);
        let lot = menu.alternatives[1].lots[0].clone();
        let auth_take = Alternative::orders(
            ActKind::Take,
            vec![auth_leg.clone()],
            vec![lot],
            Vec::new(),
        )
        .unwrap();
        let rebuilt = Menu::build(
            menu.cut,
            menu.at,
            menu.now.clone(),
            menu.chain,
            bankroll.numeraire.clone(),
            menu.domain.clone(),
            menu.inventory.clone(),
            Arc::new(Vec::new()),
            vec![Alternative::hold(), auth_take],
            Vec::new(),
            Vec::new(),
        )
        .unwrap();
        scoped.menus.push(rebuilt);
        // Ensure bankroll has plenty of headroom.
        bankroll.pools[0].available_cash = Q::from_u64(1_000);

        // Causally isolated `$Z^*$` `OrderRef` always sets `account: None, closing: false`.
        let mut zstar_order = OrderRef::of(&base_leg);
        zstar_order.account = None;
        zstar_order.closing = false;

        // Positive controls: covers authenticated opening & closing legs at <= quantity.
        assert!(zstar_order.covers(&auth_leg));
        let mut auth_closing = auth_leg.clone();
        auth_closing.closing = true;
        assert!(zstar_order.covers(&auth_closing));
        let validity = OrderRef::validity([(&zstar_order, 42)]);
        assert_eq!(validity(&auth_leg), Some(42));
        assert_eq!(validity(&auth_closing), Some(42));

        // Adversarial controls: oversized leg, wrong side, or wrong limit must NOT match.
        let bigger = auth_leg
            .with_quantity(auth_leg.quantity.add(&Q::one()))
            .unwrap();
        assert!(!zstar_order.covers(&bigger));
        assert_eq!(validity(&bigger), None);
        let mut other_side = auth_leg.clone();
        other_side.side = Side::Sell;
        assert!(!zstar_order.covers(&other_side));

        let read = JointRead {
            cut: 1,
            orders: vec![zstar_order.clone()],
            cells: vec![
                (vec![(true, true)], q(90, 100)),
                (vec![(true, false)], q(5, 100)),
                (vec![(false, true)], q(3, 100)),
                (vec![(false, false)], q(2, 100)),
            ],
            radius: q(1, 100),
        };
        let zstar_only = CredalSet::from_reads(&[read], 1).unwrap();
        let pure = super::super::joint::decide_priced(
            &scoped,
            &bankroll,
            &zstar_only,
            &BTreeMap::new(),
        )
        .unwrap();
        assert_eq!(
            pure.decision.tier,
            Some(Tier::CredalGrowth),
            "causally isolated Z* JointRead must certify authenticated live legs"
        );
        assert!(pure.decision.units[0].is_positive());

        // Sovereignty control: conflicting legacy pre-Z* marginal/conditional fill laws in the
        // same CredalSet (which would contradict P(fill) <= 0.97 if applied!) must be ignored
        // whenever a calibrated Z* JointRead already covers the leg.
        let mut mixed = zstar_only.clone();
        let legacy_ref = OrderRef::of(&auth_leg);
        mixed.laws.push(Law::Event {
            parts: vec![super::super::credal::Part {
                order: legacy_ref.clone(),
                filled: Some(true),
                paid: None,
            }],
            lower: q(999, 1_000),
            upper: Q::one(),
        });
        mixed.laws.push(Law::ConditionalFill {
            order: Box::new(legacy_ref),
            positive: false,
            lower: Q::one(),
        });
        let sovereign = super::super::joint::decide_priced(
            &scoped,
            &bankroll,
            &mixed,
            &BTreeMap::new(),
        )
        .unwrap();
        assert_eq!(sovereign.decision.tier, Some(Tier::CredalGrowth));
        assert!(sovereign.decision.units == pure.decision.units);
    }

    #[test]
    fn zstar_multi_lot_realistic_edge_preserves_size_invariant_settlement_marginals() {
        // Real live books have displayed depth >> 1 lot (e.g., 500 contracts vs 1-contract lot).
        // `CredalSet::from_reads` must emit exact TV-ball settlement marginals (`filled: None`)
        // so `P(paid = false) <= Q(T,F) + Q(F,F) + radius` transfers cleanly to 1-lot units.
        let (mut scoped, mut bankroll, base_leg) = one_take(500);
        let acct = bankroll.pools[0].account.clone();
        // Set ask to 0.50 (50c) with 500-contract displayed depth and 1-contract lot size.
        let menu = scoped.menus.remove(0);
        let lot = menu.alternatives[1].lots[0].clone();
        let mut auth_leg = base_leg.clone().in_account(&acct);
        auth_leg.limit = q(50, 100);
        let auth_take = Alternative::orders(
            ActKind::Take,
            vec![auth_leg.clone()],
            vec![lot],
            Vec::new(),
        )
        .unwrap();
        let rebuilt = Menu::build(
            menu.cut,
            menu.at,
            menu.now.clone(),
            menu.chain,
            bankroll.numeraire.clone(),
            menu.domain.clone(),
            menu.inventory.clone(),
            Arc::new(Vec::new()),
            vec![Alternative::hold(), auth_take],
            Vec::new(),
            Vec::new(),
        )
        .unwrap();
        scoped.menus.push(rebuilt);
        bankroll.pools[0].available_cash = Q::from_u64(1_000);

        // Causally isolated multi-lot `$Z^*$` order read (`quantity = 500 * lot`, `account = None`).
        let mut zstar_order = OrderRef::of(&auth_leg);
        zstar_order.account = None;
        zstar_order.closing = false;

        // Positive control: realistic +5c edge `(T,T)=0.50, (T,F)=0.40, (F,T)=0.05, (F,F)=0.05`,
        // `radius=0.01` at `ask = 0.50`. With exact TV-ball marginal `P(Y=false) <= 0.46`,
        // `EV >= 0.49*0.50 - 0.46*0.50 = +0.015 > 0` (net of Kalshi ~1.75c fee on 1ct, test
        // +6c edge: (T,T)=0.52, (T,F)=0.38, (F,T)=0.05, (F,F)=0.05 => P(T,T)>=0.51, P(Y=F)<=0.44).
        // Without the size-invariant settlement marginal, adversary sets P(T,T)=0.51, P(T,F)=0.49
        // => gross EV = +0.01 < Kalshi taker fee (~0.0175), silently killing the trade!
        let winning = JointRead {
            cut: 1,
            orders: vec![zstar_order.clone()],
            cells: vec![
                (vec![(true, true)], q(52, 100)),
                (vec![(true, false)], q(38, 100)),
                (vec![(false, true)], q(5, 100)),
                (vec![(false, false)], q(5, 100)),
            ],
            radius: q(1, 100),
        };
        let win_laws = CredalSet::from_reads(&[winning], 1).unwrap();
        let acted = super::super::joint::decide_priced(
            &scoped,
            &bankroll,
            &win_laws,
            &BTreeMap::new(),
        )
        .unwrap();
        assert_eq!(
            acted.decision.tier,
            Some(Tier::CredalGrowth),
            "realistic +7c multi-lot Z* edge must certify via size-invariant settlement marginals"
        );
        assert!(acted.decision.units[0].is_positive());

        // Adversarial control: zero-edge read `(T,T)=0.45, (T,F)=0.45, (F,T)=0.05, (F,F)=0.05`
        // at `ask = 0.50` must still refuse cleanly.
        let flat = JointRead {
            cut: 1,
            orders: vec![zstar_order],
            cells: vec![
                (vec![(true, true)], q(45, 100)),
                (vec![(true, false)], q(45, 100)),
                (vec![(false, true)], q(5, 100)),
                (vec![(false, false)], q(5, 100)),
            ],
            radius: q(1, 100),
        };
        let flat_laws = CredalSet::from_reads(&[flat], 1).unwrap();
        let held = super::super::joint::decide_priced(
            &scoped,
            &bankroll,
            &flat_laws,
            &BTreeMap::new(),
        )
        .unwrap();
        assert!(held.decision.tier.is_none());
    }

    #[test]
    fn zstar_cross_venue_two_leg_joint_read_couples_separate_scopes_without_cartesian_merge() {
        // Two completely separate single-claim scopes on two different funded venues ("kalshi"
        // and "polymarket-us") with NO System One Gamma merge. Each leg alone at ask = 0.44
        // (net cost ~0.4575 after Kalshi fee) fails worst-case credal EV under wide radius 0.06
        // (marginal P(Y_k=T) = 0.50 - 0.06 = 0.44 < 0.4575), yet a single 2-leg cross-venue
        // `$Z^*$` `JointRead` stating near-complementary joint settlement (`P(F,F) = 0.00 <= 0.06`)
        // couples the two separate scopes via multi-scope `JointAtom`s and certifies buying BOTH!
        let (mut s1, mut bankroll, base_leg) = one_take(50);
        let acct1 = bankroll.pools[0].account.clone();
        let menu1_raw = s1.menus.remove(0);
        let lot = menu1_raw.alternatives[1].lots[0].clone();

        let mut leg1 = base_leg.clone().in_account(&acct1);
        leg1.limit = q(44, 100);
        let take1 = Alternative::orders(
            ActKind::Take,
            vec![leg1.clone()],
            vec![lot.clone()],
            Vec::new(),
        )
        .unwrap();
        let menu1 = Menu::build(
            menu1_raw.cut,
            menu1_raw.at,
            menu1_raw.now.clone(),
            menu1_raw.chain,
            bankroll.numeraire.clone(),
            menu1_raw.domain.clone(),
            menu1_raw.inventory.clone(),
            Arc::new(Vec::new()),
            vec![Alternative::hold(), take1],
            Vec::new(),
            Vec::new(),
        )
        .unwrap();

        // Scope 2: distinct venue ("polymarket-us") and distinct listing key.
        let pmus_listing = (b"polymarket-us market".to_vec(), b"eth-15m-alt".to_vec());
        let pmus_acct = "pmus-acct".to_owned();
        let mut claim2 = menu1_raw.domain.claims[0].clone();
        claim2.origin = "polymarket-us".to_owned();
        claim2.listing = pmus_listing.clone();
        let domain2 = WorldDomain::compile(vec![claim2], &[], &[]).unwrap();
        let mut leg2 = base_leg.clone().in_account(&pmus_acct);
        leg2.origin = "polymarket-us".to_owned();
        leg2.listing = pmus_listing;
        leg2.limit = q(44, 100);
        let take2 = Alternative::orders(
            ActKind::Take,
            vec![leg2.clone()],
            vec![lot],
            Vec::new(),
        )
        .unwrap();
        let menu2 = Menu::build(
            menu1_raw.cut,
            menu1_raw.at,
            menu1_raw.now.clone(),
            menu1_raw.chain,
            bankroll.numeraire.clone(),
            Arc::new(domain2),
            menu1_raw.inventory.clone(),
            Arc::new(Vec::new()),
            vec![Alternative::hold(), take2],
            Vec::new(),
            Vec::new(),
        )
        .unwrap();

        bankroll.pools[0].available_cash = Q::from_u64(1_000);
        let mut pool2 = bankroll.pools[0].clone();
        pool2.origin = "polymarket-us".to_owned();
        pool2.account = pmus_acct;
        bankroll.pools.push(pool2);
        let scoped = Scoped {
            cut: 1,
            chain: [0; 32],
            menus: vec![menu1, menu2],
            refusals: BTreeMap::new(),
            timing: BTreeMap::new(),
        };

        // Causally isolated 2-leg cross-venue `$Z^*$` `JointRead` (both `account: None`).
        let mut o1 = OrderRef::of(&leg1);
        o1.account = None;
        o1.closing = false;
        let mut o2 = OrderRef::of(&leg2);
        o2.account = None;
        o2.closing = false;

        // Near-complementary outcomes: (Y1=T, Y2=F) = 0.50, (Y1=F, Y2=T) = 0.50, both fill whole.
        // Under TV radius 0.05 (at ask=0.44, net cost ~0.4575 after Kalshi fee):
        // - Uncoupled solo legs: P(F=T,Y=T) >= 0.45, P(Y=F) <= 0.55 => EV = 0.45*0.5425 - 0.55*0.4575 = -0.0075 < 0 (REFUSED!)
        // - Coupled 2-leg JointRead: multi-scope JointAtom enforces P(Y1=F,Y2=F) <= 0.05, so
        //   P(Y1=F)+P(Y2=F) <= 1.05 => pair EV >= 0.90*0.5425 - 1.05*0.4575 = +0.0079 > 0 (CERTIFIED!)
        let mut cells: Vec<(Vec<(bool, bool)>, Q)> = Vec::new();
        for f1 in [false, true] {
            for y1 in [false, true] {
                for f2 in [false, true] {
                    for y2 in [false, true] {
                        let mass = match (f1, y1, f2, y2) {
                            (true, true, true, false) | (true, false, true, true) => q(50, 100),
                            _ => Q::zero(),
                        };
                        cells.push((vec![(f1, y1), (f2, y2)], mass));
                    }
                }
            }
        }
        let joint_read = JointRead {
            cut: 1,
            orders: vec![o1.clone(), o2.clone()],
            cells,
            radius: q(5, 100),
        };
        let laws = CredalSet::from_reads(&[joint_read], 1).unwrap();

        // Control 1 (proves cross-scope coupling is load-bearing!): each leg alone with its own
        // 1-leg marginal cannot beat Hold under radius 0.05.
        let solo_read = |order: OrderRef| JointRead {
            cut: 1,
            orders: vec![order],
            cells: vec![
                (vec![(true, true)], q(50, 100)),
                (vec![(true, false)], q(50, 100)),
                (vec![(false, true)], Q::zero()),
                (vec![(false, false)], Q::zero()),
            ],
            radius: q(5, 100),
        };
        let solo_laws = CredalSet::from_reads(&[solo_read(o1), solo_read(o2)], 1).unwrap();
        let uncoupled = super::super::joint::decide_priced(
            &scoped,
            &bankroll,
            &solo_laws,
            &BTreeMap::new(),
        )
        .unwrap();
        assert!(
            uncoupled.decision.tier.is_none(),
            "without cross-scope joint coupling, neither 50% leg beats ask=0.44+fee under radius 0.06"
        );

        // Positive control: the SINGLE 2-leg cross-venue JointRead couples both separate scopes
        // via multi-scope `JointAtom`s and certifies buying BOTH legs!
        let coupled = super::super::joint::decide_priced(
            &scoped,
            &bankroll,
            &laws,
            &BTreeMap::new(),
        )
        .unwrap();
        assert_eq!(
            coupled.decision.tier,
            Some(Tier::CredalGrowth),
            "2-leg cross-venue Z* JointRead must certify hedged pair across separate scopes"
        );
        assert!(
            coupled.decision.units[0].is_positive() && coupled.decision.units[1].is_positive(),
            "must take BOTH Kalshi and PMUS legs jointly"
        );
    }

    #[test]
    fn passive_quote_coordinates_follow_the_admitted_batch() {
        let (scoped, _, _) = one_quote(10);
        let batch = &scoped.menus[0].alternatives;
        assert_eq!(batch.passive_quotes(), &[1]);
        let mut changed = batch.clone();
        changed.insert(1, one_take(10).0.menus[0].alternatives[1].clone());
        assert_eq!(changed.passive_quotes(), &[2]);
        changed.pop();
        assert!(changed.passive_quotes().is_empty());
        assert_eq!(batch.passive_quotes(), &[1]);
    }

    /// The market's menu with one more act: resting a bid of `lots` least fills at its yes bid.
    pub(in crate::outcome) fn one_quote(lots: u64) -> (Scoped, BankrollState, Leg) {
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

    #[test]
    fn a_bilateral_quote_is_one_indivisible_column_with_exclusive_exercises() {
        let (mut scoped, bankroll, mut yes) = one_quote(10);
        let menu = &mut scoped.menus[0];
        let book_read = OrderRef::of(&yes);
        let plan = Arc::new(crate::outcome::rfq::QuotePlan {
            rfq_id: "request".into(),
            rfq_cut: menu.cut,
            observed: menu.at,
            oldest_input_ns: menu.at.monotonic_ns,
            guards: Vec::new(),
            yes_bid: yes.limit.clone(),
            no_bid: q(1, 4),
        });
        yes.quote = Some(plan.clone());
        let mut no = yes.clone();
        no.side = Side::Sell;
        no.limit = Q::one().sub(&plan.no_bid);
        assert!(!book_read.covers(&yes));
        let lot = menu.alternatives[1].lots[0].clone();
        let one = |leg: &Leg| leg.reserve().unwrap().iter()
            .filter(|p| p.amount.is_negative())
            .fold(Q::zero(), |total, p| total.add(&p.amount.neg()));
        let cap = one(&yes).max(&one(&no));
        menu.alternatives[1] = Alternative::orders(
            ActKind::RfqQuote, vec![yes, no], vec![lot.clone(), lot], Vec::new(),
        ).unwrap();
        let joint = assemble(&scoped, &bankroll, &CredalSet { laws: Vec::new() }, &BTreeMap::new()).unwrap();
        assert_eq!(joint.columns.len(), 1);
        assert!(joint.columns[0].units == Q::one());
        assert!(joint.columns[0].debits == vec![(0, cap)]);
        let scope = &joint.problem.domain.scopes[0];
        assert_eq!(scope.legs.len(), 2);
        for world in 0..scope.worlds {
            assert!(scope.terms.iter().any(|term| term.world == world && term.legs == [0, 1]
                && term.coefficient == Q::one().neg() && joint.problem.domain.bounds[term.row].is_zero()));
        }
        assert!(decide(&joint).unwrap().tier.is_none());
    }

    /// The laws of a resting quote: it fills while it rests at most `fill_most` of the time,
    /// and rests unfilled with `amount` dollars accrued at least `accrued` of the time.
    fn rested(leg: &Leg, fill_most: Q, amount: Q, accrued: Q, numeraire: &Key) -> CredalSet {
        CredalSet {
            laws: vec![
                Law::Contact {
                    order: Box::new(OrderRef::of(leg)),
                    upper: fill_most,
                },
                Law::Accrual(Box::new(Accrual {
                    order: OrderRef::of(leg),
                    asset: numeraire.clone(),
                    amount,
                    seconds: Q::one(),
                    release: Some(Q::zero()),
                    lower: accrued,
                })),
            ],
        }
    }

    #[test]
    fn maintained_quote_credit_matches_cold_on_amount_size_and_capital_clock_changes() {
        use crate::outcome::joint::{FundingState, LawBook, PricingCut};
        let (scoped, bankroll, leg) = one_quote(10);
        let state = FundingState::default();
        let asset = &bankroll.numeraire;
        for (amount, size, rate) in [
            (q(2, 3), Q::one(), Q::zero()),
            (q(2, 3), Q::one(), Q::zero()),
            (q(2, 3), Q::one(), q(1, 100)),
            (q(2, 3), q(2, 1), Q::zero()),
            (q(3, 7), q(2, 1), Q::zero()),
        ] {
            let mut quote = leg.clone();
            quote.quantity = leg.quantity.mul(&size);
            let mut laws = rested(&quote, q(1, 100), amount.clone(), q(9, 10), asset);
            let Law::Accrual(credit) = &mut laws.laws[1] else { panic!("missing reward") };
            credit.release = Some(q(3, 1));
            let rates = if rate.is_zero() { BTreeMap::new() } else {
                BTreeMap::from([(bankroll.pools[0].key(), rate.clone())])
            };
            let book = LawBook::new(&laws.laws, &[]);
            let warm = PricingCut::new(&scoped, &bankroll).maintain(&state)
                .assemble_bounded(&book, &rates, None).unwrap().unwrap();
            let cold = assemble(&scoped, &bankroll, &laws, &rates).unwrap();
            assert!(warm.problem.domain == cold.problem.domain);
            if rate.is_zero() {
                let lot = &warm.columns[0].unit[0].quantity;
                let expected = proposer::qmath::q_div(&amount.mul(lot), &quote.quantity).unwrap()
                    .over(Sign::Pos, &warm.wealth_scale);
                let rewards = &warm.problem.domain.scopes[0].legs[1].cash;
                assert!(!rewards.is_empty() && rewards.iter().all(|q| q == &expected));
            }
        }
    }

    #[test]
    fn a_resting_quote_prices_joint_reward_and_fill_bounds() {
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
        // Accruing unfilled with probability >= 0.9 itself bounds a
        // fill by 0.1. The dollar reward covers a 0.10 contract order.
        let unbounded = CredalSet {
            laws: paid.laws[1..].to_vec(),
        };
        assert!(decide_under(&unbounded) == (Some(Tier::CredalGrowth), true));
        let small = rested(&leg, Q::one(), q(1,10_000), q(1,10), &numeraire);
        let accrual_alone = CredalSet { laws: small.laws[1..].to_vec() };
        assert!(decide_under(&accrual_alone) == (None, false));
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
        short.pools[0].available_cash = idle.joint.columns[0].debits[0].1.mul(&Q::from_u64(3));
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

        use crate::outcome::{
            joint::{LawBook, PricingCut, SearchBudget},
            sleeve::SleeveLedger,
        };
        use proposer::factored::envelope::Goal;
        use std::sync::atomic::{AtomicBool, Ordering};

        let evidence = edge(&leg);
        let laws = LawBook::new(&evidence.laws, &[]);
        let cut = PricingCut::for_family(&scoped, &short, &laws, &[]);
        let stop = Arc::new(AtomicBool::new(false));
        let mut reports = Vec::new();
        let live = cut.price_reporting(
            &laws, &BTreeMap::new(), Goal::CloseGap, &SleeveLedger::new(), None,
            SearchBudget { interrupt: Some(stop.clone()), ..Default::default() },
            |answer| {
                assert!(!answer.decision.timed_out);
                assert!(answer.decision.tier == Some(Tier::CredalGrowth));
                reports.push((answer.searches, answer.decision.units.clone()));
                stop.store(true, Ordering::Release);
            },
        ).unwrap();
        assert!(reports == [(1, bound.decision.units.clone())]);
        assert_eq!(live.decision.interrupted_after, Some(1));
        assert!(live.decision.units == reports[0].1);
    }

    #[test]
    fn nested_combination_reaches_untraded_legs_in_either_order() {
        let (mut scoped, funds, leg) = one_take(10);
        // Keep the recorded settlement grid and separate the identities
        // to exercise a chain plus an unrelated, inactive claim.
        let mut keys = vec![leg.listing.clone()];
        for suffix in [1, 2, 3] {
            let (mut input, _, _) = one_take(10);
            let mut menu = input.menus.remove(0);
            menu.alternatives.truncate(1);
            let key = &mut Arc::make_mut(&mut menu.domain).claims[0].listing;
            key.1.push(suffix);
            keys.push(key.clone());
            scoped.menus.push(menu);
        }
        let relation = |i: usize| Law::Combination {
            output: keys[i].clone(),
            legs: vec![(keys[i + 1].clone(), true)],
            allowed_misses: 0,
        };
        let mut evidence = CredalSet { laws: vec![relation(1), relation(0)] };
        let reverse = assemble(&scoped, &funds, &evidence, &BTreeMap::new()).unwrap();
        evidence.laws.reverse();
        let forward = assemble(&scoped, &funds, &evidence, &BTreeMap::new()).unwrap();
        assert_eq!(reverse.problem.domain.scopes.len(), 3);
        assert_eq!(forward.problem.domain.scopes.len(), 3);
        assert_eq!(reverse.problem.domain.bounds.len(), forward.problem.domain.bounds.len());
        evidence.laws.remove(0);
        let disconnected = assemble(&scoped, &funds, &evidence, &BTreeMap::new()).unwrap();
        assert_eq!(disconnected.problem.domain.scopes.len(), 1);
    }

    #[test]
    fn native_spans_survive_edits_before_between_and_after_unchanged_orders() {
        use super::super::joint::{FundingState, LawBook, PricingCut};
        let (mut scoped, funds, _) = one_take(10);
        for size in [9, 8] {
            scoped.menus.extend(one_take(size).0.menus);
        }
        for menu in &mut scoped.menus {
            let alt = &mut menu.alternatives[1];
            let leg = alt.legs[0].clone().in_account(&funds.pools[0].account);
            *alt = Alternative::orders(alt.kind, vec![leg], alt.lots.clone(), Vec::new()).unwrap();
        }
        let state = FundingState::default();
        let evidence = CredalSet { laws: Vec::new() };
        let rates = BTreeMap::new();
        let laws = LawBook::new(&evidence.laws, &[]);
        let warm = |scoped: &Scoped| PricingCut::new(scoped, &funds)
            .maintain(&state)
            .assemble_bounded(&laws, &rates, None).unwrap().unwrap();
        let mut previous = warm(&scoped);
        assert_eq!(previous.columns.len(), 3);
        for edited in [1, 0, 2] {
            let alt = &mut scoped.menus[edited].alternatives[1];
            alt.legs[0].quantity = alt.lots[0].to_q();
            let next = warm(&scoped);
            let cold = assemble(&scoped, &funds, &evidence, &rates).unwrap();
            assert!(!previous.shares_exposure(&next));
            assert!(next.shares_exposure(&warm(&scoped)));
            assert!(next.problem.domain == cold.problem.domain);
            assert!(next.problem.portfolio_a == cold.problem.portfolio_a);
            assert!(next.problem.portfolio_b == cold.problem.portfolio_b);
            assert_eq!(next.columns.len(), 3);
            for (a, b) in next.columns.iter().zip(cold.columns.iter()) {
                assert!(a.source == b.source && a.units == b.units && a.debits == b.debits);
            }
            previous = next;
        }
    }

    #[test]
    fn rebound_native_orders_keep_only_an_equivalent_funded_comparison() {
        use super::super::joint::{FundingState, LawBook, PricingCut};
        use crate::outcome::sleeve::SleeveLedger;
        let (first, funds, leg) = one_take(10);
        let evidence = edge(&leg);
        let laws = LawBook::new(&evidence.laws, &[]);
        let solve = |menu: &Scoped, state: &FundingState| {
            PricingCut::for_family(menu, &funds, &laws, &[])
                .maintain(state)
                .price_until(
                    &laws, &BTreeMap::new(), proposer::factored::envelope::Goal::Publish,
                    &SleeveLedger::new(), None, Default::default(),
                ).unwrap()
        };
        let state = FundingState::default();
        let original = solve(&first, &state);
        let (mut next, _, _) = one_take(10);
        next.refusals.insert("current cut".to_owned(), 1);
        let warm = solve(&next, &state);
        let cold = solve(&next, &FundingState::default());
        assert!(!warm.joint.shares_exposure(&original.joint));
        assert!(Arc::ptr_eq(&original.decision.units, &warm.decision.units));
        assert!(Arc::ptr_eq(&original.decision.prices, &warm.decision.prices));
        assert_eq!(warm.decision.refusals, next.refusals);
        assert!(warm.decision.units == cold.decision.units);
        assert!(warm.decision.prices == cold.decision.prices);
        assert!(warm.decision.same_law_lower == cold.decision.same_law_lower);
        assert!(warm.decision.portfolio_upper == cold.decision.portfolio_upper);
        let (smaller, _, _) = one_take(5);
        let resized = solve(&smaller, &state);
        let cold = solve(&smaller, &FundingState::default());
        assert!(resized.joint.problem.portfolio_b != warm.joint.problem.portfolio_b);
        assert!(!Arc::ptr_eq(&resized.decision.units, &warm.decision.units));
        assert!(resized.decision.units == cold.decision.units);
        assert!(resized.decision.same_law_lower == cold.decision.same_law_lower);
        assert!(resized.decision.portfolio_upper == cold.decision.portfolio_upper);
    }

    #[test]
    fn retained_matrix_survives_repricing_but_rotates_on_capital_or_order_changes() {
        use super::super::joint::{FundingState, LawBook, PricingCut};
        let (mut scoped, mut bankroll, leg) = one_take(10);
        let evidence = edge(&leg);
        let laws = LawBook::new(&evidence.laws, &[]);
        let state = FundingState::default();
        let price = |menu: &Scoped, funds: &BankrollState, rates: &BTreeMap<_, _>| {
            PricingCut::for_family(menu, funds, &laws, &[])
                .maintain(&state)
                .assemble_bounded(&laws, rates, None).unwrap().unwrap()
        };
        let rates = BTreeMap::new();
        let solve = |rates: &BTreeMap<_, _>| {
            PricingCut::for_family(&scoped, &bankroll, &laws, &[])
                .maintain(&state)
                .price_until(
                    &laws, rates, proposer::factored::envelope::Goal::Publish,
                    &crate::outcome::sleeve::SleeveLedger::new(), None, Default::default(),
                ).unwrap().decision
        };
        let first = solve(&rates);
        let second = solve(&rates);
        assert!(first.tier == Some(Tier::CredalGrowth));
        assert!(Arc::ptr_eq(first.chosen.as_ref().unwrap(), second.chosen.as_ref().unwrap()));
        assert!(Arc::ptr_eq(&first.units, &second.units));
        assert!(Arc::ptr_eq(&first.prices, &second.prices));
        let original = price(&scoped, &bankroll, &rates);
        let scarce = BTreeMap::from([(bankroll.pools[0].key(), Q::one())]);
        {
            use crate::outcome::sleeve::Sleeve;
            use std::sync::atomic::{AtomicUsize, Ordering};
            let calls = AtomicUsize::new(0);
            let classify = |_: &crate::outcome::joint::Column| {
                calls.fetch_add(1, Ordering::Relaxed);
                Sleeve::CryptoUpstream
            };
            let cut = PricingCut::for_family(&scoped, &bankroll, &laws, &[])
                .maintain(&state).with_classifier(&classify);
            let active = cut.assemble_bounded(&laws, &rates, None).unwrap().unwrap();
            let next = cut.assemble_bounded(&laws, &scarce, None).unwrap().unwrap();
            assert_eq!(calls.load(Ordering::Relaxed), active.columns.len());
            assert!(Arc::ptr_eq(&active.classifications(), &next.classifications()));
            let revised = PricingCut::for_family(&scoped, &bankroll, &laws, &[])
                .maintain(&state).with_classifier(&|_| Sleeve::ZStarLatent)
                .assemble_bounded(&laws, &rates, None).unwrap().unwrap();
            assert!(active.shares_exposure(&revised));
            assert!(active.classifications()[0] == Sleeve::CryptoUpstream);
            assert!(revised.classifications()[0] == Sleeve::ZStarLatent);
        }
        let repriced = price(&scoped, &bankroll, &scarce);
        let displaced = solve(&scarce);
        assert!(displaced.tier.is_none());
        assert!(!Arc::ptr_eq(first.chosen.as_ref().unwrap(), displaced.chosen.as_ref().unwrap()));
        assert!(original.shares_exposure(&repriced));
        assert!(Arc::ptr_eq(&original.hold, &repriced.hold));
        let cold = assemble(&scoped, &bankroll, &evidence, &scarce).unwrap();
        assert!(repriced.problem.domain == cold.problem.domain);
        assert!(repriced.problem.portfolio_a == cold.problem.portfolio_a);
        assert!(repriced.problem.portfolio_b == cold.problem.portfolio_b);
        let close = Arc::make_mut(&mut scoped.menus[0].domain).claims[0].close.take();
        let deferred = price(&scoped, &bankroll, &rates);
        let rebuilt = assemble(&scoped, &bankroll, &evidence, &rates).unwrap();
        assert!(deferred.shares_exposure(&original));
        assert!(deferred.problem.domain == rebuilt.problem.domain);
        assert!(deferred.release == rebuilt.release && deferred.release != original.release);
        Arc::make_mut(&mut scoped.menus[0].domain).claims[0].close = close;
        bankroll.pools[0].available_cash = Q::from_u64(30);
        let changed = price(&scoped, &bankroll, &rates);
        let rebuilt = assemble(&scoped, &bankroll, &evidence, &rates).unwrap();
        assert!(changed.wealth_scale != original.wealth_scale);
        assert!(changed.problem.domain == rebuilt.problem.domain);
        assert!(!repriced.shares_exposure(&changed));
        assert!(repriced.problem.portfolio_b != changed.problem.portfolio_b);
        let take = &mut scoped.menus[0].alternatives[1];
        take.legs[0].quantity = take.lots[0].to_q();
        let resized = price(&scoped, &bankroll, &rates);
        assert!(!changed.shares_exposure(&resized));
        assert!(resized.columns[0].units == Q::one());
    }

    #[test]
    fn cash_revisions_share_coefficients_but_reprice_hold_and_revoke_admission() {
        use super::super::joint::{FundingState, LawBook, PricingCut};
        let (mut scoped, mut funds, leg) = one_take(10);
        let leg = leg.in_account(&funds.pools[0].account);
        let alt = &mut scoped.menus[0].alternatives[1];
        *alt = Alternative::orders(alt.kind, vec![leg.clone()], alt.lots.clone(), Vec::new()).unwrap();
        let mut other = funds.pools[0].clone();
        other.account = "second".into();
        other.available_cash = Q::from_u64(2);
        funds.pools.push(other);
        funds.shared.push(vec![0, 1]);
        let evidence = edge(&leg);
        let laws = LawBook::new(&evidence.laws, &[]);
        let rates = BTreeMap::new();
        let state = FundingState::default();
        let price = |funds: &BankrollState| PricingCut::for_family(&scoped, funds, &laws, &[])
            .maintain(&state).assemble_bounded(&laws, &rates, None).unwrap().unwrap();
        let first = price(&funds);
        let requested = BTreeMap::from([(0, first.columns[0].units.clone())]);
        assert!(first.can_arm(&requested).unwrap());
        let key = first.exposure_key();
        for (cash, floor, can_arm) in [(30, 30, false), (30, 0, true), (100, 0, true)] {
            funds.pools[0].available_cash = Q::from_u64(cash);
            funds.pools[0].maintenance_floor = Q::from_u64(floor);
            let warm = price(&funds);
            let cold = assemble(&scoped, &funds, &evidence, &rates).unwrap();
            assert!(Arc::ptr_eq(&first.columns, &warm.columns));
            assert!(Arc::ptr_eq(&first.problem.portfolio_a, &warm.problem.portfolio_a));
            assert!(!key.matches(&warm));
            assert!(warm.shares_exposure(&price(&funds)));
            assert_eq!(warm.can_arm(&requested).unwrap(), can_arm);
            assert!(warm.problem.portfolio_a == cold.problem.portfolio_a);
            assert!(warm.problem.portfolio_b == cold.problem.portfolio_b);
            assert!(warm.problem.domain == cold.problem.domain);
            assert!(warm.precision == cold.precision && warm.wealth_scale == cold.wealth_scale);
            let selected = decide(&warm).unwrap();
            let rebuilt = decide(&cold).unwrap();
            assert!(selected.units == rebuilt.units && selected.tier == rebuilt.tier);
            assert!(selected.same_law_lower == rebuilt.same_law_lower);
        }
        funds.shared.clear();
        assert!(!Arc::ptr_eq(&first.problem.portfolio_a, &price(&funds).problem.portfolio_a));
    }

    #[test]
    fn adverse_projection_preserves_the_take_when_evidence_can_price_it() {
        use super::super::joint::{LawBook, PricingCut};
        let (scoped, bankroll, leg) = one_take(10);
        let empty = CredalSet::vacuous();
        let rates = BTreeMap::new();
        let base = LawBook::new(&empty.laws, &[]);
        let cut = PricingCut::for_family(&scoped, &bankroll, &base, &[]);
        let reduced = cut.assemble_bounded(&base, &rates, None).unwrap().unwrap();
        let full = assemble(&scoped, &bankroll, &empty, &rates).unwrap();
        assert_eq!(reduced.projected_columns(), 1);
        assert!(reduced.adverse_world(&leg.listing).is_some());
        assert!(full.precision == reduced.precision);
        assert!(decide(&full).unwrap().tier.is_none());
        let rejected = decide(&reduced).unwrap();
        assert!(rejected.tier.is_none());
        assert!(rejected.same_law_lower == Some(Q::zero()));
        assert!(rejected.portfolio_upper == Some(Q::zero()));

        let evidence = edge(&leg);
        let evidence = LawBook::new(&evidence.laws, &[]);
        assert!(cut.assemble_bounded(&evidence, &rates, None).is_err());
        let priced = PricingCut::for_family(&scoped, &bankroll, &evidence, &[]);
        let joint = priced.assemble_bounded(&evidence, &rates, None).unwrap().unwrap();
        assert_eq!(joint.projected_columns(), 0);
        let selected = decide(&joint).unwrap();
        assert!(selected.tier == Some(Tier::CredalGrowth));
        assert_eq!(selected.changed, vec![0]);
    }

    #[test]
    fn withdrawn_last_order_keeps_the_settlement_comparison_and_rejects_conflict() {
        let (mut scoped, bankroll, leg) = one_take(10);
        let settlement = |probability: Q| Law::World {
            at: std::sync::Arc::from([(leg.origin.clone(), leg.listing.clone(), Resolution::Determined(Q::one()))]),
            lower: probability.clone(),
            upper: probability,
        };
        let mut laws = CredalSet { laws: vec![settlement(q(1, 3))] };
        let optional = assemble(&scoped, &bankroll, &laws, &BTreeMap::new()).unwrap();
        assert_eq!(optional.columns.len(), 1);
        let unfilled = decide(&optional).unwrap();
        assert!(unfilled.same_law_lower == Some(Q::zero()));
        assert!(unfilled.portfolio_upper == Some(Q::zero()));
        let law = unfilled.holding.unwrap();
        assert!(law.support.iter().all(|point| point.fills[0] == [false]));
        scoped.require_inputs(|_, _| Err("withdrawn input".into()), |_| {});
        let price = |laws: &CredalSet| assemble(&scoped, &bankroll, laws, &BTreeMap::new()).unwrap();
        let joint = price(&laws);
        assert!(joint.columns.is_empty());
        let hold = decide(&joint).unwrap();
        assert!(hold.holding.is_some() && hold.changed.is_empty());
        assert!(hold.same_law_lower == Some(Q::zero()));
        assert!(hold.portfolio_upper == Some(Q::zero()));
        laws.laws.push(settlement(q(2, 3)));
        assert!(decide(&price(&laws)).is_err());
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
    fn settlement_grid_reuses_only_identical_structural_inputs() {
        use super::super::world::{ScopeFactor, WorldCache};
        let (scoped, _, _) = one_take(10);
        let mut claims = scoped.menus[0].domain.claims.clone();
        let mut cache = WorldCache::default();
        let first = cache.compile(claims.clone(), &[], &[]).unwrap();
        claims[0].close = None;
        let rebound = cache.compile(claims.clone(), &[], &[]).unwrap();
        assert!(std::ptr::eq(&first.worlds, &rebound.worlds));
        assert!(rebound.claims[0].close.is_none());
        assert!(first.claims[0].close.is_some());
        claims[0].admits_void_refund = false;
        let revised = cache.compile(claims.clone(), &[], &[]).unwrap();
        assert!(revised.worlds.len() < first.worlds.len());
        let rows = |award| ScopeFactor::Rows {
            claims: vec![0],
            rows: vec![vec![Some(Resolution::Determined(award))]],
            observation: true,
        };
        for award in [Q::one(), Q::zero()] {
            let factors = [rows(award)];
            let warm = cache.compile(claims.clone(), &factors, &[]).unwrap();
            let cold = WorldDomain::compile(claims.clone(), &factors, &[]).unwrap();
            assert!(warm.worlds == cold.worlds);
            assert!(warm.observed_with == cold.observed_with);
        }
        cache.retain_live().unwrap();
    }

    #[test]
    fn cooperative_stop_precedes_assembly_and_does_not_contaminate_the_next_cut() {
        use super::super::{joint::decide_priced_with_interrupt, sleeve::SleeveLedger};
        use proposer::factored::envelope::Goal;
        use std::sync::atomic::{AtomicBool, Ordering};
        let (scoped, bankroll, leg) = one_take(10);
        let signal = Arc::new(AtomicBool::new(true));
        let price = |laws: &CredalSet| decide_priced_with_interrupt(
            &scoped, &bankroll, laws, &BTreeMap::new(), Goal::Publish,
            &SleeveLedger::new(), None, None, Some(signal.clone()),
        );
        let invalid = CredalSet { laws: vec![Law::World {
            at: std::sync::Arc::from([]), lower: Q::one(), upper: Q::zero(),
        }] };
        let interrupted = price(&invalid).unwrap();
        assert!(interrupted.decision.timed_out);
        assert!(interrupted.decision.chosen.is_none());
        assert!(interrupted.decision.holding.is_none());
        assert!(interrupted.joint.columns.is_empty());
        signal.store(false, Ordering::Relaxed);
        assert!(price(&invalid).is_err());
        assert_eq!(price(&edge(&leg)).unwrap().decision.tier, Some(Tier::CredalGrowth));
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
        )
        .unwrap();
        assert_eq!(expired.decision.tier, None);
        assert!(expired.decision.timed_out);
        assert!(expired.decision.units == expired.joint.hold);
        assert!(expired
            .decision
            .refusals
            .contains_key("search: wall-clock budget exceeded"));
    }

    #[test]
    fn void_closure_includes_each_pair_and_respects_a_nonvoidable_claim() {
        use super::super::world::ScopeFactor;
        let (_,name,venue,settlement,..) = eth_market();
        let mut claims: Vec<_> = (0..3).map(|_| ClaimEntry {
            origin:"kalshi".into(), listing:scoped_key(name.id()), venue:venue.clone(),
            settlement:settlement.clone(), admits_void_refund:true, close:None,
        }).collect();
        let factor = ScopeFactor::Rows {
            claims: vec![0,1,2],
            rows: vec![vec![Some(Resolution::Determined(Q::one()));3]],
            observation: true,
        };
        for last in [true,false] {
            claims[2].admits_void_refund = last;
            let domain = WorldDomain::compile(claims.clone(),std::slice::from_ref(&factor),&[]).unwrap();
            let got: std::collections::BTreeSet<Vec<bool>> = domain.worlds.iter().map(|w| {
                w.resolutions.iter().map(|r| *r==Resolution::VoidRefund).collect()
            }).collect();
            let mut expected = std::collections::BTreeSet::new();
            for a in [true,false] {
                for b in [true,false] {
                    expected.insert(vec![a,b,false]);
                    if last {expected.insert(vec![a,b,true]);}
                }
            }
            assert_eq!(got,expected);
        }
    }

    #[test]
    fn inventory_unwind_is_ranked_against_keeping_the_position() {
        let (f, name, venue, settlement, lot, _, _) = eth_market();
        let numeraire = scoped_key(settlement.asset.id());
        let key = scoped_key(name.id());
        // `lot` on this recorded Kalshi market is 1/100; 2,500 lots = 25 whole contracts ($25 face).
        let held_qty = lot.to_q().mul(&Q::from_u64(2_500));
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
            vec![super::super::world::HeldClaim {
                origin: "kalshi".into(),
                account: "control".into(),
                holding: super::super::Holding {
                    listing: key.clone(),
                    side: Side::Buy,
                    quantity: held_qty.clone(),
                },
                principal_basis: q(12, 1),
                venue: venue.clone(),
                settlement: settlement.clone(),
            }],
            Vec::new(),
        )
        .unwrap();
        let view::state::ScheduledTradingClose::Declared(close) =
            f.view().scheduled_trading_close(&name)
        else {
            panic!("close")
        };
        let ten_minutes = Q::from_u64(600 * 1_000_000_000);
        let now = UtcInstant::on(
            close.clock().clone(),
            close.ticks_ns().to_q().sub(&ten_minutes).floored().floor,
            close.precision().clone(),
        );
        let claim = ClaimEntry {
            origin: "kalshi".into(),
            listing: key.clone(),
            venue: venue.clone(),
            settlement: settlement.clone(),
            admits_void_refund: false,
            close: declared_release(f.view(), &name),
        };
        let domain = WorldDomain::compile(vec![claim], &[], &[]).unwrap();

        let run_unwind = |sell_limit: Q| {
            let unwind_leg = Leg::claim(
                Order {
                    origin: "kalshi".into(),
                    listing: key.clone(),
                    side: Side::Sell,
                    mode: LimitMode::IOC,
                    limit: sell_limit,
                    quantity: held_qty.clone(),
                    closing: true,
                },
                venue.clone(),
                settlement.clone(),
            )
            .unwrap();
            let alt = Alternative::orders(
                ActKind::UnwindPosition,
                vec![unwind_leg.clone()],
                vec![lot.clone()],
                Vec::new(),
            )
            .unwrap();
            let menu = Menu::build(
                1,
                f.view().last_stamp().unwrap(),
                now.clone(),
                [0; 32],
                numeraire.clone(),
                domain.clone(),
                Arc::new(LiquidityInventory::at(f.folded(), &now).into()),
                Arc::new(Vec::new()),
                vec![Alternative::hold(), alt],
                vec![0],
                Vec::new(),
            )
            .unwrap();
            let scoped = Scoped {
                cut: 1,
                chain: [0; 32],
                menus: vec![menu],
                refusals: BTreeMap::new(),
                timing: BTreeMap::new(),
            };
            let credal = CredalSet {
                laws: vec![
                    Law::World {
                        at: std::sync::Arc::from([("kalshi".into(), key.clone(), Resolution::Determined(Q::one()))]),
                        lower: q(35, 100),
                        upper: q(55, 100),
                    },
                    Law::Event {
                        parts: vec![Part {
                            order: OrderRef::of(&unwind_leg),
                            filled: Some(true),
                            paid: None,
                        }],
                        lower: q(98, 100),
                        upper: Q::one(),
                    },
                ],
            };
            let joint = assemble(&scoped, &bankroll, &credal, &BTreeMap::new()).unwrap();
            let decision = decide(&joint).unwrap();

            // Two ladder limits can each dispose of all 2,500 lots.
            // Combined they may dispose of the position exactly once.
            let mut ladder = scoped;
            let mut deeper = ladder.menus[0].alternatives[1].clone();
            deeper.legs[0].limit = deeper.legs[0].limit.sub(&q(1, 100));
            ladder.menus[0].alternatives.push(deeper);
            let combined = assemble(&ladder, &bankroll, &credal, &BTreeMap::new()).unwrap();
            let fits = |second| {
                proposer::factored::hold_point(
                    &combined.problem,
                    &[Q::from_u64(17), Q::from_u64(second)],
                ).is_ok()
            };
            assert!(fits(2483));
            assert!(!fits(2484));
            (decision.tier, decision.chosen, decision.holding)
        };

        let (tier_ok, chosen_ok, hold_ok) = run_unwind(q(58, 100));
        assert_eq!(tier_ok, Some(Tier::CredalGrowth));
        assert!(chosen_ok.is_some() && hold_ok.is_some());
        // A standalone maximin increases at 40 cents against the 35%
        // endpoint. At the 55% endpoint that sale loses to the same hold.
        assert_eq!(run_unwind(q(40, 100)).0, None);
        assert_eq!(run_unwind(q(25, 100)).0, None);
    }

    #[test]
    fn joint_envelope_certifies_fifty_scopes_in_milliseconds() {
        let (f, name, venue, settlement, lot, _, bid) = eth_market();
        let numeraire = scoped_key(settlement.asset.id());
        let bankroll = BankrollState::new(
            numeraire.clone(),
            vec![PoolAccount {
                origin: "kalshi".into(),
                account: "control".into(),
                asset: numeraire.clone(),
                available_cash: Q::from_u64(1_000),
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
            panic!("close")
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
        let domain = WorldDomain::compile(vec![claim], &[], &[]).unwrap();
        let mut menus = Vec::with_capacity(50);
        let mut laws = Vec::with_capacity(100);
        for i in 0..50u64 {
            let leg = Leg::claim(
                Order {
                    origin: "kalshi".into(),
                    listing: key.clone(),
                    side: Side::Buy,
                    mode: LimitMode::GTC,
                    limit: bid.clone(),
                    quantity: lot.to_q().mul(&Q::from_u64(10 + (i % 5))),
                    closing: false,
                },
                venue.clone(),
                settlement.clone(),
            )
            .unwrap();
            let quote = Alternative::orders(
                ActKind::PassiveQuote,
                vec![leg.clone()],
                vec![lot.clone()],
                Vec::new(),
            )
            .unwrap();
            let menu = Menu::build(
                1,
                f.view().last_stamp().unwrap(),
                now.clone(),
                [0; 32],
                numeraire.clone(),
                domain.clone(),
                Arc::new(LiquidityInventory::at(f.folded(), &now).into()),
                Arc::new(Vec::new()),
                vec![Alternative::hold(), quote],
                Vec::new(),
                Vec::new(),
            )
            .unwrap();
            menus.push(menu);
            if i == 0 {
                laws.extend(rested(&leg, q(1, 100), Q::one(), q(9, 10), &numeraire).laws);
            }
        }
        for extra in 11..15u64 {
            let leg = Leg::claim(
                Order {
                    origin: "kalshi".into(),
                    listing: key.clone(),
                    side: Side::Buy,
                    mode: LimitMode::GTC,
                    limit: bid.clone(),
                    quantity: lot.to_q().mul(&Q::from_u64(extra)),
                    closing: false,
                },
                venue.clone(),
                settlement.clone(),
            )
            .unwrap();
            laws.extend(rested(&leg, q(1, 100), Q::one(), q(9, 10), &numeraire).laws);
        }
        let scoped = Scoped {
            cut: 1,
            chain: [0; 32],
            menus,
            refusals: BTreeMap::new(),
            timing: BTreeMap::new(),
        };
        let t0 = std::time::Instant::now();
        let joint = assemble(&scoped, &bankroll, &CredalSet { laws }, &BTreeMap::new()).unwrap();
        let decision = decide(&joint).unwrap();
        let elapsed = t0.elapsed();
        assert_eq!(decision.tier, Some(Tier::CredalGrowth));
        assert!(decision.units.iter().any(Q::is_positive));
        assert!(
            elapsed.as_millis() < 2_000,
            "50-scope solve took {} ms (must be sub-second!)",
            elapsed.as_millis()
        );
    }

    #[test]
    fn one_budget_prices_both_programs_without_an_artificial_sleeve_cap() {
        use super::super::joint::decide_with_sleeves;
        use super::super::sleeve::{Sleeve, SleeveLedger};

        let (f, name, venue, settlement, lot, _, bid) = eth_market();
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
            panic!("close")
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
        let domain = WorldDomain::compile(vec![claim], &[], &[]).unwrap();

        // Both quotes compete for the same $100 balance, one with four times the reward.
        let leg0 = Leg::claim(
            Order {
                origin: "kalshi".into(),
                listing: key.clone(),
                side: Side::Buy,
                mode: LimitMode::GTC,
                limit: bid.clone(),
                quantity: lot.to_q().mul(&Q::from_u64(40_000)),
                closing: false,
            },
            venue.clone(),
            settlement.clone(),
        )
        .unwrap();
        let leg1 = Leg::claim(
            Order {
                origin: "kalshi".into(),
                listing: key.clone(),
                side: Side::Buy,
                mode: LimitMode::GTC,
                limit: bid.clone(),
                quantity: lot.to_q().mul(&Q::from_u64(40_001)),
                closing: false,
            },
            venue.clone(),
            settlement.clone(),
        )
        .unwrap();
        let make_menu = |leg: Leg| {
            let quote = Alternative::orders(
                ActKind::PassiveQuote,
                vec![leg],
                vec![lot.clone()],
                Vec::new(),
            )
            .unwrap();
            Menu::build(
                1,
                f.view().last_stamp().unwrap(),
                now.clone(),
                [0; 32],
                numeraire.clone(),
                domain.clone(),
                Arc::new(LiquidityInventory::at(f.folded(), &now).into()),
                Arc::new(Vec::new()),
                vec![Alternative::hold(), quote],
                Vec::new(),
                Vec::new(),
            )
            .unwrap()
        };
        let mut laws = rested(&leg0, q(1, 200), Q::from_u64(40), q(9, 10), &numeraire).laws;
        laws.extend(rested(&leg1, q(1, 200), Q::from_u64(10), q(9, 10), &numeraire).laws);
        let scoped = Scoped {
            cut: 1,
            chain: [0; 32],
            menus: vec![make_menu(leg0), make_menu(leg1)],
            refusals: BTreeMap::new(),
            timing: BTreeMap::new(),
        };
        let joint = assemble(&scoped, &bankroll, &CredalSet { laws }, &BTreeMap::new()).unwrap();
        assert_eq!(joint.columns.len(), 2);
        let sleeves = SleeveLedger::new();
        let col_sleeves = vec![Sleeve::LipQuoting, Sleeve::CertifiedSurplus];
        let decision = decide_with_sleeves(&joint, &sleeves, &col_sleeves).unwrap();
        assert_eq!(decision.tier, Some(Tier::CredalGrowth));

        let first = joint.columns[0].debits[0].1.mul(&decision.units[0]);
        let second = joint.columns[1].debits[0].1.mul(&decision.units[1]);
        assert!(first.compare(&Q::from_u64(25)) == Cmp::Greater);
        assert!(first.add(&second).compare(&Q::from_u64(100)) != Cmp::Greater);
        let lower = decision.same_law_lower.as_ref().unwrap();
        let upper = decision.portfolio_upper.as_ref().unwrap();
        assert!(upper.compare(lower) != Cmp::Less);
        assert!(upper.sub(lower).compare(&joint.precision) != Cmp::Greater);
        let mut suspended = SleeveLedger::new();
        suspended.sleeves.entry(Sleeve::LipQuoting).or_default().halted = true;
        let other = decide_with_sleeves(&joint, &suspended, &col_sleeves).unwrap();
        assert!(other.units[0].is_zero() && other.units[1].is_positive());
    }

    #[test]
    fn exact_local_projection_certifies_tight_equality_holding_without_high_wealth_inflation() {
        // Non-decimal exact equality constraint P(YES) == 1/3 (not representable on 1e6 grid!)
        // on a risky held position: exact local simplex projection MUST certify a tight
        // `holding.upper` via `#![no_std]` `check_factored_upper` (`!holding.support.is_empty()`)
        // instead of falling back to `log(high_wealth)`.
        let (f, name, venue, settlement, lot, _, _) = eth_market();
        let numeraire = scoped_key(settlement.asset.id());
        let key = scoped_key(name.id());
        // `lot` on this recorded Kalshi market is 1/100; 2,500 lots = 25 whole contracts ($25 face).
        let held_qty = lot.to_q().mul(&Q::from_u64(2_500));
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
            vec![super::super::world::HeldClaim {
                origin: "kalshi".into(),
                account: "control".into(),
                holding: super::super::Holding {
                    listing: key.clone(),
                    side: Side::Buy,
                    quantity: held_qty.clone(),
                },
                principal_basis: q(12, 1),
                venue: venue.clone(),
                settlement: settlement.clone(),
            }],
            Vec::new(),
        )
        .unwrap();
        let view::state::ScheduledTradingClose::Declared(close) =
            f.view().scheduled_trading_close(&name)
        else {
            panic!("close")
        };
        let ten_minutes = Q::from_u64(600 * 1_000_000_000);
        let now = UtcInstant::on(
            close.clock().clone(),
            close.ticks_ns().to_q().sub(&ten_minutes).floored().floor,
            close.precision().clone(),
        );
        let claim = ClaimEntry {
            origin: "kalshi".into(),
            listing: key.clone(),
            venue: venue.clone(),
            settlement: settlement.clone(),
            admits_void_refund: false,
            close: declared_release(f.view(), &name),
        };
        let domain = WorldDomain::compile(vec![claim], &[], &[]).unwrap();
        let unwind_leg = Leg::claim(
            Order {
                origin: "kalshi".into(),
                listing: key.clone(),
                side: Side::Sell,
                mode: LimitMode::IOC,
                limit: q(45, 100),
                quantity: held_qty,
                closing: true,
            },
            venue,
            settlement,
        )
        .unwrap();
        let alt = Alternative::orders(
            ActKind::UnwindPosition,
            vec![unwind_leg.clone()],
            vec![lot],
            Vec::new(),
        )
        .unwrap();
        let menu = Menu::build(
            1,
            f.view().last_stamp().unwrap(),
            now.clone(),
            [0; 32],
            numeraire,
            domain,
            Arc::new(LiquidityInventory::at(f.folded(), &now).into()),
            Arc::new(Vec::new()),
            vec![Alternative::hold(), alt],
            vec![0],
            Vec::new(),
        )
        .unwrap();
        let scoped = Scoped {
            cut: 1,
            chain: [0; 32],
            menus: vec![menu],
            refusals: BTreeMap::new(),
            timing: BTreeMap::new(),
        };
        let credal = CredalSet {
            laws: vec![
                // Exact equality P(YES) == 1/3 (impossible on decimal 1e6 grid -> triggers exact local simplex!).
                Law::World {
                    at: std::sync::Arc::from([("kalshi".into(), key, Resolution::Determined(Q::one()))]),
                    lower: q(1, 3),
                    upper: q(1, 3),
                },
                Law::Event {
                    parts: vec![Part {
                        order: OrderRef::of(&unwind_leg),
                        filled: Some(true),
                        paid: None,
                    }],
                    lower: q(99, 100),
                    upper: Q::one(),
                },
            ],
        };
        let joint = assemble(&scoped, &bankroll, &credal, &BTreeMap::new()).unwrap();
        let decision = decide(&joint).unwrap();
        assert_eq!(decision.tier, Some(Tier::CredalGrowth));
        let holding = decision.holding.expect("holding worst case");
        // Must have a real certified exact support from `check_factored_upper` (never empty fallback!).
        assert!(
            !holding.support.is_empty() && !holding.law.is_empty(),
            "tight equality P=1/3 holding must carry exact certified support, not high_wealth fallback"
        );
        // Tight upper bound E_{1/3}[log(W_hold)] must be strictly below log(high_wealth) = log(125/112)!
        let hold_upper_f = super::super::observation::q_f64(&holding.upper);
        let (_, high_h) = exact::factored::wealth_range(&joint.problem.domain, &joint.hold);
        let log_high = super::super::observation::q_f64(&high_h).ln();
        assert!(
            hold_upper_f < log_high - 0.02,
            "holding.upper ({hold_upper_f:.6}) must be tightly below log(high_wealth) ({log_high:.6})"
        );
    }

    #[test]
    fn multi_leg_scope_with_inactive_accruals_certifies_exact_without_fallback() {
        // 6 distinct PassiveQuote alternatives on ONE single market scope (12 legs = 6 order legs
        // + 6 accrual legs -> `worlds * 2^12 = 8,192 > 64`), exercising exact leg-component
        // decomposition `M_s` with both active and inactive 2-leg `Accrual` rows and ZERO fallback!
        let (f, name, venue, settlement, lot, _, bid) = eth_market();
        let numeraire = scoped_key(settlement.asset.id());
        let bankroll = BankrollState::new(
            numeraire.clone(),
            vec![PoolAccount {
                origin: "kalshi".into(),
                account: "control".into(),
                asset: numeraire.clone(),
                available_cash: Q::from_u64(500),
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
            panic!("close")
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
        let domain = WorldDomain::compile(vec![claim], &[], &[]).unwrap();

        let mut alts = vec![Alternative::hold()];
        let mut laws = Vec::new();
        let tick = venue.terms().price_tick.to_q();
        for i in 0..6u64 {
            // Distinct prices `bid - i * tick` so each `OrderRef` matches strictly its own leg!
            let lim = bid.sub(&tick.mul(&Q::from_u64(i)));
            let leg = Leg::claim(
                Order {
                    origin: "kalshi".into(),
                    listing: key.clone(),
                    side: Side::Buy,
                    mode: LimitMode::GTC,
                    limit: lim,
                    quantity: lot.to_q().mul(&Q::from_u64(500)),
                    closing: false,
                },
                venue.clone(),
                settlement.clone(),
            )
            .unwrap();
            let reward_amt = if i == 0 { Q::from_u64(3) } else { q(1, 1000) };
            laws.extend(rested(&leg, q(1, 200), reward_amt, q(9, 10), &numeraire).laws);
            alts.push(
                Alternative::orders(ActKind::PassiveQuote, vec![leg], vec![lot.clone()], Vec::new())
                    .unwrap(),
            );
        }
        let menu = Menu::build(
            1,
            f.view().last_stamp().unwrap(),
            now,
            [0; 32],
            numeraire,
            domain,
            Arc::new(LiquidityInventory::at(f.folded(), &f.view().current_utc().unwrap()).into()),
            Arc::new(Vec::new()),
            alts,
            Vec::new(),
            Vec::new(),
        )
        .unwrap();
        let scoped = Scoped {
            cut: 1,
            chain: [0; 32],
            menus: vec![menu],
            refusals: BTreeMap::new(),
            timing: BTreeMap::new(),
        };
        let joint = assemble(&scoped, &bankroll, &CredalSet { laws }, &BTreeMap::new()).unwrap();
        assert_eq!(joint.problem.domain.scopes.len(), 1);
        assert_eq!(joint.problem.domain.scopes[0].legs.len(), 12);
        let t0 = std::time::Instant::now();
        let decision = decide(&joint).unwrap();
        let elapsed = t0.elapsed();
        assert_eq!(decision.tier, Some(Tier::CredalGrowth));
        assert!(decision.units[0].is_positive());
        let chosen = decision.chosen.expect("chosen");
        assert!(!chosen.support.is_empty() && !chosen.law.is_empty());
        assert!(
            elapsed.as_millis() < 1_000,
            "12-leg single-scope exact solve took {} ms",
            elapsed.as_millis()
        );
    }

    #[test]
    fn overlapping_fifteen_leg_combos_factor_without_cartesian_blowup_and_reject_incompatible_laws() {
        use reading::formula::{Clock, Flow, FlowKey, Graph, Program, Requirement, ValueExpr as E};
        use reading::semantic::egraph::{Allowed, ClaimKey, JointFactor, LoweredJointRelation, WallAuthority};

        let (f, _, venue, base_settlement, lot, _, _) = eth_market();
        let numeraire = scoped_key(base_settlement.asset.id());
        let stamp = f.view().last_stamp().expect("stamp");
        let now = f.view().current_utc().expect("now");
        let empty_inv: Arc<view::liquidity::PortfolioInventory> = Arc::new(LiquidityInventory::at(f.folded(), &now).into());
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
        .expect("bankroll");
        let make_key = |code: &str| {
            let agr = exact::name::Agreement::of(exact::name::Scoped::of(b"kalshi market", code.as_bytes()));
            scoped_key(agr.id())
        };
        let make_claim_key = |code: &str| ClaimKey {
            registry: "kalshi market".into(),
            code: code.into(),
        };
        let make_menu = |code: &str, sell_price: Option<Q>| -> Menu {
            let key = make_key(code);
            let mut settlement = (*base_settlement).clone();
            settlement.listing = key.clone();
            let settlement = Arc::new(settlement);
            let domain = WorldDomain::compile(
                vec![ClaimEntry {
                    origin: "kalshi".into(),
                    listing: key.clone(),
                    venue: venue.clone(),
                    settlement: settlement.clone(),
                    admits_void_refund: false,
                    close: None,
                }],
                &[],
                &[],
            )
            .expect("single-claim 2-world domain");
            let mut alternatives = vec![Alternative::hold()];
            if let Some(limit) = sell_price {
                let qty = lot.to_q().mul(&Q::from_u64(100));
                let leg = Leg::claim(
                    Order {
                        origin: "kalshi".into(),
                        listing: key.clone(),
                        side: Side::Sell,
                        mode: LimitMode::IOC,
                        limit,
                        quantity: qty,
                        closing: false,
                    },
                    venue.clone(),
                    settlement,
                )
                .expect("leg")
                .in_account("control");
                alternatives.push(
                    Alternative::orders(ActKind::Take, vec![leg], vec![lot.clone()], Vec::new())
                        .expect("alt"),
                );
            }
            Menu::build(
                1,
                stamp,
                now.clone(),
                [0u8; 32],
                numeraire.clone(),
                domain,
                empty_inv.clone(),
                Arc::new(Vec::new()),
                alternatives,
                Vec::new(),
                Vec::new(),
            )
            .expect("menu")
        };
        // Two overlapping 15-leg combos sharing L0 (32 claims total -> 3^30 Cartesian if merged!).
        let mut menus = Vec::new();
        for i in 0..30 {
            menus.push(make_menu(&format!("LEG-{i}"), None));
        }
        let price_25c = Q::from_u64_ratio(Sign::Pos, 25, PosMag::from_u64(100).unwrap());
        menus.push(make_menu("COMBO-A", Some(price_25c.clone())));
        menus.push(make_menu("COMBO-B", Some(price_25c)));

        let build_combo_graph = |n: usize| -> Program {
            let mut expr = E::Input { name: "leg0".into() };
            for i in 1..n {
                expr = E::Mul {
                    a: Box::new(expr),
                    b: Box::new(E::Input {
                        name: format!("leg{i}"),
                    }),
                };
            }
            let fk = FlowKey {
                obligation: "pay".into(),
                asset: (b"asset".to_vec(), b"USD".to_vec()),
                observation: Clock::Event("settlement".into()),
                due: Clock::Event("settlement".into()),
            };
            Program::new(Graph {
                requirements: vec![Requirement {
                    obligation: fk.obligation.clone(),
                    when: E::Const { value: Q::one() },
                    evidence: Vec::new(),
                }],
                flows: vec![Flow {
                    key: fk,
                    when: E::Const { value: Q::one() },
                    amount: expr,
                    evidence: Vec::new(),
                }],
            })
        };
        let mut claims_a: Vec<ClaimKey> = (0..15).map(|i| make_claim_key(&format!("LEG-{i}"))).collect();
        claims_a.push(make_claim_key("COMBO-A"));
        let mut claims_b: Vec<ClaimKey> = std::iter::once(0)
            .chain(16..30)
            .map(|i| make_claim_key(&format!("LEG-{i}")))
            .collect();
        claims_b.push(make_claim_key("COMBO-B"));
        let lowered = LoweredJointRelation {
            coordinate_classes: BTreeMap::new(),
            claims: Vec::new(),
            factors: vec![
                JointFactor {
                    claims: claims_a,
                    allowed: Allowed::Function {
                        program: build_combo_graph(15),
                    },
                    authorities: vec![WallAuthority::VenueEnforced {
                        source: "kalshi declared legs".into(),
                    }],
                    declared_by: None,
                    observation: None,
                },
                JointFactor {
                    claims: claims_b,
                    allowed: Allowed::Function {
                        program: build_combo_graph(15),
                    },
                    authorities: vec![WallAuthority::VenueEnforced {
                        source: "kalshi declared legs".into(),
                    }],
                    declared_by: None,
                    observation: None,
                },
            ],
            credal_factors: Vec::new(),
            walls: Vec::new(),
            credal_walls: Vec::new(),
            normative_programs: Vec::new(),
            unlowered: Vec::new(),
        };
        let mut kinds = BTreeMap::new();
        let (mut credal, _) =
            CredalSet::from_system_one(&lowered, &super::super::credal::source_risk(2), &mut kinds)
                .expect("extract two 15-leg combination laws");
        use super::super::credal::SystemLaws;
        let mut relation = Arc::new(lowered);
        let mut retained = SystemLaws::default();
        let first = retained.at(&relation, &mut kinds).unwrap().credal.clone();
        let steady = retained.at(&relation, &mut kinds).unwrap();
        assert!(Arc::ptr_eq(&first, &steady.credal));
        assert_eq!(first.laws.len(), credal.laws.len());
        kinds.insert("updated authority order".into(), 0);
        let reordered = retained.at(&relation, &mut kinds).unwrap();
        assert!(!Arc::ptr_eq(&first, &reordered.credal));
        Arc::make_mut(&mut relation).factors.remove(0);
        let revised = retained.at(&relation, &mut kinds).unwrap();
        assert_eq!(revised.credal.laws.len(), 1);
        assert_eq!(first.laws.len(), 2);
        assert_eq!(credal.laws.len(), 2);
        // Shared leg L0 has P(L0 = Yes) <= 0.10, forcing P(COMBO-A = Yes) <= 0.10 and P(COMBO-B = Yes) <= 0.10.
        let ten_pct = Q::from_u64_ratio(Sign::Pos, 1, PosMag::from_u64(10).unwrap());
        credal.laws.push(Law::World {
            at: std::sync::Arc::from([(
                "kalshi".into(),
                make_key("LEG-0"),
                Resolution::Determined(Q::one()),
            )]),
            lower: Q::zero(),
            upper: ten_pct,
        });
        // Add full fill probability on both combo sell legs.
        for menu in menus.iter().skip(30) {
            let leg = &menu.alternatives[1].legs[0];
            credal.laws.push(Law::Event {
                parts: vec![Part {
                    order: OrderRef::of(leg),
                    filled: Some(true),
                    paid: None,
                }],
                lower: Q::one(),
                upper: Q::one(),
            });
        }
        let scoped = Scoped {
            cut: 1,
            chain: [0u8; 32],
            menus,
            refusals: BTreeMap::new(),
            timing: BTreeMap::new(),
        };
        let started = std::time::Instant::now();
        let joint = assemble(&scoped, &bankroll, &credal, &BTreeMap::new()).expect("assemble");
        // Of the traded outputs and their inputs only the two outputs and
        // the shared observed leg carry independent economic information.
        assert_eq!(joint.problem.domain.scopes.len(), 3);
        let decision = decide(&joint).expect("decide overlapping combos");
        assert!(started.elapsed().as_millis() < 2_000, "took {:?}", started.elapsed());
        assert_eq!(decision.tier, Some(Tier::CredalGrowth));
        assert!(decision.units[0].is_positive(), "COMBO-A sell should act");
        assert!(decision.units[1].is_positive(), "COMBO-B sell should act");

        // A two-of-three threshold has a free third input. The two
        // observed legs remain priced, with an exact half on each bound.
        let mut threshold = CredalSet { laws: vec![Law::Combination {
            output: make_key("COMBO-A"),
            legs: vec![(make_key("LEG-0"), true), (make_key("LEG-1"), false), (make_key("LEG-2"), true)],
            allowed_misses: 1,
        }] };
        let observe = |name| Law::World {
            at: std::sync::Arc::from([("kalshi".into(), make_key(name), Resolution::Determined(Q::one()))]),
            lower: Q::zero(),
            upper: q(1, 2),
        };
        threshold.laws.extend([observe("LEG-0"), observe("LEG-1")]);
        let partial = assemble(&scoped, &bankroll, &threshold, &BTreeMap::new()).unwrap();
        assert_eq!(partial.problem.domain.scopes.len(), 4);
        assert!(partial.problem.domain.bounds[2] == q(1, 2));
        assert!(partial.problem.domain.bounds[3] == q(1, 2).neg());
        threshold.laws.push(observe("LEG-2"));
        let complete = assemble(&scoped, &bankroll, &threshold, &BTreeMap::new()).unwrap();
        assert_eq!(complete.problem.domain.scopes.len(), 5);
        assert!(complete.problem.domain.bounds[3] == Q::one());
        assert!(complete.problem.domain.bounds[4].is_zero());

        // Adversarial: asserting P(COMBO-A = Yes) >= 0.25 while P(LEG-0 = Yes) <= 0.10 MUST be refused as infeasible.
        let mut incompatible = credal.clone();
        incompatible.laws.push(Law::World {
            at: std::sync::Arc::from([(
                "kalshi".into(),
                make_key("COMBO-A"),
                Resolution::Determined(Q::one()),
            )]),
            lower: Q::from_u64_ratio(Sign::Pos, 25, PosMag::from_u64(100).unwrap()),
            upper: Q::one(),
        });
        let bad_joint = assemble(&scoped, &bankroll, &incompatible, &BTreeMap::new()).expect("assemble bad");
        assert!(
            decide(&bad_joint).is_err(),
            "incompatible combo vs shared-leg probability bounds must be rejected as infeasible"
        );
    }

    #[test]
    fn multi_scope_credal_rows_enforce_joint_law_without_cartesian_merge() {
        let (f, _, venue, base_settlement, lot, _, _) = eth_market();
        let numeraire = scoped_key(base_settlement.asset.id());
        let stamp = f.view().last_stamp().expect("stamp");
        let now = f.view().current_utc().expect("now");
        let empty_inv: Arc<view::liquidity::PortfolioInventory> = Arc::new(LiquidityInventory::at(f.folded(), &now).into());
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
        .expect("bankroll");
        let make_key = |code: &str| {
            let agr = exact::name::Agreement::of(exact::name::Scoped::of(b"kalshi market", code.as_bytes()));
            scoped_key(agr.id())
        };
        let sell_60c = Q::from_u64_ratio(Sign::Pos, 60, PosMag::from_u64(100).unwrap());
        let make_menu = |code: &str| -> Menu {
            let key = make_key(code);
            let mut settlement = (*base_settlement).clone();
            settlement.listing = key.clone();
            let settlement = Arc::new(settlement);
            let domain = WorldDomain::compile(
                vec![ClaimEntry {
                    origin: "kalshi".into(),
                    listing: key.clone(),
                    venue: venue.clone(),
                    settlement: settlement.clone(),
                    admits_void_refund: false,
                    close: None,
                }],
                &[],
                &[],
            )
            .expect("2-world domain");
            let qty = lot.to_q().mul(&Q::from_u64(100));
            let leg = Leg::claim(
                Order {
                    origin: "kalshi".into(),
                    listing: key.clone(),
                    side: Side::Sell,
                    mode: LimitMode::IOC,
                    limit: sell_60c.clone(),
                    quantity: qty,
                    closing: false,
                },
                venue.clone(),
                settlement,
            )
            .expect("leg")
            .in_account("control");
            Menu::build(
                1,
                stamp,
                now.clone(),
                [0u8; 32],
                numeraire.clone(),
                domain,
                empty_inv.clone(),
                Arc::new(Vec::new()),
                vec![
                    Alternative::hold(),
                    Alternative::orders(ActKind::Take, vec![leg], vec![lot.clone()], Vec::new())
                        .expect("alt"),
                ],
                Vec::new(),
                Vec::new(),
            )
            .expect("menu")
        };
        let menus = vec![make_menu("EXCL-A"), make_menu("EXCL-B")];
        let mut credal = CredalSet::default();
        // Multi-scope Law::Rows: P(at most one of EXCL-A, EXCL-B resolves Yes) >= 9/10.
        let yes = Some(Resolution::Determined(Q::one()));
        let no = Some(Resolution::Determined(Q::zero()));
        credal.laws.push(Law::Rows {
            claims: vec![make_key("EXCL-A"), make_key("EXCL-B")],
            rows: vec![
                vec![yes.clone(), no.clone()],
                vec![no.clone(), yes.clone()],
                vec![no.clone(), no],
            ],
            lower: Q::from_u64_ratio(Sign::Pos, 9, PosMag::from_u64(10).unwrap()),
        });
        for menu in &menus {
            credal.laws.push(Law::Event {
                parts: vec![Part {
                    order: OrderRef::of(&menu.alternatives[1].legs[0]),
                    filled: Some(true),
                    paid: None,
                }],
                lower: Q::one(),
                upper: Q::one(),
            });
        }
        let scoped = Scoped {
            cut: 1,
            chain: [0u8; 32],
            menus,
            refusals: BTreeMap::new(),
            timing: BTreeMap::new(),
        };
        let joint = assemble(&scoped, &bankroll, &credal, &BTreeMap::new()).expect("assemble");
        assert_eq!(joint.problem.domain.atoms.len(), 3, "3 disjoint cross-scope JointAtoms");
        let decision = decide(&joint).expect("decide cross-scope credal exclusivity");
        assert_eq!(decision.tier, Some(Tier::CredalGrowth));
        assert!(decision.units[0].is_positive() && decision.units[1].is_positive());

        // Adversarial: forcing P(EXCL-A=Yes & EXCL-B=Yes) >= 1/4 contradicts P(not both Yes) >= 9/10.
        let mut bad = credal.clone();
        bad.laws.push(Law::World {
            at: std::sync::Arc::from([
                ("kalshi".into(), make_key("EXCL-A"), Resolution::Determined(Q::one())),
                ("kalshi".into(), make_key("EXCL-B"), Resolution::Determined(Q::one())),
            ]),
            lower: Q::from_u64_ratio(Sign::Pos, 1, PosMag::from_u64(4).unwrap()),
            upper: Q::one(),
        });
        let bad_joint = assemble(&scoped, &bankroll, &bad, &BTreeMap::new()).expect("assemble bad");
        assert!(decide(&bad_joint).is_err(), "contradictory multi-scope Law::Rows must be infeasible");

        // Positive + adversarial control for automatic `(Resource ∪ World-Factor)` component
        // partitioning & checked spend-right slice lifting (`PricingCut::connected_scopes` +
        // `PricingCut::price_component_reporting`): add 20 unrelated dormant scopes on the same
        // pool and verify a branch affecting `EXCL-A` restricts strictly to `[0, 1]` (capturing
        // `EXCL-B` via `Law::Rows` while skipping all 20 dormant scopes), lifts onto the full
        // 22-scope `Joint` with checked spend-right slices, and matches exact execution.
        let mut wide_menus = scoped.menus.clone();
        for i in 0..20usize {
            wide_menus.push(make_menu(&format!("DORMANT-{i:02}")));
        }
        let wide_scoped = Scoped {
            cut: 1,
            chain: [0u8; 32],
            menus: wide_menus,
            refusals: BTreeMap::new(),
            timing: BTreeMap::new(),
        };
        let mut wide_laws = credal.laws.clone();
        // Regression lock: an unrelated sibling scope carrying its own `Law::World` (e.g.
        // another crypto series on the same venue) must NOT trigger `unbound settlement event`
        // inside `price_component_reporting` when solving a conditional branch on `EXCL-A`.
        wide_laws.push(Law::World {
            at: std::sync::Arc::from([(
                String::from("kalshi"),
                make_key("DORMANT-05"),
                Resolution::Determined(Q::one()),
            )]),
            lower: Q::from_u64_ratio(Sign::Pos, 1, PosMag::from_u64(4).unwrap()),
            upper: Q::from_u64_ratio(Sign::Pos, 3, PosMag::from_u64(4).unwrap()),
        });
        let book = crate::outcome::joint::LawBook::new(&wide_laws, &[]);
        let cut = crate::outcome::joint::PricingCut::new(&wide_scoped, &bankroll);
        let origin = String::from("kalshi");
        let excl_a = make_key("EXCL-A");
        let affected_a = std::collections::BTreeSet::from([(&origin, &excl_a)]);
        let sub_a = cut.connected_scopes(&affected_a, &book);
        assert_eq!(
            sub_a,
            vec![0, 1],
            "connected_scopes must pull in Law::Rows partner EXCL-B and skip all 20 dormant scopes"
        );
        let lifted = cut
            .price_component_reporting(
                crate::outcome::joint::ComponentQuery {
                    affected: &affected_a,
                    credal: &book,
                    base: &BTreeMap::new(),
                    goal: proposer::factored::envelope::Goal::Publish,
                    sleeves: &crate::outcome::sleeve::SleeveLedger::new(),
                    sleeve_of: None,
                    reference: None,
                    unavailable: None,
                },
                crate::outcome::joint::SearchBudget::default(),
                |_| {},
            )
            .expect("component pricing")
            .expect("strict sub-component must be used");
        assert_eq!(lifted.joint.columns.len(), 22, "lifted joint must preserve full 22-scope coordinates");
        assert_eq!(lifted.decision.tier, Some(Tier::CredalGrowth));
        assert_eq!(lifted.decision.changed, vec![0, 1]);
        assert!(lifted.decision.units[2..].iter().all(Q::is_zero));
        assert!(
            lifted.decision.chosen_cash_floor.is_some(),
            "lifted component decision must carry exact component-domain cash_difference_floor"
        );

        // Reusing an active-cut reference `Joint` (with different active credal laws) must lift
        // identically without rebuilding all 22 scopes AND must run `unavailable` filtering
        // against the branch's own component `ConditionalLaw` domain (never `reference`'s domain).
        let active_reference = crate::outcome::joint::assemble(
            &wide_scoped,
            &bankroll,
            &CredalSet::vacuous(),
            &BTreeMap::new(),
        )
        .expect("active reference joint");
        let reused = cut
            .price_component_reporting(
                crate::outcome::joint::ComponentQuery {
                    affected: &affected_a,
                    credal: &book,
                    base: &BTreeMap::new(),
                    goal: proposer::factored::envelope::Goal::Publish,
                    sleeves: &crate::outcome::sleeve::SleeveLedger::new(),
                    sleeve_of: None,
                    reference: Some(&active_reference),
                    unavailable: None,
                },
                crate::outcome::joint::SearchBudget::default(),
                |_| {},
            )
            .expect("reused reference component pricing")
            .expect("strict sub-component must be used");
        assert!(reused.decision.units == lifted.decision.units);
        assert_eq!(reused.decision.changed, lifted.decision.changed);
        assert!(reused.decision.chosen_cash_floor == lifted.decision.chosen_cash_floor);

        // Adversarial unavailable control: excluding `EXCL-A` while reusing the vacuous active
        // `reference` must still re-solve on the branch's `sub_credal` domain (NOT `reference`'s
        // vacuous domain) and exclude `EXCL-A` cleanly.
        let excl_a_key = make_key("EXCL-A");
        let block_a = |col: &crate::outcome::joint::Column| {
            col.unit.iter().any(|leg| leg.listing == excl_a_key)
        };
        let filtered = cut
            .price_component_reporting(
                crate::outcome::joint::ComponentQuery {
                    affected: &affected_a,
                    credal: &book,
                    base: &BTreeMap::new(),
                    goal: proposer::factored::envelope::Goal::Publish,
                    sleeves: &crate::outcome::sleeve::SleeveLedger::new(),
                    sleeve_of: None,
                    reference: Some(&active_reference),
                    unavailable: Some(&block_a),
                },
                crate::outcome::joint::SearchBudget::default(),
                |_| {},
            )
            .expect("filtered component pricing")
            .expect("strict sub-component must be used");
        assert!(
            filtered.decision.changed.iter().all(|&j| !block_a(&filtered.joint.columns[j])),
            "unavailable filter must exclude blocked leg on sub_priced.joint before lifting"
        );

        // Adversarial: an affected dormant scope must isolate strictly to its own 1-scope
        // component without pulling in `EXCL-A`/`EXCL-B`, and must hold cleanly.
        let dormant_5 = make_key("DORMANT-05");
        let affected_d = std::collections::BTreeSet::from([(&origin, &dormant_5)]);
        assert_eq!(cut.connected_scopes(&affected_d, &book), vec![7]);
        let dormant_priced = cut
            .price_component_reporting(
                crate::outcome::joint::ComponentQuery {
                    affected: &affected_d,
                    credal: &book,
                    base: &BTreeMap::new(),
                    goal: proposer::factored::envelope::Goal::Publish,
                    sleeves: &crate::outcome::sleeve::SleeveLedger::new(),
                    sleeve_of: None,
                    reference: Some(&active_reference),
                    unavailable: None,
                },
                crate::outcome::joint::SearchBudget::default(),
                |_| {},
            )
            .expect("dormant component pricing")
            .expect("strict 1-scope component must be used");
        assert_eq!(dormant_priced.decision.tier, None);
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
    let at = view.current_utc().expect("clock");
    let state = world::BankrollState::from_view(fold.folded(), &mut compiler, usd.clone(), &at)
        .expect("reconciled trading state");
    assert_eq!(view.accounts().len(), state.pools.len() + state.excluded.len());
    for key in view.accounts().keys() {
        let admitted = state.pools.iter().any(|pool| &pool.key() == key);
        assert_ne!(admitted, state.excluded.contains_key(key));
    }
    let unquoted = (b"asset".to_vec(), b"unquoted test unit".to_vec());
    let without_bid = world::BankrollState::from_view(fold.folded(), &mut compiler, unquoted, &at)
        .expect("native cash without a conversion");
    assert!(without_bid.pools.is_empty());
    for pool in &state.pools {
        assert_eq!(without_bid.excluded[&pool.key()], "no executable bid in the numeraire");
    }
    let listing = view.resolved_listing_by_code("coinbase", "SHP-20DEC30-CDE").expect("future");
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


#[test]
fn recorded_maker_survives_a_missing_taker_rule_without_zero_pricing() {
    use exact::schema::{BookLevel, Side};
    use view::TermRole;
    let (_, _, venue, _, lot, ask, _) = eth_market();
    let mut terms = venue.terms().clone();
    let fills = [BookLevel { price: ask, qty: lot.to_q() }];
    let maker = venue.execution(Side::Buy, TermRole::Maker, &fills, false).unwrap();
    assert!(terms.require_fees(true, false).is_ok());
    terms.taker_fee = Err("missing taker schedule");
    assert!(terms.role_schedules(Some(TermRole::Taker)).is_empty());
    assert!(terms.fee_schedules(false, true).is_ok());
    for immediate in [true, false] {
        assert_eq!(terms.require_fees(immediate, false), Err("missing taker schedule"));
        assert!(terms.reachable_term_ids(immediate, false).is_err());
    }
    let restricted = Venue::Claim(terms);
    assert!(restricted.execution(Side::Buy, TermRole::Maker, &fills, false).unwrap() == maker);
    assert!(matches!(
        restricted.execution(Side::Buy, TermRole::Taker, &fills, false),
        Err(reason) if reason == "missing taker schedule"
    ));
}

/// A reader that crossed a recording's declarations reads from the state they built the listings
/// it indexes for observation and the incentive programs it holds: the same programs, refused
/// alike, as a reader that took each declaration built, and every listing the state declares.
/// A head that has read no state indexes none of them.
#[test]
fn indexes_read_from_a_state_are_the_ones_its_declarations_build() {
    use tape::record::{Direction, Envelope, Record, Seq};
    let mut fold = intake::Fold::declared().expect("declarations");
    let sources = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    let bundle = intake::provenance::load_source_bundle(&sources).expect("source bundle");
    let mut frames: Vec<(String, String, Vec<u8>)> =
        bundle.frames.into_iter().map(|frame| (frame.origin, frame.channel, frame.payload)).collect();
    for (channel, fixture) in [
        ("rest/markets", include_str!("../../../../rows/evidence/fixtures/kalshi/rest_market_catalog.json")),
        ("rest/incentives", include_str!("../../../../rows/evidence/fixtures/kalshi/incentive_programs.json")),
    ] {
        let fixture: serde_json::Value = serde_json::from_str(fixture).expect("fixture");
        frames.push(("kalshi".into(), channel.into(), serde_json::to_vec(&fixture["payload"]).expect("payload")));
    }
    // 2026-12-14T16:05:00Z, when the incentive list was captured.
    let wall_ns = 1_797_264_300_000_000_000;
    let mut followed = reward::Rewards::default();
    for (seq, (origin, channel, payload)) in (0_u64..).zip(frames) {
        let env = Envelope {
            seq: Seq(seq),
            stamp: tape::clock::Stamp { wall_ns: wall_ns + seq, monotonic_ns: seq + 1 },
            record: Record::Frame {
                stream_id: 0, origin, channel, account: String::new(), direction: Direction::In, kind: 200, payload,
            },
        };
        let step = fold.take(&env);
        followed.observe_declarations(fold.view(), &step);
    }
    let view = fold.view();
    assert!(!followed.held_programs().is_empty(), "the recording declares no incentive program");
    let mut read = reward::Rewards::default();
    read.reindex(view);
    assert!(
        read.held_programs() == followed.held_programs() && read.refusal_counts() == followed.refusal_counts(),
        "the programs read from the state differ from the ones its declarations built"
    );
    let listings: Vec<_> = view.resolved_listings().collect();
    assert!(!listings.is_empty(), "the recording declares no listing");
    let fresh = observation::Head::new(&credal::source_risk(1));
    let mut head = observation::Head::new(&credal::source_risk(1));
    head.reindex(fold.folded());
    for listing in &listings {
        let key = view::scoped_key(listing.agreement.id());
        assert!(head.indexes_listing(&key), "a declared listing is unindexed");
        assert!(!fresh.indexes_listing(&key), "a head indexed a listing before reading any state");
    }
}
