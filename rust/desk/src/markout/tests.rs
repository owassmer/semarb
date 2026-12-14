//! Actual BTC-USD declaration and depth. Control the subsequent loss of the
//! best ask and an interruption, not the market's historical next movement.
use super::{latency::Routes, Basis, Emitted, Fold, Kind, Table};
use exact::{
    num::Q,
    schema::{BookExtent, Side},
};
use std::path::Path;
use tape::{
    clock::Stamp,
    record::{Direction, Envelope, Record, Seq},
};
use view::{DispatchOutcome, Event, LevelOp, LevelUpdate, LifecycleKind, Op, Transition};
pub(crate) fn feed(
    f: &mut intake::Fold,
    origin: String,
    channel: String,
    payload: Vec<u8>,
    kind: u16,
) -> Transition {
    feed_account(f, origin, channel, String::new(), payload, kind)
}
fn feed_account(
    f: &mut intake::Fold,
    origin: String,
    channel: String,
    account: String,
    payload: Vec<u8>,
    kind: u16,
) -> Transition {
    let n = f.view().cut_u64();
    let out = f.take(&Envelope {
        seq: Seq(n),
        stamp: Stamp {
            wall_ns: 1_796_961_337_917_580_000 + n,
            monotonic_ns: n,
        },
        record: Record::Frame {
            stream_id: 1,
            origin,
            channel,
            account,
            direction: Direction::In,
            kind,
            payload,
        },
    });
    if let Some(err) = out.decode_error {
        panic!("{err}")
    }
    out.transition
}
/// The recorded BTC-USD declaration, the account's fee tier and the recorded
/// full-depth snapshot, with the transition that snapshot made.
pub(crate) fn coinbase_book() -> (intake::Fold, Transition) {
    coinbase_accounts(&[("account", None)])
}
fn rewrite(value: &mut serde_json::Value, field: &str, to: &str) {
    match value {
        serde_json::Value::Object(map) => {
            for (key, item) in map.iter_mut() {
                if key == field {
                    *item = serde_json::Value::String(to.to_owned());
                } else {
                    rewrite(item, field, to);
                }
            }
        }
        serde_json::Value::Array(items) => {
            for item in items {
                rewrite(item, field, to);
            }
        }
        serde_json::Value::Null
        | serde_json::Value::Bool(_)
        | serde_json::Value::Number(_)
        | serde_json::Value::String(_) => {}
    }
}
/// The same, with each named account holding the recorded fee tier, or that
/// tier at another taker rate.
fn coinbase_accounts(accounts: &[(&str, Option<&str>)]) -> (intake::Fold, Transition) {
    let mut f = intake::Fold::new();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows");
    for frame in
        intake::provenance::load_scoped_bundle(&root.join("sources"), |origin| origin == "coinbase")
            .unwrap()
            .frames
    {
        feed(&mut f, frame.origin, frame.channel, frame.payload, 200);
    }
    let data =
        std::fs::read(root.join("evidence/fixtures/coinbase/rest_product_spot.json")).unwrap();
    let frame: serde_json::Value = serde_json::from_slice(&data).unwrap();
    feed(
        &mut f,
        "coinbase".into(),
        "rest/product".into(),
        serde_json::to_vec(&frame["payload"]).unwrap(),
        200,
    );
    // The venue charges by the account's tier, so an order is priced for an account.
    let data = std::fs::read(
        root.join("evidence/fixtures/coinbase/account/rest_transaction_summary.json"),
    )
    .unwrap();
    let frame: serde_json::Value = serde_json::from_slice(&data).unwrap();
    for (account, taker) in accounts {
        let mut payload = frame["payload"].clone();
        if let Some(rate) = taker {
            rewrite(&mut payload, "taker_fee_rate", rate);
        }
        feed_account(
            &mut f,
            "coinbase".into(),
            "rest/transaction_summary".into(),
            (*account).into(),
            serde_json::to_vec(&payload).unwrap(),
            200,
        );
    }
    let t = feed(
        &mut f,
        "coinbase".into(),
        "ws/advanced".into(),
        std::fs::read(root.join("evidence/fixtures/coinbase/ws_l2_snapshot_spot.json")).unwrap(),
        1,
    );
    (f, t)
}
#[test]
fn depth_deterioration_does_not_become_a_paid_fill_or_a_gap_loss() {
    let (mut f, t) = coinbase_book();
    let listing = f
        .view()
        .resolved_listing_by_code("coinbase", "BTC-USD")
        .unwrap()
        .agreement;
    let book = f.folded().market.book("coinbase", &listing).unwrap();
    let ask = book.asks.first().unwrap();
    let bid = book.bids.first().unwrap();
    let mut panel = Fold::new(vec![1, 2], Routes::default()).unwrap();
    let rows = panel.step(f.folded(), &t).unwrap();
    let mut table = Table::default();
    let mut buy = None;
    let mut sell = None;
    let mut sold = None;
    for item in rows {
        table.observe(&item);
        if let Emitted::Action(a, b) = item {
            assert_eq!(&*a.horizons, &[1, 2]);
            assert!(a.arrival_ns.is_none());
            assert_eq!(a.book_seq, t.cut);
            assert!(b.ask.as_ref() == Some(&ask.price));
            assert!(b.bid.as_ref() == Some(&bid.price));
            let mut changed = (*a).clone();
            changed.book_seq += 1;
            assert_ne!(a.id(), changed.id());
            // One level a side: each order is the best limit, issued for certain.
            assert_eq!(a.one_in, 1);
            assert!(a.inclusion_prob == Q::one());
            if a.mode.immediate() {
                match a.side {
                    Side::Buy => {
                        assert!(a.limit == ask.price);
                        buy = Some(a.id());
                    }
                    Side::Sell => {
                        assert!(a.limit == bid.price);
                        sell = Some(a.id());
                        sold = Some((a.clone(), b.clone()));
                    }
                }
            }
        }
    }
    assert!(buy.is_some() && sell.is_some(), "{:?}", panel.refusals);
    let market = listing.clone();
    let delta = Transition {
        cut: t.cut + 1,
        stamp: view::Stamp {
            wall_ns: t.stamp.wall_ns + 1,
            monotonic_ns: t.stamp.monotonic_ns + 1,
        },
        ops: vec![Op::Apply {
            event: Event::BookUpdates {
                origin: "coinbase".into(),
                stream_id: 1,
                listing,
                updates: vec![LevelUpdate {
                    side: Side::Sell,
                    price: ask.price,
                    qty: Q::zero(),
                    op: LevelOp::SetLevel,
                }],
                sequence: Some(25),
            },
            sequenced: true,
            sending_wall_ns: None,
        }],
    };
    assert!(panel.step(f.folded(), &delta).is_err());
    f.folded_mut().apply_transition(&delta);
    let mut seen = 0;
    let mut changes = 0;
    let (mut proceeds, mut closing) = (None, None);
    let rows = panel.step(f.folded(), &delta).unwrap();
    assert!(panel.unpriced.is_empty(), "{:?}", panel.unpriced);
    for item in rows {
        table.observe(&item);
        if let Emitted::Label(row) = item {
            assert_eq!(row.usable, delta.cut);
            assert_eq!(row.horizon_ns, 1);
            match row.kind {
                Kind::Fill {
                    filled,
                    basis: Basis::Displayed { .. },
                    cash,
                } => {
                    assert!(!row.censored && !row.change);
                    assert_eq!(filled.is_zero(), Some(row.action) == buy);
                    let cash = cash.expect("the venue's terms price every displayed fill");
                    if Some(row.action) == buy {
                        // The offer left before the delay; nothing executes and nothing posts.
                        assert!(cash.is_zero());
                        changes += 1;
                    } else if Some(row.action) == sell {
                        // A sale into the standing bid is paid its principal less the fee.
                        assert!(
                            cash.is_positive() && cash.sub(&bid.price.mul(&filled)).is_negative()
                        );
                        proceeds = Some(cash);
                    }
                    seen += 1;
                }
                Kind::Markout { exit, .. } if Some(row.action) == sell => closing = exit,
                Kind::Markout { exit, .. } if Some(row.action) == buy => assert!(exit.is_none()),
                Kind::Fill { .. }
                | Kind::Markout { .. }
                | Kind::Settled { .. }
                | Kind::Retracted { .. } => {}
            }
        }
    }
    // The withdrawn offer is reported once, at the delay, against the book
    // the order would have arrived on.
    assert_eq!((seen, changes), (2, 1));
    let proceeds = proceeds.unwrap();
    let (action, base) = sold.unwrap();
    let offered = f
        .folded()
        .market.book("coinbase", &market)
        .unwrap()
        .asks
        .iter()
        .fold(Q::zero(), |sum, level| sum.add(&level.qty));
    let cell = table.for_action(&action, &base, 1).unwrap();
    assert_eq!(
        (cell.labels, cell.whole, cell.priced, cell.censored),
        (1, 1, 1, 0)
    );
    assert!(cell.cash == proceeds);
    if offered.sub(&action.quantity).is_negative() {
        // The remaining offers do not cover the sale: there is no exit to price.
        assert!(closing.is_none() && cell.exits == 0);
    } else {
        // Buying back what was sold, through the displayed offers, costs more
        // than the sale paid: the spread and two fees.
        let closing = closing.expect("displayed offers cover the sale");
        assert!(closing.is_negative() && proceeds.add(&closing).is_negative());
        assert!(cell.exits == 1 && cell.round_trip == proceeds.add(&closing));
    }
    assert!(table.for_action(&action, &base, 2).is_none());
    // The desk's own order: issued when its intent is written, against the
    // book standing then, and labelled only by what the venue reports.
    let quote = intake::forecast::delivery(f.view(), &f.view().listing(&market).unwrap())
        .unwrap()
        .unwrap()
        .exchange
        .quote;
    // One whole unit, which the venue's least fill divides.
    let lot = Q::one();
    // The order as the write-ahead log holds it, before any venue reply.
    let entered = |n: u64| Transition {
        cut: delta.cut + n,
        stamp: view::Stamp {
            wall_ns: delta.stamp.wall_ns + n,
            monotonic_ns: delta.stamp.monotonic_ns + n,
        },
        ops: vec![
            Op::Advance,
            Op::OrderEntered {
                key: ("coinbase".into(), "account".into(), "client-1".into()),
                listing: Some(market.clone()),
                side: Side::Sell,
                intent: view::OrderIntent::SellLong,
                immediate: true,
                post_only: false,
                limit: bid.price.clone(),
                quantity: lot.clone(),
                decision: Some(view::DecisionRef {
                    menu: [7; 32],
                    alternative: 0,
                    chain: [9; 32],
                    cut: delta.cut,
                }),
            },
        ],
    };
    let first = entered(1);
    f.folded_mut().apply_transition(&first);
    let mut issued = panel.step(f.folded(), &first).unwrap();
    let Some(Emitted::Action(own, _)) = issued.pop() else {
        panic!(
            "the entered order is issued as an action: {:?}",
            panel.refusals
        )
    };
    assert!(issued.is_empty());
    assert!(own.inclusion_prob == Q::one());
    assert!(matches!(
        &own.source,
        super::Source::Own { client, decision: Some(d) } if client == "client-1" && d.chain == [9; 32]
    ));
    // Issued at the cut it was written, against the book standing then.
    assert_eq!((own.cut, own.book_seq), (first.cut, delta.cut));
    // The same client order written again is no second action.
    let again = entered(2);
    f.folded_mut().apply_transition(&again);
    assert!(panel.step(f.folded(), &again).unwrap().is_empty());
    assert_eq!(panel.refusals.get("own order registered twice"), Some(&1));
    let fee = Q::from_u64(1);
    let report = Transition {
        cut: again.cut + 1,
        stamp: view::Stamp {
            wall_ns: again.stamp.wall_ns + 1,
            monotonic_ns: again.stamp.monotonic_ns + 1,
        },
        ops: [
            Event::OrderState {
                origin: "coinbase".into(),
                account: "account".into(),
                asset: quote.clone(),
                listing: market.clone(),
                order_id: "venue-1".into(),
                client_order_id: "client-1".into(),
                side: Side::Sell,
                intent: view::OrderIntent::SellLong,
                limit: bid.price.clone(),
                qty: lot.clone(),
                filled: None,
                terminal: false,
                status: "open".into(),
            },
            Event::Fill {
                origin: "coinbase".into(),
                account: "account".into(),
                asset: quote,
                listing: market.clone(),
                order_id: "venue-1".into(),
                trade_id: "trade-1".into(),
                side: Side::Sell,
                intent: view::OrderIntent::SellLong,
                price: bid.price.clone(),
                qty: lot.clone(),
                fee: fee.clone(),
            },
        ]
        .into_iter()
        .map(|event| Op::Apply {
            event,
            sequenced: true,
            sending_wall_ns: None,
        })
        .collect(),
    };
    f.folded_mut().apply_transition(&report);
    let mut reported = 0;
    for item in panel.step(f.folded(), &report).unwrap() {
        if let Emitted::Label(row) = item {
            if row.action != own.id() {
                continue;
            }
            let Kind::Fill {
                filled,
                basis,
                cash,
            } = row.kind
            else {
                panic!("a fill report labels a fill")
            };
            assert!(row.change && !row.censored && row.usable == report.cut);
            assert!(matches!(basis, Basis::Venue { fill_seq: Some(seq) } if seq == report.cut));
            assert!(filled == lot);
            // The venue's stated price and fee, on the account's balance grid.
            let cash = cash.expect("the venue's fill is priced by its own report");
            let gross = bid.price.mul(&lot).mul(&own_units(&f, &market));
            assert!(cash.is_positive() && !cash.sub(&gross.sub(&fee)).is_positive());
            assert!(gross
                .sub(&fee)
                .sub(&cash)
                .sub(&Q::from_u64(1))
                .is_negative());
            reported += 1;
        }
    }
    assert_eq!(reported, 1, "{:?}", panel.refusals);
    let gaps = panel.interrupt(report.cut + 1);
    assert!(!gaps.is_empty());
    assert!(gaps
        .into_iter()
        .all(|r| matches!(r, Emitted::Label(l) if l.censored)));
    assert!(panel.interrupt(report.cut + 2).is_empty());
}
fn own_units(f: &intake::Fold, market: &exact::name::Agreement) -> Q {
    intake::forecast::delivery(f.view(), &f.view().listing(market).unwrap())
        .unwrap()
        .unwrap()
        .exchange
        .units
}

#[test]
fn a_receipt_that_leaves_the_full_book_standing_does_not_end_its_paths() {
    let (mut f, t) = coinbase_book();
    let listing = f
        .view()
        .resolved_listing_by_code("coinbase", "BTC-USD")
        .unwrap()
        .agreement;
    let book = f.folded().market.book("coinbase", &listing).unwrap();
    let ask = book.asks.first().unwrap();
    let bid = book.bids.first().unwrap();
    let mut panel = Fold::new(vec![2], Routes::default()).unwrap();
    let issued = panel
        .step(f.folded(), &t)
        .unwrap()
        .iter()
        .filter(|item| matches!(item, Emitted::Action(..)))
        .count();
    assert!(issued > 0, "{:?}", panel.refusals);
    let at = |n: u64, sequenced: bool, event: Event| Transition {
        cut: t.cut + n,
        stamp: view::Stamp {
            wall_ns: t.stamp.wall_ns + n,
            monotonic_ns: t.stamp.monotonic_ns + n,
        },
        ops: vec![Op::Apply {
            event,
            sequenced,
            sending_wall_ns: None,
        }],
    };
    // The venue's top-of-book quote for the same listing arrives on its own
    // stream. The view keeps it beside the full book and the book stands.
    let top = at(
        1,
        false,
        Event::BookSnapshot {
            origin: "coinbase".into(),
            stream_id: 2,
            listing: listing.clone(),
            extent: BookExtent::Top,
            bids: vec![bid.clone()],
            asks: vec![ask.clone()],
            sequence: None,
        },
    );
    f.folded_mut().apply_transition(&top);
    assert_eq!(f.folded().market.book("coinbase", &listing).unwrap().cut, t.cut);
    assert!(f.folded().market.top("coinbase", &listing).is_some());
    assert!(panel.step(f.folded(), &top).unwrap().is_empty());
    // At the delay the same displayed depth still stands, and every path
    // issued on it is labelled as observed, not as cut short.
    let later = at(
        2,
        true,
        Event::BookUpdates {
            origin: "coinbase".into(),
            stream_id: 1,
            listing: listing.clone(),
            updates: vec![LevelUpdate {
                side: Side::Sell,
                price: ask.price.clone(),
                qty: ask.qty.clone(),
                op: LevelOp::SetLevel,
            }],
            sequence: Some(25),
        },
    );
    f.folded_mut().apply_transition(&later);
    // (A resting order's label is cut short here for its own reason: this
    // fixture carries no print stream to say nothing traded through it.)
    let mut fills = 0;
    for item in panel.step(f.folded(), &later).unwrap() {
        if let Emitted::Label(row) = item {
            if let Kind::Fill {
                filled,
                basis: Basis::Displayed { .. },
                ..
            } = &row.kind
            {
                assert!(!row.censored);
                fills += usize::from(filled.is_positive());
            }
        }
    }
    assert!(fills > 0);
    // Control: the same top-of-book quote arriving as the full book's own
    // stream is retired does end the full book's paths.
    let mut gone = Fold::new(vec![2], Routes::default()).unwrap();
    let (mut g, t) = coinbase_book();
    gone.step(g.folded(), &t).unwrap();
    let mut retire = top.clone();
    retire.ops.insert(
        0,
        Op::RetireStreamBooks {
            origin: "coinbase".into(),
            stream_id: 1,
        },
    );
    g.folded_mut().apply_transition(&retire);
    assert!(g.folded().market.book("coinbase", &listing).is_none());
    let cut_short = gone.step(g.folded(), &retire).unwrap();
    assert!(cut_short
        .iter()
        .any(|item| matches!(item, Emitted::Label(row) if row.censored)));
}

#[test]
fn accounts_charged_alike_price_one_order_and_accounts_charged_differently_do_not() {
    // One step on the recorded book, then the withdrawal of its best offer,
    // so every path issued on it is labelled with its cash.
    let run = |accounts: &[(&str, Option<&str>)]| {
        let (mut f, t) = coinbase_accounts(accounts);
        let listing = f
            .view()
            .resolved_listing_by_code("coinbase", "BTC-USD")
            .unwrap()
            .agreement;
        let ask = f
            .folded()
            .market.book("coinbase", &listing)
            .unwrap()
            .asks
            .first()
            .unwrap();
        let mut panel = Fold::new(vec![1], Routes::default()).unwrap();
        let mut rows = panel.step(f.folded(), &t).unwrap();
        let delta = Transition {
            cut: t.cut + 1,
            stamp: view::Stamp {
                wall_ns: t.stamp.wall_ns + 1,
                monotonic_ns: t.stamp.monotonic_ns + 1,
            },
            ops: vec![Op::Apply {
                event: Event::BookUpdates {
                    origin: "coinbase".into(),
                    stream_id: 1,
                    listing,
                    updates: vec![LevelUpdate {
                        side: Side::Sell,
                        price: ask.price,
                        qty: Q::zero(),
                        op: LevelOp::SetLevel,
                    }],
                    sequence: Some(25),
                },
                sequenced: true,
                sending_wall_ns: None,
            }],
        };
        f.folded_mut().apply_transition(&delta);
        rows.extend(panel.step(f.folded(), &delta).unwrap());
        let cash = rows
            .iter()
            .filter_map(|item| match item {
                Emitted::Label(row) => match &row.kind {
                    Kind::Fill { filled, cash, .. } if filled.is_positive() => Some(cash.clone()),
                    Kind::Fill { .. }
                    | Kind::Markout { .. }
                    | Kind::Settled { .. }
                    | Kind::Retracted { .. } => None,
                },
                Emitted::Action(..) => None,
            })
            .collect::<Vec<_>>();
        (cash, panel.unpriced)
    };
    let (one, unpriced) = run(&[("account", None)]);
    assert!(!one.is_empty() && one.iter().all(Option::is_some) && unpriced.is_empty());
    // A second account on the same tier is charged the same: the order is
    // priced once, at the same cash, whichever of them would send it.
    let (alike, unpriced) = run(&[("account", None), ("second", None)]);
    assert!(alike == one && unpriced.is_empty(), "{unpriced:?}");
    // On another taker rate the two are charged differently and neither
    // holds a ledger that clears in production here, so the fold prices
    // for neither and says which fact is missing.
    let (differ, unpriced) = run(&[("account", None), ("second", Some("0.001"))]);
    assert!(!differ.is_empty() && differ.iter().all(Option::is_none));
    assert!(
        unpriced.contains_key(
            "accounts on the origin are charged differently and none holds a ledger there"
        ),
        "{unpriced:?}"
    );
}

/// A book change at `n` past `t` setting levels on the Coinbase BTC-USD book.
fn levels(
    t: &Transition,
    n: u64,
    listing: &exact::name::Agreement,
    set: Vec<(Side, Q, Q)>,
) -> Transition {
    Transition {
        cut: t.cut + n,
        stamp: view::Stamp {
            wall_ns: t.stamp.wall_ns + n,
            monotonic_ns: t.stamp.monotonic_ns + n,
        },
        ops: vec![Op::Apply {
            event: Event::BookUpdates {
                origin: "coinbase".into(),
                stream_id: 1,
                listing: listing.clone(),
                updates: set
                    .into_iter()
                    .map(|(side, price, qty)| LevelUpdate {
                        side,
                        price,
                        qty,
                        op: LevelOp::SetLevel,
                    })
                    .collect(),
                sequence: Some(24 + n),
            },
            sequenced: true,
            sending_wall_ns: None,
        }],
    }
}
#[test]
fn an_offer_pulled_and_replaced_inside_the_delay_fills_the_order_that_arrives_after() {
    let run = |replaced: bool| {
        let (mut f, t) = coinbase_book();
        let listing = f
            .view()
            .resolved_listing_by_code("coinbase", "BTC-USD")
            .unwrap()
            .agreement;
        let ask = f
            .folded()
            .market.book("coinbase", &listing)
            .unwrap()
            .asks
            .first()
            .unwrap();
        let mut panel = Fold::new(vec![3], Routes::default()).unwrap();
        let buy = panel
            .step(f.folded(), &t)
            .unwrap()
            .into_iter()
            .find_map(|item| match item {
                Emitted::Action(a, _) if a.mode.immediate() && a.side == Side::Buy => Some(a),
                Emitted::Action(..) | Emitted::Label(..) => None,
            })
            .expect("an immediate buy at the best offer");
        assert!(buy.limit == ask.price && buy.quantity == ask.qty);
        // The offer leaves, and (in one run) returns before the order arrives.
        let far = ask.price.add(&ask.price);
        let steps = [
            vec![(Side::Sell, ask.price.clone(), Q::zero())],
            if replaced {
                vec![(Side::Sell, ask.price.clone(), ask.qty.clone())]
            } else {
                vec![(Side::Sell, far.clone(), ask.qty.clone())]
            },
            vec![(Side::Sell, far.add(&ask.price), ask.qty.clone())],
        ];
        let mut filled = None;
        for (n, set) in (1..).zip(steps) {
            let delta = levels(&t, n, &listing, set);
            f.folded_mut().apply_transition(&delta);
            for item in panel.step(f.folded(), &delta).unwrap() {
                if let Emitted::Label(row) = item {
                    if let (
                        true,
                        Kind::Fill {
                            filled: q, basis, ..
                        },
                    ) = (row.action == buy.id(), row.kind)
                    {
                        // Labelled once, at the delay, on the book standing then.
                        assert!(filled.is_none() && !row.change && !row.censored);
                        assert!(row.horizon_ns == 3 && row.usable == delta.cut);
                        assert!(
                            matches!(basis, Basis::Displayed { book_seq } if book_seq == delta.cut)
                        );
                        filled = Some(q);
                    }
                }
            }
        }
        (filled.expect("the delay was labelled"), ask.qty)
    };
    // The order arriving at the delay meets the replaced offer and fills whole.
    let (filled, offered) = run(true);
    assert!(filled == offered);
    // Control: the offer does not return at the limit, and nothing fills.
    assert!(run(false).0.is_zero());
}
#[test]
fn every_limit_behind_the_best_is_issued_with_its_stated_chance() {
    // The draw alone: over every count of levels, each place behind the best
    // has one chance, the chances sum to one, and a seed draws one place.
    for count in 0..=70_usize {
        let mut seen = std::collections::BTreeMap::new();
        for seed in 0..=u8::MAX {
            let draw = |next| {
                super::behind(
                    &mut super::Draws {
                        seed: [seed; 32],
                        next,
                    },
                    count,
                )
            };
            assert!(draw(0) == draw(0));
            for next in [0, 1 << 20] {
                let Some((place, one_in)) = draw(next) else {
                    assert!(count <= 1);
                    continue;
                };
                assert!(place >= 1 && place < count);
                assert!(*seen.entry(place).or_insert(one_in) == one_in);
            }
        }
        // Every doubling of depth is as likely as any other, and each place
        // within one as any other: independently of the draw's own arithmetic.
        let deepest = count.max(1) - 1;
        let doublings = (1..=deepest)
            .filter(|place| place.is_power_of_two())
            .count();
        let mut whole = Q::zero();
        for place in 1..=deepest {
            let first = (1..=place).rev().find(|p| p.is_power_of_two()).unwrap();
            let places = (first..first + first).filter(|p| *p <= deepest).count();
            let one_in = u64::try_from(doublings * places).unwrap();
            if let Some(drawn) = seen.get(&place) {
                assert_eq!(*drawn, one_in, "{count} levels, place {place}");
            }
            whole = whole.add(&proposer::qmath::q_div(&Q::one(), &Q::from_u64(one_in)).unwrap());
        }
        assert!(deepest == 0 || whole == Q::one());
        // With this many seeds no near place goes undrawn.
        assert!(deepest == 0 || seen.contains_key(&1));
    }
    // On a book: each side and mode issues its best limit for certain and at
    // most one behind it, at the chance the draw states, the same on replay.
    let issue = || {
        let (mut f, t) = coinbase_book();
        let listing = f
            .view()
            .resolved_listing_by_code("coinbase", "BTC-USD")
            .unwrap()
            .agreement;
        let book = f.folded().market.book("coinbase", &listing).unwrap();
        let (bid, ask) = (
            book.bids.first().unwrap(),
            book.asks.first().unwrap(),
        );
        let mut panel = Fold::new(vec![1], Routes::default()).unwrap();
        panel.step(f.folded(), &t).unwrap();
        // Forty levels a side behind the best, each a whole unit further out.
        let mut set = Vec::new();
        let (mut down, mut up) = (bid.price.clone(), ask.price.clone());
        for _ in 0..40 {
            down = down.sub(&Q::one());
            up = up.add(&Q::one());
            set.push((Side::Buy, down.clone(), bid.qty.clone()));
            set.push((Side::Sell, up.clone(), ask.qty.clone()));
        }
        let deep = levels(&t, 1, &listing, set);
        f.folded_mut().apply_transition(&deep);
        let actions: Vec<_> = panel
            .step(f.folded(), &deep)
            .unwrap()
            .into_iter()
            .filter_map(|item| match item {
                Emitted::Action(a, _) => Some(a),
                Emitted::Label(..) => None,
            })
            .collect();
        (actions, bid, ask)
    };
    let (actions, bid, ask) = issue();
    let mut best = 0;
    let mut behind = 0;
    for a in &actions {
        assert!(a.inclusion_prob.mul(&Q::from_u64(a.one_in)) == Q::one());
        let offers = (a.side == Side::Buy) == a.mode.immediate();
        let front = if offers { &ask } else { &bid };
        // Whole units out from the best, which is the place.
        let out = if offers {
            a.limit.sub(&front.price)
        } else {
            front.price.sub(&a.limit)
        };
        if a.one_in == 1 {
            assert!(out.is_zero() && a.quantity == front.qty);
            best += 1;
        } else {
            // Forty places behind the best: six doublings, the last of nine.
            let places = (1_u64..=40)
                .filter(|p| Q::from_u64(*p) == out)
                .map(|p| {
                    let first = (1..=p).rev().find(|x| x.is_power_of_two()).unwrap();
                    (first..first + first).filter(|x| *x <= 40).count()
                })
                .next()
                .expect("a displayed level");
            assert_eq!(a.one_in, 6 * u64::try_from(places).unwrap());
            // Everything displayed up to the limit is the order's size.
            assert!(a.quantity == front.qty.mul(&out.add(&Q::one())));
            behind += 1;
        }
    }
    let modes = actions
        .iter()
        .map(|a| (a.side == Side::Buy, a.mode.immediate(), a.mode.post_only))
        .collect::<std::collections::BTreeSet<_>>()
        .len();
    assert!(
        best == modes && behind > 0 && behind <= modes,
        "{best} {behind} {modes}"
    );
    let again = issue().0;
    assert!(actions.len() == again.len());
    assert!(actions.iter().zip(&again).all(|(a, b)| a.id() == b.id()));
}

#[test]
fn top_quotes_lifecycle_halts_and_rejected_own_orders_label_exact_physics() {
    let (mut f, t) = coinbase_book();
    let listing = f
        .view()
        .resolved_listing_by_code("coinbase", "BTC-USD")
        .unwrap()
        .agreement;
    let book = f.folded().market.book("coinbase", &listing).unwrap();
    let ask = book.asks.first().unwrap();
    let bid = book.bids.first().unwrap();

    // 1. Retire the full book stream and supply a top-of-book quote alone:
    // the fold issues touch actions on TopQuote with inclusion_prob == 1.
    let mut panel = Fold::new(vec![2], Routes::default()).unwrap();
    let top_only = Transition {
        cut: t.cut + 1,
        stamp: view::Stamp {
            wall_ns: t.stamp.wall_ns + 1,
            monotonic_ns: t.stamp.monotonic_ns + 1,
        },
        ops: vec![
            Op::RetireStreamBooks {
                origin: "coinbase".into(),
                stream_id: 1,
            },
            Op::Apply {
                event: Event::BookSnapshot {
                    origin: "coinbase".into(),
                    stream_id: 2,
                    listing: listing.clone(),
                    extent: BookExtent::Top,
                    bids: vec![bid.clone()],
                    asks: vec![ask.clone()],
                    sequence: Some(1),
                },
                sequenced: true,
                sending_wall_ns: None,
            },
        ],
    };
    f.folded_mut().apply_transition(&top_only);
    assert!(f.folded().market.book("coinbase", &listing).is_none());
    let top_actions: Vec<_> = panel
        .step(f.folded(), &top_only)
        .unwrap()
        .into_iter()
        .filter_map(|item| match item {
            Emitted::Action(a, _) => Some(a),
            Emitted::Label(..) => None,
        })
        .collect();
    assert!(!top_actions.is_empty(), "{:?}", panel.refusals);
    assert!(top_actions
        .iter()
        .all(|a| a.one_in == 1 && a.inclusion_prob == Q::one()));

    // 2. Enter an own order on the TopQuote window, then reject it via
    // Event::OrderDispatched { VenueRejected }: immediate change=true zero-fill
    // label is emitted, contradictory fill is refused, and a later LifecycleSignal
    // Halted censors standing market paths while keeping the rejected own fill
    // uncensored at zero.
    let enter_own = Transition {
        cut: top_only.cut + 1,
        stamp: view::Stamp {
            wall_ns: top_only.stamp.wall_ns + 1,
            monotonic_ns: top_only.stamp.monotonic_ns + 1,
        },
        ops: vec![
            Op::Advance,
            Op::OrderEntered {
                key: ("coinbase".into(), "account".into(), "rej-1".into()),
                listing: Some(listing.clone()),
                side: Side::Buy,
                intent: view::OrderIntent::BuyLong,
                immediate: true,
                post_only: false,
                limit: ask.price.clone(),
                quantity: Q::one(),
                decision: None,
            },
        ],
    };
    f.folded_mut().apply_transition(&enter_own);
    let mut own_emitted = panel.step(f.folded(), &enter_own).unwrap();
    let Some(Emitted::Action(own, _)) = own_emitted.pop() else {
        panic!("expected own action on top quote");
    };

    let quote_asset = intake::forecast::delivery(f.view(), &f.view().listing(&listing).unwrap())
        .unwrap()
        .unwrap()
        .exchange
        .quote;

    let reject_and_fill = Transition {
        cut: enter_own.cut + 1,
        stamp: view::Stamp {
            wall_ns: enter_own.stamp.wall_ns + 1,
            monotonic_ns: enter_own.stamp.monotonic_ns + 1,
        },
        ops: [
            Event::OrderState {
                origin: "coinbase".into(),
                account: "account".into(),
                asset: quote_asset.clone(),
                listing: listing.clone(),
                order_id: "venue-rej-1".into(),
                client_order_id: "rej-1".into(),
                side: Side::Buy,
                intent: view::OrderIntent::BuyLong,
                limit: ask.price.clone(),
                qty: Q::one(),
                filled: None,
                terminal: true,
                status: "rejected".into(),
            },
            Event::OrderDispatched {
                client_order_id: "rej-1".into(),
                origin: "coinbase".into(),
                account: "account".into(),
                outcome: DispatchOutcome::VenueRejected,
            },
            Event::Fill {
                origin: "coinbase".into(),
                account: "account".into(),
                asset: quote_asset,
                listing: listing.clone(),
                order_id: "venue-rej-1".into(),
                trade_id: "contradictory-fill".into(),
                side: Side::Buy,
                intent: view::OrderIntent::BuyLong,
                price: ask.price,
                qty: Q::one(),
                fee: Q::zero(),
            },
        ]
        .into_iter()
        .map(|event| Op::Apply {
            event,
            sequenced: true,
            sending_wall_ns: None,
        })
        .collect(),
    };
    f.folded_mut().apply_transition(&reject_and_fill);
    let rej_rows = panel.step(f.folded(), &reject_and_fill).unwrap();
    assert_eq!(
        panel.refusals.get("fill on a refused or rejected own order"),
        Some(&1)
    );
    assert!(rej_rows.iter().any(|item| matches!(
        item,
        Emitted::Label(l)
            if l.action == own.id()
                && l.change
                && !l.censored
                && matches!(&l.kind, Kind::Fill { filled, cash: Some(c), .. } if filled.is_zero() && c.is_zero())
    )));

    // 3. LifecycleSignal::Halted closes standing paths even though View::lifecycle
    // retains the top quote in View.
    let halt = Transition {
        cut: reject_and_fill.cut + 1,
        stamp: view::Stamp {
            wall_ns: reject_and_fill.stamp.wall_ns + 1,
            monotonic_ns: reject_and_fill.stamp.monotonic_ns + 1,
        },
        ops: vec![Op::Apply {
            event: Event::LifecycleSignal {
                origin: "coinbase".into(),
                target: listing.clone(),
                kind: LifecycleKind::Halted,
                detail: "halt".into(),
                effective_at: None,
            },
            sequenced: true,
            sending_wall_ns: None,
        }],
    };
    f.folded_mut().apply_transition(&halt);
    assert!(f.folded().market.top("coinbase", &listing).is_some());
    let halted_rows = panel.step(f.folded(), &halt).unwrap();
    // Counterfactual market paths were censored on halt, while the rejected own
    // order's horizon fill label stays uncensored at zero!
    assert!(halted_rows
        .iter()
        .any(|item| matches!(item, Emitted::Label(l) if l.action != own.id() && l.censored)));
    assert!(halted_rows.iter().any(|item| matches!(
        item,
        Emitted::Label(l)
            if l.action == own.id()
                && !l.change
                && !l.censored
                && matches!(&l.kind, Kind::Fill { filled, cash: Some(c), .. } if filled.is_zero() && c.is_zero())
    )));
}
