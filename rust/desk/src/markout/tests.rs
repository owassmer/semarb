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
    let gaps = panel.interrupt(delta.cut + 1);
    assert!(!gaps.is_empty());
    assert!(gaps
        .into_iter()
        .all(|r| matches!(r, Emitted::Label(l) if l.censored)));
    assert!(panel.interrupt(delta.cut + 2).is_empty());
}

#[test]
fn private_reports_between_book_updates_count_only_at_delays_they_reached() {
    let (mut f, delta) = coinbase_book();
    let market = f
        .view()
        .resolved_listing_by_code("coinbase", "BTC-USD")
        .unwrap()
        .agreement;
    let book = f.folded().market.book("coinbase", &market).unwrap();
    let bid = book.bids.first().unwrap();
    let mut panel = Fold::on_request(vec![1, 2, 3, 4, 5], Routes::default()).unwrap();
    assert!(panel.step(f.folded(), &delta).unwrap().is_empty());
    // The desk's own order: issued when its intent is written, against the
    // book standing then, and labelled only by what the venue reports.
    let quote = intake::forecast::delivery(f.view(), &f.view().listing(&market).unwrap())
        .unwrap()
        .unwrap()
        .exchange
        .quote;
    // Two fills of one whole unit, which the venue's least fill divides.
    let lot = Q::one();
    let size = lot.add(&lot);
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
                quantity: size.clone(),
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
                qty: size.clone(),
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
    let mut posted = None;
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
            assert!(posted.replace(cash).is_none());
        }
    }
    let cash = posted.expect("one private report");
    // A second identical fill at delay 4. No book or request advanced the
    // order at delays 1, 2 or 3. Both reports must still change it at once.
    let mut later = report.clone();
    later.cut += 1;
    later.stamp.wall_ns += 2;
    later.stamp.monotonic_ns += 2;
    later.ops.remove(0);
    let Op::Apply {
        event: Event::Fill { trade_id, .. },
        ..
    } = &mut later.ops[0]
    else {
        panic!("second private fill")
    };
    *trade_id = "trade-2".into();
    f.folded_mut().apply_transition(&later);
    let total = cash.add(&cash);
    let changes = panel.step(f.folded(), &later).unwrap();
    assert!(matches!(&changes[..], [Emitted::Label(l)]
        if l.action == own.id() && l.change && l.horizon_ns == 4 && l.usable == later.cut
        && matches!(&l.kind, Kind::Fill { filled, basis: Basis::Venue { fill_seq }, cash: Some(c) }
            if *filled == size && *c == total && *fill_seq == Some(later.cut))));

    let rows = panel
        .request(f.folded(), &later, "coinbase", &market, &[1], 1)
        .unwrap();
    let mut fills = Vec::new();
    for item in rows {
        if let Emitted::Label(row) = item {
            if row.action == own.id() {
                assert!(!row.change && !row.censored && row.usable == later.cut);
                if let Kind::Fill {
                    filled,
                    basis: Basis::Venue { fill_seq },
                    cash: Some(c),
                } = row.kind
                {
                    fills.push((row.horizon_ns, filled, c, fill_seq));
                }
            }
        }
    }
    assert!(
        fills
            == [
                (1, Q::zero(), Q::zero(), None),
                (2, lot.clone(), cash.clone(), Some(report.cut)),
                (3, lot, cash, Some(report.cut)),
                (4, size, total, Some(later.cut)),
            ]
    );
    let gaps = panel.interrupt(later.cut + 1);
    assert!(!gaps.is_empty());
    assert!(gaps
        .into_iter()
        .all(|r| matches!(r, Emitted::Label(l) if l.censored)));
    assert!(panel.interrupt(later.cut + 2).is_empty());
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
    let mut panel = Fold::new(vec![1, 2], Routes::default()).unwrap();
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
            wall_ns: enter_own.stamp.wall_ns + 2,
            monotonic_ns: enter_own.stamp.monotonic_ns + 2,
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
    // Only the second delay had a rejection on record when it fell due.
    assert!(halted_rows
        .iter()
        .any(|item| matches!(item, Emitted::Label(l) if l.action != own.id() && l.censored)));
    assert!(halted_rows.iter().any(|item| matches!(
        item,
        Emitted::Label(l)
            if l.action == own.id()
                && !l.change
                && l.horizon_ns == 1
                && l.censored
                && matches!(&l.kind, Kind::Fill { basis: Basis::Venue { fill_seq: None }, .. })
    )));
    assert!(halted_rows.iter().any(|item| matches!(
        item,
        Emitted::Label(l)
            if l.action == own.id()
                && !l.change
                && l.horizon_ns == 2
                && !l.censored
                && matches!(&l.kind, Kind::Fill { filled, cash: Some(c), basis: Basis::Venue { fill_seq } }
                    if filled.is_zero() && c.is_zero() && *fill_seq == Some(reject_and_fill.cut))
    )));
}

/// What `labelable` admits is what `request` launches on, and what it refuses `request` refuses
/// for the same reason: on a recorded Coinbase book with its venue's terms, the standing book is
/// admitted and a request on it resolves; the same listing asked of an origin it has no book on is
/// refused by both, with one reason; and a second ask of the unchanged market is answered from the
/// cache `labelable` keeps under the epochs a request's own resolution is held to.
#[test]
fn labelable_admits_what_request_launches_on() {
    let (f, t) = coinbase_book();
    let listing = f
        .view()
        .resolved_listing_by_code("coinbase", "BTC-USD")
        .unwrap()
        .agreement;
    let mut panel = Fold::on_request(Vec::new(), Routes::default()).unwrap();
    assert!(panel.step(f.folded(), &t).unwrap().is_empty());
    assert_eq!(panel.labelable(f.folded(), "coinbase", &listing), Ok(()));
    let mut resolver = f.view().listing_resolver();
    assert_eq!(
        panel.labelable_with(f.folded(), &mut resolver, "coinbase", &listing),
        Ok(()),
        "resolver-backed labelable matches uncached labelable"
    );
    let market = ("coinbase".to_owned(), view::scoped_key(listing.id()));
    assert!(panel.admitted.contains_key(&market), "the resolution is kept");
    assert_eq!(panel.labelable(f.folded(), "coinbase", &listing), Ok(()), "and asked again, found");
    assert!(panel
        .request(f.folded(), &t, "coinbase", &listing, &[20, 100], 1)
        .is_ok());
    let refused = panel.labelable(f.folded(), "kalshi", &listing);
    assert_eq!(refused, Err("no standing book".to_owned()));
    assert_eq!(
        panel
            .request(f.folded(), &t, "kalshi", &listing, &[20, 100], 1)
            .map(|_| ()),
        refused
    );
}

#[test]
fn on_request_sampling_and_scaling_controls() {
    use super::MIN_PRINT_DEDUP_NS;
    use view::scoped_key;

    let (mut f, t) = coinbase_book();
    let listing = f
        .view()
        .resolved_listing_by_code("coinbase", "BTC-USD")
        .unwrap()
        .agreement;
    let book = f.folded().market.book("coinbase", &listing).unwrap();
    let bid = book.bids.first().unwrap().clone();
    let ask = book.asks.first().unwrap().clone();

    // 1. Fold::on_request matches Fold::new on the standing book (multiplied one_in and asked delays),
    // refuses every-change panel, bad delays, zero chance, and missing standing books.
    let mut routes = Routes::default();
    let lat_cut = f.view().cut_u64();
    assert!(lat_cut >= 10);
    let lat_wall = t.stamp.wall_ns + 1;
    let latency_payload = serde_json::json!({
        "schema": 2,
        "series": [],
        "routes": [{
            "origin": "coinbase",
            "endpoint": "orders",
            "kind": "order",
            "client_order_id": "probe-1",
            "send_ns": lat_cut - 10,
            "receive_ns": lat_cut,
            "send_wall_ns": lat_wall - 10,
            "receive_wall_ns": lat_wall,
            "venue_wall_ns": lat_wall - 5,
            "field": "created_time",
            "precision_ns": 1,
            "offset_ns": 0,
            "uncertainty_ns": 1
        }]
    })
    .to_string()
    .into_bytes();
    let lat_env = Envelope {
        seq: Seq(lat_cut),
        stamp: Stamp {
            wall_ns: lat_wall,
            monotonic_ns: lat_cut,
        },
        record: Record::Frame {
            origin: "capture".into(),
            channel: "runtime/latency".into(),
            stream_id: 0,
            account: String::new(),
            direction: Direction::In,
            kind: 0,
            payload: latency_payload,
        },
    };
    let lat_out = f.take(&lat_env);
    let t = lat_out.transition.clone();
    routes
        .observe(&intake::bus::Receipt::of(&lat_env.record), &lat_out)
        .unwrap();
    assert_eq!(routes.arrival_ns("coinbase", t.cut), Some(5));
    let mut every = Fold::new(vec![20, 100], routes.clone()).unwrap();
    assert!(every
        .request(f.folded(), &t, "coinbase", &listing, &[20, 100], 1)
        .is_err());

    let mut panel = Fold::on_request(Vec::new(), routes).unwrap();
    assert!(panel.step(f.folded(), &t).unwrap().is_empty());
    assert!(panel.windows.is_empty());

    // Adversarial controls on request() inputs.
    for (delays, one_in) in [
        (&[10u64][..], 0),
        (&[10u64, 5][..], 1),
        (&[][..], 1),
        (&[0u64, 10][..], 1),
    ] {
        assert!(panel
            .request(f.folded(), &t, "coinbase", &listing, delays, one_in)
            .is_err());
    }
    assert!(panel
        .request(f.folded(), &t, "kalshi", &listing, &[20, 100], 1)
        .is_err());

    // 2. Fold::request issues standing-book orders at delays + route arrival/RTT/bounds with
    // exact multiplied inclusion denominator `request_one_in * interior_one_in`.
    let request_one_in = 7u64;
    let emitted = panel
        .request(f.folded(), &t, "coinbase", &listing, &[20, 100], request_one_in)
        .unwrap();
    let actions: Vec<_> = emitted
        .iter()
        .filter_map(|e| match e {
            Emitted::Action(a, _) => Some(a.clone()),
            Emitted::Label(_) => None,
        })
        .collect();
    assert!(!actions.is_empty(), "{:?}", panel.refusals);
    for a in &actions {
        assert_eq!(a.arrival_ns, Some(5));
        assert!(a.horizons.contains(&5) && a.horizons.contains(&20) && a.horizons.contains(&100));
        assert!(a.one_in >= request_one_in && a.one_in.is_multiple_of(request_one_in));
        assert!(a.inclusion_prob.mul(&Q::from_u64(a.one_in)) == Q::one());
    }
    // Single pending entry per unsettled listing regardless of multiple actions/cuts.
    assert_eq!(panel.pending.len(), 1);

    // 3. Saturated resting trials are immediately removed from w.bids / w.offers on TradePrint
    // while preserving their open trial and exact fill label at horizon.
    let key = ("coinbase".to_owned(), scoped_key(listing.id()));
    let resting_bids_before = panel.windows.get(&key).unwrap().bids.len();
    assert!(resting_bids_before > 0);
    let crush_price = bid.price.sub(&Q::from_u64(1000));
    let huge_qty = Q::from_u64(1_000_000);
    let trade_t = Transition {
        cut: t.cut + 1,
        stamp: view::Stamp {
            wall_ns: t.stamp.wall_ns + 2,
            monotonic_ns: t.stamp.monotonic_ns + 2,
        },
        ops: vec![Op::Apply {
            event: Event::TradePrint {
                origin: "coinbase".into(),
                listing: listing.clone(),
                side: Some(Side::Sell),
                price: crush_price.clone(),
                qty: huge_qty.clone(),
                trade_id: "trade-sat-1".into(),
                event_ts: None,
                sending_ts: None,
            },
            sequenced: true,
            sending_wall_ns: None,
        }],
    };
    f.folded_mut().apply_transition(&trade_t);
    panel.step(f.folded(), &trade_t).unwrap();
    // Every resting bid with limit > crush_price is now saturated and evicted from w.bids.
    assert_eq!(panel.windows.get(&key).unwrap().bids.len(), 0);
    // Duplicate trade_id within retention window is ignored.
    let dup_t = Transition {
        cut: trade_t.cut + 1,
        stamp: view::Stamp {
            wall_ns: trade_t.stamp.wall_ns + 1,
            monotonic_ns: trade_t.stamp.monotonic_ns + 1,
        },
        ops: vec![Op::Apply {
            event: Event::TradePrint {
                origin: "coinbase".into(),
                listing: listing.clone(),
                side: Some(Side::Sell),
                price: crush_price.clone(),
                qty: huge_qty.clone(),
                trade_id: "trade-sat-1".into(),
                event_ts: None,
                sending_ts: None,
            },
            sequenced: true,
            sending_wall_ns: None,
        }],
    };
    f.folded_mut().apply_transition(&dup_t);
    panel.step(f.folded(), &dup_t).unwrap();
    assert_eq!(panel.print_order.len(), 1);

    // 4. Advancing past the last horizon (100 ns) matures all trials and evicts the empty window
    // in on_request mode, while a print older than MIN_PRINT_DEDUP_NS is evicted from `prints`.
    let mature_t = Transition {
        cut: dup_t.cut + 1,
        stamp: view::Stamp {
            wall_ns: dup_t.stamp.wall_ns + MIN_PRINT_DEDUP_NS + 10_000,
            monotonic_ns: dup_t.stamp.monotonic_ns + MIN_PRINT_DEDUP_NS + 10_000,
        },
        ops: vec![
            Op::Apply {
                event: Event::BookUpdates {
                    origin: "coinbase".into(),
                    stream_id: 1,
                    listing: listing.clone(),
                    updates: vec![LevelUpdate {
                        side: Side::Sell,
                        price: ask.price,
                        qty: ask.qty,
                        op: LevelOp::SetLevel,
                    }],
                    sequence: Some(30),
                },
                sequenced: true,
                sending_wall_ns: None,
            },
            Op::Apply {
                event: Event::TradePrint {
                    origin: "coinbase".into(),
                    listing: listing.clone(),
                    side: Some(Side::Buy),
                    price: crush_price,
                    qty: Q::one(),
                    trade_id: "trade-after-retention".into(),
                    event_ts: None,
                    sending_ts: None,
                },
                sequenced: true,
                sending_wall_ns: None,
            },
        ],
    };
    f.folded_mut().apply_transition(&mature_t);
    let matured = panel.step(f.folded(), &mature_t).unwrap();
    assert!(matured.iter().any(|e| matches!(e, Emitted::Label(_))));
    assert!(
        panel.windows.is_empty(),
        "on_request must evict empty window after all trials mature"
    );
    assert_eq!(
        panel.print_order.len(),
        1,
        "expired trade print must be evicted after retention window"
    );
}

#[test]
fn a_requested_issue_is_the_every_change_issue_at_the_asked_delays_and_chance() {
    let (mut f, t) = coinbase_book();
    let listing = f
        .view()
        .resolved_listing_by_code("coinbase", "BTC-USD")
        .unwrap()
        .agreement;
    let ask = f
        .folded()
        .market
        .book("coinbase", &listing)
        .unwrap()
        .asks
        .first()
        .unwrap()
        .clone();
    let mut every = Fold::new(vec![1, 2], Routes::default()).unwrap();
    let mut asked = Fold::on_request(vec![1, 2], Routes::default()).unwrap();
    let issued = |rows: &[Emitted]| -> Vec<(bool, bool, bool, String, u64, Vec<u64>)> {
        let mut orders: Vec<_> = rows
            .iter()
            .filter_map(|item| match item {
                Emitted::Action(a, _) => Some((
                    a.side == Side::Buy,
                    a.mode.immediate(),
                    a.mode.post_only,
                    intake::order_wire::format_ratio(&a.limit),
                    a.one_in,
                    a.horizons.to_vec(),
                )),
                Emitted::Label(_) => None,
            })
            .collect();
        orders.sort();
        orders
    };
    let every_rows = every.step(f.folded(), &t).unwrap();
    assert!(!issued(&every_rows).is_empty());
    assert!(issued(&asked.step(f.folded(), &t).unwrap()).is_empty());
    let asked_rows = asked
        .request(f.folded(), &t, "coinbase", &listing, &[1, 2], 4)
        .unwrap();
    let expected: Vec<_> = issued(&every_rows)
        .into_iter()
        .map(|(buy, immediate, post_only, limit, one_in, horizons)| {
            (buy, immediate, post_only, limit, one_in * 4, horizons)
        })
        .collect();
    assert_eq!(issued(&asked_rows), expected);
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
    let fills = |panel: &mut Fold, issued: &[Emitted]| -> Vec<(bool, bool, bool, String, String)> {
        let orders: std::collections::BTreeMap<_, _> = issued
            .iter()
            .filter_map(|item| match item {
                Emitted::Action(a, _) => Some((a.id(), a.clone())),
                Emitted::Label(_) => None,
            })
            .collect();
        let mut labelled: Vec<_> = panel
            .step(f.folded(), &delta)
            .unwrap()
            .into_iter()
            .filter_map(|item| match item {
                Emitted::Label(row) => match row.kind {
                    Kind::Fill { filled, .. } if !row.change => {
                        let a = &orders[&row.action];
                        Some((
                            a.side == Side::Buy,
                            a.mode.immediate(),
                            a.mode.post_only,
                            intake::order_wire::format_ratio(&a.limit),
                            intake::order_wire::format_ratio(&filled),
                        ))
                    }
                    Kind::Fill { .. }
                    | Kind::Markout { .. }
                    | Kind::Settled { .. }
                    | Kind::Retracted { .. } => None,
                },
                Emitted::Action(..) => None,
            })
            .collect();
        labelled.sort();
        labelled
    };
    let every_fills = fills(&mut every, &every_rows);
    assert!(!every_fills.is_empty());
    assert_eq!(fills(&mut asked, &asked_rows), every_fills);
}

#[test]
fn terms_cache_hits_on_book_updates_and_invalidates_immediately_on_account_tier_change() {
    let (mut f, t) = coinbase_book();
    let listing = f
        .view()
        .resolved_listing_by_code("coinbase", "BTC-USD")
        .unwrap()
        .agreement;
    let ask = f
        .folded()
        .market
        .book("coinbase", &listing)
        .unwrap()
        .asks
        .first()
        .unwrap()
        .clone();
    let mut panel = Fold::new(vec![1], Routes::default()).unwrap();
    let first_rows = panel.step(f.folded(), &t).unwrap();
    assert!(!first_rows.is_empty());
    let key = ("coinbase".to_owned(), view::scoped_key(listing.id()));
    let cached_epoch = panel
        .windows
        .get(&key)
        .unwrap()
        .cached_terms
        .as_ref()
        .unwrap()
        .origin_epoch;

    // 1. A subsequent book update keeps the exact same cache epoch (cache hit).
    let book_t = Transition {
        cut: t.cut + 1,
        stamp: view::Stamp {
            wall_ns: t.stamp.wall_ns + 1,
            monotonic_ns: t.stamp.monotonic_ns + 1,
        },
        ops: vec![Op::Apply {
            event: Event::BookUpdates {
                origin: "coinbase".into(),
                stream_id: 1,
                listing: listing.clone(),
                updates: vec![LevelUpdate {
                    side: Side::Sell,
                    price: ask.price.clone(),
                    qty: ask.qty.add(&Q::one()),
                    op: LevelOp::SetLevel,
                }],
                sequence: Some(25),
            },
            sequenced: true,
            sending_wall_ns: None,
        }],
    };
    f.folded_mut().apply_transition(&book_t);
    let second_rows = panel.step(f.folded(), &book_t).unwrap();
    assert!(!second_rows.is_empty());
    assert_eq!(
        panel
            .windows
            .get(&key)
            .unwrap()
            .cached_terms
            .as_ref()
            .unwrap()
            .origin_epoch,
        cached_epoch
    );

    // 2. An AccountTerms update changing the taker fee rate bumps origin_epoch immediately and
    // re-prices fills at the new fee rate rather than serving stale cached terms.
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows");
    let data = std::fs::read(
        root.join("evidence/fixtures/coinbase/account/rest_transaction_summary.json"),
    )
    .unwrap();
    let frame: serde_json::Value = serde_json::from_slice(&data).unwrap();
    let mut payload = frame["payload"].clone();
    rewrite(&mut payload, "taker_fee_rate", "0.001");
    let tier_t = feed_account(
        &mut f,
        "coinbase".into(),
        "rest/transaction_summary".into(),
        "account".into(),
        serde_json::to_vec(&payload).unwrap(),
        200,
    );
    panel.step(f.folded(), &tier_t).unwrap();
    let after_tier_t = Transition {
        cut: tier_t.cut + 1,
        stamp: view::Stamp {
            wall_ns: tier_t.stamp.wall_ns + 1,
            monotonic_ns: tier_t.stamp.monotonic_ns + 1,
        },
        ops: vec![Op::Apply {
            event: Event::BookUpdates {
                origin: "coinbase".into(),
                stream_id: 1,
                listing,
                updates: vec![LevelUpdate {
                    side: Side::Sell,
                    price: ask.price,
                    qty: ask.qty,
                    op: LevelOp::SetLevel,
                }],
                sequence: Some(26),
            },
            sequenced: true,
            sending_wall_ns: None,
        }],
    };
    f.folded_mut().apply_transition(&after_tier_t);
    panel.step(f.folded(), &after_tier_t).unwrap();
    assert!(
        panel
            .windows
            .get(&key)
            .unwrap()
            .cached_terms
            .as_ref()
            .unwrap()
            .origin_epoch
            > cached_epoch,
        "AccountTerms fee-tier change must immediately invalidate cached window terms"
    );
}

/// Term boundaries are passed exactly as a rescan of every noted boundary on
/// every receipt passed them: the same receipts change the terms epoch, and a
/// receipt that passes none visits none. Repeated statements of one close,
/// and readings coarser than a nanosecond, are included.
#[test]
fn term_boundaries_pass_exactly_as_a_full_rescan_would() {
    use exact::instant::{Precision, UtcInstant};
    use exact::name::{Clock, Scoped};
    use exact::num::{Int, PosMag, Sign};
    let at = |ns: u64, step: u64| {
        UtcInstant::on(
            Clock::of(Scoped::of(b"clock", b"host_utc")),
            Int::Of { sign: Sign::Pos, mag: PosMag::from_u64(ns).expect("positive") },
            Precision::of(PosMag::from_u64(step).expect("positive step")),
        )
    };
    let mut seed = 0x9e37_79b9_7f4a_7c15_u64;
    let mut next = |bound: u64| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed % bound
    };
    let mut boundaries = super::Boundaries::default();
    let mut rescanned: Vec<UtcInstant> = Vec::new();
    let mut now_ns = 1_000;
    for _ in 0..2_000 {
        // Each receipt can state future boundaries, often one already noted.
        for _ in 0..next(4) {
            let ts = at(now_ns + 1 + next(500), 1 + next(3));
            let now = at(now_ns, 1 + next(5));
            if now.strictly_before(&ts) {
                boundaries.note(&ts);
                rescanned.push(ts);
            }
        }
        now_ns += next(40);
        let now = at(now_ns, 1 + next(5));
        let before = rescanned.len();
        rescanned.retain(|ts| now.strictly_before(ts));
        let passed = boundaries.pass(&now);
        assert_eq!(passed, rescanned.len() != before, "at {now_ns}");
        assert!(boundaries.0.values().all(|ts| now.strictly_before(ts)));
        let mut starts: Vec<_> = rescanned.iter().map(|ts| super::BoundaryStart(ts.ticks_ns().clone())).collect();
        starts.sort();
        starts.dedup();
        assert!(starts.into_iter().eq(boundaries.0.keys().cloned()), "at {now_ns}");
    }
    assert!(!rescanned.is_empty() || boundaries.is_empty());
    // A checkpoint stores the boundaries as the list of instants it always
    // was, and restores the same set.
    use crate::outcome::observation::checkpoint::Store;
    let mut bytes = Vec::new();
    boundaries.save(&mut bytes).expect("save");
    let restored = super::Boundaries::load(&mut bytes.as_slice()).expect("load");
    assert!(restored.0.keys().eq(boundaries.0.keys()));
}

/// Pillar 4 Control: `CensorCause` distinguishes terminal world states (`MarketEnded` on
/// `LifecycleKind::Finalized` / `SettlementFinalized`) from exogenous disconnects
/// (`ExogenousGap` on `RetireStreamBooks` / `LifecycleKind::Halted`) and carries exact
/// `elapsed_ns` for right-censored survival likelihood `-log S_any(t_c)`.
#[test]
fn control_4_censor_cause_distinguishes_market_ended_from_exogenous_gap_and_carries_elapsed_ns() {
    use super::CensorCause;
    let run_case = |terminal: bool| -> Vec<super::Label> {
        let (mut f, book_tr) = coinbase_book();
        let listing = book_tr
            .events()
            .find_map(|e| {
                if let Event::BookSnapshot { listing, .. } = e {
                    Some(listing.clone())
                } else {
                    None
                }
            })
            .expect("coinbase listing");
        let mut panel = Fold::new(vec![100], Routes::default()).unwrap();
        // Establish print coverage on coinbase before opening trials.
        let print_cut = f.view().cut_u64();
        let print_tr = Transition {
            cut: print_cut,
            stamp: view::Stamp {
                wall_ns: 1_796_961_337_917_580_000 + print_cut,
                monotonic_ns: print_cut,
            },
            ops: vec![Op::Apply {
                event: Event::TradePrint {
                    origin: "coinbase".into(),
                    listing: listing.clone(),
                    price: Q::from_u64(100_000),
                    qty: Q::one(),
                    side: Some(Side::Buy),
                    trade_id: "seed-print".into(),
                    event_ts: None,
                    sending_ts: None,
                },
                sequenced: true,
                sending_wall_ns: None,
            }],
        };
        f.folded_mut().apply_transition(&print_tr);
        let _ = panel.step(f.folded(), &print_tr).unwrap();

        // Issue book snapshot trials at monotonic_ns = book_cut.
        let book_cut = f.view().cut_u64();
        let mut issue_tr = book_tr.clone();
        issue_tr.cut = book_cut;
        issue_tr.stamp.monotonic_ns = book_cut;
        issue_tr.stamp.wall_ns = 1_796_961_337_917_580_000 + book_cut;
        f.folded_mut().apply_transition(&issue_tr);
        let emitted = panel.step(f.folded(), &issue_tr).unwrap();
        assert!(
            emitted.iter().any(|e| matches!(e, Emitted::Action(_, _))),
            "expected counterfactual actions"
        );

        // Close 25 ns later (< 100 ns horizon) via either MarketEnded or ExogenousGap.
        let close_cut = f.view().cut_u64();
        let close_ops = if terminal {
            vec![Op::Apply {
                event: Event::LifecycleSignal {
                    origin: "coinbase".into(),
                    target: listing.clone(),
                    kind: LifecycleKind::Finalized,
                    detail: String::new(),
                    effective_at: None,
                },
                sequenced: true,
                sending_wall_ns: None,
            }]
        } else {
            vec![
                Op::RetireStreamBooks {
                    origin: "coinbase".into(),
                    stream_id: 1,
                },
                Op::Advance,
            ]
        };
        let close_tr = Transition {
            cut: close_cut,
            stamp: view::Stamp {
                wall_ns: 1_796_961_337_917_580_000 + close_cut,
                monotonic_ns: book_cut + 25,
            },
            ops: close_ops,
        };
        f.folded_mut().apply_transition(&close_tr);
        panel
            .step(f.folded(), &close_tr)
            .unwrap()
            .into_iter()
            .filter_map(|e| match e {
                Emitted::Label(l) if matches!(l.kind, Kind::Fill { .. }) => Some(*l),
                Emitted::Action(_, _) | Emitted::Label(_) => None,
            })
            .collect()
    };

    let ended = run_case(true);
    assert!(!ended.is_empty());
    assert!(ended
        .iter()
        .all(|l| l.censor_cause == CensorCause::MarketEnded && l.elapsed_ns == Some(25)));

    let gap = run_case(false);
    assert!(!gap.is_empty());
    assert!(gap
        .iter()
        .all(|l| l.censor_cause == CensorCause::ExogenousGap && l.elapsed_ns == Some(25)));
}
