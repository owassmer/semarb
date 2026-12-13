//! Actual BTC-USD declaration and depth. Control the subsequent loss of the
//! best ask and an interruption, not the market's historical next movement.
use super::{latency::Routes, Basis, Emitted, Fold, Kind, Table};
use exact::{num::Q, schema::Side};
use std::path::Path;
use tape::{
    clock::Stamp,
    record::{Direction, Envelope, Record, Seq},
};
use view::{Event, LevelOp, LevelUpdate, Op, Transition};
fn feed(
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
#[test]
fn depth_deterioration_does_not_become_a_paid_fill_or_a_gap_loss() {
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
    feed_account(
        &mut f,
        "coinbase".into(),
        "rest/transaction_summary".into(),
        "account".into(),
        serde_json::to_vec(&frame["payload"]).unwrap(),
        200,
    );
    let t = feed(
        &mut f,
        "coinbase".into(),
        "ws/advanced".into(),
        std::fs::read(root.join("evidence/fixtures/coinbase/ws_l2_snapshot_spot.json")).unwrap(),
        1,
    );
    let listing = f
        .view()
        .resolved_listing_by_code("coinbase", "BTC-USD")
        .unwrap()
        .agreement;
    let book = f.view().book("coinbase", &listing).unwrap();
    let ask = book.asks.first().unwrap().clone();
    let bid = book.bids.first().unwrap().clone();
    let mut panel = Fold::new(vec![1, 2], Routes::default()).unwrap();
    let rows = panel.step(f.view(), &t).unwrap();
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
    assert!(panel.step(f.view(), &delta).is_err());
    f.view_mut().apply_transition(&delta);
    let mut seen = 0;
    let mut changes = 0;
    let (mut proceeds, mut closing) = (None, None);
    let rows = panel.step(f.view(), &delta).unwrap();
    assert!(panel.unpriced.is_empty(), "{:?}", panel.unpriced);
    for item in rows {
        table.observe(&item);
        if let Emitted::Label(row) = item {
            assert_eq!(row.usable, delta.cut);
            assert_eq!(row.horizon_ns, 1);
            match row.kind {
                Kind::Fill {
                    filled,
                    basis: Basis::DisplayedSurvived { .. },
                    cash,
                } => {
                    assert!(!row.censored);
                    assert_eq!(filled.is_zero(), Some(row.action) == buy);
                    let cash = cash.expect("the venue's terms price every displayed fill");
                    if Some(row.action) == buy {
                        // The offer left before the delay; nothing executes and nothing posts.
                        assert!(cash.is_zero());
                        changes += 1;
                    } else if Some(row.action) == sell {
                        // A sale into the standing bid is paid its principal less the fee.
                        assert!(cash.is_positive() && cash.sub(&bid.price.mul(&filled)).is_negative());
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
    // The withdrawn offer is reported once when it fell and once at the delay.
    assert_eq!((seen, changes), (3, 2));
    let proceeds = proceeds.unwrap();
    let (action, base) = sold.unwrap();
    let offered = f
        .view()
        .book("coinbase", &market)
        .unwrap()
        .asks
        .iter()
        .fold(Q::zero(), |sum, level| sum.add(&level.qty));
    let cell = table.for_action(&action, &base, 1).unwrap();
    assert_eq!((cell.labels, cell.whole, cell.priced, cell.censored), (1, 1, 1, 0));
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
        .all(|r| matches!(r,Emitted::Label(l) if l.censored)));
    assert!(panel.interrupt(delta.cut + 2).is_empty());
}
