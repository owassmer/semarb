//! Direct and prepared folds must agree at every physical receipt, not just
//! on the book visible after the last update (or after retirement).
use exact::schema::{BookExtent, Side};
use intake::{
    book_lane::{BookLane, Footprint},
    Fold,
};
use std::{collections::BTreeMap, path::Path, sync::Arc, time::Instant};
use tape::{
    clock::Stamp,
    record::{Direction, Envelope, Record, Seq},
    store::TapeReader,
};
use view::Event;

fn frame(seq: u64, id: u64, direction: Direction, payload: Vec<u8>) -> Arc<Envelope> {
    Arc::new(Envelope {
        seq: Seq(seq),
        stamp: Stamp {
            wall_ns: 1000 - seq,
            monotonic_ns: seq / 2,
        },
        record: Record::Frame {
            stream_id: id,
            origin: "coinbase".into(),
            channel: "ws/advanced".into(),
            account: String::new(),
            kind: 1,
            direction,
            payload,
        },
    })
}
fn fixture(text: &str) -> Vec<u8> {
    let val: serde_json::Value = serde_json::from_str(text).unwrap();
    serde_json::to_vec(&val["payload"]).unwrap()
}
fn snapshot() -> Vec<u8> {
    fixture(include_str!(
        "../../../../rows/evidence/fixtures/coinbase/ws_l2_snapshot_cde.json"
    ))
}
fn update() -> Vec<u8> {
    fixture(include_str!(
        "../../../../rows/evidence/fixtures/coinbase/ws_l2_update_cde.json"
    ))
}

#[test]
fn sealed_receipts_preserve_global_order_socket_identity_and_retirement() {
    let mut a = BookLane::new(7);
    let mut b = BookLane::new(8);
    let mut f = Fold::declared().expect("checked-in declarations");
    let mut cold = Fold::declared().expect("checked-in declarations");
    let env = frame(0, 7, Direction::In, snapshot());
    assert!(b.prepare(env.clone()).is_err());
    let receipt = a.prepare(env.clone()).unwrap();
    let next = frame(1, 8, Direction::In, snapshot());
    assert!(f.take_prepared(b.prepare(next.clone()).unwrap()).is_err());
    assert_eq!(f.count().records, 0);
    let got = f.take_prepared(receipt).unwrap();
    assert!(got.events == cold.take(&env).events && got.decode_error.is_none());
    assert!(a.prepare(env.clone()).is_err());
    let mut b = BookLane::new(8);
    let second = f.take_prepared(b.prepare(next.clone()).unwrap()).unwrap();
    assert!(second.events == cold.take(&next).events);
    let Event::BookSnapshot {
        origin, listing, ..
    } = &second.events[0]
    else {
        panic!()
    };
    let u = frame(2, 7, Direction::In, update());
    let result = f.take_prepared(a.prepare(u.clone()).unwrap()).unwrap();
    assert!(result.events == cold.take(&u).events);
    let old = f.folded().market.book(origin, listing).unwrap();
    assert!(old.stream_id == 7 && old.cut == 2 && old.updated_at.wall_ns == 998);
    // A truncated frame cannot publish the valid part or poison socket 8.
    let mut bad = snapshot();
    bad.pop();
    let err = frame(3, 7, Direction::In, bad);
    let answer = f.take_prepared(a.prepare(err.clone()).unwrap()).unwrap();
    assert!(answer.decode_error.is_some() && answer.events.is_empty());
    assert_eq!(answer.decode_error, cold.take(&err).decode_error);
    let restored = f.folded().market.book(origin, listing).unwrap();
    assert_eq!((restored.stream_id, restored.cut), (8, 1));
    let closed = Envelope {
        seq: Seq(4),
        stamp: env.stamp,
        record: Record::Frame {
            stream_id: 91,
            origin: "capture".into(),
            channel: "stream/closed".into(),
            account: String::new(),
            kind: 1,
            direction: Direction::In,
            payload: br#"{"schema":1,"stream_id":8,"origin":"coinbase"}"#.to_vec(),
        },
    };
    assert_eq!(BookLane::reset(&closed), Some(8));
    f.take(&closed);
    cold.take(&closed);
    assert!(f.folded().market.book(origin, listing).is_none());
    let delayed = frame(5, 8, Direction::In, snapshot());
    let late = f
        .take_prepared(b.prepare(delayed.clone()).unwrap())
        .unwrap();
    assert_eq!(late.decode_error, cold.take(&delayed).decode_error);
    assert!(late.decode_error.is_some() && late.events.is_empty());
    assert!(f.folded().market.book(origin, listing).is_none());
    let replacement = frame(6, 9, Direction::In, snapshot());
    let fresh = BookLane::new(9).prepare(replacement.clone()).unwrap();
    assert!(f.take_prepared(fresh).unwrap().events == cold.take(&replacement).events);
    let book = f.folded().market.book(origin, listing).unwrap();
    assert_eq!((book.stream_id, book.cut), (9, 6));
    assert_eq!(cold.count(), f.count());
}

#[test]
fn roster_is_a_dirty_superset_not_authority() {
    let mut lane = BookLane::new(41);
    let req =
        br#"{"type":"subscribe","channel":"level2","product_ids":["BIP-20DEC30-CDE","BTC-USDC"]}"#;
    lane.prepare(frame(0, 41, Direction::Out, req.to_vec()))
        .unwrap();
    assert!(matches!(lane.footprint(), Footprint::Barrier));
    let ack=br#"{"channel":"subscriptions","events":[{"subscriptions":{"level2":["BIP-20DEC30-CDE"],"heartbeats":["heartbeats"]}}]}"#;
    let sealed = lane
        .prepare(frame(1, 41, Direction::In, ack.to_vec()))
        .unwrap();
    assert!(matches!(sealed.footprint(), Footprint::Barrier));
    assert!(matches!(lane.footprint(),Footprint::Books(r) if r.len()==2));
    let book = lane
        .prepare(frame(2, 41, Direction::In, snapshot()))
        .unwrap();
    assert!(matches!(book.footprint(),Footprint::Books(r) if r.len()==1));
    let change=br#"{"channel":"l2_data","sequence_num":3,"events":[{"product_id":"BIP-20DEC30-CDE","type":"update","updates":[{"side":"bid","price_level":"2","new_quantity":"1"}]},{"product_id":"FOREIGN","type":"update","updates":[{"side":"bid","price_level":"1","new_quantity":"1"}]}]}"#;
    let unexpected = lane
        .prepare(frame(3, 41, Direction::In, change.to_vec()))
        .unwrap();
    assert!(matches!(unexpected.footprint(), Footprint::Barrier));
    assert!(matches!(lane.footprint(), Footprint::Barrier));
}

#[test]
fn scalar_fidelity_and_duplicate_fields() {
    for wire in [
        "0",
        "0.000000000000000001",
        "1000000000000000000",
        "18446744073709551616",
        "123456789123456789123456789.99999999999999999999",
        "1e-40",
        "1e+51",
        "-1.0",
    ] {
        let text = format!(
            r#"{{"channel":"l2_data","events":[{{"type":"update","product_id":"X","updates":[{{"side":"bid","price_level":{wire},"new_quantity":"{wire}"}}]}}]}}"#
        );
        let out = codec::declared_frame("coinbase", "ws/advanced", "", 7, text.as_bytes()).unwrap();
        let Event::BookUpdates { updates, .. } = &out[0] else {
            panic!()
        };
        let q = exact::decimal::read(
            wire.as_bytes(),
            exact::decimal::Exponents::UpTo { greatest: 64 },
        )
        .unwrap();
        assert!(updates[0].price == q && updates[0].qty == q);
    }
    for body in [
        r#"{"channel":"heartbeats","channel":"subscriptions"}"#,
        r#"{"channel":"l2_data","events":[{"type":"snapshot","product_id":"Y","updates":[{"side":"bid","price_level":"0","price_level":"1","new_quantity":2}]}]}"#,
        r#"{"channel":"l2_data","events":[{"type":"snapshot","product_id":"Y","updates":[{"side":"bid","price_level":1e65,"new_quantity":2}]}]}"#,
    ] {
        assert!(codec::declared_frame("coinbase", "ws/market", "", 7, body.as_bytes()).is_err());
    }
}

#[test]
fn public_market_metadata_and_halt_cannot_narrow_to_book_only() {
    let mut cold = Fold::declared().expect("checked-in declarations");
    let mut hot = Fold::declared().expect("checked-in declarations");
    let mut lane = BookLane::new(303);
    for (i, src) in [
        include_str!("../../../../rows/evidence/fixtures/polymarket-us/book_open_no_settlement.json"),
        include_str!("../../../../rows/evidence/fixtures/polymarket-us/book_halted_tier1.json"),
    ]
    .into_iter()
    .enumerate()
    {
        let mut env = frame(u64::try_from(i).unwrap(), 303, Direction::In, fixture(src));
        let Record::Frame {
            origin,
            channel,
            account,
            ..
        } = &mut Arc::get_mut(&mut env).unwrap().record
        else {
            panic!()
        };
        *origin = "polymarket-us".into();
        *channel = "ws/markets".into();
        *account = "protected".into();
        assert!(BookLane::classify(&env).is_none());
        let Record::Frame { account, .. } = &mut Arc::get_mut(&mut env).unwrap().record else {
            panic!()
        };
        account.clear();
        let mut observed = false;
        let p = lane
            .prepare_observed(env.clone(), |mask| {
                assert_eq!(mask, &Footprint::Barrier);
                observed = true;
            })
            .unwrap();
        assert!(observed);
        let a = hot.take_prepared(p).unwrap();
        let b = cold.take(&env);
        assert!(a.events == b.events && a.decode_error.is_none());
        assert!(a
            .events
            .iter()
            .any(|ev| matches!(ev, Event::BookSnapshot { .. })));
        if i == 1 {
            assert!(a.events.iter().any(|ev| matches!(
                ev,
                Event::LifecycleSignal {
                    kind: view::LifecycleKind::Halted,
                    ..
                }
            )));
        } else {
            assert!(a
                .events
                .iter()
                .any(|ev| matches!(ev, Event::AgreementTerms { .. })));
        }
        assert_eq!(hot.count(), cold.count());
    }
}

fn print_times(label: &str, v: &mut [(u128, u64)]) {
    v.sort_unstable();
    let n = v.len();
    assert!(n > 0);
    eprintln!(
        "{label}: n={n} p50 p99 p999 max (ns,Seq) {:?}",
        [500, 990, 999, 1000].map(|p| v[(n * p - 1) / 1000])
    );
}

#[test]
#[ignore = "ordered public Coinbase tape in SEMARB_BOOK_TAPE, service only"]
fn recorded_lane_equals_cold_at_each_receipt() {
    let path = std::env::var_os("SEMARB_BOOK_TAPE").expect("public tape");
    let mut src = TapeReader::open(Path::new(&path)).unwrap();
    let mut lanes = BTreeMap::new();
    let mut cold = Fold::declared().expect("checked-in declarations");
    let mut hot = Fold::declared().expect("checked-in declarations");
    let mut prep = vec![];
    let mut publish = vec![];
    let mut both = vec![];
    let mut known = 0usize;
    let mut total = 0;
    let mut depth = 0;
    while let Some(e) = src.read_next().unwrap() {
        let e = Arc::new(e);
        let cut = e.seq.0;
        let reference = cold.take(&e);
        if matches!(&e.record, Record::Began { .. } | Record::Stopped { .. }) {
            lanes.clear();
        }
        if let Some(id) = BookLane::reset(&e) {
            lanes.remove(&id);
        }
        let out = if let Some(id) = BookLane::classify(&e) {
            let lane = lanes.entry(id).or_insert_with(|| BookLane::new(id));
            let a = Instant::now();
            let ready = lane.prepare(e.clone()).unwrap();
            let b = Instant::now();
            if matches!(ready.footprint(), Footprint::Books(_)) {
                known += 1;
            }
            let out = hot.take_prepared(ready).unwrap();
            let c = Instant::now();
            if matches!(
                e.record,
                Record::Frame {
                    direction: Direction::In,
                    ..
                }
            ) {
                prep.push(((b - a).as_nanos(), cut));
                publish.push(((c - b).as_nanos(), cut));
                both.push(((c - a).as_nanos(), cut));
            }
            out
        } else {
            hot.take(&e)
        };
        assert!(
            out.events == reference.events
                && out.stamp == reference.stamp
                && out.cut == reference.cut
                && out.decode_error == reference.decode_error,
            "receipt {cut}"
        );
        assert!(hot.count() == cold.count() && hot.folded().cut_u64() == cold.folded().cut_u64());
        for ev in &out.events {
            let (Event::BookUpdates {
                origin, listing, ..
            }
            | Event::BookSnapshot {
                origin,
                listing,
                extent: BookExtent::Full,
                ..
            }) = ev
            else {
                continue;
            };
            if let Some(a) = hot.folded().market.book(origin, listing) {
                let b = cold.folded().market.book(origin, listing).unwrap();
                assert!(
                    a.stream_id == b.stream_id
                        && a.bids == b.bids
                        && a.asks == b.asks
                        && a.updated_at == b.updated_at
                        && a.cut == b.cut
                        && a.epoch == b.epoch
                        && a.last_sequence == b.last_sequence
                );
                for (side, ladder) in [(Side::Buy, &a.bids), (Side::Sell, &a.asks)] {
                    let levels: Vec<_> = ladder.iter().collect();
                    assert!(levels.iter().all(|l| l.qty.is_positive()));
                    assert!(levels.iter().zip(levels.iter().skip(1)).all(|(l, r)| match side {
                        Side::Buy => matches!(l.price.compare(&r.price), exact::num::Cmp::Greater),
                        Side::Sell => matches!(l.price.compare(&r.price), exact::num::Cmp::Less),
                    }));
                    depth += ladder.len();
                }
            } else {
                assert!(cold.folded().market.book(origin, listing).is_none());
            }
        }
        total += 1;
    }
    assert!(known > 0 && depth > 0);
    eprintln!("records={total} scoped={known} compared_level_visits={depth}");
    print_times("prepare", &mut prep);
    print_times("publish", &mut publish);
    print_times("serial service", &mut both);
}
