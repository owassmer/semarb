//! Receipt controls based on the recorded populated snapshot and positive NO delta.
//! Interleave a second market and an acknowledgement in the same SID, or withhold them.
use intake::Fold;
use serde_json::{json, Value};
use tape::{
    clock::Stamp,
    record::{Direction, Envelope, Record, Seq},
};

fn frame(cut: u64, stream_id: u64, v: &Value) -> Envelope {
    Envelope {
        seq: Seq(cut),
        stamp: Stamp {
            wall_ns: 1796680831742000000 + cut,
            monotonic_ns: cut,
        },
        record: Record::Frame {
            stream_id,
            origin: "kalshi".into(),
            channel: "ws/v2".into(),
            account: String::new(),
            direction: Direction::In,
            kind: 1,
            payload: serde_json::to_vec(v).unwrap(),
        },
    }
}
fn fixture(raw: &str) -> Value {
    serde_json::from_str::<Value>(raw).unwrap()["payload"].take()
}

#[test]
fn receipt_qualified_trade_prints_exclude_blocks_and_preserve_both_clocks() {
    let mut f = Fold::declared().expect("checked-in declarations");
    let mut msg = fixture(include_str!(
        "../../../../rows/evidence/fixtures/kalshi/trade_print.json"
    ));
    let out = f.take(&frame(1, 55, &msg));
    assert_eq!(
        out.trade,
        Some(intake::TradeDelivery {
            stream: 55,
            sid: 1,
            sequence: Some(1176005),
            event_wall_ns: 1796608720161000000,
            sending_wall_ns: 1796608720162000000,
            resolution_ns: 1000000
        })
    );
    assert!(matches!(
        out.events.as_slice(),
        [view::Event::TradePrint {
            side: Some(exact::schema::Side::Sell),
            ..
        }]
    ));
    msg["msg"]["is_block_trade"] = json!(true);
    let block = f.take(&frame(2, 55, &msg));
    assert!(block.trade.is_none() && block.decode_error.is_none() && block.events.len() == 1);
    msg["msg"]["is_block_trade"] = json!(false);
    msg["msg"]["taker_book_side"] = json!("bid");
    let conflict = f.take(&frame(3, 55, &msg));
    assert!(conflict.trade.is_none() && conflict.decode_error.is_some());
    let mut packet = frame(4, 9, &msg);
    // Decoded binary payload of the recorded public trade. Verify against its issuer-wire digest.
    let original = serde_json::from_str::<Value>(include_str!(
        "../../../../rows/evidence/fixtures/kalshi/sbe_trade.json"
    ))
    .unwrap();
    let bytes = vec![
        68, 0, 4, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 94, 21, 136, 78,
        162, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 228, 36, 0, 0, 0, 0, 0, 0, 94, 21, 136, 78, 162, 1,
        0, 0, 132, 28, 1, 0, 7, 43, 116, 168, 67, 57, 178, 99, 118, 224, 218, 142, 115, 215, 136,
        21, 23, 0, 0, 0, 75, 88, 69, 84, 72, 49, 53, 77, 45, 50, 54, 68, 69, 67, 48, 54, 50, 50,
        51, 48, 45, 51, 48,
    ];
    assert_eq!(
        tape::blob::digest_hex(&tape::blob::sha256_bytes(&bytes)),
        original["payload_sha256"]
    );
    if let Record::Frame { payload, kind, .. } = &mut packet.record {
        *payload = bytes;
        *kind = 2;
    }
    let good = f.take(&packet);
    assert_eq!(
        good.trade,
        Some(intake::TradeDelivery {
            stream: 9,
            sid: 1,
            sequence: Some(1),
            event_wall_ns: 1796613870942000000,
            sending_wall_ns: 1796613870942000000,
            resolution_ns: 1000000
        })
    );
    for flag in [1, 2] {
        packet.seq = packet.seq.next();
        if let Record::Frame { payload, .. } = &mut packet.record {
            payload[59] = flag;
        }
        let out = f.take(&packet);
        assert!(out.trade.is_none());
        assert_eq!(out.decode_error.is_some(), flag == 2);
    }
}

#[test]
fn withdrawn_symbols_need_a_new_subscription_and_snapshot() {
    let mut snapshot = fixture(include_str!(
        "../../../../rows/evidence/fixtures/kalshi/orderbook_snapshot_populated.json"
    ));
    let ticker = snapshot["msg"]["market_ticker"].clone();
    let command = |cut, action| {
        let mut request = frame(
            cut,
            7,
            &json!({
                "cmd":"update_subscription",
                "params":{"sid":1,"action":action,"market_tickers":[ticker,"OTHER"]}
            }),
        );
        if let Record::Frame { direction, .. } = &mut request.record {
            *direction = Direction::Out;
        }
        request
    };
    let mut f = Fold::declared().expect("checked-in declarations");
    for (seq, symbol) in [(1, ticker.clone()), (2, json!("OTHER")), (3, json!("KEEP"))] {
        snapshot["seq"] = json!(seq);
        snapshot["msg"]["market_ticker"] = symbol;
        assert!(f.take(&frame(seq, 7, &snapshot)).decode_error.is_none());
    }
    assert_eq!(f.folded().market.book_count(), 3);
    f.take(&command(4, "delete_markets"));
    assert_eq!(f.folded().market.book_count(), 1);
    snapshot["seq"] = json!(4);
    snapshot["msg"]["market_ticker"] = ticker.clone();
    assert!(f.take(&frame(5, 7, &snapshot)).decode_error.is_none());
    assert_eq!(f.folded().market.book_count(), 1);
    f.take(&command(6, "add_markets"));
    assert_eq!(f.folded().market.book_count(), 1);
    snapshot["seq"] = json!(5);
    f.take(&frame(7, 7, &snapshot));
    assert_eq!(f.folded().market.book_count(), 2);
    assert!(f.folded().market.books().any(|b| b.cut == 3));
}

#[test]
fn subscription_sequence_is_not_a_listing_sequence() {
    let base = fixture(include_str!(
        "../../../../rows/evidence/fixtures/kalshi/orderbook_snapshot_populated.json"
    ));
    let delta = fixture(include_str!(
        "../../../../rows/evidence/fixtures/kalshi/orderbook_delta_no.json"
    ));
    assert_eq!(base["seq"], 1);
    assert_eq!(delta["seq"], 3);
    let mut other = base.clone();
    other["msg"]["market_ticker"] = json!("OTHER");
    other["seq"] = json!(2);
    let ack = json!({"type":"ok","id":2,"sid":1,"seq":2,"msg":{"market_tickers":[base["msg"]["market_ticker"]]}});
    for between in [Some(&other), Some(&ack), None] {
        let mut f = Fold::declared().expect("checked-in declarations");
        let mut request = frame(
            0,
            7,
            &json!({"cmd":"subscribe","params":{"channels":["orderbook_delta"],"use_yes_price":true}}),
        );
        if let Record::Frame { direction, .. } = &mut request.record {
            *direction = Direction::Out;
        }
        assert!(f.take(&request).decode_error.is_none());
        assert!(f.take(&frame(1, 7, &base)).decode_error.is_none());
        let mut fresh = other.clone();
        fresh["msg"]["market_ticker"] = json!("INDEPENDENT");
        assert!(f.take(&frame(2, 9, &fresh)).decode_error.is_none());
        if let Some(v) = between {
            assert!(f.take(&frame(3, 7, v)).decode_error.is_none());
        }
        assert!(f.take(&frame(4, 7, &delta)).decode_error.is_none());
        let books = &f.folded().market;
        assert!(books
            .books()
            .any(|b| b.stream_id == 9 && b.sequence_run == Some(2)));
        assert_eq!(
            books.books().any(|b| b.stream_id == 7
                && b.last_sequence == Some(3)
                && b.sequence_run == Some(1)),
            between.is_some()
        );
        assert!(f.take(&frame(5, 7, &delta)).decode_error.is_some());
        assert!(f.folded().market.books().all(|b| b.stream_id == 9));
        let mut replacement = base.clone();
        replacement["seq"] = json!(15);
        assert!(f.take(&frame(6, 7, &replacement)).decode_error.is_none());
        assert!(f
            .folded()
            .market
            .books()
            .any(|b| b.sequence_run == Some(6)));
        let mut different = delta.clone();
        different["sid"] = json!(2);
        different["seq"] = json!(16);
        assert!(f.take(&frame(7, 7, &different)).decode_error.is_none());
        assert!(f.folded().market.books().all(|b| b.stream_id == 9));
    }
}

/// Recorded depth and controlled subscription changes on one multiplexed
/// connection. Both exact publishers see every sent command, even though
/// the market alone owns subscription withdrawals.
#[test]
fn subscription_withdrawals_join_after_custody_restart() {
    use intake::{bus::{join::Rows, Publisher}, Plane};
    use view::Op;

    let mut snapshot = fixture(include_str!(
        "../../../../rows/evidence/fixtures/kalshi/orderbook_snapshot_populated.json"
    ));
    let ticker = snapshot["msg"]["market_ticker"].clone();
    let sent = |cut, action, names: Value| {
        let mut request = frame(cut, 7, &json!({
            "cmd": "update_subscription",
            "params": {"sid": 1, "action": action, "market_tickers": names}
        }));
        if let Record::Frame { direction, account, .. } = &mut request.record {
            *direction = Direction::Out;
            *account = "control".into();
        }
        request
    };
    let mut catalog = Publisher::new(Fold::declared().unwrap().for_plane(Plane::Catalog));
    let mut custody = Publisher::new(Fold::declared_custody().unwrap().for_plane(Plane::Custody));
    let mut market = Publisher::new(Fold::declared().unwrap().for_plane(Plane::Market));
    for (seq, symbol) in [(1, ticker.clone()), (2, json!("OTHER")), (3, json!("KEEP"))] {
        snapshot["seq"] = json!(seq);
        snapshot["msg"]["market_ticker"] = symbol;
        let env = frame(seq - 1, 7, &snapshot);
        assert!(market.take(&env).unwrap().unwrap().step.decode_error.is_none());
        assert!(custody.take(&env).unwrap().is_none());
        assert!(catalog.take(&env).unwrap().is_none());
    }
    let mut resumed = Publisher::resume(&custody.snapshot().unwrap(), None).unwrap();
    assert_eq!(market.fold().market().book_count(), 3);
    for (seq, action, retired) in [(3, "delete_markets", 2), (4, "delete_markets", 2),
        (5, "add_markets", 0)] {
        let env = sent(seq, action, json!([ticker, "OTHER"]));
        let observed = market.take(&env).unwrap().unwrap();
        assert_eq!(observed.step.transition.ops.iter().filter(|op|
            matches!(op, Op::RetireSubscription { stream_id: 7, .. })).count(), retired);
        assert_eq!(market.fold().market().book_count(), 1);
        let published = custody.take(&env).unwrap().unwrap();
        assert!(resumed.take(&env).unwrap().unwrap() == published);
        let mut rows = Rows {
            catalog: Some((*catalog.take(&env).unwrap().unwrap()).clone()),
            custody: Some((*published).clone()),
        };
        assert!(matches!(published.step.transition.ops.as_slice(), [Op::Advance]));
        assert!(matches!(rows.step().unwrap().transition.ops.as_slice(), [Op::Advance]));
        // A real ledger discrepancy must still fail the join.
        rows.custody.as_mut().unwrap().step.transition.ops.push(Op::RetireStreamBooks {
            origin: "kalshi".into(), stream_id: 7,
        });
        assert!(rows.step().is_err());
        resumed = Publisher::resume(&resumed.snapshot().unwrap(), None).unwrap();
    }
    snapshot["seq"] = json!(4);
    snapshot["msg"]["market_ticker"] = ticker;
    market.take(&frame(6, 7, &snapshot)).unwrap().unwrap();
    assert_eq!(market.fold().market().book_count(), 2);
    assert!(market.fold().market().books().any(|book| book.cut == 2));
    assert!(custody.snapshot().unwrap() == resumed.snapshot().unwrap());
}
