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
fn subscription_sequence_is_not_a_listing_sequence() {
    let base = fixture(include_str!(
        "../../../rows/evidence/fixtures/kalshi/orderbook_snapshot_populated.json"
    ));
    let delta = fixture(include_str!(
        "../../../rows/evidence/fixtures/kalshi/orderbook_delta_no.json"
    ));
    assert_eq!(base["seq"], 1);
    assert_eq!(delta["seq"], 3);
    let mut other = base.clone();
    other["msg"]["market_ticker"] = json!("OTHER");
    other["seq"] = json!(2);
    let ack = json!({"type":"ok","id":2,"sid":1,"seq":2,"msg":{"market_tickers":[base["msg"]["market_ticker"]]}});
    for between in [Some(&other), Some(&ack), None] {
        let mut f = Fold::new();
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
        let books = f.view().books();
        assert!(books
            .values()
            .any(|b| b.stream_id == 9 && b.sequence_run() == Some(2)));
        assert_eq!(
            books.values().any(|b| b.stream_id == 7
                && b.last_sequence == Some(3)
                && b.sequence_run() == Some(1)),
            between.is_some()
        );
        assert!(f.take(&frame(5, 7, &delta)).decode_error.is_some());
        assert!(f.view().books().values().all(|b| b.stream_id == 9));
        let mut replacement = base.clone();
        replacement["seq"] = json!(15);
        assert!(f.take(&frame(6, 7, &replacement)).decode_error.is_none());
        assert!(f
            .view()
            .books()
            .values()
            .any(|b| b.sequence_run() == Some(6)));
        let mut different = delta.clone();
        different["sid"] = json!(2);
        different["seq"] = json!(16);
        assert!(f.take(&frame(7, 7, &different)).decode_error.is_none());
        assert!(f.view().books().values().all(|b| b.stream_id == 9));
    }
}
