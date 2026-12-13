use super::*;
use tape::record::{Direction, Seq};

fn receipt(seq: u64, id: u64, body: &[u8], wall_ns: u64, monotonic_ns: u64) -> Arc<Envelope> {
    Arc::new(Envelope {
        seq: Seq(seq),
        stamp: Stamp {
            wall_ns,
            monotonic_ns,
        },
        record: Record::Frame {
            origin: "coinbase".into(),
            channel: "ws/advanced".into(),
            stream_id: id,
            direction: Direction::In,
            account: String::new(),
            kind: 1,
            payload: body.to_vec(),
        },
    })
}
fn actual() -> Vec<u8> {
    let v: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../../../rows/evidence/fixtures/coinbase/ws_l2_snapshot_cde.json"
    ))
    .unwrap();
    serde_json::to_vec(&v["payload"]).unwrap()
}

#[test]
fn out_of_order_workers_do_not_move_the_evidence_cut() {
    let mut q = Pending::default();
    let mut lane = BookLane::new(7);
    let a = receipt(23, 7, &actual(), 500, 14);
    let b=receipt(24,8,br#"{"channel":"ticker","events":[{"tickers":[{"product_id":"BIP-20DEC30-CDE","best_ask":"12","best_ask_quantity":"2"},{"product_id":"BTC-USD","best_bid":"45","best_bid_quantity":"1"}]}]}"#,300,18);
    let c = receipt(25, 7, &actual(), 300, 17);
    for e in [&a, &b, &c] {
        q.insert(Arc::clone(e), 1, Ready::Working).unwrap();
    }
    assert_eq!(
        q.through(),
        Some(Stamp {
            wall_ns: 500,
            monotonic_ns: 18
        })
    );
    assert_eq!(q.barriers, 3);
    let mut other = BookLane::new(8);
    let top = other
        .prepare_observed(b, |s| q.observe(Notice::Identified(24, s.clone())).unwrap())
        .unwrap();
    q.observe(Notice::Done(24, Ok(top))).unwrap();
    assert!(q.take().is_none());
    assert_eq!((q.barriers, q.books.len()), (2, 2));
    let first = lane
        .prepare_observed(a, |s| q.observe(Notice::Identified(23, s.clone())).unwrap())
        .unwrap();
    let last = lane
        .prepare_observed(c, |s| q.observe(Notice::Identified(25, s.clone())).unwrap())
        .unwrap();
    assert_eq!(q.barriers, 0);
    assert!(q.take().is_none());
    let key = (b"coinbase product".to_vec(), b"BIP-20DEC30-CDE".to_vec());
    assert_eq!(q.books[&key], 3);
    assert!(!q
        .books
        .contains_key(&(b"coinbase product".to_vec(), b"unrelated".to_vec())));
    q.observe(Notice::Done(23, Ok(first))).unwrap();
    assert!(q.observe(Notice::Failed).is_err());
    assert_eq!(q.take().unwrap().env.seq.0, 23);
    assert_eq!(
        q.through(),
        Some(Stamp {
            wall_ns: 300,
            monotonic_ns: 18
        })
    );
    assert_eq!(q.take().unwrap().env.seq.0, 24);
    assert_eq!(
        q.through(),
        Some(Stamp {
            wall_ns: 300,
            monotonic_ns: 17
        })
    );
    assert_eq!(q.books[&key], 1);
    q.observe(Notice::Done(25, Ok(last))).unwrap();
    assert_eq!(q.take().unwrap().env.seq.0, 25);
    assert!(q.books.is_empty() && q.through().is_none() && q.bytes == 0);
}

#[test]
fn substituted_receipts_controls_and_malformed_frames_stay_blocked() {
    let mut q = Pending::default();
    let original = receipt(40, 7, &actual(), 41, 12);
    q.insert(original.clone(), 1, Ready::Working).unwrap();
    let other = BookLane::new(7)
        .prepare(Arc::new((*original).clone()))
        .unwrap();
    q.observe(Notice::Identified(40, other.effects().clone()))
        .unwrap();
    assert!(q.observe(Notice::Done(40, Ok(other))).is_err());
    assert!(q
        .observe(Notice::Identified(40, Footprint::Barrier))
        .is_err());
    assert!(q.take().is_none());
    let mut q = Pending::default();
    let mut broken = actual();
    broken.pop();
    let mut lane = BookLane::new(7);
    for (i, wire) in [
        broken,
        br#"{"channel":"subscriptions","events":[]}"#.to_vec(),
    ]
    .into_iter()
    .enumerate()
    {
        let e = receipt(u64::try_from(i).unwrap(), 7, &wire, 0, 0);
        let sealed = lane.prepare(e.clone()).unwrap();
        assert_eq!(sealed.effects(), &Footprint::Barrier);
        q.insert(e, 1, Ready::Sealed(sealed)).unwrap();
    }
    assert_eq!(q.barriers, 2);
    assert!(q.insert(receipt(3, 8, &[], 0, 0), 1, Ready::Raw).is_err());
}
