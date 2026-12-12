//! Retained native keeper records. Reblocking changes receipt order but never
//! the recorded order, fill, commission or settlement identifiers.
use desk::execution::ExecutionJournal;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use tape::record::{Direction, Record};
use tape::store::{TapeConfig, TapeWriter};

struct Tape(PathBuf);
impl Drop for Tape {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}
fn tape() -> (Tape, TapeWriter) {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let p = std::env::temp_dir().join(format!(
        "execution-{}-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns,
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    let w = TapeWriter::open(&p, TapeConfig::unbounded()).unwrap();
    (Tape(p), w)
}
fn frame(channel: &str, account: &str, payload: Vec<u8>) -> Record {
    Record::Frame {
        stream_id: 1,
        origin: "kalshi".into(),
        channel: channel.into(),
        account: account.into(),
        direction: Direction::In,
        kind: 200,
        payload,
    }
}
fn raw(name: &str) -> Vec<u8> {
    evidence::read(&format!("20261205T0700Z/kalshi/{name}.json"))
}
fn receipt(t: &Tape) -> Value {
    let mut cursor = ExecutionJournal::open(&t.0, None, None).unwrap();
    cursor.catch_up().unwrap();
    cursor.receipt().unwrap()
}

#[test]
fn native_execution_occurrences_precede_order_states_and_are_not_decisions() {
    let (t, w) = tape();
    let mut actual = BTreeMap::new();
    for key in ["portfolio_fills_p1", "portfolio_fills_p2"] {
        let bytes = raw(key);
        let doc: Value = serde_json::from_slice(&bytes).unwrap();
        for f in doc["fills"].as_array().unwrap() {
            assert!(actual
                .insert(
                    f["fill_id"].as_str().unwrap().to_owned(),
                    f["order_id"].as_str().unwrap().to_owned()
                )
                .is_none());
        }
        w.append_durable(frame("rest/fills", "keeper", bytes))
            .unwrap();
    }
    let mut cursor = ExecutionJournal::open(&t.0, None, None).unwrap();
    cursor.catch_up().unwrap();
    let pending = cursor.receipt().unwrap();
    assert!(pending["accounts"][0]["orders"]
        .as_array()
        .unwrap()
        .iter()
        .all(|o| o["terminal_quantity"].is_null()));
    let mut ids = BTreeSet::new();
    for key in [
        "portfolio_orders_executed_p1",
        "portfolio_orders_canceled_p2",
        "portfolio_orders_canceled_p1",
        "portfolio_orders_resting_p1",
    ] {
        let bytes = raw(key);
        let doc: Value = serde_json::from_slice(&bytes).unwrap();
        for o in doc["orders"].as_array().unwrap() {
            ids.insert(o["order_id"].as_str().unwrap().to_owned());
        }
        w.append_durable(frame("rest/orders", "keeper", bytes))
            .unwrap();
    }
    w.append_durable(frame(
        "rest/settlements",
        "keeper",
        raw("portfolio_settlements_p1"),
    ))
    .unwrap();
    w.append_durable(frame("rest/fills", "keeper", raw("portfolio_fills_p1")))
        .unwrap();
    cursor.catch_up().unwrap();
    let live = cursor.receipt().unwrap();
    assert_eq!(live, receipt(&t));
    assert_eq!(ids.len(), 568);
    assert_eq!(actual.len(), 208);
    let orders = live["accounts"][0]["orders"].as_array().unwrap();
    let mut missing = 0;
    let mut paired = BTreeMap::new();
    for order in orders {
        let id = order["order"].as_str().unwrap();
        if !ids.contains(id) {
            missing += 1;
            assert!(order["terminal_quantity"].is_null());
        }
        for trade in order["fills"].as_array().unwrap() {
            assert!(paired
                .insert(trade["id"].as_str().unwrap().to_owned(), id.to_owned())
                .is_none());
        }
    }
    assert_eq!(missing, 10);
    assert_eq!(paired, actual);
    let mut applications = BTreeMap::new();
    for posting in live["accounts"][0]["postings"].as_array().unwrap() {
        if let Some(edge) = posting["order_execution"].as_array() {
            let trade = edge[1].as_str().unwrap();
            assert_eq!(actual[trade], edge[0].as_str().unwrap());
            applications
                .entry(trade)
                .or_insert_with(BTreeSet::new)
                .insert(posting["posting"].as_str().unwrap());
        }
    }
    assert_eq!(applications.len(), 208);
    assert!(
        applications.values().all(|ids| ids.len() == 2),
        "one principal and one fee occurrence for every fill"
    );
    assert!(cursor.observations().unwrap().is_empty());
    assert!(cursor.reservations(0, "not-a-decision", 1).is_err());
}

#[test]
fn repeated_fill_identity_is_scoped_by_account_and_cannot_switch_orders() {
    let (t, w) = tape();
    let bytes = raw("portfolio_fills_p1");
    for account in ["first", "second"] {
        w.append_durable(frame("rest/fills", account, bytes.clone()))
            .unwrap();
    }
    let mut cursor = ExecutionJournal::open(&t.0, None, None).unwrap();
    cursor.catch_up().unwrap();
    assert_eq!(
        cursor.receipt().unwrap()["accounts"]
            .as_array()
            .unwrap()
            .len(),
        2
    );
    let mut d: Value = serde_json::from_slice(&bytes).unwrap();
    d["fills"][0]["order_id"] = Value::String("not-the-original-order".into());
    w.append_durable(frame(
        "rest/fills",
        "first",
        serde_json::to_vec(&d).unwrap(),
    ))
    .unwrap();
    assert!(cursor.catch_up().is_err());
    assert!(cursor.step().is_err());
    assert!(cursor.receipt().is_err());
}
