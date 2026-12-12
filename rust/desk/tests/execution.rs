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
    let groups = live["accounts"][0]["claim_cash"]["groups"]
        .as_array()
        .expect("trade identity partition");
    let mut realized = exact::num::Q::zero();
    let mut allocated = BTreeSet::new();
    let mut trades = BTreeSet::new();
    for claim in groups {
        assert!(claim["without_principal"].as_array().unwrap().is_empty());
        assert!(claim["without_matching_commission"]
            .as_array()
            .unwrap()
            .is_empty());
        for id in claim["trades"].as_array().unwrap() {
            assert!(trades.insert(id.as_str().unwrap()));
        }
        for id in claim["postings"].as_array().unwrap() {
            assert!(allocated.insert(id.as_str().unwrap()));
        }
        realized = realized.add(&intake::forecast::number(claim["net"].as_str().unwrap()).unwrap());
    }
    assert_eq!(trades.len(), 208);
    assert_eq!(allocated.len(), 2 * 208 + 2 * 89);
    assert_eq!(proposer::q_to_ratio_string(&realized), "-826189/10000");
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

/// Counterfactual tape: actual recorded maker executions and discharges in an
/// isolated account, with a constructed pre-send prefix, client correlation,
/// deposit/balance, inventory and pagination. These are NOT live capital.
#[test]
fn lost_ack_recovers_only_at_the_first_covered_spendable_cut() {
    use exact::{
        funding::{Funded, LossRoom},
        num::Q,
    };
    use serde_json::json;
    const ORIGIN: &str = "polymarket-us";
    let capture = "20261205T073848Z";
    let manifest: Value =
        serde_json::from_slice(&evidence::read(&format!("{capture}/manifest.json"))).unwrap();
    let mut activities = Vec::new();
    for page in manifest["entries"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|p| p["path"] == "/v1/portfolio/activities")
    {
        let bytes = evidence::read(&format!("{capture}/{}", page["file"].as_str().unwrap()));
        let value: Value = serde_json::from_slice(&bytes).unwrap();
        activities.extend(value["activities"].as_array().unwrap().iter().cloned());
    }
    let deposit = activities
        .iter()
        .find(|a| {
            a["type"] == "ACTIVITY_TYPE_ACCOUNT_DEPOSIT"
                && a["accountBalanceChange"]["amount"]["value"] == "65"
        })
        .unwrap();
    let q = |s: &str| intake::forecast::number(s).unwrap();
    for (slug, net, total, remaining) in [
        ("cpc-btc-updown-1h-2026-12-03-1400z", "41/5", "73.2", "30"),
        (
            "cpceth-eth-above-hr-2026-12-03-2000z-1575",
            "-126/25",
            "59.96",
            "24.96",
        ),
    ] {
        let trade = activities
            .iter()
            .find(|a| a["trade"]["marketSlug"] == slug)
            .unwrap();
        let payment = activities
            .iter()
            .find(|a| a["positionResolution"]["marketSlug"] == slug)
            .unwrap();
        let mut order = trade["trade"]["passiveExecution"]["order"].clone();
        order["clientOrderId"] = json!("control-client");
        let (t, w) = tape();
        let append = |r| w.append_durable(r).unwrap();
        let push = |origin: &str, channel: &str, direction: Direction, v: Value| {
            append(Record::Frame {
                stream_id: 7,
                origin: origin.into(),
                channel: channel.into(),
                account: "cycle".into(),
                direction,
                kind: 200,
                payload: serde_json::to_vec(&v).unwrap(),
            })
        };
        let inbound = |channel: &str, v| push(ORIGIN, channel, Direction::In, v);
        let request = |stream: &str| {
            let base = format!("/v1/portfolio/{stream}");
            push(
                "capture",
                "history/request",
                Direction::Out,
                json!({"schema":1,"origin":ORIGIN,"channel":format!("rest/{stream}"),"base_path":base,"target":format!("{base}?limit=100"),"cursor":null,"cursor_param":"cursor","limit":100,"walk_id":format!("covered-{stream}"),"page":1}),
            )
        };
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
        for f in intake::provenance::load_source_bundle(&path)
            .unwrap()
            .frames
        {
            append(Record::Frame {
                stream_id: 1,
                origin: f.origin,
                channel: f.channel,
                account: String::new(),
                direction: Direction::In,
                kind: 200,
                payload: f.payload,
            });
        }
        inbound("rest/markets", json!({"market":trade["trade"]["market"]}));
        append(Record::Word {
            said: "isolated-test".into(),
            at: "test".into(),
            given_in: "test".into(),
            bound_asset: "USD".into(),
            bound_loss: "30".into(),
            acting: vec![ORIGIN.into()],
        });
        append(Record::OrderIntent {
            client_order_id: "control-client".into(),
            origin: ORIGIN.into(),
            account: "cycle".into(),
            asset: "USD".into(),
            worst_loss: "20".into(),
            worst_debit: "20".into(),
            deadline_monotonic_ns: 1,
            payload: serde_json::to_vec(&json!({"body":order})).unwrap(),
        });
        append(Record::OrderOutcome {
            client_order_id: "control-client".into(),
            origin: ORIGIN.into(),
            account: "cycle".into(),
            status: tape::record::DispatchStatus::WireUncertain,
            detail: "loopback:lost acknowledgement".into(),
        });
        inbound("rest/orders", json!({"orders":[order]}));
        inbound(
            "rest/activities",
            json!({"activities":[payment,trade,deposit]}),
        );
        let balance = || {
            inbound(
                "rest/balances",
                json!({"balances":[{"currency":"USD","currentBalance":total,"buyingPower":total}]}),
            )
        };
        balance();
        request("positions");
        inbound(
            "rest/positions",
            json!({"positions":{},"nextCursor":"","eof":true}),
        );
        let mut live = ExecutionJournal::open(&t.0, None, None).unwrap();
        live.catch_up().unwrap();
        assert_eq!(live.receipt().unwrap()["capital_releases"], json!([]));
        request("activities");
        inbound(
            "rest/activities",
            json!({"activities":[trade,payment,deposit],"nextCursor":"","eof":true}),
        );
        let at = live.catch_up().unwrap() - 1;
        let r = live.receipt().unwrap();
        assert_eq!(
            r["accounts"][0]["conservation"], true,
            "{}",
            r["accounts"][0]["claim_cash"]
        );
        assert_eq!(r["capital_releases"][0]["at"], at, "{}", r["clients"]);
        assert_eq!(r["capital_releases"][0]["net"], net);
        assert_eq!(r, receipt(&t));
        let mut desk = desk::Desk::open_view_only(&t.0).unwrap();
        desk.catch_up().unwrap();
        let v = desk.view();
        assert!(v.open_reserves().is_empty());
        let asset = &v.accounts().values().next().unwrap().asset;
        assert!(
            matches!(v.check_funded(ORIGIN,"cycle",asset,&q(total)), Funded::Admits{left} if left.is_zero())
        );
        assert!(
            matches!(v.check_loss_room(ORIGIN,asset,&Q::zero()),Some(LossRoom::Within{remaining:room}) if room==q(remaining))
        );
        // Re-observation cannot extend coverage or reset the recovery clock.
        balance();
        live.catch_up().unwrap();
        assert_eq!(
            live.receipt().unwrap()["capital_releases"],
            r["capital_releases"]
        );
        let mut revised = order.clone();
        revised["cumQuantity"] = json!("99");
        inbound("rest/orders", json!({"orders":[revised]}));
        let revoked = live.catch_up().unwrap() - 1;
        let corrected = live.receipt().unwrap();
        assert_eq!(corrected["capital_releases"][0]["retracted_at"], revoked);
        assert_eq!(corrected, receipt(&t));
    }
}

#[test]
fn transport_needs_the_scoped_intent_and_same_run_clock() {
    use intake::transport::{Receipt, WriteOutcome};
    use tape::record::DispatchStatus;
    let begin = || Record::Began {
        run_id: 42,
        monotonic_clock: "test".into(),
        binary_sha256: [2; 32],
    };
    for fault in 0..8 {
        let (t, w) = tape();
        w.append_durable(begin()).unwrap();
        let client = "transport-test";
        let at = w
            .append_durable(Record::OrderIntent {
                client_order_id: client.into(),
                origin: "kalshi".into(),
                account: "keeper".into(),
                asset: "USD".into(),
                worst_loss: "1".into(),
                worst_debit: "1".into(),
                deadline_monotonic_ns: u64::MAX,
                payload: br#"{"body":{}}"#.to_vec(),
            })
            .unwrap();
        let now = tape::clock::now().monotonic_ns;
        w.append_durable(Record::OrderOutcome {
            client_order_id: client.into(),
            origin: "kalshi".into(),
            account: "keeper".into(),
            status: if fault == 6 {
                DispatchStatus::PreSendRefused
            } else {
                DispatchStatus::WireUncertain
            },
            detail: "lost response".into(),
        })
        .unwrap();
        let mut write = Receipt {
            schema: 1,
            intent_seq: at.seq.0,
            run_id: 42,
            origin: "kalshi".into(),
            account: "keeper".into(),
            client_order_id: client.into(),
            write_start_monotonic_ns: now,
            write_end_monotonic_ns: now,
            write_outcome: WriteOutcome::Flushed,
            response_monotonic_ns: None,
        };
        match fault {
            1 => write.intent_seq -= 1,
            2 => write.account = "foreign".into(),
            3 => write.run_id = 43,
            4 => write.write_start_monotonic_ns = 0,
            5 => {
                w.append_durable(begin()).unwrap();
            }
            7 => {
                w.append_durable(write.clone().into_frame().unwrap())
                    .unwrap();
            }
            _ => {}
        }
        w.append_durable(write.into_frame().unwrap()).unwrap();
        let mut j = ExecutionJournal::open(&t.0, None, None).unwrap();
        if fault == 0 {
            j.catch_up().unwrap();
            assert_eq!(j.publish(None).unwrap()["write_attempts"], 1);
            assert_eq!(j.receipt().unwrap(), receipt(&t));
        } else {
            assert!(j.catch_up().is_err(), "foreign receipt {fault}");
            assert!(j.receipt().is_err());
        }
    }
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
