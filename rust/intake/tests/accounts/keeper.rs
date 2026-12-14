//! The archived request actually asks for SettledCash too, but the broker
//! only answered the other four tags. For the positive control change ONLY
//! the outbound requested set to the four used on the live recorder.
use super::*;
use codec::ibkr::{decode_sent_v228, Request};
use tape::{clock::Stamp, record::Envelope};
const ACCOUNT: &str = "U00000000";
fn original() -> Vec<Record> {
    let raw: Value = serde_json::from_slice(
        &fs::read(evidence().join("fixtures/ibkr/account/tws_v228_history_window.json")).unwrap(),
    )
    .unwrap();
    let mut frames = vec![Record::Began {
        run_id: 99,
        monotonic_clock: "test".into(),
        binary_sha256: [8; 32],
    }];
    for f in raw["frames"].as_array().unwrap() {
        let direction = match f["kind"].as_str() {
            Some("received") => Direction::In,
            Some("sent") => Direction::Out,
            Some("session_unit" | "handshake" | "client_opening") => continue,
            _ => panic!("unexpected fixture frame"),
        };
        frames.push(Record::Frame {
            stream_id: 7,
            origin: "ibkr".into(),
            channel: "tws/v228".into(),
            account: String::new(),
            direction,
            kind: 0,
            payload: decode_hex(f["hex"].as_str().unwrap()),
        });
    }
    frames
}
fn tag(row: &Record, direction: Direction, id: u32) -> bool {
    matches!(row,Record::Frame{direction:d,payload,..} if *d==direction && payload[..4]==(id+200).to_be_bytes())
}
fn batch() -> Vec<Record> {
    let mut rows = original();
    let Record::Frame { payload, .. } = rows
        .iter_mut()
        .find(|r| tag(r, Direction::Out, 62))
        .unwrap()
    else {
        unreachable!()
    };
    let Request::ReqAccountSummary { req_id, group, .. } = decode_sent_v228(payload).unwrap()
    else {
        unreachable!()
    };
    *payload = Request::ReqAccountSummary {
        req_id,
        group,
        tags: "AvailableFunds,TotalCashValue,BuyingPower,NetLiquidation".into(),
    }
    .to_v228_payload()
    .unwrap();
    rows
}
fn run(rows: &[Record]) -> Fold {
    run_after(rows, rows.len(), 0)
}

fn run_after(rows: &[Record], start: usize, days: u64) -> Fold {
    let mut fold = Fold::declared().expect("checked-in declarations");
    fold.load_default_venue_terms().unwrap();
    for (i, r) in rows.iter().enumerate() {
        let n = u64::try_from(i).unwrap();
        let stamp = Stamp {
            wall_ns: 1_797_050_000_000_000_000
                + n
                + if i >= start {
                    days * 86_400_000_000_000
                } else {
                    0
                },
            monotonic_ns: n,
        };
        let out = fold.take(&Envelope {
            seq: Seq(n),
            stamp,
            record: r.clone(),
        });
        assert!(out.decode_error.is_none(), "failure at {i}");
    }
    fold
}
fn receipt(f: &Fold) -> Value {
    let v = f.folded();
    let l = v
        .account("ibkr", ACCOUNT, &codec::num::usd_asset())
        .unwrap();
    intake::admission::keeper_receipt(v, l)
}
#[test]
fn requested_coordinates_are_complete_or_separate() {
    let raw = run(&original());
    let d = receipt(&raw);
    let obs = &d["reported_not_coverage"];
    assert!(obs["summary"].is_null());
    assert_eq!(obs["positions"]["rows"], 0);
    assert_eq!(obs["executions"]["rows"], 0);
    assert_eq!(obs["executions"]["requested_days"], 7);
    assert!(d["observed"]["inventory"].is_u64() && d["covered"]["inventory"].is_null());
    let frames = batch();
    let f = run(&frames);
    let d = receipt(&f);
    let report = &d["reported_not_coverage"]["summary"];
    assert_eq!(report["delivery"]["run"], 99);
    assert_eq!(report["delivery"]["stream"], 7);
    assert_eq!(report["delivery"]["request_id"], 78);
    assert_eq!(
        report["fields"]["AvailableFunds"][0],
        d["observed"]["available"]
    );
    assert_eq!(
        report["fields"]["TotalCashValue"][0],
        d["observed"]["total"]
    );
    assert!(d["covered"]["total"].is_null() && d["covered"]["available"].is_null());
    assert_eq!(d["conserved"], false);
    assert_eq!(receipt(&run(&frames)), d);
    let mut duplicate = frames.clone();
    let row = frames
        .iter()
        .find(|r| tag(r, Direction::In, 63))
        .unwrap()
        .clone();
    duplicate.insert(duplicate.len() - 1, row.clone());
    duplicate.push(frames.last().unwrap().clone());
    assert_eq!(
        receipt(&run(&duplicate))["reported_not_coverage"]["summary"]["fields"]["AvailableFunds"]
            .as_array()
            .unwrap()
            .len(),
        2
    );
    duplicate.push(row.clone());
    let echoed = receipt(&run(&duplicate));
    assert!(echoed["reported_not_coverage"]["summary"].is_object());
    assert!(echoed["covered"]["total"].is_null());
    let Record::Frame { mut payload, .. } = row else {
        unreachable!()
    };
    payload[5] += 1;
    duplicate.push(incoming(payload));
    assert!(receipt(&run(&duplicate))["reported_not_coverage"]["summary"].is_null());
}
#[test]
fn roster_replacement_reprices_and_cannot_reuse_inflight_request_ids() {
    let original = batch();
    let roster = original
        .iter()
        .find(|r| tag(r, Direction::In, 15))
        .unwrap()
        .clone();
    let mut rows = original.clone();
    rows.push(roster.clone());
    let f = run(&rows);
    assert_eq!(f.folded().last_keeper_change(), Some(f.folded().cut_u64() - 1));
    assert!(receipt(&f)["reported_not_coverage"]["summary"].is_null());
    let i = original
        .iter()
        .position(|r| tag(r, Direction::Out, 62))
        .unwrap();
    rows.extend_from_slice(&original[i..]);
    assert!(receipt(&run(&rows))["reported_not_coverage"]["summary"].is_null());
    let j = original
        .iter()
        .position(|r| tag(r, Direction::Out, 61))
        .unwrap();
    let mut pending = original[..=j].to_vec();
    pending.push(roster);
    pending.extend_from_slice(&original[j..]);
    assert!(run(&pending)
        .folded()
        .position_delivery("ibkr", ACCOUNT)
        .is_none());
}

#[test]
fn no_cross_session_account_request_or_unrequested_empty_inventory() {
    let rows = batch();
    for case in 0..7 {
        let mut bad = rows.clone();
        let i = bad.iter().position(|r| tag(r, Direction::In, 63)).unwrap();
        let j = bad.iter().position(|r| tag(r, Direction::Out, 61)).unwrap();
        match case {
            0 => {
                if let Record::Frame { stream_id, .. } = &mut bad[i] {
                    *stream_id += 1
                }
            }
            1 => {
                if let Record::Frame { payload, .. } = &mut bad[i] {
                    payload[6 + 2 + 1] = b'9';
                }
            }
            2 => {
                if let Record::Frame { payload, .. } = &mut bad[i] {
                    payload[5] += 1;
                }
            }
            3 => {
                bad.insert(
                    i,
                    Record::Stopped {
                        reason: "interrupted".into(),
                    },
                );
                bad.insert(i + 1, rows[0].clone());
            }
            4 => {
                bad.remove(j);
            }
            5 => {
                bad.insert(j, rows[j].clone());
            }
            6 => bad.push(Record::Frame {
                stream_id: 8,
                origin: "capture".into(),
                channel: "stream/closed".into(),
                account: String::new(),
                direction: Direction::In,
                kind: 200,
                payload: br#"{"schema":1,"origin":"ibkr","stream_id":7}"#.to_vec(),
            }),
            _ => unreachable!(),
        }
        let f = run(&bad);
        let v = f.folded();
        let observed = &receipt(&f)["reported_not_coverage"];
        if case <= 3 || case == 6 {
            assert!(observed["summary"].is_null(), "case {case}");
        }
        if case >= 3 {
            assert!(
                v.position_delivery("ibkr", ACCOUNT).is_none(),
                "case {case}"
            );
        }
        assert!(v
            .keeper_coverage("ibkr", ACCOUNT, &codec::num::usd_asset())
            .inventory
            .is_none());
    }
}

fn incoming(payload: Vec<u8>) -> Record {
    Record::Frame {
        stream_id: 7,
        origin: "ibkr".into(),
        channel: "tws/v228".into(),
        account: String::new(),
        direction: Direction::In,
        kind: 228,
        payload,
    }
}

#[test]
fn terminal_354_withdraws_only_the_bound_quote_even_during_positions() {
    use codec::ibkr::{ContractSpec, MSG_MARKET_DATA_TYPE};

    let send = |req: Request| {
        let mut frame = incoming(req.to_v228_payload().unwrap());
        if let Record::Frame { direction, .. } = &mut frame {
            *direction = Direction::Out;
        }
        frame
    };
    let subscribe = |id: u8| {
        send(Request::ReqMktData {
            req_id: i32::from(id),
            contract: ContractSpec {
                con_id: Some(757582345),
                exchange: Some("FORECASTX".into()),
                ..Default::default()
            },
            generic_tick_list: String::new(),
            snapshot: false,
        })
    };
    let live = |id| {
        let mut mode = MSG_MARKET_DATA_TYPE.to_be_bytes().to_vec();
        mode.extend([8, id, 16, 1]);
        incoming(mode)
    };
    let tick = |id| {
        // ibkr/tws_v228_tick_price, changing only the request on reacquisition.
        let mut wire = decode_hex("000000c9080f10011948e17a14ae47e13f22033730302801");
        wire[5] = id;
        incoming(wire)
    };
    let partial = incoming(decode_hex("000000cc080f18ea4e")); // 10090
    let terminal = incoming(decode_hex("000000cc080f18e202")); // 354
    let unknown = incoming(decode_hex("000000cc080f18ac02")); // 300
    let mut rows = batch();
    let after_request = rows.iter().position(|r| tag(r, Direction::Out, 61)).unwrap() + 1;
    let suffix = rows.split_off(after_request);
    rows.extend([subscribe(15), live(15), partial, tick(15)]);
    let quoted = run(&rows);
    let quoted_cell = quoted.folded().market.cells().iter().find(|cell| cell.top.is_some()).unwrap();
    let quote = quoted_cell.top.as_ref().unwrap();
    assert!(quote.bids.first().unwrap().qty == Q::from_u64(700));
    let mut other_stream = terminal.clone();
    if let Record::Frame { stream_id, .. } = &mut other_stream {
        *stream_id += 1;
    }
    rows.push(other_stream);
    let unaffected = run(&rows);
    let preserved = unaffected.folded().market.top("ibkr", &quoted_cell.listing).unwrap();
    assert_eq!(preserved.cut, quote.cut);
    rows.push(terminal.clone());
    assert!(run(&rows).folded().market.top_count() == 0);
    rows.extend([live(15), tick(15)]);
    assert!(run(&rows).folded().market.top_count() == 0);

    // A duplicate refusal and late cancellation of 15 must spare its replacement.
    rows.extend([subscribe(16), live(16), tick(16)]);
    let restored_seq = u64::try_from(rows.len() - 1).unwrap();
    rows.extend([terminal, send(Request::CancelMktData { req_id: 15 }), unknown]);
    rows.extend(suffix);
    let result = run(&rows);
    let replacement = result.folded().market.top("ibkr", &quoted_cell.listing).unwrap();
    assert_eq!(replacement.cut, restored_seq);
    assert!(replacement.bids.first().unwrap().qty == Q::from_u64(700));
    assert!(result.folded().position_delivery("ibkr", ACCOUNT).is_some());
}

fn statement_run(case: usize) -> Vec<Record> {
    let rows = batch();
    let statement = include_str!("activity.xml");
    let body = match case {
        1 => statement.replace("IBLLC-US", "another-entity"),
        2 => statement.replace(ACCOUNT, "other-account"),
        3 => statement.replace("dateOpened=\"20261204\"", ""),
        7 => statement
            .replace("endingCash=\"59\"", "endingCash=\"58\"")
            .replace("amount=\"49\"", "amount=\"48\""),
        _ => statement.to_owned(),
    };
    let mut records = vec![
        rows[0].clone(),
        Record::Frame {
            origin: "ibkr".into(),
            channel: "flex/statement".into(),
            account: String::new(),
            direction: Direction::In,
            kind: 200,
            stream_id: 10,
            payload: body.into_bytes(),
        },
    ];
    if case != 5 {
        records.push(Record::Frame {
            origin: "capture".into(),
            channel: intake::clearing::DESIGNATION.into(),
            account: if case == 6 { "foreign" } else { ACCOUNT }.into(),
            stream_id: 11,
            direction: Direction::In,
            kind: 1,
            payload: b"ibkr".to_vec(),
        });
    }
    records.extend(
        rows[1..]
            .iter()
            .filter(|r| case != 4 || !tag(r, Direction::In, 15))
            .cloned(),
    );
    records
}

/// Trading inception (ACCEPTANCE B2) on the IBKR keeper's own reports: with custody begun before
/// them, the account opens at a total the session reports after custody began, and a run
/// boundary changes nothing that is covered.
#[test]
fn the_account_opens_after_custody_and_a_restart_keeps_what_is_covered() {
    let mut records = vec![Record::Word {
        said: "custody".into(),
        at: "2026-12-12T00:00:00Z".into(),
        given_in: "control".into(),
        acting: vec!["ibkr".into()],
        withdrawn_bound: None,
    }];
    records.extend(statement_run(0));
    let first = run(&records);
    let covered = receipt(&first)["covered"].clone();
    let ledger = first
        .folded()
        .account("ibkr", ACCOUNT, &codec::num::usd_asset())
        .expect("ledger");
    assert!(
        covered["total"].is_u64(),
        "{} opening={:?} cash={} statements={:?} postings={:?}",
        receipt(&first),
        first.folded().opening(ledger),
        matches!(first.folded().check_opening_cash(ledger), exact::certificate::Verdict::Established { .. }),
        ledger.cash_attestations.keys().collect::<Vec<_>>(),
        ledger.postings.values().map(|p| (p.cut, p.effective_at.is_some())).collect::<Vec<_>>()
    );
    let mut resumed = records.clone();
    resumed.push(Record::Stopped {
        reason: "rotation".into(),
    });
    resumed.push(Record::Began {
        run_id: 100,
        monotonic_clock: "test".into(),
        binary_sha256: [9; 32],
    });
    assert_eq!(receipt(&run(&resumed))["covered"], covered);
}
