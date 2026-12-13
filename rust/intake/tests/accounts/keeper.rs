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
    let mut fold = Fold::new();
    fold.load_default_venue_terms().unwrap();
    for (i, r) in rows.iter().enumerate() {
        let n = u64::try_from(i).unwrap();
        let stamp = Stamp {
            wall_ns: 1_797_050_000_000_000_000 + n,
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
    let v = f.view();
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
    duplicate.push(row);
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
    assert_eq!(f.view().last_keeper_change(), Some(f.view().cut_u64() - 1));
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
        .view()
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
        let v = f.view();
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

#[test]
fn retained_statement_and_current_roster_bind_the_same_account_not_a_new_balance() {
    let base_summary_xml = br#"<FlexQueryResponse queryName="Ledger" type="AF"><FlexStatements count="1"><FlexStatement accountId="U00000000" fromDate="20260101" toDate="20261211" period="YearToDate"><AccountInformation dateOpened="20261204" accountId="U00000000" currency="USD" accountType="Individual" accountCapabilities="Margin" ibEntity="IBLLC-US" /><OpenPositions /><CashReport><CashReportCurrency accountId="U00000000" currency="BASE_SUMMARY" levelOfDetail="BaseCurrency" startingCash="0" endingCash="59" /></CashReport><CashTransactions><CashTransaction dateTime="20261204;230919" type="Deposits/Withdrawals" amount="10" currency="USD" accountId="U00000000" transactionID="txBaseA" /><CashTransaction dateTime="20261204;232056" type="Deposits/Withdrawals" amount="49" currency="USD" accountId="U00000000" transactionID="txBaseB" /></CashTransactions></FlexStatement></FlexStatements></FlexQueryResponse>"#;
    let rows = batch();
    let statement = std::str::from_utf8(base_summary_xml).unwrap();
    for case in 0..7 {
        let body = match case {
            1 => statement.replace("IBLLC-US", "another-entity"),
            2 => statement.replace(ACCOUNT, "other-account"),
            3 => statement.replace("dateOpened=\"20261204\"", ""),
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
        let f = run(&records);
        let proof = receipt(&f);
        assert_eq!(
            proof["production"]["correspondence"].is_object(),
            case == 0,
            "case {case}"
        );
        assert!(proof["covered"]["available"].is_null() && proof["covered"]["total"].is_null());
        records.push(Record::Stopped {
            reason: "closed".into(),
        });
        assert_eq!(receipt(&run(&records))["production"]["verified"], false);
    }
}
