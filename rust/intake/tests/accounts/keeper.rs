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
    let v = f.view();
    let l = v
        .account("ibkr", ACCOUNT, &codec::num::usd_asset())
        .unwrap();
    intake::admission::keeper_receipt(v, l)
}

/// A later total no history binds is never the one covered: what is covered, if anything, is
/// the total of the bound statement, and an account whose current figures are not all bound
/// stays unfunded.
fn bound_only(proof: &serde_json::Value) -> bool {
    (proof["covered"]["total"].is_null()
        || proof["covered"]["total"] == proof["history"]["bound_total"])
        && proof["funding_check"]["Err"].is_string()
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
    let quote = quoted.view().top_quotes().values().next().unwrap();
    assert!(quote.bids[0].qty == Q::from_u64(700));
    let mut other_stream = terminal.clone();
    if let Record::Frame { stream_id, .. } = &mut other_stream {
        *stream_id += 1;
    }
    rows.push(other_stream);
    let unaffected = run(&rows);
    let preserved = unaffected.view().top_quote("ibkr", &quote.listing).unwrap();
    assert_eq!(preserved.cut, quote.cut);
    rows.push(terminal.clone());
    assert!(run(&rows).view().top_quotes().is_empty());
    rows.extend([live(15), tick(15)]);
    assert!(run(&rows).view().top_quotes().is_empty());

    // A duplicate refusal and late cancellation of 15 must spare its replacement.
    rows.extend([subscribe(16), live(16), tick(16)]);
    let restored_seq = u64::try_from(rows.len() - 1).unwrap();
    rows.extend([terminal, send(Request::CancelMktData { req_id: 15 }), unknown]);
    rows.extend(suffix);
    let result = run(&rows);
    let replacement = result.view().top_quote("ibkr", &quote.listing).unwrap();
    assert_eq!(replacement.cut, restored_seq);
    assert!(replacement.bids[0].qty == Q::from_u64(700));
    assert!(result.view().position_delivery("ibkr", ACCOUNT).is_some());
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

#[test]
fn retained_statement_and_current_reports_confirm_the_same_account_state() {
    for case in 0..7 {
        let mut records = statement_run(case);
        let f = run(&records);
        let proof = receipt(&f);
        assert_eq!(
            proof["production"]["correspondence"].is_object(),
            case == 0,
            "case {case}"
        );
        let unchanged = matches!(case, 0 | 5 | 6);
        // Case 1's statement is outside the declared clearing domain and case 4 lacks the
        // managed-account roster: each refuses the account for production and funding, and
        // neither is any part of its cash or position history, which still conserves.
        assert_eq!(
            proof["conserved"],
            unchanged || case == 1 || case == 4,
            "case {case} {proof}"
        );
        assert_eq!(
            proof["funding_check"]["Ok"].is_u64(),
            case == 0,
            "case {case} {proof}"
        );
        if unchanged {
            assert_eq!(proof["history"]["bound_total"], 1);
            for key in ["total", "available", "inventory", "net_liquidation"] {
                assert!(proof["covered"][key].is_u64());
                assert_eq!(proof["covered"][key], proof["observed"][key]);
            }
            assert!(proof["covered"]["hold"].is_null());
            assert!(proof["required_for_funding"].as_array().unwrap().is_empty());
        } else {
            assert!(
                proof["covered"]["available"].is_null() && bound_only(&proof),
                "case {case} {proof}"
            );
        }
        records.push(Record::Stopped {
            reason: "closed".into(),
        });
        assert_eq!(receipt(&run(&records))["production"]["verified"], false);
    }
}

fn change_amount(rows: &mut [Record], field: &[u8], amount: &[u8; 5]) {
    let Record::Frame { payload, .. } = rows
        .iter_mut()
        .find(|r| {
            tag(r, Direction::In, 63)
                && matches!(r, Record::Frame { payload, .. }
            if payload.windows(field.len()).any(|w| w == field))
        })
        .unwrap()
    else {
        unreachable!()
    };
    let start = payload.windows(5).position(|w| w == b"59.00").unwrap();
    payload[start..start + amount.len()].copy_from_slice(amount);
}

#[test]
fn overlapping_execution_windows_extend_unchanged_state_without_moving_the_statement() {
    let mut rows = statement_run(0);
    let previous = receipt(&run(&rows));
    rows.push(rows[1].clone());
    let repeated = receipt(&run(&rows));
    assert_eq!(repeated["history"], previous["history"]);
    assert_eq!(repeated["covered"], previous["covered"]);
    assert_eq!(repeated["funding_check"]["Ok"], 1);
    let start = rows.len();
    rows.push(Record::Stopped {
        reason: "rotation".into(),
    });
    rows.push(Record::Began {
        run_id: 100,
        monotonic_clock: "test".into(),
        binary_sha256: [9; 32],
    });
    rows.extend_from_slice(&statement_run(0)[2..]);
    let overlap = receipt(&run_after(&rows, start, 6));
    assert_eq!(overlap["funding_check"]["Ok"], 1);
    assert_eq!(overlap["history"]["bound_total"], 1);
    let span = &overlap["history"]["empty_execution_inquiries"];
    assert!(span["first_end"].as_u64().unwrap() < span["last_end"].as_u64().unwrap());
    let interrupted = receipt(&run_after(&rows, start, 8));
    assert!(interrupted["covered"]["total"].is_null());
}

#[test]
fn current_funds_and_original_cash_are_independent_and_survive_restart() {
    let mut records = statement_run(7);
    change_amount(&mut records, b"TotalCashValue", b"58.00");
    change_amount(&mut records, b"NetLiquidation", b"58.00");
    change_amount(&mut records, b"AvailableFunds", b"55.00");
    let first = run(&records);
    let usd = codec::num::usd_asset();
    let original = intake::admission::funding_basis(first.view(), &usd).unwrap();
    assert_eq!(original.len(), 1);
    assert!(original[0].attested_total_cash == Some(q(58, 1)));
    assert!(original[0].attested_available == Some(q(55, 1)));
    let before = intake::admission::funding_basis_sha256(first.view(), &usd).unwrap();
    let mut resumed = records.clone();
    resumed.push(Record::Stopped {
        reason: "rotation".into(),
    });
    resumed.push(Record::Began {
        run_id: 100,
        monotonic_clock: "test".into(),
        binary_sha256: [9; 32],
    });
    assert!(receipt(&run(&resumed))["covered"]["total"].is_null());
    resumed.extend_from_slice(&records[2..]);
    let after = run(&resumed);
    assert_eq!(receipt(&after)["history"]["bound_total"], 1);
    assert_eq!(receipt(&after)["funding_check"]["Ok"], 1);
    assert_ne!(
        before,
        intake::admission::funding_basis_sha256(after.view(), &usd).unwrap()
    );
}

#[test]
fn updates_cannot_hide_changed_cash_or_borrow_incomplete_reports() {
    let base = statement_run(0);
    for marker in [55, 62, 64] {
        let mut partial = base.clone();
        partial.retain(|r| !tag(r, Direction::In, marker));
        assert!(receipt(&run(&partial))["funding_check"]["Err"].is_string());
    }
    let mut recent = base.clone();
    let Record::Frame { payload, .. } = recent
        .iter_mut()
        .find(|r| tag(r, Direction::Out, 7))
        .unwrap()
    else {
        unreachable!()
    };
    let mut req = decode_sent_v228(payload).unwrap();
    let Request::ReqExecutions { last_n_days, .. } = &mut req else {
        unreachable!()
    };
    *last_n_days = Some(1);
    *payload = req.to_v228_payload().unwrap();
    assert!(bound_only(&receipt(&run(&recent))));

    let mut changed = base.clone();
    change_amount(&mut changed, b"TotalCashValue", b"58.99");
    let updates = |rows: &[Record]| {
        rows.iter()
            .filter(|r| tag(r, Direction::In, 63))
            .cloned()
            .collect::<Vec<_>>()
    };
    let mut repeated = base.clone();
    repeated.extend(updates(&base));
    let same = receipt(&run(&repeated));
    assert_eq!(same["funding_check"]["Ok"], 1);
    assert_eq!(same["history"]["confirmed_summary"], base.len() - 1);
    repeated.extend(updates(&changed));
    assert!(receipt(&run(&repeated))["covered"]["total"].is_null());
    repeated.extend(updates(&base));
    let restored = receipt(&run(&repeated));
    assert!(restored["reported_not_coverage"]["summary"].is_object());
    assert_eq!(restored["conserved"], false);
}

#[test]
fn maintained_connection_reuses_only_the_roster_and_reacquires_every_report() {
    // Native interruption and restoration packets from custody receipts 70135 and 70957.
    let lost = incoming(decode_hex("000000cc08ffffffffffffffffff01108afdc5eea63418cc08223f436f6e6e6563746976697479206265747765656e2049424b5220616e642054726164657220576f726b73746174696f6e20686173206265656e206c6f73742e"));
    let maintained = decode_hex("000000cc08ffffffffffffffffff0110d2fcc9eea63418ce08229701436f6e6e6563746976697479206265747765656e2049424b5220616e642054726164657220576f726b73746174696f6e20686173206265656e20726573746f726564202d2064617461206d61696e7461696e65642e20416c6c2064617461206661726d732061726520636f6e6e65637465643a2075736f70742e6e6a3b2075736661726d3b207573686d64733b207365636465666e6a2e");
    let base = statement_run(0);
    let start = base.iter().position(|r| tag(r, Direction::Out, 7)).unwrap();
    let mut fresh = base[start..].to_vec();
    for row in &mut fresh {
        if tag(row, Direction::Out, 7)
            || tag(row, Direction::In, 55)
            || tag(row, Direction::Out, 62)
            || tag(row, Direction::In, 63)
            || tag(row, Direction::In, 64)
        {
            let Record::Frame { payload, .. } = row else {
                unreachable!()
            };
            payload[5] += 2;
        }
    }
    let mut rows = base.clone();
    rows.push(lost);
    assert!(receipt(&run(&rows))["covered"]["total"].is_null());
    let mut data_lost = rows.clone();
    let mut reset = maintained.clone();
    let code = reset.windows(3).position(|v| v == [0x18, 0xce, 8]).unwrap();
    reset[code + 1] = 0xcd;
    data_lost.push(incoming(reset));
    data_lost.extend_from_slice(&fresh);
    assert!(bound_only(&receipt(&run(&data_lost))));
    rows.push(incoming(maintained));
    assert!(bound_only(&receipt(&run(&rows))));
    rows.extend_from_slice(&fresh);
    let restored = receipt(&run(&rows));
    assert_eq!(restored["funding_check"]["Ok"], 1);
    assert_eq!(restored["history"]["bound_total"], 1);
}
