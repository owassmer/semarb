//! Executable positive and adverse control, never linked into a desk binary.
//! Keep the original ETH book, contract text, fee inputs and terminal payoff.
//! Clocks, repeated calendar, public source trajectory, fills and the isolated
//! issuer's inception statement are CONTROLLED, not observed market behavior.
use super::*;
use crate::{
    persistence,
    settlement::{
        journal::{recorded_observation, Issuer},
        observation::Program,
    },
};
use tape::{
    clock::Stamp,
    record::Direction,
    retention::StorageClass,
    store::{TapeConfig, TapeWriter},
};

mod rolling;
const NS: u64 = 1_000_000_000;
const CLOSE: u64 = 1_797_046_200;
const HISTORY: u64 = 32;
const PERIOD: u64 = 900;
const ACCOUNT: &str = "drill-key";
fn frame(origin: &str, channel: &str, account: &str, body: Value) -> Record {
    Record::Frame {
        origin: origin.into(),
        channel: channel.into(),
        account: account.into(),
        direction: Direction::In,
        stream_id: 2,
        kind: 200,
        payload: serde_json::to_vec(&body).unwrap(),
    }
}
fn append(w: &TapeWriter, s: u64, r: Record) {
    let stamp = Stamp {
        wall_ns: s,
        monotonic_ns: s,
    };
    assert_eq!(
        w.append_batch_stamped(vec![(stamp, r, StorageClass::Permanent)])
            .unwrap(),
        1
    );
}
fn archive(d: &crate::Desk, bytes: &[u8]) -> ([u8; 32], u64) {
    (
        d.blob_store().put(bytes).unwrap(),
        u64::try_from(bytes.len()).unwrap(),
    )
}
fn time(close: u64) -> String {
    let day = if close < CLOSE - 12600 { 11 } else { 12 };
    format!(
        "2026-12-{day:02}T{:02}:{:02}:00Z",
        close % 86400 / 3600,
        close % 3600 / 60
    )
}
fn declarations(w: &TapeWriter, at: u64, plan: Option<[u8; 32]>) {
    append(
        w,
        at,
        Record::Began {
            run_id: 17,
            monotonic_clock: "controlled".into(),
            binary_sha256: [1; 32],
        },
    );
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    for f in intake::provenance::load_source_bundle(&root)
        .unwrap()
        .frames
    {
        append(
            w,
            at,
            Record::Frame {
                origin: f.origin,
                channel: f.channel,
                account: String::new(),
                direction: Direction::In,
                stream_id: 1,
                kind: 200,
                payload: f.payload,
            },
        );
    }
    append(
        w,
        at,
        frame(
            "kalshi",
            "rest/series",
            "",
            json!({"series":{"ticker":"KXETH15M","fee_type":"quadratic","fee_multiplier":1}}),
        ),
    );
    let mut clock = vec![0u8; 64];
    clock[0] = 0x24;
    clock[1] = 3;
    clock[40..44].copy_from_slice(&u32::try_from(at / NS + 2208988800).unwrap().to_be_bytes());
    clock[56..64].copy_from_slice(&1000u64.to_le_bytes());
    append(
        w,
        at,
        Record::Frame {
            origin: "cloudflare_ntp".into(),
            channel: "udp/123".into(),
            account: String::new(),
            stream_id: 3,
            kind: 1,
            direction: Direction::In,
            payload: clock,
        },
    );
    let balance = json!({"balance":10000,"portfolio_value":0});
    let hash = tape::blob::digest_hex(&sha256_bytes(&serde_json::to_vec(&balance).unwrap()));
    let b = w.next_seq().0;
    append(w, at, frame("kalshi", "rest/balance", ACCOUNT, balance));
    append(
        w,
        at,
        frame(
            "loopback-test-issuer",
            "complete-account",
            ACCOUNT,
            json!({
                "origin":"kalshi","account":ACCOUNT,"from_account_opening":true,"all_cash_streams":true,"complete_position_inventory":[],"attestation_cut":b,"inventory_cut":b+1,"balance_sha256":hash,"payment_instruction":{"id":"loopback-initial-transfer","amount":"100"},"cash_posting":"100","payment_term":"A completed transfer credits its signed instructed amount."
            }),
        ),
    );
    // Recorded *input* to the environment decoder, never a connection.
    append(
        w,
        at,
        frame(
            "capture",
            "session/environment",
            ACCOUNT,
            json!({"schema":1,"origin":"kalshi","account":ACCOUNT,"host":"external-api.kalshi.com","tls_verified":true,"authenticated":true}),
        ),
    );
    let Some(plan) = plan else {
        return;
    };
    append(
        w,
        at,
        Record::Word {
            said: "isolated unit control only".into(),
            at: "test".into(),
            given_in: "test".into(),
            bound_asset: "USD".into(),
            bound_loss: "5".into(),
            acting: vec!["kalshi".into()],
        },
    );
    append(
        w,
        at,
        intake::execution::Verifier {
            protocol: intake::admission::PROTOCOL.into(),
            binary_sha256: [2; 32],
            execution_plans: Some(vec![plan]),
            run_id: 17,
        }
        .record()
        .unwrap(),
    );
}
fn schedule() -> Vec<u8> {
    let scenarios = |fills: Value| {
        (0..2).map(|i|json!({"settlement_row":i,"elapsed_ns":600*NS,"successor":"open","released":false,"fills":fills,"weight":"1"})).collect::<Vec<_>>()
    };
    serde_json::to_vec(&json!({"schema":1,"start_s":CLOSE-(HISTORY+1)*PERIOD,"period_s":PERIOD,"lead_s":180,"issue_grace_s":60,"max_age_s":20,"min_span_s":10,"lookback_s":60,"average_s":60,"samples":60,"risk":"1/20","floor":"1/2","opponents":[1,0,1],"operator":"controlled positive","target":"ETH","roles":[{"id":"eth","series":"KXETH15M","venue":"kalshi","registry":"kalshi market","publisher":"kraken","source":["kraken","XETHZUSD"],"strike":["term","floor strike"]}],
      "responses":{"estimator_sha256":vec![3u8;32],"horizon_ns":600*NS,
       "transport":{"write_ns":2*NS,"arrival_ns":3*NS,"issuer_clock_error_ns":1000,"max_age_ns":8*NS,"drift":"0.01","late_or_rejected":"0.01","displacement":"0.01","unpaid_at_horizon":"0.01","opportunity_cost":"0.01"},
       "baskets":[{"tag":"hold","legs":[],"outcomes":scenarios(json!([]))},{"tag":"take","legs":[{"origin":"kalshi","claim":0,"buy":true,"limit":"ask","quantity":"1","condition":"limit_ioc"}],"outcomes":scenarios(json!([[]]))}]}})).unwrap()
}

#[test]
fn first_funded_basket_requires_no_past_orders() -> Result<(), String> {
    first_order(None, true)
}

#[test]
fn unarmed_recommendation_reacts_to_price_without_a_new_issue() -> Result<(), String> {
    first_order(None, false)
}

/// Same book and same basket menu. Depth at the ask supports only the
/// immediate order. A sell at our bid does not prove queue consumption;
/// sufficient sell volume strictly through it changes the winning order.
#[test]
fn execution_evidence_follows_the_order_through_custody() -> Result<(), String> {
    first_order(Some(false), true)?;
    first_order(Some(true), true)
}

fn first_order(through: Option<bool>, armed: bool) -> Result<(), String> {
    let dir = std::env::temp_dir().join(format!(
        "desk-first-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns
    ));
    let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).unwrap();
    let mut raw = schedule();
    if through.is_some() {
        let mut program: Value = serde_json::from_slice(&raw).unwrap();
        let menu = program["responses"]["baskets"].as_array_mut().unwrap();
        let mut quote = menu[1].clone();
        quote["tag"] = json!("rest");
        let leg = &mut quote["legs"][0];
        leg["limit"] = json!("bid");
        leg["condition"] = json!("limit_gtc");
        leg["rest_until_ns"] = json!(10 * NS);
        menu.push(quote);
        raw = serde_json::to_vec(&program).unwrap();
    }
    let plan = Program::parse(&raw)?;
    declarations(
        &writer,
        (CLOSE - (HISTORY + 1) * PERIOD) * NS,
        armed.then(|| sha256_bytes(&raw)),
    );
    let mut issuer = Issuer::open(&dir, latent::Latent::new(43), None)?;
    let reference = archive(issuer.desk(), &raw);
    let fixture: Value = serde_json::from_str(include_str!("../bin/zstar/eth_leg.json")).unwrap();
    let doc: Value = serde_json::from_str(fixture[0]["body"].as_str().unwrap()).unwrap();
    let original = &doc["markets"][0];
    let mut previous = None;
    for i in 0..=HISTORY {
        let close = CLOSE - (HISTORY - i) * PERIOD;
        let at = (close - 170) * NS;
        let mut market = original.clone();
        if i != HISTORY {
            market["ticker"] = json!(format!("KXETH15M-REPLAY-{i}"));
            market["event_ticker"] = json!(format!("KXETH15M-REPLAY{i}"));
            market["open_time"] = json!(time(close - PERIOD));
            market["close_time"] = json!(time(close));
        }
        let ticker = market["ticker"].as_str().unwrap();
        append(
            &writer,
            at - 11 * NS,
            frame(
                "kalshi",
                "rest/events",
                "",
                json!({"events":[{"event_ticker":market["event_ticker"],"series_ticker":"KXETH15M","markets":[market]}]}),
            ),
        );
        for t in [at - 10 * NS, at] {
            append(
                &writer,
                t,
                frame(
                    "kraken",
                    "rest/ticker",
                    "",
                    json!({"error":[],"result":{"XETHZUSD":{"a":["1456.01","1","1.00"],"b":["1456.00","1","1.00"]}}}),
                ),
            );
        }
        append(
            &writer,
            at,
            frame(
                "kalshi",
                "ws/v2",
                "",
                json!({"type":"orderbook_snapshot","sid":1,"seq":i*2+1,"sending_ts_ms":at/1_000_000,"msg":{"market_ticker":ticker,"yes_dollars_fp":[[market["yes_bid_dollars"],market["yes_bid_size_fp"]]],"no_dollars_fp":[[market["no_bid_dollars"],market["yes_ask_size_fp"]]]}}),
            ),
        );
        if let Err(e) = issuer.advance() {
            return Err(format!(
                "{e} {:?}",
                issuer.desk().counts().decode_error_counts
            ));
        }
        let d = issuer.desk();
        let f = plan.derive(d, reference, "eth", ticker.as_bytes(), previous)?;
        let manifest = recorded_observation(d, f)?;
        let loc = archive(d, &serde_json::to_vec(&manifest).unwrap());
        previous = Some(loc.0);
        append(&writer, at + 1_000_000, manifest.record(loc));
        if i < HISTORY {
            append(
                &writer,
                at + 4 * NS,
                frame(
                    "kalshi",
                    "ws/v2",
                    "",
                    json!({"type":"orderbook_delta","sid":1,"seq":i*2+2,"sending_ts_ms":at/1_000_000+4000,"msg":{"market_ticker":ticker,"side":"yes","price_dollars":market["yes_bid_dollars"],"delta_fp":"1.00"}}),
                ),
            );
            if let Some(crossed) = through {
                let time = at + 5 * NS;
                let price = if crossed { "0.3500" } else { "0.3600" };
                append(
                    &writer,
                    time,
                    frame(
                        "kalshi",
                        "ws/v2",
                        "",
                        json!({"type":"trade","sid":2,"seq":i+1,"sending_ts_ms":time/1_000_000,"msg":{"ts_ms":time/1_000_000,"trade_id":format!("controlled-{i}"),"market_ticker":ticker,"taker_side":"no","yes_price_dollars":price,"count_fp":"1.00","is_block_trade":false}}),
                    ),
                );
            }
            append(
                &writer,
                (close + 5) * NS,
                frame(
                    "kalshi",
                    "ws/v2",
                    "",
                    json!({"type":"market_lifecycle_v2","msg":{"market_ticker":ticker,"event_type":"settled","settlement_value_dollars":"1.0000","result":"yes"}}),
                ),
            );
        }
    }
    let mut journal = ExecutionJournal::open(&dir, None, None)?;
    let cut = journal.catch_up()?;
    assert!(journal.release_trials()?.is_empty());
    let (choice, rows) = journal.select()?;
    if !armed {
        assert!(choice.is_none());
        let last = rows.last().unwrap();
        assert_eq!(last["decision"], "hold");
        assert_eq!(
            last["recommendation"]["requirements"]["principal"], "793/2000",
            "{last}"
        );
        assert!(last.get("selected").is_none());
        assert!(journal.desk().view().word().is_none());
        assert!(journal.desk().view().open_reserves().is_empty());
        drop(writer);
        let writer =
            TapeWriter::open_live(&dir, TapeConfig::unbounded()).map_err(|e| e.to_string())?;
        let mut live = ExecutionJournal::live(&dir, None, None)?;
        let issue = live.next_issue()?;
        assert_eq!(issue + 1, cut);
        let (d, live_rows) = live.select()?;
        assert!(d.is_none());
        assert_eq!(live_rows, rows);
        let at = (CLOSE - 170) * NS + 2_000_000;
        append(
            &writer,
            at,
            frame(
                "kalshi",
                "ws/v2",
                "",
                json!({"type":"orderbook_delta","sid":1,"seq":HISTORY*2+2,"sending_ts_ms":at/1_000_000,"msg":{"market_ticker":original["ticker"],"side":"yes","price_dollars":original["yes_bid_dollars"],"delta_fp":"1.00"}}),
            ),
        );
        assert_eq!(live.next_issue()?, issue);
        assert_eq!(live.desk().view().cut_u64(), cut + 1);
        let (next, changed) = live.select()?;
        assert!(next.is_none() && changed.last().unwrap().get("recommendation").is_none());
        assert_eq!(journal.catch_up()?, cut + 1);
        assert_eq!(journal.select()?.1, changed);
        assert!(live.release_trials()?.is_empty());
        writer.close("done").unwrap();
        std::fs::remove_dir_all(dir).unwrap();
        return Ok(());
    }
    let passive = through == Some(true);
    if through.is_some() {
        let alternatives = rows
            .iter()
            .rev()
            .find(|r| r.get("issue").is_some())
            .unwrap()["alternatives"]
            .as_array()
            .unwrap();
        assert_eq!(alternatives.len(), 2);
        for (i, row) in alternatives.iter().enumerate() {
            let expected = if i == 0 || passive { HISTORY } else { 0 };
            assert_eq!(row["transport"]["covered"], expected, "{row}");
            eprintln!(
                "issued {}: covered={} peak={} mass={} boundary={} rate={} refusal={}",
                row["tag"],
                row["transport"]["covered"],
                row["frontier"]["peak_cash_draw"],
                row["transport"]["completion_lower"],
                row["frontier"]["required_mass_strictly_above"],
                row["horizon"]["positive_lower"],
                row["refused"]
            );
            let slack = intake::forecast::number(
                row["frontier"]["completion_mass_slack"].as_str().unwrap(),
            )?;
            assert_eq!(slack.is_positive(), expected != 0);
            assert_eq!(
                row["frontier"]["at_evidence"]["gross_debit"],
                row["frontier"]["peak_cash_draw"]
            );
        }
    }
    let d = choice.ok_or_else(|| {
        let row = rows
            .iter()
            .rev()
            .find(|v| v.get("issue").is_some())
            .expect("controlled issuance");
        format!(
            "control refused: {:?} / {:?}",
            row.get("refused"),
            row["alternatives"][0].get("refused")
        )
    })?;
    assert!(d.admitted && d.selected.len() == 1);
    let prepared = persistence::prepare(journal.desk().view(), &d)?
        .archive_payload(&journal.desk().blob_store())?;
    let now = (CLOSE - 170) * NS + 2_000_000;
    append(&writer, now, prepared.record);
    journal.catch_up()?;
    // A reprice trigger cannot repeat this issued intervention, including
    // when no order write or WAL has arrived yet.
    let (again, report) = journal.select()?;
    assert!(
        again.is_none()
            && report
                .iter()
                .any(|r| r["refused"] == "issued menu already committed")
    );
    let mut physical = tape::store::TapeReader::open(&dir).unwrap();
    let origin = physical.read_next().unwrap().unwrap();
    let mut payload = Vec::new();
    persistence::write_canonical_payload(&d, &mut payload)?;
    let key = DecisionKey {
        seq: cut,
        cut,
        tape: sha256_bytes(&encode_envelope(&origin).unwrap()),
        sha256: sha256_bytes(&payload),
    };
    let mut cold = ExecutionJournal::open(&dir, None, None)?;
    cold.advance_prefix(cut)?;
    let verified = cold.verify_request(&key)?;
    assert_eq!(verified["certificate"], d.outcome_json()["certificate"]);
    assert!(cold.verify_request(&key).is_err());
    let manifest: Manifest = serde_json::from_value(verified["execution"].clone()).unwrap();
    let bound = journal.reservations(cut, &manifest.prefix, manifest.deadline_monotonic_ns)?;
    let orders = crate::decide::build_economic_order_submissions(&bound, 0).unwrap();
    assert_eq!(orders.len(), 1);
    let actual: Value = serde_json::from_slice(&orders[0]).unwrap();
    let (price, tif, tag) = if passive {
        ("yes_bid_dollars", "good_till_canceled", "rest")
    } else {
        ("yes_ask_dollars", "immediate_or_cancel", "take")
    };
    assert_eq!(actual["body"]["price"], original[price]);
    assert_eq!(actual["body"]["time_in_force"], tif);
    assert_eq!(verified["certificate"]["arm_tag"], tag);
    assert!(crate::decide::build_economic_order_submissions(&bound, 0).is_err());
    eprintln!(
        "cold verified cut={cut} first paid arms=0 positive={} contrast={}",
        verified["certificate"]["lower"], verified["certificate"]["relative_lower"]
    );
    // The order and liquidity evidence are derived again by the same code
    // used immediately before a real socket write. There is no venue here.
    let view = journal.desk().view();
    let capacity = intake::liquidity::admit_wire_liquidity(
        view,
        "kalshi",
        &actual["body"],
        &view.current_utc().unwrap(),
    )?;
    assert_eq!(capacity.reservation.uses.is_empty(), passive);
    let wal = writer.next_seq().0;
    let client = actual["client_order_id"].as_str().unwrap().to_owned();
    let meta = json!({"method":actual["method"],"target":actual["target"],"body":actual["body"],"liquidity":capacity.encoded()?,"economic_decision":actual["economic_decision"]});
    let intent = Record::OrderIntent {
        origin: "kalshi".into(),
        account: ACCOUNT.into(),
        client_order_id: client.clone(),
        asset: "USD".into(),
        worst_debit: actual["worst_debit"].as_str().unwrap().into(),
        worst_loss: actual["worst_loss"].as_str().unwrap().into(),
        deadline_monotonic_ns: manifest.deadline_monotonic_ns,
        payload: serde_json::to_vec(&meta).unwrap(),
    };
    append(&writer, now + 1, intent);
    journal.catch_up()?;
    let post = journal.desk().view();
    intake::admission::verify_after(post, &key, &manifest, &verified["certificate"], 0, wal)?;
    assert!(intake::admission::verify(post, &key, &manifest, &verified["certificate"], 0).is_err());
    let reserve = post
        .open_reserves()
        .get(&("kalshi".into(), ACCOUNT.into(), client.clone()))
        .ok_or("WAL lacks reserve")?;
    assert!(reserve
        .governing_term_sources
        .iter()
        .any(|s| s.source.id().code() == b"kalshi_fee_schedule_pdf"));
    let mut forged = verified["certificate"].clone();
    forged["relative_lower"] = json!("0");
    assert!(intake::admission::verify_after(post, &key, &manifest, &forged, 0, wal).is_err());
    // No acknowledgement or write receipt: neither duration nor clock expiry
    // may make that reserve available to the next decision after a restart.
    append(
        &writer,
        now + 601 * NS,
        frame(
            "kalshi",
            "ws/v2",
            "",
            json!({"type":"market_lifecycle_v2","msg":{"market_ticker":original["ticker"],"event_type":"settled","result":"yes","settlement_value_dollars":"1.0000"}}),
        ),
    );
    journal.catch_up()?;
    assert!(intake::admission::verify_after(
        journal.desk().view(),
        &key,
        &manifest,
        &verified["certificate"],
        0,
        wal
    )
    .is_err());
    let mut replay = ExecutionJournal::open(&dir, None, None)?;
    replay.catch_up()?;
    assert_eq!(replay.receipt()?, journal.receipt()?);
    let trials = replay.release_trials()?;
    assert_eq!(trials.len(), 1);
    assert!(!trials[0].success && trials[0].observed_at != u64::MAX);
    assert_eq!(replay.desk().view().open_reserves().len(), 1);
    writer.close("test").unwrap();
    std::fs::remove_dir_all(dir).unwrap();
    Ok(())
}
