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
    first_order(None, true, false)
}

#[test]
fn unarmed_recommendation_reacts_to_price_without_a_new_issue() -> Result<(), String> {
    first_order(None, false, false)
}

/// Same book and same basket menu. Depth at the ask supports only the
/// immediate order. A sell at our bid does not prove queue consumption;
/// sufficient sell volume strictly through it changes the winning order.
#[test]
fn execution_evidence_follows_the_order_through_custody() -> Result<(), String> {
    first_order(Some(false), true, false)?;
    first_order(Some(true), true, false)
}

#[test]
fn explicit_refusal_returns_zero_exposure_but_never_a_success() -> Result<(), String> {
    first_order(None, true, true)
}
fn first_order(through: Option<bool>, armed: bool, refused: bool) -> Result<(), String> {
    exercise(through, armed, refused, false)
}

#[test]
fn registered_same_treatment_does_not_require_or_invent_an_initial_fill() -> Result<(), String> {
    exercise(None, true, true, true)
}

const COMPARISON_ACCOUNT: &str = "comparison-pool";

fn balance(account: &str, amount: &str) -> Record {
    frame(
        "polymarket-us",
        "rest/balances",
        account,
        json!({"balances":[{"currency":"USD","currentBalance":amount,"buyingPower":amount}]}),
    )
}

// The second keeper contributes to holding cash but carries no order leg.
fn comparison_pool(writer: &TapeWriter, at: u64) {
    let account = COMPARISON_ACCOUNT;
    append(writer, at, balance(account, "1.00"));
    let deposit = json!({
        "type":"ACTIVITY_TYPE_ACCOUNT_DEPOSIT",
        "accountBalanceChange":{"transactionId":"control-deposit","amount":{"value":"1.00"},
            "status":"ACCOUNT_BALANCE_CHANGE_STATUS_COMPLETED","updateTime":"2026-12-01T00:00:00Z"}
    });
    for (kind, data) in [("positions", json!({})), ("activities", json!([deposit]))] {
        let path = format!("/v1/portfolio/{kind}");
        let channel = format!("rest/{kind}");
        let request = json!({
            "schema":1,"origin":"polymarket-us","channel":channel,"base_path":path,
            "target":format!("{path}?limit=100"),"cursor":null,"cursor_param":"cursor",
            "limit":100,"walk_id":format!("control-{kind}"),"page":1
        });
        let mut outbound = frame("capture", "history/request", account, request);
        if let Record::Frame { direction, .. } = &mut outbound {
            *direction = Direction::Out;
        }
        append(writer, at, outbound);
        let response = json!({(kind):data,"eof":true,"nextCursor":""});
        append(writer, at, frame("polymarket-us", &channel, account, response));
    }
    let environment = json!({
        "schema":1,"origin":"polymarket-us","account":account,"host":"api.polymarket.us",
        "authenticated":true,"tls_verified":true,"channel":"rest/balances"
    });
    append(writer, at, frame("capture", "session/environment", account, environment));
}

fn deliver(desk: &mut crate::Desk, record: Record) -> u64 {
    let seq = tape::record::Seq(desk.view().cut_u64());
    let last = desk.view().last_stamp().unwrap();
    let stamp = Stamp {
        wall_ns: last.wall_ns + 1,
        monotonic_ns: last.monotonic_ns + 1,
    };
    let receipt = desk.step_live(&Envelope { seq, stamp, record }).unwrap();
    assert!(receipt.decode_error.is_none(), "{:?}", receipt.decode_error);
    seq.0
}

fn check_delayed_decision(
    dir: &Path,
    decision: &Record,
    key: &DecisionKey,
    manifest: &Manifest,
    certificate: &Value,
    intent: &Record,
) -> Result<(), String> {
    use intake::admission::{check_choice, funding_basis, verify, verify_after};
    let mut delayed = key.clone();
    delayed.seq += 1;
    let changed = Err("funding comparison changed since valuation".to_owned());
    for account in ["uncovered", COMPARISON_ACCOUNT] {
        let mut fork = crate::Desk::open_view_only(dir).unwrap();
        assert_eq!(fork.catch_up_limit(key.cut).unwrap(), key.cut);
        let asset = fork.view().word().unwrap().bound_asset.clone();
        assert_eq!(funding_basis(fork.view(), &asset)?.len(), 2);
        check_choice(fork.view(), manifest, certificate)?;
        let mut altered = certificate.clone();
        altered["funding_basis_sha256"] = json!(vec![0u8; 32]);
        assert_eq!(check_choice(fork.view(), manifest, &altered), changed);

        deliver(&mut fork, balance(account, "2.00"));
        let basis = funding_basis(fork.view(), &asset)?;
        assert!(basis.iter().any(|pool| pool.account == ACCOUNT));
        let lost_pool = account == COMPARISON_ACCOUNT;
        assert_eq!(basis.len(), if lost_pool { 1 } else { 2 });
        assert_eq!(deliver(&mut fork, decision.clone()), delayed.seq);
        assert_eq!(
            verify(fork.view(), key, manifest, certificate, 0).unwrap_err(),
            "missing or superseded decision receipt"
        );
        let before = verify(fork.view(), &delayed, manifest, certificate, 0);

        // Custody reserves liquidity after the physical receipt, using the
        // unchanged order and book at the actual submission cut.
        let mut request = intent.clone();
        let Record::OrderIntent { origin, payload, .. } = &mut request else {
            unreachable!()
        };
        let mut meta: Value = serde_json::from_slice(payload).unwrap();
        let view = fork.view();
        let depth = intake::liquidity::admit_wire_liquidity(
            view,
            origin,
            &meta["body"],
            &view.current_utc().unwrap(),
        )?;
        meta["liquidity"] = depth.encoded()?;
        meta["economic_decision"]["decision"] = json!(delayed);
        meta["economic_decision"]["basket"] = json!(manifest.basket_id(&delayed)?);
        *payload = serde_json::to_vec(&meta).unwrap();
        let wal = deliver(&mut fork, request);
        let after = verify_after(fork.view(), &delayed, manifest, certificate, 0, wal);
        let expected = if lost_pool { changed.clone() } else { Ok(()) };
        assert_eq!([before, after], [expected.clone(), expected], "{account}");
    }
    Ok(())
}

// Fork the approved prefix in memory. Keep the original decision, book, wire
// and fee IDs while changing one published rate at a time before the WAL.
fn check_fee_revision(
    dir: &Path,
    key: &DecisionKey,
    manifest: &Manifest,
    certificate: &Value,
    intent: &Record,
) -> Result<(), String> {
    use intake::admission::{verify, verify_after};
    assert_eq!(
        certificate["sources"]["issues"][0]["tickets"][0]["condition"],
        "limit_ioc"
    );
    let terms: Value =
        serde_json::from_str(include_str!("../../../../rows/sources/kalshi.json")).unwrap();
    let declared = |id: &str| {
        terms["terms"]
            .as_array()
            .unwrap()
            .iter()
            .find(|t| t["id"] == id)
            .unwrap()
            .clone()
    };
    let revision = |id: &str| {
        let mut term = declared(id);
        if id == "kalshi.maker_fee_quadratic" {
            assert_eq!(term["rule"]["formula"], "zero");
            term["rule"] = declared("kalshi.maker_fee_quadratic_maker")["rule"].clone();
        } else {
            let factor = &mut term["rule"]["rate"]["factor"];
            assert!(factor.is_string() && *factor != "0.08");
            *factor = json!("0.08");
        }
        frame(
            "kalshi",
            "venue/terms",
            "",
            json!({
                "schema_version": terms["schema_version"],
                "origin": terms["origin"],
                "terms": [term]
            }),
        )
    };
    let ids = certificate["term_ids"][0].as_array().unwrap();
    for (fee, required) in [
        ("kalshi.maker_fee_quadratic_combo", false),
        ("kalshi.maker_fee_quadratic", false),
        ("kalshi.taker_fee_quadratic", true),
    ] {
        assert_eq!(ids.contains(&json!(fee)), required, "{fee}");
        let mut fork = crate::Desk::open_view_only(dir).unwrap();
        fork.catch_up().unwrap();
        verify(fork.view(), key, manifest, certificate, 0)?;
        deliver(&mut fork, revision(fee));
        let expected = if required {
            Err(format!("missing or changed funding term kalshi/{fee}"))
        } else {
            Ok(())
        };
        assert_eq!(
            verify(fork.view(), key, manifest, certificate, 0),
            expected,
            "{fee}"
        );
        let wal = deliver(&mut fork, intent.clone());
        assert_eq!(
            verify_after(fork.view(), key, manifest, certificate, 0, wal),
            expected,
            "{fee}"
        );
    }
    Ok(())
}

fn exercise(through: Option<bool>, armed: bool, refused: bool, direct: bool) -> Result<(), String> {
    let dir = std::env::temp_dir().join(format!(
        "desk-first-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns
    ));
    let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).unwrap();
    let mut raw = schedule();
    if direct {
        let mut program: Value = serde_json::from_slice(&raw).unwrap();
        program["responses"]["transport"]["paid_drift"] = json!("1");
        raw = serde_json::to_vec(&program).unwrap();
    }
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
    if direct {
        comparison_pool(&writer, (CLOSE - (HISTORY + 1) * PERIOD) * NS);
    }
    let mut issuer = Issuer::open(&dir, latent::Latent::new(43), None)?;
    let reference = archive(issuer.desk(), &raw);
    let fixture: Value = serde_json::from_str(include_str!("../bin/zstar/eth_leg.json")).unwrap();
    let doc: Value = serde_json::from_str(fixture[0]["body"].as_str().unwrap()).unwrap();
    let original = &doc["markets"][0];
    // A distinct prospective observation can cite a ticket without
    // granting a fill law, a second unit of depth or a second trial.
    let mut component: Value = serde_json::from_slice(&raw).unwrap();
    component["operator"] = json!("separate constituent observation");
    component["start_s"] = json!(CLOSE - 2 * PERIOD);
    component["responses"]["transport"] = Value::Null;
    let bytes = serde_json::to_vec(&component).unwrap();
    let constituent = Program::parse(&bytes)?;
    let registered = archive(issuer.desk(), &bytes);
    let mut prior = None;
    let mut issue = |issuer: &mut Issuer, i: u64, previous| -> Result<_,String> {
        let close = (CLOSE - HISTORY * PERIOD) + i * PERIOD;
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
        if refused && (HISTORY - 1..=HISTORY).contains(&i) {
            let d = issuer.desk();
            let forecast = constituent.derive(d, registered, "eth", ticker.as_bytes(), prior)?;
            let m = recorded_observation(d, forecast)?;
            let loc = archive(d, &serde_json::to_vec(&m).unwrap());
            append(&writer, at + 500_000, m.record(loc));
            prior = Some(loc.0);
            issuer.advance()?;
        }
        let d = issuer.desk();
        let f = plan.derive(d, reference, "eth", ticker.as_bytes(), previous)?;
        let manifest = recorded_observation(d, f)?;
        let loc = archive(d, &serde_json::to_vec(&manifest).unwrap());
        append(&writer, at + 1_000_000, manifest.record(loc));
        Ok((at, ticker.to_owned(), close, manifest.domain, Some(loc.0)))
    };
    let mut previous = None;
    let mut issued_domain = None;
    for i in 0..=HISTORY {
        let (at, ticker, close, domain, digest) = issue(&mut issuer, i, previous)?;
        if i == HISTORY { issued_domain = Some(domain); }
        previous = digest;
        if i < HISTORY {
            append(
                &writer,
                at + 4 * NS,
                frame(
                    "kalshi",
                    "ws/v2",
                    "",
                    json!({"type":"orderbook_delta","sid":1,"seq":i*2+2,"sending_ts_ms":at/1_000_000+4000,"msg":{"market_ticker":ticker,"side":"yes","price_dollars":original["yes_bid_dollars"],"delta_fp":"1.00"}}),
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
    let result = live::commit(&mut journal, &dir, choice.as_ref(), false, false)?;
    let public = live::policy(None, None, cut, &rows, &result);
    assert!(public["evaluations"].as_u64().is_some_and(|n| n > 0));
    let current=rows.iter().rev().find(|r|r["keeper"].is_object()).ok_or("no active funding status")?;
    let pools = 1 + usize::from(direct);
    assert_eq!(current["keeper"]["pools"], pools);
    assert_eq!(current["keeper"]["eligible"], pools);
    assert_eq!(current["keeper"]["production"], pools);
    if direct {
        let t = &current["alternatives"][0]["transport"];
        assert_eq!(t["paid"]["n"], 0);
        assert_eq!(t["paid"]["completion_lower"], "0");
        assert_eq!(t["paid"]["pinned_before_issue"], true);
        assert_eq!(t["completion_lower"], t["public_completion_lower"]);
        assert_eq!(t["sparse"]["hits"], HISTORY);
    }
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
        let issue = live.next_decision()?.0.ok_or("missing live issue")?;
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
        assert_eq!(live.next_decision()?, (Some(issue), None));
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
            let paths = &row["horizon"]["cash_paths"];
            assert_eq!(paths["hold"], 0);
            let actual = paths["paths"][1].as_array().ok_or("missing spendable paths")?;
            assert!(actual.iter().all(|p|p["seconds"]=="600"));
            assert!(actual.iter().any(|p|p["complete"]==true && p["released_quantities"]==json!(["1"])));
            assert!(actual.iter().any(|p|p["complete"]==false && p["released_quantities"].is_null()));
            let diagnosis = &row["diagnosis"];
            assert_eq!(intake::forecast::number(diagnosis["public_slack"].as_str().ok_or("missing strict evidence gap")?)?.is_positive(), expected!=0);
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
    crate::economic::policy::choice::check_recorded_bounds(&d, &issued_domain.ok_or("missing domain")?)?;
    let selection = &rows.last().ok_or("missing funded comparison")?["choice"];
    let rate = |key: &str| {
        intake::forecast::number(selection[key].as_str().ok_or("missing bound")?)
    };
    let winner = &d.activation.as_ref().ok_or("missing activation")?.identified;
    // This menu has only fixed actions. Its guaranteed rate must satisfy
    // both absolute growth and the paired improvement over holding.
    let lower = winner.bound.positive_lower.min(&winner.bound.relative_lower);
    let upper = winner.upper.min(&winner.relative_upper);
    assert!(selection["successor_root"].is_null());
    assert!(rate("funded_first_command_floor")? == lower);
    assert!(rate("lower")? == lower);
    assert!(rate("seconds")? == winner.bound.elapsed);
    assert!(rate("upper")? == upper.max(&rate("competing_upper")?));
    assert!(rate("regret_upper")?.is_zero());
    assert!(!winner.relative_upper.sub(&winner.bound.relative_lower).is_negative());
    assert!(selection["admitted_programs"] == if passive { 2 } else { 1 });
    let prepared = persistence::prepare(journal.desk().view(), &d)?
        .archive_payload(&journal.desk().blob_store())?;
    let now = (CLOSE - 170) * NS + 2_000_000;
    append(&writer, now, prepared.record.clone());
    journal.catch_up()?;
    // A reprice trigger cannot repeat this issued intervention, including
    // when no order write or WAL has arrived yet.
    let (again, report) = journal.select()?;
    assert!(
        again.is_none()
            && report
                .iter()
                .flat_map(|r| r["alternatives"].as_array().into_iter().flatten())
                .any(|r| r["refused"] == "issued ticket already committed")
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
    let sources=&verified["certificate"]["sources"]["issues"];
    assert_eq!(sources.as_array().unwrap().len(), 1+usize::from(refused));
    if refused {
        assert_eq!(sources[0]["seq"],cut-2);
        assert_eq!(sources[1]["seq"],cut-1);
        assert_ne!(sources[0]["manifest_sha256"],sources[1]["manifest_sha256"]);
        assert_eq!(sources[0]["tickets"],sources[1]["tickets"]);
        assert_eq!(journal.release_trials()?.len(),1);
        assert_eq!(journal.receipt()?["decisions"][0]["sources"]["issues"], *sources);
    }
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
    assert_eq!(verified["certificate"]["sources"]["arm_tag"], tag);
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
    // A delayed pre-send refusal can straddle another decision. Without
    // custody coverage the uncertain leg is still a shared liability.
    let mut interrupted = DecisionAudit::new(&dir, None, None);
    let stale = ("kalshi".into(), ACCOUNT.into(), client.clone());
    interrupted.leg_by_client.insert(stale.clone(), (cut, 0));
    interrupted.invalidated.insert(stale);
    assert!(interrupted.blocked(view, wal + 1));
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
    if refused {
        check_fee_revision(&dir, &key, &manifest, &verified["certificate"], &intent)?;
    }
    if direct {
        check_delayed_decision(
            &dir,
            &prepared.record,
            &key,
            &manifest,
            &verified["certificate"],
            &intent,
        )?;
    }
    append(&writer, now + 1, intent);
    journal.catch_up()?;
    let post = journal.desk().view();
    assert!(interrupted.blocked(post, cut));
    assert!(!interrupted.blocked(post, wal + 1));
    intake::admission::verify_after(post, &key, &manifest, &verified["certificate"], 0, wal)?;
    assert!(intake::admission::verify(post, &key, &manifest, &verified["certificate"], 0).is_err());
    if refused {
        for change in ["seq","manifest_sha256","before_ns","tickets","condition","reduce_only","omitted","reordered"] {
            let mut bad = verified["certificate"].clone();
            let refs = &mut bad["sources"]["issues"];
            match change {
                "seq" => refs[0]["seq"] = json!(cut),
                "manifest_sha256" => refs[0]["manifest_sha256"] = sources[1]["manifest_sha256"].clone(),
                "before_ns" => refs[0]["before_ns"] = json!(now),
                "tickets" => refs[0]["tickets"][0]["quantity"] = json!("2"),
                "condition" => refs[0]["tickets"][0]["condition"] = json!("limit_gtc"),
                "reduce_only" => refs[0]["tickets"][0]["reduce_only"] = json!(true),
                "omitted" => *refs = json!([sources[1]]),
                "reordered" => refs.as_array_mut().unwrap().swap(0,1),
                _ => unreachable!(),
            }
            let rejected = |roster: &Manifest, reason: &str| {
                for check in [
                    intake::admission::verify(cold.desk().view(), &key, roster, &bad, 0),
                    intake::admission::verify_after(post, &key, roster, &bad, 0, wal),
                ] {
                    assert_eq!(check.unwrap_err(), reason, "{change}");
                }
            };
            rejected(&manifest, "unbound whole-action citation");
            if matches!(change, "condition" | "reduce_only") {
                // Recompute the prefix so this reaches the independent check
                // that the supporting ticket agrees with the joint order.
                let c: intake::admission::Certificate = serde_json::from_value(bad.clone()).unwrap();
                let mut rebound = manifest.clone();
                rebound.prefix = c.sources.prefix(Some(c.run_seq), Some(c.word_seq), cut)?;
                rejected(&rebound, "unbound constituent instruction");
            }
        }
    }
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
    if refused {
        // No current window. The old decision has an open WAL reservation,
        // not a fill, even though the transport and forecast leases elapsed.
        append(&writer, now + 60 * NS, frame("kraken", "rest/ticker", "",
            json!({"error":[],"result":{"XETHZUSD":{"a":["1456.01","1","1.00"],"b":["1456.00","1","1.00"]}}})));
        journal.catch_up()?;
        assert_eq!(journal.receipt()?["continuation"]["open_intents"], json!([wal]));
        append(&writer,now+61*NS,Record::OrderOutcome{
            client_order_id:client.clone(),origin:"kalshi".into(),account:ACCOUNT.into(),
            status:tape::record::DispatchStatus::PreSendRefused,detail:"withdrawn before socket".into(),
        });
        let after = journal.catch_up()?;
        let (next, rows) = journal.select()?;
        assert!(next.is_none());
        let hold = rows.last().ok_or("missing continuation hold")?;
        assert_eq!(hold["refused"], "no current forecast window");
        assert_eq!(hold["funding_seq"], after - 1);
        let path = &hold["continuation"];
        assert_eq!(path["predecessor"]["seq"], cut);
        let instruction = &path["instructions"][0];
        assert_eq!(instruction["decision"], path["predecessor"]);
        assert_eq!(instruction["leg"], 0);
        assert_eq!(instruction["cut"], after);
        assert_eq!(instruction["reports"], json!([wal, after - 1]));
        assert_eq!(path["open_intents"], json!([]));
        assert_eq!(path["events"][1][1][0]["intent"]["decision_leg"], json!([cut, 0]));
        assert_eq!(path["events"][1][1][0]["outcome"], "pre_send_refused");
        assert_eq!(journal.release_trials()?[0].observed_at, u64::MAX);
        let mut cold = ExecutionJournal::open(&dir, None, None)?;
        cold.catch_up()?;
        assert_eq!(cold.select()?.1, rows);
    }
    // Without affirmative refusal, neither duration nor clock expiry
    // makes that reserve available to the next decision after a restart.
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
    if direct {
        let t = &current["alternatives"][0]["transport"];
        assert_eq!(json!(trials[0].treatment), t["paid"]["treatment"]);
        assert_eq!(json!(trials[0].arm), t["paid"]["arm"]);
    }
    assert!(!trials[0].success && trials[0].observed_at != u64::MAX);
    assert_eq!(replay.desk().view().open_reserves().len(),usize::from(!refused));
    let result=replay.receipt()?;
    if refused {
        assert_eq!(result["realized_paths"][0]["quantities"],json!(["0"]));
        assert_eq!(result["realized_paths"][0]["unexposed_legs"],json!([0]));
        assert_eq!(result["realized_paths"][0]["net"],"0");
        // A fresh prospective comparison must commit the predecessor's
        // actual WAL and release, and never resubmit its expired issue.
        issue(&mut issuer, HISTORY + 1, previous)?;
        let successor_cut = journal.catch_up()?;
        let (next, rows) = journal.select()?;
        let path = &rows.last().ok_or("no successor")?["continuation"];
        assert_eq!(path["predecessor"]["seq"], cut);
        assert_eq!(path["events"][0][0], wal);
        let next = next.ok_or_else(|| format!("fresh decision refused: {:?}",rows.iter().rev().take(2).collect::<Vec<_>>()))?;
        assert_eq!(next.input_identity["sources"]["issues"][0]["seq"], successor_cut - 1);
        assert_eq!(next.input_identity["continuation_sha256"], json!(persistence::input_identity_digest(path)?));
        let mut forged = next.clone();
        forged.input_identity["continuation_sha256"] = json!([0]);
        let prepared = persistence::prepare(journal.desk().view(), &next)?;
        assert_ne!(persistence::canonical_payload(&forged)?, persistence::canonical_payload(&next)?);
        append(&writer, (CLOSE + PERIOD - 170)*NS + 2_000_000, prepared.record);
        journal.catch_up()?;
        replay.catch_up()?;
        assert_eq!(journal.receipt()?, replay.receipt()?);
        assert_eq!(journal.receipt()?["continuation"]["predecessor"]["seq"], successor_cut);
        assert!(journal.select()?.0.is_none());
        // Once a fresh comparison has won, its lease can still expire
        // before the first WAL. Keep the same consumer and custody history.
        let expired = next.activation.as_ref().unwrap().manifest.deadline_monotonic_ns;
        append(&writer, expired, frame("kraken", "rest/ticker", "",
            json!({"error":[],"result":{"XETHZUSD":{"a":["1456.01","1","1.00"],"b":["1456.00","1","1.00"]}}})));
        let after_expiry = journal.catch_up()?;
        let outcome = journal.dispatch(successor_cut)?;
        assert_eq!(outcome["decision"], "reprice");
        assert_eq!(outcome["durable_intents"], 0);
        assert_eq!(outcome["observed_through"], after_expiry);
        assert!(journal.dispatch(successor_cut).is_err());
        assert!(journal.select()?.0.is_none());
        replay.catch_up()?;
        assert_eq!(journal.receipt()?, replay.receipt()?);
    } else {assert_eq!(result["realized_paths"],json!([]));}
    writer.close("test").unwrap();
    std::fs::remove_dir_all(dir).unwrap();
    Ok(())
}
