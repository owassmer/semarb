//! Original simultaneous Kalshi quotes. Controlled preceding expiry, clocks,
//! sequenced depth and balance. No implied keeper trade or calibrated edge.
use super::*;
use crate::settlement::journal::Journal;
mod publication;
mod composite;

#[test]
fn public_frontier_first_issue_replays_without_prior_stakes() -> Result<(), String> {
    let dir = std::env::temp_dir().join(format!(
        "public-group-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns
    ));
    let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).unwrap();
    let first = (CLOSE - 170) * NS;
    let plan = json!({"schema":3,"role":"unseeded","first_ns":first,"period_ns":PERIOD*NS,"width_ns":5*NS,"cadence_ns":20*NS,"windows_per_period":2,"risk":"1/20","floor":"1/2","contamination":"1/20","learning_rate":0.001,"claims":[],"payouts":[],"group":{"unit":["asset","USD"],"buy":true,"lots":1,"condition":"limit_ioc"},"portfolio":{"estimator_sha256":vec![3u8;32],"horizon_ns":600*NS,"orders":[],"groups":[],"scenarios":[]}});
    let bytes = serde_json::to_vec(&plan).unwrap();
    let program = Program::parse(&bytes)?;
    declarations(&writer, first - 60 * NS, None);
    writer.blob_store().put(&bytes).unwrap();
    let mut data = Vec::new();
    for (series, fixture) in [
        ("KXBTC15M", include_str!("../../bin/zstar/btc_pair.json")),
        ("KXETH15M", include_str!("../../bin/zstar/eth_leg.json")),
    ] {
        let a: Value = serde_json::from_str(fixture).unwrap();
        let raw = a[0]["body"].as_str().unwrap();
        assert_eq!(
            tape::blob::digest_hex(&sha256_bytes(raw.as_bytes())),
            a[0]["receipt"]["sha256"]
        );
        let doc: Value = serde_json::from_str(raw).unwrap();
        let m = doc["markets"][0].clone();
        append(
            &writer,
            first - NS,
            frame(
                "kalshi",
                "rest/series",
                "",
                json!({"series":{"ticker":series,"fee_type":"quadratic","fee_multiplier":1}}),
            ),
        );
        append(
            &writer,
            first - NS,
            frame(
                "kalshi",
                "rest/events",
                "",
                json!({"events":[{"event_ticker":m["event_ticker"],"series_ticker":series,"markets":[m]}]}),
            ),
        );
        data.push(m);
    }
    append(
        &writer,
        first,
        frame(
            "kalshi",
            "rest/series",
            "",
            json!({"series":{"ticker":"KXETH15M","fee_type":"quadratic","fee_multiplier":1}}),
        ),
    );
    let mut journal = Journal::open(&dir, latent::Latent::new(43), None)?;
    for j in 0..2 {
        let at = first + j * 20 * NS;
        if j > 0 {
            for (i, m) in data.iter().enumerate() {
                append(
                    &writer,
                    at,
                    frame(
                        "kalshi",
                        "ws/v2",
                        "",
                        json!({"type":"orderbook_snapshot","sid":1,"seq":i+1,"sending_ts_ms":at/1_000_000,"msg":{"market_ticker":m["ticker"],"yes_dollars_fp":[[m["yes_bid_dollars"],m["yes_bid_size_fp"]]],"no_dollars_fp":[[m["no_bid_dollars"],m["yes_ask_size_fp"]]]}}),
                    ),
                );
            }
        }
        let (_, _, due) = program.advance_rolling(&mut journal)?;
        let forecast = due.ok_or("missing group issue")?;
        let report = program.inspect_rolling(journal.desk().view())?;
        assert_eq!(report["census"]["eligible"], 2);
        assert_eq!(report["census"]["refused"], 0);
        if j == 0 {
            assert_eq!(
                report["census"]["by_stage_and_reason"]["offer"]
                    ["no authoritative depth at registered quantity"],
                2
            );
        }
        let m = recorded_observation(journal.desk(), forecast)?;
        let menu = m.observation.as_ref().unwrap().menu.as_ref().unwrap();
        assert_eq!(m.domain.claims().count(), 2);
        assert_eq!(
            menu.orders.len(),
            if j == 0 { 0 } else { 2 },
            "{:?}",
            menu.refusals
        );
        if j == 1 {
            assert_eq!(menu.alternatives.len(), 3);
            crate::settlement::response::check_roster_evidence(
                &plan["portfolio"], journal.desk().view(), &m.domain, menu, "limit_ioc",
            )?;
            let mut bad = m.clone();
            bad.observation
                .as_mut()
                .unwrap()
                .menu
                .as_mut()
                .unwrap()
                .orders[0]
                .book_seq = m.cut;
            assert!(bad.validate(tape::record::Seq(m.cut), at).is_err());
            let mut bad = m.clone();
            bad.observation
                .as_mut()
                .unwrap()
                .menu
                .as_mut()
                .unwrap()
                .alternatives[0] = vec![0, 0];
            assert!(bad.validate(tape::record::Seq(m.cut), at).is_err());
            assert_eq!(m.domain, journal.binding(0)?.manifest.domain);
            let mut forged = program.derive(
                journal.desk(),
                (sha256_bytes(&bytes), u64::try_from(bytes.len()).unwrap()),
                "unseeded",
                m.domain.claims().next().unwrap().id().code(),
                Some(journal.binding(0)?.manifest_sha256),
            )?;
            forged.observation.menu.as_mut().unwrap().orders[0].quantity = "999".into();
            assert!(recorded_observation(journal.desk(), forged).is_err());
        }
        let loc = archive(journal.desk(), &serde_json::to_vec(&m).unwrap());
        append(&writer, at + 1_000_000, m.record(loc));
        journal.catch_up()?;
        let mut current = ExecutionJournal::open(&dir, None, None)?;
        current.catch_up()?;
        let (choice, rows) = current.select()?;
        let issue = journal.binding(usize::try_from(j).unwrap())?;
        let result = live::commit(&mut current, &dir, choice.as_ref(), false, false)?;
        let status = live::policy(Some(issue.seq), None, current.desk().view().cut_u64(), &rows, &result);
        assert_eq!(status["evaluations"], 0);
        let checked = journal.at_economic_cut(journal.tape_identity(),m.cut,issue.seq,&m.domain)?;
        assert_eq!(checked.survivors.len(), 1);
        assert_eq!(checked.survivors[0].settled_stakes, 0);
        let r = &rows[usize::try_from(j).unwrap()];
        assert_eq!(r["public_population"]["settled_stakes"], json!([0]), "{r}");
        assert_eq!(r["public_population"]["residual_grade"], json!(menu.residual_grade));
        if j == 0 {
            assert_eq!(r["refused"], "settlement forecast only: no executable public roster");
        }
        if j == 1 {
            assert_eq!(r["break_even"]["cash_families"]["units"][0]["nonpositive_even_at_full_recovery"], true,
                "{} / {} / {}",r["refused"], r["break_even"]["cash_families"], r["break_even"]["requires"]);
            assert_eq!(
                r["alternatives"].as_array().map(Vec::len),
                Some(3),
                "{} / {}",
                r["refused"],
                r["conditional"]
            );
        }
        assert!(choice.is_none());
    }
    for (j, m) in data.iter().enumerate() {
        append(
            &writer,
            (CLOSE + 1) * NS + u64::try_from(j).unwrap(),
            frame(
                "kalshi",
                "ws/v2",
                "",
                json!({"type":"market_lifecycle_v2","msg":{"market_ticker":m["ticker"],"event_type":"settled","result":if j==0{"yes"}else{"no"},"settlement_value_dollars":if j==0{"1.0000"}else{"0.0000"}}}),
            ),
        );
    }
    journal.catch_up()?;
    let e = &journal.entries()[0];
    assert_ne!(
        e.resolved[0].as_ref().unwrap().1.is_zero(),
        e.resolved[1].as_ref().unwrap().1.is_zero()
    );
    assert!(e.grades().unwrap().iter().any(exact::num::Q::is_positive));
    assert!(e
        .scoring_grade()
        .expect("validated score")
        .unwrap()
        .iter()
        .all(exact::num::Q::is_zero));
    assert_eq!(journal.learn(0.001)?, 0);
    writer.close("test").unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    Ok(())
}

#[test]
fn rolling_native_portfolio_reprices_learns_and_restarts() -> Result<(), String> {
    let dir = std::env::temp_dir().join(format!(
        "rolling-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns
    ));
    let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).unwrap();
    let first = (CLOSE - PERIOD - 170) * NS;
    let selectors=["KXBTC15M","KXETH15M"].map(|key|json!({"registry":"kalshi market","close_after_ns":170*NS,"terms":[{"name":["term","series"],"value":{"agreement":["kalshi series",key]}}]}));
    let base: Value = serde_json::from_slice(&schedule()).unwrap();
    let orders=[0,1].map(|claim|json!({"origin":"kalshi","claim":claim,"buy":true,"limit":"ask","quantity":"1","condition":"limit_ioc"}));
    let mut raw = json!({"schema":3,"role":"paired","first_ns":first,"period_ns":PERIOD*NS,"width_ns":5*NS,"cadence_ns":20*NS,"windows_per_period":2,"risk":"1/20","floor":"1/2","contamination":"1/20","learning_rate":0.001,"claims":selectors,"payouts":[["0","0"],["1","0"],["0","1"],["1","1"]],"portfolio":{"estimator_sha256":vec![3u8;32],"horizon_ns":600*NS,"transport":base["responses"]["transport"],"orders":orders,"groups":[[[0]],[[1]]],"scenarios":[]}});
    let bytes = serde_json::to_vec(&raw).unwrap();
    let plan = Program::parse(&bytes)?;
    raw["portfolio"]["groups"][1][0][0] = json!(0);
    assert!(Program::parse(&serde_json::to_vec(&raw).unwrap()).is_err());
    declarations(&writer, first - 60 * NS, Some(sha256_bytes(&bytes)));
    append(
        &writer,
        first - 50 * NS,
        frame(
            "kalshi",
            "rest/series",
            "",
            json!({"series":{"ticker":"KXBTC15M","fee_type":"quadratic","fee_multiplier":1}}),
        ),
    );
    writer.blob_store().put(&bytes).unwrap();
    let open = || Journal::open(&dir, latent::Latent::new(43), None);
    let mut learner = open()?;
    let mut seq = 0;
    let mut prior = None;
    for i in 0..3 {
        let at = first + (i / 2 * PERIOD + i % 2 * 20) * NS;
        let mut tickers = Vec::new();
        let mut events = Vec::new();
        let mut books = Vec::new();
        for (series, fixture) in [
            ("KXBTC15M", include_str!("../../bin/zstar/btc_pair.json")),
            ("KXETH15M", include_str!("../../bin/zstar/eth_leg.json")),
        ] {
            let a: Value = serde_json::from_str(fixture).unwrap();
            let b = a[0]["body"].as_str().unwrap();
            assert_eq!(
                tape::blob::digest_hex(&sha256_bytes(b.as_bytes())),
                a[0]["receipt"]["sha256"]
            );
            let doc: Value = serde_json::from_str(b).unwrap();
            let mut m = doc["markets"][0].clone();
            if i < 2 {
                m["ticker"] = json!(format!("{series}-PREVIOUS"));
                m["event_ticker"] = json!(format!("{series}-PREV"));
                m["open_time"] = json!(time(CLOSE - 2 * PERIOD));
                m["close_time"] = json!(time(CLOSE - PERIOD));
            }
            tickers.push(m["ticker"].clone());
            events.push(
                json!({"event_ticker":m["event_ticker"],"series_ticker":series,"markets":[m]}),
            );
            // Repricing must not select only expiries with active depth.
            // First window has no authoritative book; second has only BTC.
            if i == 0 || (i == 1 && series == "KXETH15M") {
                continue;
            }
            seq += 1;
            books.push(json!({"type":"orderbook_snapshot","sid":1,"seq":seq,"sending_ts_ms":at/1_000_000,"msg":{"market_ticker":m["ticker"],"yes_dollars_fp":[[m["yes_bid_dollars"],m["yes_bid_size_fp"]]],"no_dollars_fp":[[m["no_bid_dollars"],m["yes_ask_size_fp"]]]}}));
        }
        if i != 1 {
            append(
                &writer,
                at - NS,
                frame("kalshi", "rest/events", "", json!({"events":events})),
            );
        }
        for b in books {
            append(&writer, at, frame("kalshi", "ws/v2", "", b));
        }
        if i == 0 {
            append(
                &writer,
                at,
                frame(
                    "kalshi",
                    "rest/series",
                    "",
                    json!({"series":{"ticker":"KXBTC15M","fee_type":"quadratic","fee_multiplier":1}}),
                ),
            );
        }
        let (_, _, due) = plan.advance_rolling(&mut learner)?;
        let forecast = due.ok_or("missing due portfolio")?;
        assert_eq!(forecast.evidence.len(), usize::try_from(i).unwrap());
        let readiness = plan.inspect_rolling(learner.desk().view())?;
        let missing = readiness["unavailable"]
            .as_array()
            .ok_or("missing arm refusals")?;
        assert_eq!(missing.len(), [4, 2, 0][usize::try_from(i).unwrap()]);
        let m = recorded_observation(learner.desk(), forecast)?;
        // Stop immediately before the WAL send and compare the original
        // issuer bytes against the independent program reconstruction.
        let mut offered = None;
        let result = learner.rolling(&plan)?.publish(|deadline, digest| {
            offered = Some((deadline, digest));
            Err("control before WAL".into())
        });
        assert!(matches!(result, Err(e) if e == "control before WAL"));
        assert_eq!(offered, Some((
            m.observation.as_ref().unwrap().before_ns,
            tape::blob::sha256_bytes(&serde_json::to_vec(&m).unwrap()),
        )));
        assert_eq!(m.calibration.as_ref().unwrap().previous, prior);
        assert_eq!(m.domain.claims().count(), 2);
        if i == 2 {
            assert!(m.model_training_cut > 0);
            let (trials, records) = plan.rank_trials(learner.desk(), "paired", prior)?;
            assert_eq!((trials, records.len()), (1, 2));
            assert!(records.iter().all(|s| *s < m.cut));
            assert!(plan.rank_trials(learner.desk(), "paired:1", prior).is_err());
            let mut cold = open()?;
            let (_, trained, due) = plan.advance_rolling(&mut cold)?;
            // One update per settlement receipt across all issue contexts.
            assert_eq!(trained, tickers.len());
            assert_eq!(
                m,
                recorded_observation(cold.desk(), due.ok_or("missing replay")?)?
            );
        }
        let loc = archive(learner.desk(), &serde_json::to_vec(&m).unwrap());
        prior = Some(loc.0);
        append(&writer, at + 1_000_000, m.record(loc));
        assert!(plan.advance_rolling(&mut learner)?.2.is_none());
        if i == 1 {
            for (j, ticker) in tickers.iter().enumerate() {
                append(
                    &writer,
                    (CLOSE - PERIOD + 5) * NS + u64::try_from(j).unwrap(),
                    frame(
                        "kalshi",
                        "ws/v2",
                        "",
                        json!({"type":"market_lifecycle_v2","msg":{"market_ticker":ticker,"event_type":"settled","result":"yes","settlement_value_dollars":"1.0000"}}),
                    ),
                );
                let (_, trained, next) = plan.advance_rolling(&mut learner)?;
                assert_eq!(trained, 1);
                assert_eq!(learner.learn(0.001)?, 0);
                assert_eq!(
                    plan.rank_trials(learner.desk(), "paired", prior)?.0,
                    u64::try_from(j).unwrap()
                );
                assert!(next.is_none());
            }
        }
    }
    let mut execution = ExecutionJournal::open(&dir, None, None)?;
    execution.catch_up()?;
    let (selected, report) = execution.select()?;
    let row = &report[2];
    let alternatives = row["alternatives"]
        .as_array()
        .ok_or_else(|| format!("no native comparison: {}", row["refused"]))?;
    assert_eq!(alternatives.len(), 3, "{}", row["conditional"]);
    for (a, n) in alternatives.iter().zip([1, 1, 2]) {
        assert_eq!(
            a["frontier"]["orders"]["instructions"]
                .as_array()
                .unwrap()
                .len(),
            n
        );
    }
    assert!(selected.is_none());
    assert_eq!(report.last().unwrap()["decision"], "hold");
    // Deliberately omit the fourth window. Never refill a missing observation.
    append(
        &writer,
        first + (PERIOD + 30) * NS,
        frame(
            "kalshi",
            "rest/series",
            "",
            json!({"series":{"ticker":"KXETH15M","fee_type":"quadratic","fee_multiplier":1}}),
        ),
    );
    assert!(
        matches!(plan.advance_rolling(&mut learner),Err(s) if s==format!("missed rolling issue 3 ending {}",first+(PERIOD+25)*NS))
    );
    writer.close("test").unwrap();
    std::fs::remove_dir_all(dir).unwrap();
    Ok(())
}
