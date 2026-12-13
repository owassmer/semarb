//! Original simultaneous Kalshi quotes. Controlled preceding expiry, clocks,
//! sequenced depth and balance. No implied keeper trade or calibrated edge.
use super::*;
use crate::settlement::journal::Journal;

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
        let (_, _, due) = plan.advance_rolling(&mut learner)?;
        let m = recorded_observation(learner.desk(), due.ok_or("missing due portfolio")?)?;
        assert_eq!(m.calibration.as_ref().unwrap().previous, prior);
        assert_eq!(m.domain.claims().count(), 2);
        if i == 2 {
            assert!(m.model_training_cut > 0);
            let mut cold = open()?;
            let (_, trained, due) = plan.advance_rolling(&mut cold)?;
            assert_eq!(trained, 2);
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
                assert_eq!(trained, 2 * j);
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
