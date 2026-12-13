//! Two original simultaneous markets, independently issued as well as
//! jointly. Calendar, earlier declarations and settlement are controls.
use super::*;

#[test]
fn two_constituent_receipts_bind_distinct_legs_of_one_joint_program() -> Result<(), String> {
    let dir = std::env::temp_dir().join(format!(
        "composite-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns
    ));
    let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).unwrap();
    let first = (CLOSE - PERIOD - 170) * NS;
    let transport: Value = serde_json::from_slice(&schedule()).unwrap();
    let mut plans = Vec::new();
    for (role, series, payouts) in [
        ("btc", vec!["KXBTC15M"], json!([["0"], ["1"]])),
        ("eth", vec!["KXETH15M"], json!([["0"], ["1"]])),
        (
            "joint",
            vec!["KXBTC15M", "KXETH15M"],
            json!([["0", "0"], ["1", "0"], ["0", "1"], ["1", "1"]]),
        ),
    ] {
        let claims=series.iter().map(|s|json!({"registry":"kalshi market","close_after_ns":170*NS,"terms":[{"name":["term","series"],"value":{"agreement":["kalshi series",s]}}]})).collect::<Vec<_>>();
        let orders=(0..series.len()).map(|claim|json!({"origin":"kalshi","claim":claim,"buy":true,"limit":"ask","quantity":"1","condition":"limit_ioc"})).collect::<Vec<_>>();
        let groups = (0..series.len()).map(|i| vec![vec![i]]).collect::<Vec<_>>();
        let plan = json!({"schema":3,"role":role,"first_ns":first,"period_ns":PERIOD*NS,"width_ns":5*NS,"cadence_ns":PERIOD*NS,"windows_per_period":1,"risk":"1/20","floor":"1/2","contamination":"1/20","learning_rate":0.001,"claims":claims,"payouts":payouts,"portfolio":{"estimator_sha256":vec![3u8;32],"horizon_ns":600*NS,"transport":transport["responses"]["transport"],"orders":orders,"groups":groups,"scenarios":[]}});
        let bytes = serde_json::to_vec(&plan).unwrap();
        let digest = writer.blob_store().put(&bytes).unwrap();
        plans.push((Program::parse(&bytes)?, digest));
    }
    declarations(&writer, first - 60 * NS, Some(plans[2].1));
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
    let mut journal = Journal::open(&dir, latent::Latent::new(43), None)?;
    let mut receipts = Vec::new();
    for round in 0..2 {
        let at = first + round * PERIOD * NS;
        let mut tickers = Vec::new();
        for (series, fixture) in [
            ("KXBTC15M", include_str!("../../../bin/zstar/btc_pair.json")),
            ("KXETH15M", include_str!("../../../bin/zstar/eth_leg.json")),
        ] {
            let doc: Value = serde_json::from_str(fixture).unwrap();
            let body = doc[0]["body"].as_str().unwrap();
            assert_eq!(
                tape::blob::digest_hex(&sha256_bytes(body.as_bytes())),
                doc[0]["receipt"]["sha256"]
            );
            let mut m = serde_json::from_str::<Value>(body).unwrap()["markets"][0].clone();
            if round == 0 {
                m["ticker"] = json!(format!("{series}-PREVIOUS"));
                m["event_ticker"] = json!(format!("{series}-PREV"));
                m["open_time"] = json!(time(CLOSE - 2 * PERIOD));
                m["close_time"] = json!(time(CLOSE - PERIOD));
            }
            tickers.push(m["ticker"].clone());
            append(
                &writer,
                at,
                frame(
                    "kalshi",
                    "rest/events",
                    "",
                    json!({"events":[{"event_ticker":m["event_ticker"],"series_ticker":series,"markets":[m]}]}),
                ),
            );
            let seq = round * 2 + u64::try_from(tickers.len()).unwrap();
            append(
                &writer,
                at,
                frame(
                    "kalshi",
                    "ws/v2",
                    "",
                    json!({"type":"orderbook_snapshot","sid":1,"seq":seq,"sending_ts_ms":at/1_000_000,"msg":{"market_ticker":m["ticker"],"yes_dollars_fp":[[m["yes_bid_dollars"],m["yes_bid_size_fp"]]],"no_dollars_fp":[[m["no_bid_dollars"],m["yes_ask_size_fp"]]]}}),
                ),
            );
        }
        receipts.clear();
        for (plan, _) in &plans {
            let (_, _, due) = plan.advance_rolling(&mut journal)?;
            let m = recorded_observation(journal.desk(), due.ok_or("missing observation")?)?;
            let loc = archive(journal.desk(), &serde_json::to_vec(&m).unwrap());
            receipts.push((writer.next_seq().0, loc.0));
            append(&writer, at + 1_000_000, m.record(loc));
        }
        if round == 0 {
            for ticker in tickers {
                append(
                    &writer,
                    (CLOSE - PERIOD + 5) * NS,
                    frame(
                        "kalshi",
                        "ws/v2",
                        "",
                        json!({"type":"market_lifecycle_v2","msg":{"market_ticker":ticker,"event_type":"settled","result":"yes","settlement_value_dollars":"1.0000"}}),
                    ),
                );
            }
        }
    }
    let mut execution = ExecutionJournal::open(&dir, None, None)?;
    execution.catch_up()?;
    let (winner, rows) = execution.select()?;
    assert!(winner.is_none());
    let joint = rows
        .iter()
        .find(|r| r["issue"] == receipts[2].0)
        .ok_or("missing joint comparison")?;
    let alternatives = joint["alternatives"]
        .as_array()
        .ok_or_else(|| format!("portfolio not evaluated: {}", joint["refused"]))?;
    let pair = alternatives
        .iter()
        .find(|a| {
            a["frontier"]["orders"]["instructions"]
                .as_array()
                .is_some_and(|v| v.len() == 2)
        })
        .ok_or("no two-leg allocation")?;
    let sources = &pair["sources"]["issues"];
    assert_eq!(sources.as_array().unwrap().len(), 3);
    for (i, (seq, hash)) in receipts.iter().enumerate() {
        assert_eq!(sources[i]["seq"], *seq);
        assert_eq!(sources[i]["manifest_sha256"], json!(hash));
    }
    for i in 0..2 {
        let [ticket] = sources[i]["tickets"].as_array().unwrap().as_slice() else {
            panic!("one original ticket")
        };
        assert_eq!(ticket["leg"], i);
        for field in [
            "origin",
            "listing",
            "book_seq",
            "quantity",
            "limit",
            "buy",
            "condition",
            "reduce_only",
        ] {
            assert_eq!(ticket[field], sources[2]["tickets"][i][field]);
        }
    }
    assert_ne!(
        sources[0]["tickets"][0]["book_seq"],
        sources[1]["tickets"][0]["book_seq"]
    );
    assert!(execution.release_trials()?.is_empty());
    let mut cold = ExecutionJournal::open(&dir, None, None)?;
    cold.catch_up()?;
    assert_eq!(cold.select()?.1, rows);
    writer.close("test").unwrap();
    std::fs::remove_dir_all(dir).unwrap();
    Ok(())
}
