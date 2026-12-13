use super::*;
use serde_json::json;
use tape::{
    clock::Stamp,
    record::{Direction, Record},
    retention::StorageClass,
    store::{TapeConfig, TapeWriter},
};

#[test]
fn a_recorded_spot_declaration_binds_assets_without_a_payout_column() -> Result<(), String> {
    use crate::economic::valuation::Frontier;
    use intake::forecast::PublicOrder;
    use tape::record::{Envelope, Seq};
    let mut fold = intake::Fold::new();
    let mut put = |origin, channel, payload| -> Result<(), String> {
        let seq = fold.view().cut_u64();
        let outcome = fold.take(&Envelope {
            seq: Seq(seq),
            stamp: Stamp {
                wall_ns: 1_797_135_000_000_000_000 + seq,
                monotonic_ns: seq,
            },
            record: Record::Frame {
                origin,
                channel,
                payload,
                stream_id: 1,
                kind: 200,
                direction: Direction::In,
                account: String::new(),
            },
        });
        if let Some(error) = outcome.decode_error {
            return Err(error.to_string());
        }
        Ok(())
    };
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows");
    for frame in intake::provenance::load_source_bundle(&root.join("sources"))
        .unwrap()
        .frames
    {
        put(frame.origin, frame.channel, frame.payload)?;
    }
    let raw =
        std::fs::read(root.join("evidence/fixtures/coinbase/rest_product_spot.json")).unwrap();
    let frame: serde_json::Value = serde_json::from_slice(&raw).unwrap();
    assert_eq!(
        frame["channel"],
        "api.coinbase.com/api/v3/brokerage/market/products/{product_id}"
    );
    put(
        frame["origin"].as_str().unwrap().into(),
        "rest/product".into(),
        serde_json::to_vec(&frame["payload"]).unwrap(),
    )?;
    let frontier = Frontier::at(fold.view())?;
    let (key, terms) = frontier
        .exchanges
        .iter()
        .find(|(k, _)| k.1 == b"BTC-USD")
        .ok_or_else(|| format!("missing asset exchange: {:?}", frontier.exchange_errors))?;
    let delivery = terms.public(key);
    assert_eq!(delivery.base.1, b"BTC");
    assert_eq!(delivery.quote.1, b"USD");
    assert_eq!(delivery.book.as_ref().unwrap().1, b"BTC-USD");
    assert!(delivery.lot_size()?.to_q() == number("0.00000001")?);
    assert!(!delivery.sources.is_empty());
    let domain = NativeDomain {
        factors: vec![],
        rows: vec![vec![]],
    };
    let order = PublicOrder {
        claim: 0,
        origin: delivery.origin.clone(),
        buy: true,
        quantity: delivery.lot.clone(),
        limit: delivery.tick.clone(),
        book_seq: fold.view().cut_u64(),
    };
    let menu = PublicMenu {
        deliveries: vec![delivery],
        orders: vec![order],
        alternatives: vec![vec![0]],
        refusals: vec![],
        residual_grade: None,
    };
    let portfolio: Portfolio = serde_json::from_value(json!({
        "estimator_sha256":vec![3u8;32],"horizon_ns":600_000_000_000u64,
        "orders":[],"groups":[],"scenarios":[]
    }))
    .unwrap();
    let design = portfolio
        .realize_roster(&menu, &domain, "limit_ioc")?
        .ok_or("missing delivery response")?;
    // A genuine declaration alone supplies neither an order book nor a fill.
    let (receipts, unavailable) = design.bind_books(fold.view(), &domain)?;
    assert!(receipts.is_empty());
    assert_eq!(unavailable.len(), 1);
    assert!(domain.claims().next().is_none());
    Ok(())
}

const NS: u64 = 1_000_000_000;

fn schedule_plan(first: u64) -> serde_json::Value {
    json!({
        "schema":4,"role":"public","first_ns":first,"period_ns":10*NS,
        "width_ns":10*NS,"cadence_ns":10*NS,"windows_per_period":1,
        "risk":"1/20","floor":"1/2","contamination":"1/20","learning_rate":0.001,
        "claims":[],"payouts":[],
        "group":{"unit":["asset","USD"],"buy":true,"lots":1,"condition":"limit_ioc","native":true,"sweep":true},
        "portfolio":{"estimator_sha256":vec![3u8;32],"horizon_ns":600*NS,"orders":[],"groups":[],"scenarios":[]}
    })
}

fn schedule(first: u64) -> Result<(Program, std::path::PathBuf, TapeWriter), String> {
    schedule_with_plan(schedule_plan(first))
}

fn schedule_with_plan(
    plan: serde_json::Value,
) -> Result<(Program, std::path::PathBuf, TapeWriter), String> {
    let bytes = serde_json::to_vec(&plan).unwrap();
    let program = Program::parse(&bytes)?;
    let dir = std::env::temp_dir().join(format!(
        "windows-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns
    ));
    let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).unwrap();
    writer.blob_store().put(&bytes).unwrap();
    Ok((program, dir, writer))
}

fn append(writer: &TapeWriter, wall_ns: u64, origin: &str, channel: &str, payload: Vec<u8>) -> u64 {
    let stamp = Stamp {
        wall_ns,
        monotonic_ns: writer.next_seq().0,
    };
    let frame = Record::Frame {
        origin: origin.into(),
        channel: channel.into(),
        stream_id: 1,
        kind: 200,
        direction: Direction::In,
        account: String::new(),
        payload,
    };
    assert_eq!(
        writer
            .append_batch_stamped(vec![(stamp, frame, StorageClass::Permanent)])
            .unwrap(),
        1
    );
    writer.next_seq().0
}

fn weather(writer: &TapeWriter, wall_ns: u64) {
    append(
        writer,
        wall_ns,
        "issuer_document",
        "https://weather.com/kalshi/api/climate/primary?date=2026-12-04",
        include_bytes!("../../../../../reading/tests/fixtures/2026-12-04.json").to_vec(),
    );
}

#[test]
fn standalone_delivery_replays_without_settlement_evidence() -> Result<(), String> {
    use crate::settlement::journal::{recorded_observation, Issuer};
    use crate::settlement::score::Score;
    use intake::provenance::{load_scoped_bundle, DOCUMENT_ORIGIN};

    let first = 1_796_961_337_917_580_000;
    let eth: Vec<serde_json::Value> =
        serde_json::from_str(include_str!("../../../bin/zstar/eth_leg.json")).unwrap();
    let mixed = eth[0]["receipt"]["recorded"].as_u64().unwrap();
    let mut plan = schedule_plan(first);
    plan["windows_per_period"] = json!(2);
    plan["period_ns"] = json!(mixed - first);
    plan["rank_drift"] = json!("1");
    let (program, dir, writer) = schedule_with_plan(plan)?;
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows");
    for f in load_scoped_bundle(&root.join("sources"), |_| false)
        .unwrap()
        .frames
    {
        if f.origin == "coinbase" || f.origin == "kalshi" || f.origin == DOCUMENT_ORIGIN {
            append(&writer, first - NS, &f.origin, &f.channel, f.payload);
        }
    }
    let product: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../../../../rows/evidence/fixtures/coinbase/rest_product_spot.json"
    ))
    .unwrap();
    append(
        &writer,
        first - NS,
        "coinbase",
        "rest/product",
        serde_json::to_vec(&product["payload"]).unwrap(),
    );
    let book = append(
        &writer,
        first,
        "coinbase",
        "ws/advanced",
        include_bytes!(
            "../../../../../../rows/evidence/fixtures/coinbase/ws_l2_snapshot_spot.json"
        )
        .to_vec(),
    ) - 1;
    // A manual request cannot use an unbounded deadline for an empty product.
    let mut issuer = Issuer::open(&dir, latent::Latent::new(43), None)?;
    issuer.advance()?;
    let request = program.derive(
        issuer.desk(),
        program.identity,
        "public:0",
        b"BTC-USD",
        None,
    )?;
    assert_eq!(
        issuer.submit_observation(request, u64::MAX).unwrap_err(),
        "requested close mismatch"
    );
    drop(issuer);
    let mut journal = Journal::open(&dir, latent::Latent::new(43), None)?;
    for at in [first, first + 10 * NS, mixed] {
        if at == mixed {
            quoted_market(&writer, at, 1, "KXETH15M", &eth_response(0));
        } else if at > first {
            weather(&writer, at);
        }
        let (_, trained, due) = program.advance_rolling(&mut journal)?;
        assert_eq!(trained, 0);
        let Some(forecast) = due else {
            return Err(program.inspect_rolling(journal.desk().view())?.to_string());
        };
        let m = recorded_observation(journal.desk(), forecast)?;
        assert_eq!(m.calibration.as_ref().unwrap().risk, "1/80");
        let obs = m.observation.as_ref().unwrap();
        assert_eq!(obs.before_ns, at + 10 * NS);
        let menu = obs.menu.as_ref().unwrap();
        assert_eq!(menu.deliveries.len(), 1);
        assert!(menu.residual_grade.is_none());
        assert!(!menu.alternatives.is_empty());
        let claims = m.domain.claims().count();
        if at == mixed {
            assert_eq!(claims, 1);
            assert!(m.close_wall_ns > obs.before_ns);
            assert!(menu.orders.iter().any(|o| o.claim == 0));
        } else {
            assert!(m.domain.factors.is_empty());
            assert_eq!(m.domain.rows, [Vec::<usize>::new()]);
            assert_eq!(m.probabilities, ["1"]);
            assert_eq!(m.close_wall_ns, obs.before_ns);
        }
        assert!(menu
            .orders
            .iter()
            .any(|o| o.claim == claims && o.book_seq == book));
        let encoded = serde_json::to_vec(&m).unwrap();
        let digest = writer.blob_store().put(&encoded).unwrap();
        let stamp = Stamp {
            wall_ns: at + 1,
            monotonic_ns: writer.next_seq().0,
        };
        let record = m.record((digest, u64::try_from(encoded.len()).unwrap()));
        writer
            .append_batch_stamped(vec![(stamp, record, StorageClass::Permanent)])
            .unwrap();
        journal.catch_up()?;
    }

    let mut cold = Journal::audit(&dir, None)?;
    cold.catch_up()?;
    for replay in [&journal, &cold] {
        assert_eq!(replay.entries().len(), 3);
        for entry in replay.entries() {
            assert!(entry.grades().is_none());
            assert!(entry.scoring_grade()?.is_none());
            assert!(entry.revealed(u64::MAX)?.release.is_none());
        }
        let issue = replay.binding(2)?;
        let role = &issue.manifest.observation.as_ref().unwrap().role;
        let (trials, receipts) =
            program.rank_trials(replay.desk(), role, Some(issue.manifest_sha256))?;
        assert_eq!(trials, 0);
        assert!(receipts.is_empty());
        for i in [1, 2] {
            let issue = replay.binding(i)?;
            let checked = replay.at_economic_cut(
                replay.tape_identity(),
                issue.manifest.cut,
                issue.seq,
                &issue.manifest.domain,
            )?;
            assert_eq!(checked.survivors.len(), 1);
            let law = &checked.survivors[0];
            assert_eq!(law.settled_stakes, 0);
            assert!(law.pending_stake.is_zero());
            assert!(law.wealth == Q::one());
        }
    }
    // Only the ETH payout supplies a rank trial and a learning receipt.
    let release = append(
        &writer,
        eth[1]["receipt"]["recorded"].as_u64().unwrap(),
        "kalshi",
        "rest/markets",
        eth_response(1),
    ) - 1;
    assert_eq!(journal.train_through_tail(0.001)?, 1);
    assert_eq!(journal.learn(0.001)?, 0);
    cold.catch_up()?;
    for replay in [&journal, &cold] {
        for entry in &replay.entries()[..2] {
            assert!(entry.grades().is_none());
            assert!(Score::joint(&entry.forecast, &[], 8).is_err());
        }
        let settled = &replay.entries()[2];
        let grade = settled.grades().unwrap();
        assert!(grade == vec![Q::one()]);
        Score::joint(&settled.forecast, &grade, 8)?;
        let issue = replay.binding(2)?;
        let role = &issue.manifest.observation.as_ref().unwrap().role;
        assert_eq!(
            program.rank_trials(replay.desk(), role, Some(issue.manifest_sha256))?,
            (1, BTreeSet::from([release]))
        );
    }
    writer.close("test").unwrap();
    std::fs::remove_dir_all(dir).unwrap();
    Ok(())
}

#[test]
fn empty_prefix_retries_and_only_observed_empty_windows_survive_restart() -> Result<(), String> {
    let first = 1_796_745_600 * NS;
    let (program, dir, writer) = schedule(first)?;
    let record = |s| weather(&writer, first + s * NS);
    record(0);
    let mut journal = Journal::open(&dir, latent::Latent::new(43), None)?;
    assert!(program.advance_rolling(&mut journal)?.2.is_none());
    record(9);
    assert!(program.advance_rolling(&mut journal)?.2.is_none());
    assert!(journal.empty_windows(program.identity.0).next().is_none());
    record(10);
    assert!(program.advance_rolling(&mut journal)?.2.is_none());
    assert_eq!(
        journal
            .empty_windows(program.identity.0)
            .collect::<Vec<_>>(),
        vec![(0, 1, 2)]
    );
    let mut cold = Journal::audit(&dir, None)?;
    assert_eq!(program.reconcile_rolling(&mut cold)?, first + 20 * NS);
    assert!(cold.entries().is_empty());
    record(30);
    assert!(
        matches!(program.advance_rolling(&mut journal),Err(e) if e=="missed native rolling issue 2")
    );
    assert_eq!(program.reconcile_rolling(&mut cold)?, first + 30 * NS);
    let mut restarted = Journal::audit(&dir, None)?;
    assert_eq!(program.reconcile_rolling(&mut restarted)?, first + 30 * NS);
    for check in [&journal, &cold, &restarted] {
        assert_eq!(
            check.empty_windows(program.identity.0).collect::<Vec<_>>(),
            vec![(0, 1, 2), (1, 3, 3)]
        );
        assert!(check.entries().is_empty());
    }
    std::fs::remove_dir_all(dir).unwrap();
    Ok(())
}

#[test]
fn an_unreadable_member_cannot_discharge_a_missing_receipt() -> Result<(), String> {
    unreadable_member(false)?;
    unreadable_member(true)
}

fn unreadable_member(declared: bool) -> Result<(), String> {
    let first = 1_797_135_000 * NS;
    let (program, dir, writer) = schedule(first)?;
    if declared {
        // Supply the actual exchange terms while withholding their cited
        // documents. This reaches the discovery error before cash binding.
        append(
            &writer,
            first - NS,
            "coinbase",
            "venue/terms",
            include_bytes!("../../../../../../rows/sources/coinbase.json").to_vec(),
        );
    }
    weather(&writer, first);
    let mut live = Journal::open(&dir, latent::Latent::new(43), None)?;
    assert!(program.advance_rolling(&mut live)?.2.is_none());
    let frame: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../../../../rows/evidence/fixtures/coinbase/rest_product_spot.json"
    ))
    .unwrap();
    let cut = append(
        &writer,
        first + NS,
        frame["origin"].as_str().unwrap(),
        "rest/product",
        serde_json::to_vec(&frame["payload"]).unwrap(),
    );
    assert!(program.advance_rolling(&mut live)?.2.is_none());
    let frontier = crate::economic::valuation::Frontier::at(live.desk().view())?;
    assert_eq!(frontier.exchange_errors.len(), usize::from(declared));
    let report = program.inspect_rolling(live.desk().view())?;
    assert_eq!(report["census"]["refused"], 1, "{report}");
    let reason = report["candidates"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["stage"] == "membership")
        .and_then(|row| row["refused"].as_str())
        .unwrap();
    if declared {
        assert_eq!(frontier.exchange_errors.values().next().unwrap(), reason);
    } else {
        assert_eq!(reason, "no declared close");
    }
    let expected = format!("unresolved native rolling window 0 at cut {cut}: {reason}");
    weather(&writer, first + 10 * NS);
    assert!(matches!(program.advance_rolling(&mut live), Err(e) if e == expected));
    let mut cold = Journal::audit(&dir, None)?;
    assert_eq!(program.reconcile_rolling(&mut cold), Err(expected));
    for check in [&live, &cold] {
        assert!(check.empty_windows(program.identity.0).next().is_none());
        assert!(check.entries().is_empty());
    }
    std::fs::remove_dir_all(dir).unwrap();
    Ok(())
}

fn eth_response(index: usize) -> Vec<u8> {
    recorded_response(include_str!("../../../bin/zstar/eth_leg.json"), index)
}

fn recorded_response(fixture: &str, index: usize) -> Vec<u8> {
    let rows: Vec<serde_json::Value> = serde_json::from_str(fixture).unwrap();
    let bytes = rows[index]["body"].as_str().unwrap().as_bytes();
    assert_eq!(
        tape::blob::digest_hex(&sha256_bytes(bytes)),
        rows[index]["receipt"]["sha256"]
    );
    bytes.to_vec()
}

fn quoted_market(writer: &TapeWriter, wall_ns: u64, sequence: usize, series: &str, raw: &[u8]) {
    let body: serde_json::Value = serde_json::from_slice(raw).unwrap();
    let market = &body["markets"][0];
    let record = |channel, data| {
        append(
            writer,
            wall_ns,
            "kalshi",
            channel,
            serde_json::to_vec(&data).unwrap(),
        );
    };
    record(
        "rest/series",
        json!({
            "series":{"ticker":series,"fee_type":"quadratic","fee_multiplier":1}
        }),
    );
    record(
        "rest/events",
        json!({"events":[{
            "event_ticker":market["event_ticker"],"series_ticker":series,"markets":[market]
        }]}),
    );
    record(
        "ws/v2",
        json!({
            "type":"orderbook_snapshot","sid":1,"seq":sequence,"sending_ts_ms":wall_ns/1_000_000,
            "msg":{"market_ticker":market["ticker"],
                "yes_dollars_fp":[[market["yes_bid_dollars"],market["yes_bid_size_fp"]]],
                "no_dollars_fp":[[market["no_bid_dollars"],market["yes_ask_size_fp"]]]}
        }),
    );
}

#[test]
fn inspection_prices_each_signed_cohort_at_its_own_market() -> Result<(), String> {
    let first = (1_797_046_200 - 170) * NS;
    let (_, dir, writer) = schedule(first)?;
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    for f in intake::provenance::load_source_bundle(&root)
        .unwrap()
        .frames
    {
        append(&writer, first - NS, &f.origin, &f.channel, f.payload);
    }
    for (i, (series, raw)) in [
        ("KXETH15M", eth_response(0)),
        (
            "KXBTC15M",
            recorded_response(include_str!("../../../bin/zstar/btc_pair.json"), 0),
        ),
    ]
    .into_iter()
    .enumerate()
    {
        quoted_market(&writer, first, i + 1, series, &raw);
    }
    let mut journal = Journal::audit(&dir, None)?;
    journal.catch_up()?;
    let view = journal.desk().view();
    let mut plan = schedule_plan(first);
    plan["portfolio"]["transport"] = json!({
        "arrival_ns":2*NS, "write_ns":NS, "issuer_clock_error_ns":1_000_000,
        "max_age_ns":2*NS, "drift":"1", "late_or_rejected":"1",
        "displacement":"1", "unpaid_at_horizon":"1", "paid_drift":"1",
        "opportunity_cost":"1/8"
    });
    for (schema, count) in [(3, 2), (4, 1)] {
        plan["schema"] = json!(schema);
        let program = Program::parse(&serde_json::to_vec(&plan).unwrap())?;
        let report = program.inspect_rolling(view)?;
        let cohorts = report["cohorts"].as_array().ok_or("missing cohorts")?;
        assert_eq!(cohorts.len(), count, "{report}");
        let mut markets = BTreeSet::new();
        for (slot, row) in cohorts.iter().enumerate() {
            assert_eq!(row["slot"], slot);
            let surface = &row["break_even"];
            assert_eq!(surface["cut"], view.cut_u64(), "{row}");
            assert_eq!(surface["recovery_ns"], 600 * NS);
            assert_eq!(surface["displacement"], "1/8");
            assert_eq!(surface["registered_displacement"], true);
            assert!(markets.insert(
                serde_json::from_value::<[u8; 32]>(surface["market_sha256"].clone()).unwrap()
            ));
            for (coverage, values) in [("tickets", "orders"), ("seeds", "seeds")] {
                let cells = surface[values]
                    .as_array()
                    .ok_or("missing break-even cells")?;
                assert!(!cells.is_empty());
                assert_eq!(row[coverage], cells.len());
            }
        }
    }
    std::fs::remove_dir_all(dir).unwrap();
    Ok(())
}

#[test]
fn retired_claim_reuses_one_verified_exclusion_through_adjacent_windows() -> Result<(), String> {
    let first = 1_797_046_300 * NS;
    let (program, dir, writer) = schedule(first)?;
    append(&writer, first, "kalshi", "rest/markets", eth_response(1));
    let frame: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../../../../rows/evidence/fixtures/coinbase/ws_market_trades_update.json"
    ))
    .unwrap();
    let data = serde_json::to_vec(&frame["payload"]).unwrap();
    for s in 1..=30 {
        append(
            &writer,
            first + s * NS,
            "coinbase",
            "ws/market",
            data.clone(),
        );
    }
    let mut live = Journal::open(&dir, latent::Latent::new(43), None)?;
    assert!(program.advance_rolling(&mut live)?.2.is_none());
    assert_eq!(live.desk().view().resolved_listings().len(), 1);
    let mut cold = Journal::audit(&dir, None)?;
    cold.catch_up()?;
    let Source::Rolling(schedule) = &program.source else {
        unreachable!()
    };
    let group = schedule.group.as_ref().unwrap();
    let mut inspected = Vec::new();
    for index in 0..3 {
        let window = schedule.window(index)?;
        let gap = cold.verify_empty(program.identity.0, index, window, |view| {
            inspected.push(view.cut_u64());
            group.presence(schedule, view, window.1)
        })?;
        assert_eq!(gap, Gap::Empty);
    }
    assert_eq!(inspected, [1]);
    assert_eq!(program.reconcile_rolling(&mut cold)?, first + 40 * NS);
    for check in [&live, &cold] {
        assert_eq!(
            check.empty_windows(program.identity.0).collect::<Vec<_>>(),
            vec![(0, 1, 10), (1, 11, 20), (2, 21, 30)]
        );
        assert!(check.entries().is_empty());
    }
    std::fs::remove_dir_all(dir).unwrap();
    Ok(())
}

#[test]
fn a_withdrawal_cannot_hide_the_first_qualifying_cut() -> Result<(), String> {
    let first = (1_797_046_200 - 170) * NS;
    let (program, dir, writer) = schedule(first)?;
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    for f in intake::provenance::load_source_bundle(&root)
        .unwrap()
        .frames
    {
        append(&writer, first - NS, &f.origin, &f.channel, f.payload);
    }
    append(
        &writer,
        first - NS,
        "kalshi",
        "rest/series",
        serde_json::to_vec(&json!({
            "series":{"ticker":"KXETH15M","fee_type":"quadratic","fee_multiplier":1}
        }))
        .unwrap(),
    );
    let open: serde_json::Value = serde_json::from_slice(&eth_response(0)).unwrap();
    let market = &open["markets"][0];
    weather(&writer, first);
    let start = writer.next_seq().0;
    let mut live = Journal::open(&dir, latent::Latent::new(43), None)?;
    assert!(program.advance_rolling(&mut live)?.2.is_none());
    weather(&writer, first + 10 * NS);
    assert!(program.advance_rolling(&mut live)?.2.is_none());
    // The raw receipt clock regresses. The running view clock still
    // places this listing in window 1, after the verified empty window.
    let cut = append(
        &writer,
        first + 9 * NS,
        "kalshi",
        "rest/events",
        serde_json::to_vec(&json!({"events":[{
            "event_ticker":market["event_ticker"],"series_ticker":"KXETH15M","markets":[market]
        }]}))
        .unwrap(),
    );
    let (observed, _, due) = program.advance_rolling(&mut live)?;
    assert_eq!(cut, observed);
    assert!(
        due.is_some(),
        "{}",
        program.inspect_rolling(live.desk().view())?
    );
    // Suppress submission, then retire the opportunity using the original
    // final determination. Both transitions precede the next deadline.
    append(
        &writer,
        first + 11 * NS,
        "kalshi",
        "rest/markets",
        eth_response(1),
    );
    assert!(program.advance_rolling(&mut live)?.2.is_none());
    weather(&writer, first + 20 * NS);
    let expected = format!("missed native rolling issue 1 at cut {cut}");
    assert!(matches!(program.advance_rolling(&mut live), Err(e) if e == expected));
    let mut cold = Journal::audit(&dir, None)?;
    assert_eq!(program.reconcile_rolling(&mut cold)?, first + 20 * NS);
    let Source::Rolling(schedule) = &program.source else {
        unreachable!()
    };
    assert_eq!(program.calendar(&mut cold, schedule)?.missed_at, Some(cut));
    for check in [&live, &cold] {
        assert_eq!(
            check.empty_windows(program.identity.0).collect::<Vec<_>>(),
            vec![(0, start, start)]
        );
        assert!(check.entries().is_empty());
    }
    std::fs::remove_dir_all(dir).unwrap();
    Ok(())
}
