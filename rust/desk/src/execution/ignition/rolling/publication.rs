//! Original measurement and correction. On the real close the contract is
//! already expired. Moving only the clock of the contract in a control
//! exercises the trigger without inventing a live publication advantage.
use super::*;
#[test]
fn public_frontier_publication_requires_open_claim_and_original_image() -> Result<(), String> {
    let original: Value = serde_json::from_slice(include_bytes!(
        "../../../../../reading/tests/fixtures/revision/contracts.json"
    ))
    .unwrap();
    let reports: Value = serde_json::from_slice(include_bytes!(
        "../../../../../reading/tests/fixtures/revision/reports.json"
    ))
    .unwrap();
    let at = 1_796_745_600 * NS;
    let spec = json!({"schema":3,"role":"source-observation","first_ns":at,"period_ns":600*NS,"width_ns":300*NS,"cadence_ns":600*NS,"windows_per_period":1,"risk":"1/20","floor":"1/2","learning_rate":0.001,"claims":[],"payouts":[],"group":{"unit":["asset","USD"],"buy":true,"lots":1,"condition":"limit_ioc"},"require_trigger":true,"portfolio":{"estimator_sha256":vec![4u8;32],"horizon_ns":600*NS,"orders":[],"groups":[],"scenarios":[]}});
    for (extended, native) in [(false, false), (true, false), (true, true)] {
        let mut rule = spec.clone();
        if native {
            rule["payouts"] = json!([["1"], ["0"]]);
        }
        let bytes = serde_json::to_vec(&rule).unwrap();
        let plan = Program::parse(&bytes)?;
        let dir = std::env::temp_dir().join(format!(
            "trigger-{}-{}",
            std::process::id(),
            tape::clock::now().monotonic_ns
        ));
        let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).unwrap();
        writer.blob_store().put(&bytes).unwrap();
        intake::fixture::declare(&writer, &["governing-document", "issuer_document", "kalshi"]);
        let put = |when, origin: &str, channel: &str, body: &[u8]| {
            append(
                &writer,
                when,
                Record::Frame {
                    origin: origin.into(),
                    channel: channel.into(),
                    stream_id: 1,
                    kind: 200,
                    direction: Direction::In,
                    account: String::new(),
                    payload: body.to_vec(),
                },
            )
        };
        let mut markets = original["markets"].as_array().unwrap().clone();
        for m in &mut markets {
            m.as_object_mut().unwrap().retain(|name, _| {
                matches!(
                    name.as_str(),
                    "ticker"
                        | "event_ticker"
                        | "market_type"
                        | "rules_primary"
                        | "rules_secondary"
                        | "notional_value_dollars"
                        | "floor_strike"
                        | "cap_strike"
                        | "strike_type"
                        | "settlement_bounds_type"
                        | "latest_expiration_time"
                        | "close_time"
                )
            });
            if extended {
                m["close_time"] = json!("2026-12-08T19:00:00Z");
            }
        }
        put(
            at - NS,
            "issuer_document",
            "https://weather.com/kalshi/api/climate/primary?date=2026-12-04",
            include_bytes!("../../../../../reading/tests/fixtures/2026-12-04.json"),
        );
        let url = "https://assets.kalshi.com/contract_terms/GLOBALTEMPERATURE.pdf";
        put(
            at - NS,
            "issuer_document",
            url,
            include_bytes!("../../../../../reading/tests/fixtures/temperature.pdf"),
        );
        put(at-NS,"kalshi","rest/series",&serde_json::to_vec(&json!({"series":[{"ticker":original["event"]["series_ticker"],"contract_terms_url":url}]})).unwrap());
        put(
            at - NS,
            "kalshi",
            "rest/events",
            &serde_json::to_vec(&json!({"events":[original["event"]]})).unwrap(),
        );
        put(
            at - NS,
            "kalshi",
            "rest/markets",
            &serde_json::to_vec(&json!({"markets":markets})).unwrap(),
        );
        {
            let mut unlicensed = crate::Desk::open_view_only(&dir).map_err(|e| e.to_string())?;
            unlicensed.catch_up().map_err(|e| e.to_string())?;
            let view = unlicensed.view();
            let listing = view.resolved_listings().next().ok_or("missing test listing")?;
            assert!(view.public_spec(&listing)?.is_none());
            assert!(crate::economic::shadow::settlement(view, &listing).is_err());
        }
        for f in crate::economic::shadow::settlement_frames("kalshi") {
            put(at - NS, &f.origin, &f.channel, &f.payload);
        }
        let report = |i: usize, t| {
            let r = &reports[i];
            let body = r["text"].as_str().unwrap().as_bytes();
            assert_eq!(tape::blob::digest_hex(&sha256_bytes(body)), r["digest"]);
            put(t, "issuer_document", r["url"].as_str().unwrap(), body);
        };
        report(0, at - NS);
        report(1, at);
        let mut journal = Journal::open(&dir, latent::Latent::new(43), None)?;
        journal.catch_up()?;
        let read = plan.inspect_rolling(journal.desk().view())?;
        if !extended {
            assert!(read["refused"].is_string());
        } else {
            assert_eq!(read["ordinary_grades"], json!([0]), "{read}");
            let (_, _, due) = plan.advance_rolling(&mut journal)?;
            let manifest = recorded_observation(journal.desk(), due.ok_or("no projected issue")?)?;
            // The primary climate record follows the three declarations at the head of the tape.
            assert!(manifest.evidence_seqs.contains(&3));
            assert_eq!(manifest.domain.claims().count(), 1);
            assert!(manifest
                .observation
                .as_ref()
                .unwrap()
                .menu
                .as_ref()
                .unwrap()
                .orders
                .is_empty());
            plan.recheck_publication(journal.desk().view(), &manifest)?;
            let seq = writer.next_seq().0;
            let loc = archive(journal.desk(), &serde_json::to_vec(&manifest).unwrap());
            append(&writer, at + 1, manifest.record(loc));
            journal.catch_up()?;
            let check = journal.at_economic_cut(
                journal.tape_identity(),
                manifest.cut,
                seq,
                &manifest.domain,
            );
            let checked = check?;
            assert_eq!(checked.survivors.len(), 1);
            assert_eq!(checked.survivors[0].settled_stakes, 0);
            let menu = manifest.observation.as_ref().unwrap().menu.as_ref().unwrap();
            assert_eq!(menu.residual_grade, (!native).then_some(1));
            // Controlled receipt order, not a trading timestamp.
            report(2, at + NS);
            journal.catch_up()?;
            assert!(plan
                .recheck_publication(journal.desk().view(), &manifest)
                .is_err());
        }
        writer.close("test").unwrap();
        std::fs::remove_dir_all(&dir).unwrap();
    }
    Ok(())
}
