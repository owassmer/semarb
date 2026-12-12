//! Actual archived issuer declarations through tape, intake and view. An
//! inactive implication cannot become a losing award or a release instant.
use desk::Desk;
use exact::{
    name::{Agreement, Scoped},
    num::Q,
};
use reading::{
    corpus::{Corpus, Rulebook},
    formula::{Bindings, Clock},
    governing,
    quantity::quantity,
};
use tape::{
    record::{Direction, Record},
    store::{TapeConfig, TapeWriter},
};

#[test]
fn conditional_graph_at_the_desk_cut() {
    let tmp = std::env::temp_dir().join(format!(
        "governing-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns
    ));
    let writer = TapeWriter::open(&tmp, TapeConfig::unbounded()).expect("tape");
    writer
        .append(Record::Frame {
            stream_id: 1,
            origin: "kalshi".to_owned(),
            channel: "rest/markets".to_owned(),
            account: String::new(),
            direction: Direction::In,
            kind: 200,
            payload: include_bytes!("../../reading/tests/fixtures/kalshi_settled_markets.json")
                .to_vec(),
        })
        .expect("record");
    let mut desk = Desk::open_view_only(&tmp).expect("desk");
    desk.catch_up().expect("replay");
    let corpus = Corpus::from_view(desk.view());
    let id = Agreement::of(Scoped::of(b"kalshi market", b"KXETHD-26DEC0822-T1854.99"));
    let book = Rulebook::listing(desk.view(), &id).expect("public claim");
    let scope = book.close(&corpus);
    assert!(
        governing::at(&book, &scope).is_err(),
        "no reference closure in a lone GET"
    );
    let graph = governing::conditional(&book, &scope).expect("cited implication");
    assert_eq!(graph.ports().len(), 1);
    let name = graph
        .ports()
        .into_iter()
        .next()
        .expect("measurement")
        .to_owned();
    for flow in &graph.flows {
        assert!(matches!(flow.key.due, Clock::Event(_)));
        for p in &flow.evidence {
            assert!(!scope
                .bytes_at(p.original())
                .expect("same version")
                .is_empty());
        }
    }
    let at = |x: &str| {
        graph
            .evaluate(&Bindings::from([(
                name.clone(),
                quantity(x).expect("price"),
            )]))
            .expect("projection")
    };
    assert!(at("1413.34").is_empty());
    assert!(at("1854.99").is_empty());
    let above = at("1855");
    assert_eq!(above.len(), 1);
    let (key, amount) = above.first_key_value().expect("affirmative");
    assert!(*amount == Q::one());
    assert_eq!(key.asset.1, b"USD");
    assert!(graph.evaluate(&Bindings::new()).is_err());
    // The actual economic compiler carries the graph through the owned
    // solve without using it as a restriction on the native problem.
    let view = desk.view();
    let input =
        desk::economic::compile_view(view, &corpus, &view.current_utc().expect("timestamp"));
    let snapshot = std::sync::Arc::clone(&input.public_valuation);
    let decision = desk::economic::decide_input_owned(input);
    assert!(std::sync::Arc::ptr_eq(
        &snapshot,
        &decision.public_valuation
    ));
    let k = view::scoped_key(id.id());
    assert!(snapshot.inquiry(&k).is_some());
    assert!(snapshot.filed().get(&k).is_none());
    let bind = |x: &str| Bindings::from([(name.clone(), quantity(x).expect("price"))]);
    let reprice = |x: &str| {
        decision
            .public_valuation
            .reprice(decision.cut, [name.as_str()], &bind(x))
            .expect("projection")
    };
    let at_tie = reprice("1854.99");
    assert!(at_tie.inferred.is_empty());
    assert!(at_tie.exploratory[&k].effects.is_empty());
    let active = reprice("1855");
    assert_eq!(active.exploratory.len(), 1);
    assert!(active.exploratory[&k].effects == above);
    assert!(snapshot
        .reprice(decision.cut + 1, [name.as_str()], &bind("1855"))
        .is_err());
    assert!(snapshot
        .reprice(decision.cut, [name.as_str()], &Bindings::new())
        .is_err());
    // Alter only the derived valuation; neither canonical input nor output
    // bytes, cash support, or admission can depend on it.
    let mut control = decision.clone();
    control.public_valuation = std::sync::Arc::default();
    assert_eq!(control.to_json(), decision.to_json());
    assert_eq!(control.admitted, decision.admitted);
    drop(desk);
    drop(writer);
    std::fs::remove_dir_all(tmp).expect("remove test tape");
}

#[test]
fn public_releases_at_original_receipts() {
    use desk::shadow::ShadowReplay;
    let tmp = std::env::temp_dir().join(format!(
        "public-releases-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns
    ));
    let writer = TapeWriter::open(&tmp, TapeConfig::unbounded()).unwrap();
    let put = |origin: &str, channel: &str, body: &[u8]| {
        writer
            .append(Record::Frame {
                stream_id: 1,
                origin: origin.into(),
                channel: channel.into(),
                account: String::new(),
                kind: 200,
                direction: Direction::In,
                payload: body.to_vec(),
            })
            .unwrap();
    };
    let m: serde_json::Value =
        serde_json::from_slice(include_bytes!("../../reading/tests/fixtures/observed.json"))
            .unwrap();
    let url = m["source"]["url"].as_str().unwrap();
    let raw = m["wire"].as_str().unwrap().as_bytes();
    assert_eq!(
        tape::blob::digest_hex(&tape::blob::sha256_bytes(raw)),
        m["source"]["sha256"]
    );
    let live = include_bytes!("../../reading/tests/fixtures/release.json");
    let product: serde_json::Value = serde_json::from_slice(live).unwrap();
    // Withhold even the exchange's stated number, not just its cash label.
    let mut listing = m["markets"][0].clone();
    for k in [
        "result",
        "expiration_value",
        "settlement_value_dollars",
        "settlement_ts",
    ] {
        listing.as_object_mut().unwrap().remove(k);
    }
    listing["status"] = "active".into();
    put(
        "kalshi",
        "rest/markets",
        &serde_json::to_vec(&serde_json::json!({"markets":[listing]})).unwrap(),
    );
    put("issuer_document", product["@id"].as_str().unwrap(), live);
    put("issuer_document", url, raw);
    let page = include_bytes!("../../reading/tests/fixtures/doge_adjacent.json");
    put("kalshi", "rest/markets", page);
    put(
        "kalshi",
        "rest/markets",
        include_bytes!("../../reading/tests/fixtures/kalshi_settled_interval_tie.json"),
    );
    drop(writer);
    let open = || {
        ShadowReplay::open(&tmp, None, None)
            .unwrap()
            .with_valuation()
            .unwrap()
    };
    let mut cursor = open();
    let k = |id: &str| (b"kalshi market".to_vec(), id.as_bytes().to_vec());
    let rain = k("KXRAINNYC-26MAR08-T0");
    cursor.advance_to(1).unwrap();
    let before = cursor.valuation().unwrap().get(&rain).unwrap().clone();
    assert!(before.effects.is_empty() && before.basis.series.is_some());
    assert_eq!(
        cursor.valuation().unwrap().revisions()[0].added().count(),
        before.basis.inputs.len()
    );
    cursor.advance_to(2).unwrap();
    assert!(cursor.valuation().unwrap().revisions().is_empty());
    cursor.advance_to(3).unwrap();
    let v = cursor.valuation().unwrap();
    let after = v.get(&rain).unwrap();
    assert!(
        before.effects.is_empty() && after.errors.is_empty(),
        "{:?}",
        after.errors
    );
    assert_eq!(after.effects.len(), 1);
    assert!(after.effects[0].values().next() == Some(&Q::one()));
    assert_eq!(v.revisions().len(), 1);
    assert!(v.revisions()[0].before.as_ref() == Some(&before));
    assert!(std::sync::Arc::ptr_eq(&before.graph, &after.graph));
    let cut = cursor.evaluate().unwrap();
    let series = before.basis.series.as_ref().unwrap();
    let rows = cut.view().observations(series);
    assert_eq!(rows.len(), 1);
    let row = &rows[0];
    assert!(
        row.literal == "T" && row.numeric.is_none() && row.seq == 2 && row.revision_seq.is_none()
    );
    let mut other = series.clone();
    other.period = "DECEMBER 11 2026".into();
    let native = &cut.view().observations(&other)[0];
    assert!(native.numeric == Some(Q::zero()));
    for (o, data) in [(row, raw), (native, live.as_slice())] {
        let pos = |n: &exact::num::Mag| match n {
            exact::num::Mag::Small { value } => usize::try_from(*value).unwrap(),
            exact::num::Mag::Wide { .. } => panic!(),
        };
        let span = &o.value.span;
        assert_eq!(
            &data[pos(span.start())..pos(span.stop())],
            o.literal.as_bytes()
        );
    }
    let key = k("KXDOGE15M-26SEP282030-30");
    cursor.advance_to(4).unwrap();
    let doge = cursor.valuation().unwrap().get(&key).unwrap();
    assert!(
        doge.basis.inputs.len() == 2 && doge.effects.len() == 1 && doge.effects[0].is_empty(),
        "{:?}",
        doge.errors
    );
    cursor.advance_to(5).unwrap();
    let tie = k("KXLOWTSDF-26NOV10-B42.5");
    // The exchange reported a number, but the named publication has not
    // arrived. The report must not be replaced by the exchange's answer.
    let state = cursor.valuation().unwrap().get(&tie).unwrap();
    assert_eq!(
        state.basis.series.as_ref().unwrap().party,
        "The Weather Company"
    );
    assert!(state.effects.is_empty() && state.receipts.is_empty());
    let port = state.basis.reported.as_ref().unwrap();
    let reading::governing::disagreement::Effects::Disputed(d) = state
        .basis
        .project(
            &state.graph,
            &Bindings::from([(port.clone(), quantity("43").unwrap())]),
        )
        .unwrap()
    else {
        panic!("uncited tie resolved")
    };
    assert!(d.left.is_empty() && !d.right.is_empty());
    let mut restart = open();
    restart.advance_to(5).unwrap();
    for id in [&key, &tie, &rain] {
        assert!(cursor.valuation().unwrap().get(id) == restart.valuation().unwrap().get(id));
    }
    drop(restart);
    drop(cursor);
    verify_release_tape(&tmp);
    std::fs::remove_dir_all(tmp).unwrap();
    if let Some(path) = std::env::var_os("SEM_ARB_PUBLIC_RELEASE_TAPE") {
        verify_release_tape(std::path::Path::new(&path));
    }
}

#[test]
fn a_public_correction_revises_the_whole_event_without_rewriting_the_original() {
    use desk::shadow::ShadowReplay;
    use serde_json::{json, Value};
    let rows: Value = serde_json::from_slice(include_bytes!(
        "../../reading/tests/fixtures/revision/reports.json"
    ))
    .unwrap();
    let contracts: Value = serde_json::from_slice(include_bytes!(
        "../../reading/tests/fixtures/revision/contracts.json"
    ))
    .unwrap();
    let ticker = |m: &Value| {
        (
            b"kalshi market".to_vec(),
            m["ticker"].as_str().unwrap().as_bytes().to_vec(),
        )
    };
    let markets = contracts["markets"].as_array().unwrap();
    let mut withheld = markets.clone();
    for m in &mut withheld {
        m.as_object_mut().unwrap().retain(|k, _| {
            matches!(
                k.as_str(),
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
            )
        });
    }
    let root = std::env::temp_dir().join(format!(
        "public-review-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns
    ));
    let writer = TapeWriter::open_live(&root, TapeConfig::unbounded()).unwrap();
    let put = |origin: &str, channel: &str, payload: &[u8]| {
        writer
            .append(Record::Frame {
                origin: origin.into(),
                channel: channel.into(),
                direction: Direction::In,
                stream_id: 1,
                kind: 200,
                account: String::new(),
                payload: payload.to_vec(),
            })
            .unwrap();
    };
    let table = include_bytes!("../../reading/tests/fixtures/2026-12-04.json");
    put(
        "issuer_document",
        "https://weather.com/kalshi/api/climate/primary?date=2026-12-04",
        table,
    );
    let url = "https://assets.kalshi.com/contract_terms/GLOBALTEMPERATURE.pdf";
    put(
        "issuer_document",
        url,
        include_bytes!("../../reading/tests/fixtures/temperature.pdf"),
    );
    put("kalshi","rest/series",&serde_json::to_vec(&json!({"series":[{"ticker":contracts["event"]["series_ticker"],"contract_terms_url":url}]})).unwrap());
    put(
        "kalshi",
        "rest/events",
        &serde_json::to_vec(&json!({"events":[contracts["event"]]})).unwrap(),
    );
    put(
        "kalshi",
        "rest/markets",
        &serde_json::to_vec(&json!({"markets":withheld})).unwrap(),
    );
    let mut hot = ShadowReplay::live(&root, None, None).unwrap();
    assert_eq!(hot.next_sequence(), 5);
    let mut messages = vec![];
    let mut elapsed = vec![];
    for i in [0, 1, 2, 3, 3, 4, 5, 6] {
        let item = &rows[i];
        let raw = item["text"].as_str().unwrap().as_bytes();
        assert_eq!(
            tape::blob::digest_hex(&tape::blob::sha256_bytes(raw)),
            item["digest"]
        );
        put("issuer_document", item["url"].as_str().unwrap(), raw);
        let start = std::time::Instant::now();
        hot.receive_live().unwrap();
        elapsed.push(start.elapsed().as_nanos());
        hot.valuation()
            .unwrap()
            .write_corrections(&mut messages, false)
            .unwrap();
    }
    let alerts: Vec<Value> = std::str::from_utf8(&messages)
        .unwrap()
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(alerts.len(), 2, "{}", String::from_utf8_lossy(&messages));
    for (i, record) in alerts.iter().enumerate() {
        assert_eq!(record["exclusive_cut"], 8 + i);
        assert_eq!(record["claims"].as_array().unwrap().len(), 2);
    }
    println!("live receive + projection ns {elapsed:?}");
    writer.published_cut().unwrap();
    let open = || {
        ShadowReplay::open(&root, None, None)
            .unwrap()
            .with_valuation()
            .unwrap()
    };
    let mut reader = open();
    reader.advance_to(7).unwrap();
    let states: Vec<_> = markets
        .iter()
        .map(|m| reader.valuation().unwrap().get(&ticker(m)).unwrap().clone())
        .collect();
    assert!(states
        .iter()
        .all(|s| s.challenges.is_empty() && s.effects.len() == 1));
    reader.advance_to(8).unwrap();
    let cursor = reader.valuation().unwrap();
    assert_eq!(
        cursor.revisions().len(),
        6,
        "{:?}",
        cursor.publications().faults().collect::<Vec<_>>()
    );
    for m in markets {
        let state = cursor.get(&ticker(m)).unwrap();
        assert_eq!(state.challenges.len(), 1);
        let c = &state.challenges[0];
        assert!(c.basis.notice_at.is_none());
        assert_eq!(c.basis.available_at, 8);
    }
    reader.advance_to(9).unwrap();
    let cursor = reader.valuation().unwrap();
    let mut flips = vec![];
    for (m, before) in markets.iter().zip(&states) {
        let k = ticker(m);
        let state = cursor.get(&k).unwrap();
        assert!(std::sync::Arc::ptr_eq(&state.graph, &before.graph));
        assert_eq!(state.challenges.len(), 1);
        let c = &state.challenges[0];
        assert!(
            c.basis.notice_at == Some(9),
            "{:?}",
            cursor.publications().faults().collect::<Vec<_>>()
        );
        assert_eq!(c.basis.available_at, 8);
        assert!(
            c.basis.original == quantity("88").unwrap()
                && c.basis.replacement == quantity("86").unwrap()
        );
        assert!(before.effects == c.original && before.challenges.is_empty());
        if c.material() {
            flips.push(m["ticker"].clone());
            assert_eq!(state.effects.len(), 2);
        }
        assert_eq!(!c.revised[0].is_empty(), m["result"] == "yes");
        assert!(state.receipts.contains(&8));
    }
    assert_eq!(flips.len(), 2);
    println!("correction: {flips:?}");
    reader.advance_to(10).unwrap();
    assert!(reader.valuation().unwrap().revisions().is_empty());
    reader.advance_to(13).unwrap();
    assert!(reader.valuation().unwrap().revisions().is_empty());
    let mut second = open();
    second.advance_to(13).unwrap();
    for m in markets {
        assert!(
            reader.valuation().unwrap().get(&ticker(m))
                == second.valuation().unwrap().get(&ticker(m))
        );
        assert!(
            hot.valuation().unwrap().get(&ticker(m)) == second.valuation().unwrap().get(&ticker(m))
        );
    }
    assert_eq!(
        hot.evaluate().unwrap().decision().to_json(),
        second.evaluate().unwrap().decision().to_json()
    );
    writer.close("done").unwrap();
    while hot.receive_live().is_ok() {}
    assert!(hot.valuation().is_err());
    drop(hot);
    drop(writer);
    drop(reader);
    drop(second);
    std::fs::remove_dir_all(&root).unwrap();
    for env in ["SEM_ARB_BULLETINS", "SEM_ARB_ARCHIVE_BULLETINS"] {
        if let Some(path) = std::env::var_os(env) {
            let mut r = ShadowReplay::open(std::path::Path::new(&path), None, None)
                .unwrap()
                .with_valuation()
                .unwrap();
            while r.step().unwrap().is_some() {}
            let idx = r.valuation().unwrap().publications();
            let key = states[0].basis.series.as_ref().unwrap();
            let obs = idx.reports(key).collect::<Vec<_>>();
            let faults = idx
                .faults()
                .map(|(k, _, e)| (String::from_utf8_lossy(&k.1), e))
                .collect::<Vec<_>>();
            println!(
                "{env} {} cuts, {} publications, {} fields, {} relevant, faults {faults:?}",
                r.next_sequence(),
                idx.receipts(),
                idx.series().count(),
                obs.len()
            );
            assert!(faults.is_empty());
            assert!(obs.iter().any(|e|matches!(&e.role,governing::revision::Role::Correction{before}if *before==quantity("88").unwrap()) && e.literal=="86"));
            for x in ["88", "86"] {
                assert!(
                    obs.iter()
                        .any(|e| matches!(&e.role, governing::revision::Role::Table)
                            && e.literal == x)
                );
            }
        }
    }
}

/// Cross-check each actual payload and product identifier independently
/// from the native decoder. The @graph is an index, never a publication.
fn verify_release_tape(path: &std::path::Path) {
    use std::collections::BTreeSet;
    let mut replay = desk::shadow::ShadowReplay::open(path, None, None)
        .unwrap()
        .with_valuation()
        .unwrap();
    let cut = replay.poll().unwrap().unwrap();
    let view = cut.view();
    let mut ids = BTreeSet::new();
    let mut expected = BTreeSet::new();
    let mut receipts = vec![];
    for series in view.observed_series() {
        for item in view.observations(series) {
            let doc = view
                .retained_governing_document(&item.value.version)
                .expect("public receipt");
            let url = std::str::from_utf8(doc.version().source.id().code()).unwrap();
            receipts.push((item.seq, series.period.clone(), item.literal.clone()));
            if matches!(
                url.rsplit_once('/'),
                Some(("https://api.weather.gov/products", _))
            ) {
                let product: serde_json::Value = serde_json::from_slice(doc.bytes()).unwrap();
                assert_eq!(product["@id"], url);
                let section = product["productText"]
                    .as_str()
                    .unwrap()
                    .split_once("PRECIPITATION (IN)")
                    .unwrap()
                    .1;
                assert_eq!(section.split_whitespace().nth(1).unwrap(), item.literal);
                ids.insert(url.to_owned());
            }
        }
    }
    for lineage in view.source_lineages().values() {
        for r in &lineage.revisions {
            if r.version.source.id().code()
                == b"https://api.weather.gov/products/types/CLI/locations/NYC"
            {
                let index: serde_json::Value =
                    serde_json::from_slice(r.body.as_ref().unwrap().bytes()).unwrap();
                for link in index["@graph"].as_array().unwrap() {
                    expected.insert(link["@id"].as_str().unwrap().to_owned());
                }
            }
        }
    }
    assert!(!ids.is_empty());
    if !expected.is_empty() {
        assert_eq!(ids, expected);
    }
    receipts.sort();
    println!(
        "records={} products={} observations={receipts:?}",
        view.cut_u64(),
        ids.len()
    );
    let cold = desk::persistence::recompute(view).unwrap();
    assert_eq!(cold.to_json(), cut.decision().to_json());
}

#[test]
fn original_station_report_and_governing_definition_meet_on_the_same_cut() {
    let root = std::env::temp_dir().join(format!(
        "climate-primary-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns
    ));
    let writer = TapeWriter::open(&root, TapeConfig::unbounded()).unwrap();
    let put = |origin: &str, channel: &str, payload: &[u8]| {
        writer
            .append(Record::Frame {
                stream_id: 1,
                origin: origin.into(),
                channel: channel.into(),
                account: String::new(),
                kind: 200,
                direction: Direction::In,
                payload: payload.into(),
            })
            .unwrap()
    };
    // The first release arrives before the listing and contains three
    // explicitly absent station reports. Neither is an observation of zero.
    let raw = include_bytes!("../../reading/tests/fixtures/climate.json");
    let meta: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../reading/tests/fixtures/climate.receipt"
    ))
    .unwrap();
    assert_eq!(
        tape::blob::digest_hex(&tape::blob::sha256_bytes(raw)),
        meta["sha256"]
    );
    put("issuer_document", meta["url"].as_str().unwrap(), raw);
    let mut payload: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../reading/tests/fixtures/kalshi_settled_interval_tie.json"
    ))
    .unwrap();
    let m = &mut payload["markets"][0];
    for k in [
        "status",
        "expiration_value",
        "settlement_ts",
        "settlement_value_dollars",
        "result",
    ] {
        m.as_object_mut().unwrap().remove(k);
    }
    let event = m["event_ticker"].clone();
    put(
        "kalshi",
        "rest/markets",
        &serde_json::to_vec(&payload).unwrap(),
    );
    put(
        "kalshi",
        "rest/events",
        &serde_json::to_vec(
            &serde_json::json!({"events":[{"event_ticker":event,"series_ticker":"KXLOWTSDF"}]}),
        )
        .unwrap(),
    );
    let url = "https://assets.kalshi.com/contract_terms/GLOBALTEMPERATURE.pdf";
    put(
        "kalshi",
        "rest/series",
        &serde_json::to_vec(
            &serde_json::json!({"series":[{"ticker":"KXLOWTSDF","contract_terms_url":url}]}),
        )
        .unwrap(),
    );
    put(
        "issuer_document",
        url,
        include_bytes!("../../reading/tests/fixtures/temperature.pdf"),
    );
    drop(writer);
    let mut cursor = desk::shadow::ShadowReplay::open(&root, None, None)
        .unwrap()
        .with_valuation()
        .unwrap();
    let key = (
        b"kalshi market".to_vec(),
        b"KXLOWTSDF-26NOV10-B42.5".to_vec(),
    );
    cursor.advance_to(4).unwrap();
    let before = cursor.valuation().unwrap().get(&key).unwrap().clone();
    assert_eq!(before.effects.len(), 2, "{:?}", before.errors);
    cursor.advance_to(5).unwrap();
    let after = cursor.valuation().unwrap().get(&key).unwrap();
    assert_eq!(after.effects.len(), 1);
    assert!(after.effects[0].values().next() == Some(&Q::one()));
    let series = after.basis.series.as_ref().unwrap();
    assert_eq!(series.subject, "SDF");
    assert_eq!(series.quantity, "minTemp");
    assert_eq!(
        cursor.valuation().unwrap().revisions()[0].removed().count(),
        2
    );
    let cut = cursor.evaluate().unwrap();
    let view = cut.view();
    let observed = view.observations(series);
    assert_eq!(observed.len(), 1);
    assert_eq!(observed[0].literal, "43");
    let mut alias = series.clone();
    alias.subject = "KSDF".into();
    assert!(std::sync::Arc::ptr_eq(
        &observed[0],
        &view.observations(&alias)[0]
    ));
    assert_eq!(observed[0].official, Some(true));
    let mut altered = (*observed[0]).clone();
    altered.official = Some(false);
    assert!(after.basis.report(&altered).is_err());
    altered.official = Some(true);
    altered.series.quantity = "maxTemp".into();
    assert!(after.basis.report(&altered).is_err());
    assert_eq!(view.observed_series().count(), 69 * 9);
    assert_eq!(
        view.observed_series()
            .filter(|s| s.quantity == "minTemp" && view.observations(s)[0].numeric.is_none())
            .count(),
        3
    );
    drop(cut);
    drop(cursor);
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn station_collections_preserve_records_and_nulls() {
    let root = std::env::temp_dir().join(format!(
        "climate-collections-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns
    ));
    let writer = TapeWriter::open(&root, TapeConfig::unbounded()).unwrap();
    for (wire, header) in [
        (
            include_bytes!("../../reading/tests/fixtures/climate.json").as_slice(),
            include_bytes!("../../reading/tests/fixtures/climate.receipt").as_slice(),
        ),
        (
            include_bytes!("../../reading/tests/fixtures/international.json").as_slice(),
            include_bytes!("../../reading/tests/fixtures/international.receipt").as_slice(),
        ),
    ] {
        let meta: serde_json::Value = serde_json::from_slice(header).unwrap();
        assert_eq!(
            meta["sha256"],
            tape::blob::digest_hex(&tape::blob::sha256_bytes(wire))
        );
        writer
            .append(Record::Frame {
                stream_id: 1,
                origin: "issuer_document".into(),
                channel: meta["url"].as_str().unwrap().into(),
                account: String::new(),
                direction: Direction::In,
                kind: 200,
                payload: wire.to_vec(),
            })
            .unwrap();
    }
    drop(writer);
    verify_station_collection(&root);
    std::fs::remove_dir_all(root).unwrap();
    if let Some(tape) = std::env::var_os("SEM_ARB_CLIMATE_TAPE") {
        verify_station_collection(std::path::Path::new(&tape));
    }
}
fn verify_station_collection(path: &std::path::Path) {
    use std::collections::BTreeMap;
    let mut cursor = desk::shadow::ShadowReplay::open(path, None, None)
        .unwrap()
        .with_valuation()
        .unwrap();
    let cut = cursor.poll().unwrap().unwrap();
    let v = cut.view();
    let mut source_rows = BTreeMap::new();
    let mut counts = BTreeMap::<String, usize>::new();
    for lineage in v.source_lineages().values() {
        for rev in &lineage.revisions {
            let url = std::str::from_utf8(rev.version.source.id().code()).unwrap();
            let Some((endpoint, _)) = url.split_once('?') else {
                continue;
            };
            let domestic = match endpoint {
                "https://weather.com/kalshi/api/climate/primary" => true,
                "https://weather.com/kalshi/api/climate/international" => false,
                _ => continue,
            };
            let json: serde_json::Value =
                serde_json::from_slice(rev.body.as_ref().unwrap().bytes()).unwrap();
            for row in json["results"].as_array().unwrap() {
                let subject = if domestic {
                    &row["station"]["cliId"]
                } else {
                    &row["icao"]
                };
                let date = json["date"].as_str().unwrap().to_owned();
                let subject = subject.as_str().unwrap().to_owned();
                let data = if domestic { &row["data"] } else { row };
                let mut values = vec![
                    ("minTemp", &data["minTemp"]),
                    ("maxTemp", &data["maxTemp"]),
                    ("avgHours", &row["avgHours"]),
                    ("avgTemp", &row["avgTemp"]),
                ];
                if domestic {
                    values.extend([
                        ("precipitation", &data["precipitation"]),
                        ("snowfall", &data["snowfall"]),
                        ("dailyMean", &row["dailyMean"]),
                        ("hdd", &row["hdd"]),
                        ("cdd", &row["cdd"]),
                    ]);
                } else {
                    values.extend([
                        ("precipitation", &row["precip"]),
                        ("observationCount", &row["observationCount"]),
                    ]);
                }
                for (name, cell) in values {
                    let key = (
                        rev.version.digest.bytes().to_vec(),
                        subject.clone(),
                        date.clone(),
                        name.to_owned(),
                    );
                    assert!(source_rows.insert(key, cell.clone()).is_none());
                }
                *counts
                    .entry(format!("{endpoint}:{}", row["status"]))
                    .or_default() += 1;
            }
        }
    }
    let n = source_rows.len();
    assert!(n > 0);
    let mut checked = 0;
    for s in v.observed_series() {
        for obs in v.observations(s) {
            let key = (
                obs.value.version.digest.bytes().to_vec(),
                s.subject.clone(),
                s.period.clone(),
                s.quantity.clone(),
            );
            let expected = source_rows.remove(&key).expect("unmatched release");
            let doc = v.retained_governing_document(&obs.value.version).unwrap();
            let pos = |m: &exact::num::Mag| match m {
                exact::num::Mag::Small { value } => usize::try_from(*value).unwrap(),
                exact::num::Mag::Wide { .. } => panic!(),
            };
            let span = &obs.value.span;
            let wire = &doc.bytes()[pos(span.start())..pos(span.stop())];
            assert_eq!(
                serde_json::from_slice::<serde_json::Value>(wire).unwrap(),
                expected
            );
            if expected.is_null() {
                assert!(obs.numeric.is_none());
            } else if expected.is_number() {
                assert!(obs.numeric == quantity(&expected.to_string()));
            }
            checked += 1;
        }
    }
    assert!(source_rows.is_empty());
    println!(
        "climate cut={} checked={} rows={counts:?}",
        v.cut_u64(),
        checked
    );
    assert_eq!(
        desk::persistence::recompute(v).unwrap().to_json(),
        cut.decision().to_json()
    );
}
