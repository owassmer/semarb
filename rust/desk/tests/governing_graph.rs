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

/// Public records, no outcome fields. The intervention is a common
/// trading window and a controlled book; no historical execution asserted.
/// Binding holds independently for unrelated reports. A challenge to one
/// report must withdraw the joint trigger but leave its sibling tradable.
#[test]
fn joint_evidence_through_native_binder() -> Result<(), String> {
    use desk::economic::{
        interval::{Binder, Request},
        valuation::Frontier,
    };
    use exact::schema::Side;
    use serde_json::{json, Value};
    use tape::record::{Envelope, Seq};
    const AT: u64 = 1_796_745_600_000_000_000;
    let contracts: Value = serde_json::from_slice(include_bytes!(
        "../../reading/tests/fixtures/revision/contracts.json"
    ))
    .unwrap();
    let second: Value = serde_json::from_slice(include_bytes!(
        "../../reading/tests/fixtures/kalshi_settled_interval_tie.json"
    ))
    .unwrap();
    let reports: Value = serde_json::from_slice(include_bytes!(
        "../../reading/tests/fixtures/revision/reports.json"
    ))
    .unwrap();
    let table_meta: Value = serde_json::from_slice(include_bytes!(
        "../../reading/tests/fixtures/climate.receipt"
    ))
    .unwrap();
    let sources = [
        (
            "https://weather.com/kalshi/api/climate/primary?date=2026-12-04",
            include_bytes!("../../reading/tests/fixtures/2026-12-04.json").as_slice(),
        ),
        (
            table_meta["url"].as_str().unwrap(),
            include_bytes!("../../reading/tests/fixtures/climate.json").as_slice(),
        ),
    ];
    let first = contracts["markets"]
        .as_array()
        .unwrap()
        .iter()
        .find(|m| m["ticker"] == "KXHIGHTHOU-26DEC04-T86")
        .unwrap();
    let mut markets = [first.clone(), second["markets"][0].clone()];
    let keys = markets.each_ref().map(|m| {
        (
            b"kalshi market".to_vec(),
            m["ticker"].as_str().unwrap().as_bytes().to_vec(),
        )
    });
    for m in &mut markets {
        m.as_object_mut().unwrap().retain(|k, _| {
            matches!(
                k.as_str(),
                "ticker"
                    | "event_ticker"
                    | "rules_primary"
                    | "rules_secondary"
                    | "notional_value_dollars"
                    | "floor_strike"
                    | "cap_strike"
                    | "strike_type"
                    | "market_type"
                    | "price_level_structure"
                    | "price_ranges"
                    | "settlement_bounds_type"
                    | "close_time"
                    | "open_time"
                    | "latest_expiration_time"
            )
        });
    }
    for extended in [false, true] {
        let mut fold = intake::Fold::declared().expect("checked-in declarations");
        fold.load_default_venue_terms()
            .map_err(|e| format!("{e:?}"))?;
        let put = |f: &mut intake::Fold, origin: &str, channel: &str, body: Vec<u8>| {
            let seq = f.view().cut_u64();
            let r = f.take(&Envelope {
                seq: Seq(seq),
                stamp: tape::clock::Stamp {
                    wall_ns: AT + seq,
                    monotonic_ns: seq,
                },
                record: Record::Frame {
                    origin: origin.into(),
                    channel: channel.into(),
                    stream_id: 1,
                    account: String::new(),
                    direction: Direction::In,
                    kind: 200,
                    payload: body,
                },
            });
            assert!(r.decode_error.is_none(), "{channel}: {:?}", r.decode_error);
            seq
        };
        let json_frame = |f: &mut intake::Fold, channel: &str, body: Value| {
            put(f, "kalshi", channel, serde_json::to_vec(&body).unwrap())
        };
        let url = "https://assets.kalshi.com/contract_terms/GLOBALTEMPERATURE.pdf";
        put(
            &mut fold,
            "issuer_document",
            url,
            include_bytes!("../../reading/tests/fixtures/temperature.pdf").to_vec(),
        );
        let mut series = vec![];
        let mut events = vec![];
        for m in &mut markets {
            let event = m["event_ticker"].as_str().unwrap().to_owned();
            let id = event.split_once('-').unwrap().0;
            series.push(json!({"ticker":id,"contract_terms_url":url,"fee_type":"quadratic","fee_multiplier":1}));
            events.push(json!({"event_ticker":event,"series_ticker":id}));
            if extended {
                m["close_time"] = json!("2026-12-08T19:00:00Z");
                m["latest_expiration_time"] = json!("2026-12-11T15:00:00Z");
            }
        }
        json_frame(&mut fold, "rest/series", json!({"series":series}));
        json_frame(&mut fold, "rest/events", json!({"events":events}));
        json_frame(&mut fold, "rest/markets", json!({"markets":markets}));
        let report = |fold: &mut intake::Fold, i: usize| {
            let r = &reports[i];
            put(
                fold,
                "issuer_document",
                r["url"].as_str().unwrap(),
                r["text"].as_str().unwrap().as_bytes().to_vec(),
            )
        };
        let seqs =
            sources.map(|(channel, b)| put(&mut fold, "issuer_document", channel, b.to_vec()));
        report(&mut fold, 0);
        report(&mut fold, 1);
        for (j, m) in markets.iter().enumerate() {
            json_frame(
                &mut fold,
                "ws/v2",
                json!({"type":"orderbook_snapshot","sid":1,"seq":j+1,"sending_ts_ms":AT/1_000_000,"msg":{"market_ticker":m["ticker"],"yes_dollars_fp":[["0.30","10.00"]],"no_dollars_fp":[["0.50","10.00"]]}}),
            );
        }
        let frontier = Frontier::at(fold.view())?;
        let binder = Binder::new(fold.view(), &frontier)?;
        if !extended {
            assert!(keys.iter().all(|k| binder.offers(k).is_empty()));
            continue;
        }
        let orders = keys
            .iter()
            .map(|key| {
                let terms = binder.terms("kalshi", key)?;
                let offer = binder
                    .offers(key)
                    .iter()
                    .find(|o| o.side == Side::Buy)
                    .ok_or("missing displayed route under the resolved terms")?;
                assert!(offer.lot == terms.least_fill.to_q());
                Ok::<_, String>(Request {
                    listing: key.clone(),
                    origin: offer.origin.clone(),
                    side: offer.side,
                    limit: offer.limit.clone(),
                    quantity: offer.lot.clone(),
                })
            })
            .collect::<Result<Vec<_>, _>>()?;
        let bound = binder.bind(&orders)?;
        let trigger = bound
            .publication
            .as_ref()
            .ok_or_else(|| format!("missing joint image: {}", bound.receipt))?;
        assert!(trigger.ordinary == vec![vec![Q::one(), Q::one()]]);
        assert_eq!(trigger.seq, seqs[1]);
        assert!(seqs.iter().all(|s| bound.evidence.contains(s)));
        assert!(trigger
            .sources
            .iter()
            .all(|s| bound.evidence.contains(&s.seq)));
        assert_eq!(bound.books.len(), 2);
        assert!(binder
            .bind(&[orders[0].clone(), orders[0].clone()])
            .is_err());
        report(&mut fold, 2);
        let frontier = Frontier::at(fold.view())?;
        let revised = Binder::new(fold.view(), &frontier)?;
        assert!(revised.publication(&keys)?.is_none());
        assert!(revised.bind(&orders)?.publication.is_none());
        assert!(revised.bind(&orders[1..])?.publication.is_some());
    }
    Ok(())
}

#[test]
fn measured_intervention_reaches_native_portfolio() {
    use serde_json::Value;
    use std::path::Path;
    let dir = std::env::temp_dir().join(format!(
        "reading-native-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns
    ));
    let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).unwrap();
    intake::fixture::declare(&writer, &["issuer_document", "kalshi"]);
    let put = |origin: &str, channel: &str, account: &str, payload: Vec<u8>| {
        writer
            .append(Record::Frame {
                origin: origin.into(),
                channel: channel.into(),
                account: account.into(),
                payload,
                direction: Direction::In,
                stream_id: 1,
                kind: 200,
            })
            .unwrap();
    };
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows");
    for frame in intake::provenance::load_source_bundle(&root.join("sources"))
        .unwrap()
        .frames
    {
        put(&frame.origin, &frame.channel, "", frame.payload);
    }
    for (channel, name) in [
        ("rest/events", "rest_events_price_range"),
        ("rest/book", "rest_market_book"),
    ] {
        let raw = std::fs::read(root.join(format!(
            "evidence/fixtures/polymarket-us/catalog/{name}.json"
        )))
        .unwrap();
        let json: Value = serde_json::from_slice(&raw).unwrap();
        put(
            "polymarket-us",
            channel,
            "",
            serde_json::to_vec(&json["payload"]).unwrap(),
        );
    }
    put(
        "polymarket-us",
        "rest/balances",
        "recorded-account",
        evidence::read("20261205T0700Z/pmus/account_balances.json"),
    );
    drop(writer);
    let mut replay = desk::shadow::ShadowReplay::open(&dir, None, None)
        .unwrap()
        .with_valuation()
        .unwrap();
    while replay.step().unwrap().is_some() {}
    let cursor = replay.valuation().unwrap();
    let cut = replay.evaluate().unwrap();
    let key = cut
        .view()
        .listings()
        .into_iter()
        .find(|l| l.agreement.id().code() == b"cpc-btc-pricerange-yr-12-31-2026-47500")
        .map(|l| view::scoped_key(l.agreement.id()))
        .unwrap();
    let s = cursor.get(&key).expect("published interval missing");
    let port = s.basis.reported.as_ref().unwrap();
    let world = |value: &str| Bindings::from([(port.clone(), quantity(value).unwrap())]);
    let active = replay.sensitivity(&world("47500")).unwrap();
    let inactive = replay.sensitivity(&world("51000")).unwrap();
    let result = &active["after"]["conditional"];
    println!("funded conditional comparison: {result}");
    assert!(active["baseline"]["orders"].as_array().unwrap().is_empty());
    assert!(!result["orders"].as_array().unwrap().is_empty());
    assert!(result["failure"].is_null());
    assert_eq!(inactive["after"]["unchanged_support"], true);
    let disputed = replay.sensitivity(&world("45000")).unwrap();
    assert_eq!(disputed["joint_images"], 2);
    assert_eq!(disputed["after"]["unchanged_support"], true);
    // Use a complete separating control, not the eventual determination
    // or an independently chosen endpoint answer. One observed image
    // eliminates precisely the competing program. Revoke and reprice.
    let mut at_edge = world("45000");
    for (name, role) in &s.basis.inputs {
        if *role == governing::Input::UnitAmount {
            at_edge.insert(name.clone(), Q::one());
        }
    }
    let support = s.basis.residual(&s.graph, &at_edge).unwrap();
    let mut learned = reading::formula::image::VersionSpace::default();
    let mut activating = None;
    learned
        .predict(&[&s.graph], &support, &at_edge, |region| {
            if !region.sample.awards[0].is_empty() {
                activating = Some(region.sample.awards);
            }
            Ok(())
        })
        .unwrap();
    let id = b"constructed separating intervention".to_vec();
    learned
        .observe(
            id.clone(),
            &[&s.graph],
            &activating.unwrap(),
            &support,
            &at_edge,
        )
        .unwrap();
    let revised = replay.inference(&world("45000"), &learned).unwrap();
    assert_eq!(revised["joint_images"], 1);
    assert_eq!(revised["after"]["conditional"]["orders"], result["orders"]);
    assert!(learned.revoke(&id));
    assert_eq!(
        replay.inference(&world("45000"), &learned).unwrap(),
        disputed
    );
    assert_eq!(active, replay.sensitivity(&world("47500")).unwrap());
    assert_eq!(
        cut.decision().to_json(),
        desk::persistence::recompute(cut.view()).unwrap().to_json()
    );
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn conditional_graph_at_the_desk_cut() {
    let tmp = std::env::temp_dir().join(format!(
        "governing-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns
    ));
    let writer = TapeWriter::open(&tmp, TapeConfig::unbounded()).expect("tape");
    intake::fixture::declare(&writer, &["issuer_document", "kalshi"]);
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
    // Run independent hard and inferred paths against the same receipt.
    let view = desk.view();
    let control = desk::persistence::recompute(view).unwrap();
    assert!(control.public_valuation.is_none());
    let mut subscriber = desk::shadow::ShadowReplay::open(&tmp, None, None)
        .unwrap()
        .with_valuation()
        .unwrap();
    subscriber.advance_to(view.cut_u64()).unwrap();
    let address = std::ptr::from_ref(subscriber.valuation().unwrap().valuation());
    let issued = subscriber.evaluate().unwrap();
    let decision = issued.decision();
    let snapshot = decision.public_valuation.as_ref().unwrap();
    assert_eq!(address, std::sync::Arc::as_ptr(snapshot));
    let k = view::scoped_key(id.id());
    assert!(snapshot.inquiry(&k).is_some());
    assert!(snapshot.filed().get(&k).is_none());
    let bind = |x: &str| Bindings::from([(name.clone(), quantity(x).expect("price"))]);
    let reprice = |x: &str| {
        decision
            .public_valuation
            .as_ref()
            .unwrap()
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
    // Neither canonical input nor output, cash support, or admission
    // depends on whether the optional subscriber is even running.
    assert_eq!(control.to_json(), decision.to_json());
    assert_eq!(control.admitted, decision.admitted);
    drop(issued);
    drop(subscriber);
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
    intake::fixture::declare(&writer, &["issuer_document", "kalshi"]);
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
    cursor.advance_to(3).unwrap();
    let before = cursor.valuation().unwrap().get(&rain).unwrap().clone();
    assert!(before.effects.is_empty() && before.basis.series.is_some());
    assert_eq!(
        cursor.valuation().unwrap().revisions()[0].added().count(),
        before.basis.inputs.len()
    );
    cursor.advance_to(4).unwrap();
    assert!(cursor.valuation().unwrap().revisions().is_empty());
    cursor.advance_to(5).unwrap();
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
        row.literal == "T" && row.numeric.is_none() && row.seq == 4 && row.revision_seq.is_none()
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
    cursor.advance_to(6).unwrap();
    let doge = cursor.valuation().unwrap().get(&key).unwrap();
    assert!(
        doge.basis.inputs.len() == 2 && doge.effects.len() == 1 && doge.effects[0].is_empty(),
        "{:?}",
        doge.errors
    );
    cursor.advance_to(7).unwrap();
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
    restart.advance_to(7).unwrap();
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
    intake::fixture::declare(&writer, &["issuer_document", "kalshi"]);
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
    assert_eq!(hot.next_sequence(), 7);
    let mut messages = vec![];
    let mut comparisons = vec![];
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
        hot.write_portfolios(&mut comparisons, false).unwrap();
        hot.valuation()
            .unwrap()
            .write_corrections(&mut messages, false)
            .unwrap();
    }
    let comparison_records = std::str::from_utf8(&comparisons)
        .unwrap()
        .lines()
        .map(|s| serde_json::from_str::<Value>(s).unwrap())
        .collect::<Vec<_>>();
    assert_eq!(
        comparison_records
            .iter()
            .map(|r| r["cut"].as_u64().unwrap())
            .collect::<Vec<_>>(),
        [10, 11]
    );
    assert!(comparison_records
        .iter()
        .all(|r| r["challenged"].as_array().unwrap().len() == 2));
    let alerts: Vec<Value> = std::str::from_utf8(&messages)
        .unwrap()
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(alerts.len(), 2, "{}", String::from_utf8_lossy(&messages));
    for (i, record) in alerts.iter().enumerate() {
        assert_eq!(record["exclusive_cut"], 10 + i);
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
    reader.advance_to(9).unwrap();
    let states: Vec<_> = markets
        .iter()
        .map(|m| reader.valuation().unwrap().get(&ticker(m)).unwrap().clone())
        .collect();
    assert!(states
        .iter()
        .all(|s| s.challenges.is_empty() && s.effects.len() == 1));
    let activated = markets
        .iter()
        .zip(&states)
        .filter(|(_, s)| !s.effects[0].is_empty())
        .map(|(m, _)| ticker(m))
        .collect::<Vec<_>>();
    assert_eq!(activated.len(), 1);
    let mut independent = ShadowReplay::open(&root, None, None).unwrap();
    independent.advance_to(9).unwrap();
    let proof = |r: &ShadowReplay| {
        desk::economic::valuation::publication(r.evaluate().unwrap().view(), &activated).unwrap()
    };
    let projection = proof(&independent).expect("original published award");
    assert_eq!(projection.seq, 2);
    assert!(projection.ordinary == vec![vec![Q::one()]]);
    let at = independent.evaluate().unwrap();
    let cache = desk::economic::valuation::Publications::new(at.view());
    assert!(cache.project(&activated).unwrap().as_ref() == Some(&projection));
    let pair = cache
        .project(&[activated[0].clone(), activated[0].clone()])
        .unwrap()
        .unwrap();
    assert!(pair.ordinary == vec![vec![Q::one(), Q::one()]]);
    assert!(pair.sources == projection.sources);
    assert!(proof(&reader) == Some(projection));
    reader.advance_to(10).unwrap();
    independent.advance_to(10).unwrap();
    assert!(proof(&reader).is_none() && proof(&independent).is_none());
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
        assert_eq!(c.basis.available_at, 10);
    }
    reader.advance_to(11).unwrap();
    let cursor = reader.valuation().unwrap();
    let mut flips = vec![];
    for (m, before) in markets.iter().zip(&states) {
        let k = ticker(m);
        let state = cursor.get(&k).unwrap();
        assert!(std::sync::Arc::ptr_eq(&state.graph, &before.graph));
        assert_eq!(state.challenges.len(), 1);
        let c = &state.challenges[0];
        assert!(
            c.basis.notice_at == Some(11),
            "{:?}",
            cursor.publications().faults().collect::<Vec<_>>()
        );
        assert_eq!(c.basis.available_at, 10);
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
        assert!(state.receipts.contains(&10));
    }
    assert_eq!(flips.len(), 2);
    println!("correction: {flips:?}");
    reader.advance_to(12).unwrap();
    assert!(reader.valuation().unwrap().revisions().is_empty());
    reader.advance_to(15).unwrap();
    assert!(reader.valuation().unwrap().revisions().is_empty());
    let mut second = open();
    second.advance_to(15).unwrap();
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
    use reading::governing::revision::grade::Fit;
    assert!(hot.valuation().unwrap().feedback().panels().is_empty());
    let settle = |rows: &[Value]| {
        put(
            "kalshi",
            "rest/markets",
            &serde_json::to_vec(&json!({"markets":rows})).unwrap(),
        )
    };
    // A partial release is not a joint outcome, even if it happens to be
    // the winning member. The panel cannot grow after seeing a label.
    settle(&markets[4..5]);
    hot.receive_live().unwrap();
    let initial = hot.valuation().unwrap().feedback().panels()[0].clone();
    assert_eq!(initial.before, 15);
    assert_eq!(initial.predictions().len(), 6);
    assert_eq!(initial.grade().labels.len(), 1);
    assert_eq!(initial.grade().revised, Fit::Indeterminate);
    settle(markets);
    hot.receive_live().unwrap();
    let panels = hot.valuation().unwrap().feedback().panels();
    assert_eq!(panels.len(), 1);
    let grade = panels[0].grade();
    assert_eq!(grade.original, Fit::Contradicts);
    assert_eq!(grade.revised, Fit::Supports);
    assert_eq!(grade.affected.len(), 2);
    assert_eq!(grade.labels.len(), 6);
    assert!(grade.disputed.is_empty());
    assert_eq!(initial.grade().labels.len(), 1);
    // Partition the same event by the two *published* station identifiers.
    // The common observation predates every label, so they must coalesce.
    {
        use reading::governing::revision::grade::Feedback;
        use std::collections::{BTreeMap, BTreeSet};
        let cut = hot.evaluate().unwrap();
        let mut alias = initial.series.clone();
        alias.subject = "KHOU".into();
        let keys: BTreeSet<_> = markets.iter().map(&ticker).collect();
        let early: BTreeSet<_> = keys.iter().take(3).cloned().collect();
        let groups = BTreeMap::from([
            (initial.series.clone(), early.clone()),
            (alias.clone(), keys.difference(&early).cloned().collect()),
        ]);
        let prior = |k: &view::Key| {
            let name = if early.contains(k) {
                &initial.series
            } else {
                &alias
            };
            Some((name, std::slice::from_ref(initial.predictions().get(k)?)))
        };
        let mut joined = Feedback::default();
        joined.advance(cut.view(), initial.before, &keys, &[], &groups, prior);
        assert_eq!(joined.panels().len(), 1);
        assert_eq!(joined.panels()[0].grade(), grade);
        // A previously seen result, even without a matching declaration
        // at that cut, cannot earn retrospective prediction credit.
        let mut late = Feedback::default();
        late.advance(
            cut.view(),
            initial.before,
            &early,
            &[],
            &BTreeMap::new(),
            |_| None,
        );
        late.advance(cut.view(), initial.before + 1, &keys, &[], &groups, prior);
        assert!(late.panels().is_empty());
    }
    let mut receipt = vec![];
    hot.valuation()
        .unwrap()
        .write_corrections(&mut receipt, false)
        .unwrap();
    let recorded: Value = serde_json::from_slice(&receipt).unwrap();
    assert_eq!(recorded["feedback"][0]["revised_fit"], "Supports");
    settle(markets);
    hot.receive_live().unwrap();
    assert_eq!(hot.valuation().unwrap().feedback().updates().count(), 0);
    // Same paid cash, different stated measurement, on a strike which
    // both readings leave inactive. The entire group must lose credit.
    let mut other_basis = markets[0].clone();
    other_basis["expiration_value"] = json!("88");
    settle(&[other_basis]);
    hot.receive_live().unwrap();
    let conflict = hot.valuation().unwrap().feedback().panels()[0].grade();
    assert!(conflict.disputed.contains(&ticker(&markets[0])));
    assert_eq!(conflict.revised, Fit::Indeterminate);
    settle(markets);
    hot.receive_live().unwrap();
    assert_eq!(
        hot.valuation().unwrap().feedback().panels()[0].grade(),
        conflict
    );
    let mut conflicting = markets[4].clone();
    conflicting["settlement_value_dollars"] = json!("0.0000");
    settle(&[conflicting]);
    hot.receive_live().unwrap();
    let actual = hot.valuation().unwrap().feedback().panels()[0].grade();
    assert_eq!(actual.disputed.len(), 2);
    assert_eq!(actual.revised, Fit::Indeterminate);
    writer.published_cut().unwrap();
    second.advance_to(21).unwrap();
    assert_eq!(
        second.valuation().unwrap().feedback().panels()[0].grade(),
        actual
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
            check_lanes(std::path::Path::new(&path));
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
    check_lanes(path);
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
    intake::fixture::declare(&writer, &["issuer_document", "kalshi"]);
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
    cursor.advance_to(6).unwrap();
    let before = cursor.valuation().unwrap().get(&key).unwrap().clone();
    assert_eq!(before.effects.len(), 2, "{:?}", before.errors);
    cursor.advance_to(7).unwrap();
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
    intake::fixture::declare(&writer, &["issuer_document", "kalshi"]);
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
// Same physical envelope, alternate the first consumer. Exclude disk read
// and the downstream reader from both timings. Compare immutable versions,
// not just a balance or count that could survive loss of the source bytes.
fn check_lanes(path: &std::path::Path) {
    let mut tape = tape::store::TapeReader::open(path).unwrap();
    let open = || intake::Fold::with_blob_store(tape::blob::BlobStore::for_tape_dir(path)).with_codecs(intake::declared_codecs().expect("checked-in declarations"));
    let mut hard = open();
    let mut subscriber = open();
    subscriber.subscribe_publications().unwrap();
    let mut timings = vec![];
    while let Some(e) = tape.read_next().unwrap() {
        let step = |f: &mut intake::Fold| {
            let t = std::time::Instant::now();
            let r = f.take(&e);
            (r, t.elapsed().as_nanos())
        };
        let ((h, a), (v, b)) = if hard.count().records % 2 == 0 {
            (step(&mut hard), step(&mut subscriber))
        } else {
            let s = step(&mut subscriber);
            (step(&mut hard), s)
        };
        assert_eq!(h.cut, v.cut);
        assert!(h.decode_error.is_none() && v.decode_error.is_none());
        assert!(h.observations.is_empty() && h.bulletins.is_empty());
        if !v.observations.is_empty() || !v.bulletins.is_empty() {
            timings.push((a, b));
        }
        assert!(hard.subscribe_publications().is_err());
    }
    assert!(!timings.is_empty());
    assert_eq!(hard.view().observed_series().count(), 0);
    let lhs = hard.view().source_lineages();
    let rhs = subscriber.view().source_lineages();
    assert!(!lhs.is_empty() && lhs.len() == rhs.len());
    for (k, l) in lhs {
        let r = &rhs[k];
        assert!(
            l.revisions == r.revisions
                && l.active_index == r.active_index
                && l.conflicts == r.conflicts
                && l.unavailable == r.unavailable
        );
    }
    let decision = |f: &intake::Fold| {
        let mut bytes = vec![];
        desk::persistence::recompute(f.view())
            .unwrap()
            .write_json(&mut bytes)
            .unwrap();
        bytes
    };
    assert_eq!(decision(&hard), decision(&subscriber));
    let stats = |mut a: Vec<u128>| {
        a.sort_unstable();
        [a[a.len() / 2], a[a.len() * 99 / 100], a.iter().sum()]
    };
    println!(
        "{path:?} paired {} release folds ns [median,p99,total] hard {:?} derived {:?}",
        timings.len(),
        stats(timings.iter().map(|t| t.0).collect()),
        stats(timings.iter().map(|t| t.1).collect())
    );
}
fn verify_station_collection(path: &std::path::Path) {
    check_lanes(path);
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
