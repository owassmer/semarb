use exact::instant::UtcInstant;
use exact::name::{Agreement, Scoped};
use intake::Fold;
use serde_json::{Value, json};
use tape::record::{Direction, Envelope, Record, Seq};

fn instant(text: &str) -> UtcInstant {
    codec::num::parse_rfc3339("control", text).expect("original source timestamp")
}

fn receipt(cut: u64, record: Record) -> Envelope {
    Envelope {
        seq: Seq(cut),
        stamp: tape::clock::Stamp {
            wall_ns: 1_800_000_000_000_000_000 + cut,
            monotonic_ns: cut,
        },
        record,
    }
}

fn archive(channel: &str, entry: &Value, body: &str) -> Record {
    let manifest = json!({"captured_by":entry["source"],"entries":[entry]});
    Record::Frame {
        stream_id: 0,
        origin: "capture".to_owned(),
        channel: "archive/entry".to_owned(),
        account: String::new(),
        direction: Direction::In,
        kind: 200,
        payload: serde_json::to_vec(&json!({"schema":1,"origin":"kalshi","channel":channel,
            "manifest":serde_json::to_string(&manifest).expect("original receipt"),
            "entry_index":0,"response":body}))
        .expect("capture wrapper"),
    }
}

fn prepared() -> Fold {
    let mut fold = Fold::new();
    fold.load_default_venue_terms()
        .expect("retained publisher declarations");
    fold.prepare_source_texts().expect("original source text");
    fold
}

fn original_snapshot(fold: &mut Fold) -> Agreement {
    let fixture: Value = serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/kalshi/catalog/rest_series_list.json"
    ))
    .expect("native public snapshot");
    let body = serde_json::to_string(&fixture["payload"]).expect("native response");
    let entry = json!({"source":fixture["source_ref"],"file":"rest_series_list.json",
        "method":fixture["http_exchange"]["method"],"path":fixture["http_exchange"]["target"],
        "params":{},"http_status":fixture["http_exchange"]["status"],
        "fetched_at_utc":fixture["captured_utc"],"bytes":body.len()});
    let outcome = fold.take(&receipt(1, archive("rest/series", &entry, &body)));
    assert!(outcome.decode_error.is_none(), "snapshot decode failed");
    Agreement::of(Scoped::of(
        b"kalshi series",
        fixture["payload"]["series"][0]["ticker"]
            .as_str()
            .expect("native identity")
            .as_bytes(),
    ))
}

fn changes() -> (Value, &'static str) {
    let entry = serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/kalshi/catalog/rest_series_fee_changes.receipt.json"
    ))
    .expect("original query and observation receipt");
    let body = std::str::from_utf8(include_bytes!(
        "../../../rows/evidence/fixtures/kalshi/catalog/rest_series_fee_changes.raw.json"
    ))
    .expect("original response bytes");
    (entry, body)
}

#[test]
fn complete_native_history_connects_unchanged_parameters_without_backdating_a_revision() {
    let mut fold = prepared();
    let series = original_snapshot(&mut fold);
    let at = instant("2026-02-07T12:00:00Z");
    assert!(fold.view().agreement_terms_at(&series, &at).is_none());
    let (entry, body) = changes();
    assert!(
        fold.take(&receipt(
            2,
            archive("rest/series_fee_changes", &entry, body)
        ))
        .decode_error
        .is_none()
    );
    let terms = fold
        .view()
        .agreement_terms_at(&series, &at)
        .expect("no changes in complete original inventory");
    assert_eq!(terms.params.len(), 2);
    assert!(terms.sources.len() >= 4);
    assert!(
        terms
            .sources
            .iter()
            .all(|source| fold.view().has_retained_source(source))
    );
    assert!(
        fold.view()
            .agreement_terms_revision_at(&series, &at)
            .is_none(),
        "continuity must not manufacture a revision before the actual source update"
    );
    let observation = &fold.view().agreement_term_observations(&series)[0];
    assert!(terms.sources.contains(&observation.observation.source));
    let after_observation = view::terms::utc_from_wall_ns(observation.stamp.wall_ns + 1);
    assert!(
        fold.view()
            .agreement_terms_at(&series, &after_observation)
            .is_none(),
        "a complete later inventory does not promote the snapshot into a future effective revision"
    );
    let wrong = Agreement::of(Scoped::of(b"other publisher series", series.id().code()));
    assert!(fold.view().agreement_terms_at(&wrong, &at).is_none());
}

#[test]
fn future_only_or_scoped_query_does_not_prove_absence_of_an_old_change() {
    let (original, body) = changes();
    for params in [
        json!({"show_historical":"false"}),
        json!({"show_historical":"true","series_ticker":"KXMLBGAME"}),
    ] {
        let mut fold = prepared();
        let series = original_snapshot(&mut fold);
        let mut entry = original.clone();
        entry["params"] = params;
        assert!(
            fold.take(&receipt(
                2,
                archive("rest/series_fee_changes", &entry, body)
            ))
            .decode_error
            .is_none()
        );
        assert!(
            fold.view()
                .agreement_terms_at(&series, &instant("2026-02-07T12:00:00Z"))
                .is_none()
        );
    }
}

#[test]
fn original_revision_inventory_does_not_fill_the_unknown_side_of_its_first_change() {
    let mut fold = prepared();
    let (entry, body) = changes();
    assert!(
        fold.take(&receipt(
            1,
            archive("rest/series_fee_changes", &entry, body)
        ))
        .decode_error
        .is_none()
    );
    let series = Agreement::of(Scoped::of(b"kalshi series", b"KXMLBGAME"));
    assert!(
        fold.view()
            .agreement_terms_at(&series, &instant("2025-10-04T06:59:59Z"))
            .is_none()
    );
    assert!(
        fold.view()
            .agreement_terms_at(&series, &instant("2025-10-04T07:00:00Z"))
            .is_some()
    );
    let unknown = Agreement::of(Scoped::of(b"kalshi series", b"not-a-published-series"));
    assert!(
        fold.view()
            .agreement_terms_at(&unknown, &instant("2026-02-07T12:00:00Z"))
            .is_none()
    );
}
