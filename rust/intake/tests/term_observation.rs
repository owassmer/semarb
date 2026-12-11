//! Original account-rate observations carry a receipt cut, not an issuer valid-from date.

use exact::name::{Agreement, Scoped};
use intake::Fold;
use serde_json::{Value, json};
use tape::record::{Direction, Envelope, Record, Seq};
use view::Event;

fn fixture() -> Value {
    serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/coinbase/account/rest_transaction_summary.json"
    ))
    .expect("original current-fee response")
}

fn account() -> Agreement {
    Agreement::of(Scoped::of(b"coinbase account", b"original-summary-scope"))
}

fn original_archive() -> Envelope {
    let fixture = fixture();
    let body = serde_json::to_string(&fixture["payload"]).expect("retained native payload");
    let entry = json!({"file":"rest_transaction_summary.json", "method":fixture["http_exchange"]["method"],
        "path":fixture["http_exchange"]["target"], "params":{},
        "http_status":fixture["http_exchange"]["status"], "fetched_at_utc":fixture["captured_utc"],
        "bytes":body.len()});
    let manifest = json!({"captured_by":fixture["source_ref"], "entries":[entry]});
    Envelope {
        seq: Seq(41),
        stamp: tape::clock::Stamp {
            wall_ns: 1_800_000_000_000_000_000,
            monotonic_ns: 7,
        },
        record: Record::Frame {
            stream_id: 0,
            origin: "capture".to_owned(),
            channel: "archive/entry".to_owned(),
            account: "original-summary-scope".to_owned(),
            direction: Direction::In,
            kind: 200,
            payload: serde_json::to_vec(
                &json!({"schema":1,"origin":"coinbase","channel":"rest/transaction_summary",
            "manifest":serde_json::to_string(&manifest).expect("retained query receipt"),
            "entry_index":0,"response":body}),
            )
            .expect("archive container"),
        },
    }
}

fn prepared() -> Fold {
    let mut fold = Fold::new();
    fold.load_default_venue_terms()
        .expect("original endpoint grammar");
    fold
}

#[test]
fn original_snapshot_preserves_observation_clock_and_never_creates_an_effective_interval() {
    let env = original_archive();
    let mut live = prepared();
    let outcome = live.take(&env);
    assert!(outcome.decode_error.is_none());
    let records = live.view().agreement_term_observations(&account());
    assert_eq!(records.len(), 1);
    let original_at = codec::num::parse_rfc3339(
        "coinbase",
        fixture()["captured_utc"].as_str().expect("original clock"),
    )
    .expect("original UTC clock");
    assert!(
        view::terms::utc_from_wall_ns(records[0].stamp.wall_ns).ticks_ns()
            == original_at.ticks_ns()
    );
    assert_ne!(records[0].stamp.wall_ns, env.stamp.wall_ns);
    assert_eq!(records[0].cut, env.seq.0);
    assert_eq!(records[0].observation.params.len(), 2);
    let selected = live
        .view()
        .agreement_terms_observed_at(&account(), env.seq.0)
        .expect("same native cut");
    assert_eq!(selected.sources.len(), 1);
    assert!(live.view().has_retained_source(&selected.sources[0]));
    assert!(
        live.view()
            .agreement_terms_observed_at(&account(), env.seq.0 - 1)
            .is_none()
    );
    assert!(
        live.view()
            .agreement_terms_observed_at(&account(), env.seq.0 + 1)
            .is_none()
    );
    assert!(
        live.view()
            .agreement_terms_at(&account(), &original_at)
            .is_none()
    );
    assert!(
        live.view()
            .agreement_terms_revision_at(&account(), &original_at)
            .is_none()
    );
    let before = codec::num::parse_rfc3339("coinbase", "2024-12-03T00:17:48Z")
        .expect("old native execution clock");
    assert!(
        live.view()
            .agreement_terms_at(&account(), &before)
            .is_none()
    );
    let mut replay = prepared();
    assert!(replay.take(&env).decode_error.is_none());
    assert!(
        live.view().agreement_term_observations(&account())
            == replay.view().agreement_term_observations(&account())
    );
}

#[test]
fn absent_original_source_foreign_account_and_conflicting_snapshot_cannot_supply_rates() {
    let payload = serde_json::to_vec(&fixture()["payload"]).expect("original body");
    let events = codec::decode_frame(
        "coinbase",
        "rest/transaction_summary",
        "original-summary-scope",
        0,
        &payload,
    )
    .expect("original native snapshot");
    let stamp = view::Stamp {
        wall_ns: 1_796_663_400_341_863_000,
        monotonic_ns: 7,
    };
    let mut view = view::View::new();
    for event in events
        .iter()
        .filter(|event| !matches!(event, Event::SourceServed { .. }))
    {
        view.apply(41, stamp, event);
    }
    assert!(view.agreement_terms_observed_at(&account(), 41).is_none());
    for event in &events {
        view.apply(41, stamp, event);
    }
    assert!(view.agreement_terms_observed_at(&account(), 41).is_some());
    let foreign = Agreement::of(Scoped::of(b"coinbase account", b"another-account"));
    assert!(view.agreement_terms_observed_at(&foreign, 41).is_none());
    let mut changed = fixture()["payload"].clone();
    changed["fee_tier"]["taker_fee_rate"] = json!("0.012");
    for event in codec::decode_frame(
        "coinbase",
        "rest/transaction_summary",
        "original-summary-scope",
        0,
        &serde_json::to_vec(&changed).expect("counterfactual native rate"),
    )
    .expect("native rate grammar")
    {
        view.apply(41, stamp, &event);
    }
    assert!(
        view.agreement_terms_observed_at(&account(), 41).is_none(),
        "conflicting rate observations at one native cut cannot be selected by arrival order"
    );
}

#[test]
fn current_fee_query_requires_both_original_cut_and_original_utc_time() {
    let product: Value = serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/coinbase/rest_product_spot.json"
    ))
    .expect("original native BTC contract");
    let mut fold = prepared();
    let original = original_archive();
    let outcome = fold.take(&Envelope {
        seq: Seq(40),
        stamp: original.stamp,
        record: Record::Frame {
            stream_id: 1,
            origin: "coinbase".to_owned(),
            channel: "rest/product".to_owned(),
            account: String::new(),
            direction: Direction::In,
            kind: 200,
            payload: serde_json::to_vec(&product["payload"]).expect("original product payload"),
        },
    });
    assert!(outcome.decode_error.is_none());
    assert!(fold.take(&original).decode_error.is_none());
    let at = codec::num::parse_rfc3339(
        "coinbase",
        fixture()["captured_utc"].as_str().expect("source time"),
    )
    .expect("source UTC reading");
    let tags = [("order_entry".to_owned(), "api".to_owned())];
    let query = |at, cut| view::terms::TermParameterQuery::Observed { at, cut };
    assert!(
        fold.view()
            .resolve_venue_terms_query(
                "coinbase",
                "original-summary-scope",
                "BTC-USD",
                None,
                &tags,
                query(&at, original.seq.0)
            )
            .is_ok()
    );
    assert!(
        fold.view()
            .resolve_venue_terms(
                "coinbase",
                "original-summary-scope",
                "BTC-USD",
                None,
                &tags,
                &at
            )
            .is_err(),
        "observed rates have no effective-date interval"
    );
    assert!(
        fold.view()
            .resolve_venue_terms_query(
                "coinbase",
                "original-summary-scope",
                "BTC-USD",
                None,
                &tags,
                query(&at, original.seq.0 + 1)
            )
            .is_err()
    );
    let old = codec::num::parse_rfc3339("coinbase", "2024-12-03T00:17:48Z")
        .expect("old native execution");
    assert!(
        fold.view()
            .resolve_venue_terms_query(
                "coinbase",
                "original-summary-scope",
                "BTC-USD",
                None,
                &tags,
                query(&old, original.seq.0)
            )
            .is_err(),
        "a current cut cannot be paired with an old execution clock"
    );
}
