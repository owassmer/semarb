//! The production compiler selects the original native point, including archived responses
//! whose enclosing receipt has a later clock. No balance or order authority is supplied here.

use desk::persistence::recompute;
use exact::name::{Agreement, Scoped};
use intake::Fold;
use serde_json::{Value, json};
use tape::record::{Direction, Envelope, Record, Seq};
use view::Event;

const ACCOUNT: &str = "original-summary-scope";

fn account() -> Agreement {
    Agreement::of(Scoped::of(b"coinbase account", ACCOUNT.as_bytes()))
}

fn recorded_point() -> (Fold, Envelope, u64) {
    let product: Value = serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/coinbase/rest_product_spot.json"
    ))
    .expect("original product");
    let fees: Value = serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/coinbase/account/rest_transaction_summary.json"
    ))
    .expect("original account fee observation");
    let native_wall_ns = intake::archive::observation_time_ns(
        fees["captured_utc"].as_str().expect("original observation UTC"),
    )
    .expect("original source clock");
    let body = serde_json::to_string(&fees["payload"]).expect("original native payload");
    let manifest = json!({"captured_by":fees["source_ref"],"entries":[{
        "file":"rest_transaction_summary.json","method":fees["http_exchange"]["method"],
        "path":fees["http_exchange"]["target"],"params":{},
        "http_status":fees["http_exchange"]["status"],"fetched_at_utc":fees["captured_utc"],
        "bytes":body.len()
    }]});
    let archived = Envelope {
        seq: Seq(41),
        stamp: tape::clock::Stamp {
            wall_ns: 1_800_000_000_000_000_000,
            monotonic_ns: 7,
        },
        record: Record::Frame {
            stream_id: 0,
            origin: "capture".to_owned(),
            channel: "archive/entry".to_owned(),
            account: ACCOUNT.to_owned(),
            direction: Direction::In,
            kind: 200,
            payload: serde_json::to_vec(&json!({
                "schema":1,"origin":"coinbase","channel":"rest/transaction_summary",
                "manifest":serde_json::to_string(&manifest).expect("original query receipt"),
                "entry_index":0,"response":body
            }))
            .expect("archive container"),
        },
    };
    let mut fold = Fold::new();
    fold.load_default_venue_terms()
        .expect("original publisher declarations");
    let product_wall_ns = intake::archive::observation_time_ns(
        product["captured_utc"].as_str().expect("original product UTC"),
    )
    .expect("original product clock");
    let output = fold.take(&Envelope {
        seq: Seq(40),
        stamp: tape::clock::Stamp {
            wall_ns: product_wall_ns,
            monotonic_ns: 6,
        },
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
    assert!(output.decode_error.is_none());
    assert!(fold.take(&archived).decode_error.is_none());
    (fold, archived, native_wall_ns)
}

#[test]
fn production_query_preserves_the_original_observation_cut_and_clock() {
    let (fold, archived, native_wall_ns) = recorded_point();
    let (cut, at) = fold
        .view()
        .current_parameter_observation()
        .expect("retained native observation at the last cut");
    assert_eq!(cut, archived.seq.0);
    assert_eq!(fold.view().cut_u64(), cut + 1);
    assert!(at == view::terms::utc_from_wall_ns(native_wall_ns));
    assert!(fold.view().current_utc().expect("receipt clock") != at);

    let decision = recompute(fold.view()).expect("production query selection");
    let expected = json!({"original_cut":cut,"observed_utc_ns":native_wall_ns.to_string()});
    assert_eq!(decision.input_identity["parameter_query"], expected);
    assert_eq!(decision.input_identity["continuation"]["term_query"], expected);
    assert_eq!(decision.input_identity["evaluation_time"], native_wall_ns.to_string());
    assert!(decision.input_identity.get("parameter_query_reason").is_none());

    let (cold, _, _) = recorded_point();
    let replayed = recompute(cold.view()).expect("independent source reconstruction");
    assert_eq!(decision.input_identity, replayed.input_identity);
}

#[test]
fn a_later_record_or_conflicting_source_clock_cannot_reuse_the_snapshot() {
    let (fold, archived, native_wall_ns) = recorded_point();
    let mut later = fold.view().clone();
    later.advance(
        archived.seq.0 + 1,
        view::Stamp {
            wall_ns: archived.stamp.wall_ns + 1,
            monotonic_ns: archived.stamp.monotonic_ns + 1,
        },
    );
    let reason = match later.current_parameter_observation() {
        Ok(_) => panic!("the original snapshot does not extend to the next record"),
        Err(reason) => reason,
    };
    assert_eq!(reason, "the last recorded cut has no native parameter observation");
    let decision = recompute(&later).expect("effective-time query remains explicit");
    assert_eq!(
        decision.input_identity["parameter_query"],
        json!({"effective_utc_ns":(archived.stamp.wall_ns + 1).to_string()})
    );
    assert_eq!(decision.input_identity["parameter_query_reason"], reason);

    let original = &fold.view().agreement_term_observations(&account())[0];
    let mut conflicting = fold.view().clone();
    conflicting.apply(
        original.cut,
        view::Stamp {
            wall_ns: native_wall_ns + 1,
            monotonic_ns: original.stamp.monotonic_ns,
        },
        &Event::AgreementTermsObservation {
            agreement: account(),
            observation: Box::new(original.observation.clone()),
        },
    );
    assert!(matches!(
        conflicting.current_parameter_observation(),
        Err("the last recorded cut has conflicting native parameter observation clocks")
    ));

    let mut missing_source = view::View::new();
    missing_source.apply(
        original.cut,
        original.stamp,
        &Event::AgreementTermsObservation {
            agreement: account(),
            observation: Box::new(original.observation.clone()),
        },
    );
    assert!(matches!(
        missing_source.current_parameter_observation(),
        Err("the last native parameter observation has no retained original source")
    ));
}
