use exact::name::{Agreement, Scoped};
use exact::schema::ParamValue;
use serde_json::Value;
use view::{Stamp, View};

fn take(view: &mut View, cut: u64, channel: &str, payload: &[u8]) {
    for event in codec::decode_frame("kalshi", channel, "", 1, payload).expect("actual public source") {
        view.apply(cut, Stamp { wall_ns: 1_797_000_000_000_000_000 + cut, monotonic_ns: cut }, &event);
    }
}

fn instant(text: &str) -> exact::instant::UtcInstant {
    codec::num::parse_rfc3339("kalshi", text).expect("native effective clock")
}

fn fee_type(parameters: &[exact::schema::Param]) -> &[u8] {
    let parameter = parameters.iter().find(|parameter| parameter.quantity.id().code() == b"fee_type")
        .expect("native fee type");
    let ParamValue::Quantity { quantity } = &parameter.value else { panic!("native symbolic fee type"); };
    quantity.id().code()
}

#[test]
fn original_scheduled_changes_bind_parameters_at_the_actual_effective_time() {
    let bytes = include_bytes!("../../../rows/evidence/fixtures/kalshi/catalog/rest_series_fee_changes.raw.json");
    let native: Value = serde_json::from_slice(bytes).expect("original complete public inventory");
    let rows = native["series_fee_change_arr"].as_array().expect("changes");
    assert_eq!(rows.len(), 107);
    let mut grouped = std::collections::BTreeMap::<&str, Vec<&Value>>::new();
    for row in rows {
        grouped.entry(row["series_ticker"].as_str().expect("native series")).or_default().push(row);
    }
    let (series, mut revisions) = grouped.into_iter().find(|(_, revisions)| revisions.len() > 1)
        .expect("retained native series with several changes");
    revisions.sort_by_key(|row| row["scheduled_ts"].as_str().expect("effective timestamp"));
    let agreement = Agreement::of(Scoped::of(b"kalshi series", series.as_bytes()));
    let mut view = View::new();
    take(&mut view, 1, "rest/series_fee_changes", bytes);
    assert!(view.agreement_term_parameters_at(&agreement, &instant("2020-01-01T00:00:00Z")).is_none(),
        "later acquisition must not fabricate the schedule before the first revision");
    for row in revisions {
        let at = instant(row["scheduled_ts"].as_str().expect("effective timestamp"));
        let revision = view.agreement_terms_revision_at(&agreement, &at).expect("applicable native revision");
        assert_eq!(revision.record_id, row["id"].as_str().expect("native change identity"));
        assert_eq!(fee_type(&revision.params), row["fee_type"].as_str().expect("native type").as_bytes());
        assert!(view.has_retained_source(&revision.source));
        assert_eq!(view.agreement_term_parameter_names(&agreement).len(), 2);
    }
}

#[test]
fn snapshot_metadata_clock_and_conflicting_native_change_do_not_rewrite_the_past() {
    let fixture: Value = serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/kalshi/catalog/rest_series_list.json")).expect("actual public snapshot");
    let body = &fixture["payload"];
    let row = &body["series"][0];
    let agreement = Agreement::of(Scoped::of(b"kalshi series", row["ticker"].as_str().expect("series").as_bytes()));
    let at = instant(row["last_updated_ts"].as_str().expect("original metadata update time"));
    let mut view = View::new();
    take(&mut view, 1, "rest/series", &serde_json::to_vec(body).expect("native body"));
    assert!(view.agreement_term_parameters_at(&agreement, &instant("2026-01-01T00:00:00Z")).is_none());
    assert_eq!(fee_type(view.agreement_term_parameters_at(&agreement, &at).expect("native metadata")),
        row["fee_type"].as_str().expect("native type").as_bytes());

    let mut changed = body.clone();
    changed["series"][0]["fee_multiplier"] = serde_json::json!(2);
    take(&mut view, 2, "rest/series", &serde_json::to_vec(&changed).expect("adverse native body"));
    assert!(view.agreement_term_parameters_at(&agreement, &at).is_none(),
        "receipt order cannot settle conflicting values at the same original update identity");
}
