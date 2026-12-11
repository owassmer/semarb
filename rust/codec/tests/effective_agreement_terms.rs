use exact::name::{Agreement, Scoped};
use exact::schema::ParamValue;
use serde_json::Value;
use view::{Stamp, View};

fn take(view: &mut View, cut: u64, at: &exact::instant::UtcInstant, channel: &str, payload: &[u8]) {
    let wall_ns = match at.ticks_ns() {
        exact::num::Int::Of {
            sign: exact::num::Sign::Pos,
            mag,
        } => match mag.as_mag() {
            exact::num::Mag::Small { value } => *value,
            exact::num::Mag::Wide { .. } => panic!("original observation exceeds tape clock"),
        },
        exact::num::Int::Zero
        | exact::num::Int::Of {
            sign: exact::num::Sign::Neg,
            ..
        } => {
            panic!("original observation clock is positive")
        }
    };
    for event in
        codec::decode_frame("kalshi", channel, "", 1, payload).expect("actual public source")
    {
        view.apply(
            cut,
            Stamp {
                wall_ns,
                monotonic_ns: cut,
            },
            &event,
        );
    }
}

fn instant(text: &str) -> exact::instant::UtcInstant {
    codec::num::parse_rfc3339("kalshi", text).expect("native effective clock")
}

fn fee_type(parameters: &[exact::schema::Param]) -> &[u8] {
    let parameter = parameters
        .iter()
        .find(|parameter| parameter.quantity.id().code() == b"fee_type")
        .expect("native fee type");
    let ParamValue::Quantity { quantity } = &parameter.value else {
        panic!("native symbolic fee type");
    };
    quantity.id().code()
}

#[test]
fn original_scheduled_changes_bind_parameters_at_the_actual_effective_time() {
    let bytes = include_bytes!(
        "../../../rows/evidence/fixtures/kalshi/catalog/rest_series_fee_changes.raw.json"
    );
    let native: Value = serde_json::from_slice(bytes).expect("original complete public inventory");
    let rows = native["series_fee_change_arr"].as_array().expect("changes");
    assert_eq!(rows.len(), 107);
    let mut grouped = std::collections::BTreeMap::<&str, Vec<&Value>>::new();
    for row in rows {
        grouped
            .entry(row["series_ticker"].as_str().expect("native series"))
            .or_default()
            .push(row);
    }
    let (series, mut revisions) = grouped
        .into_iter()
        .find(|(_, revisions)| revisions.len() > 1)
        .expect("retained native series with several changes");
    revisions.sort_by_key(|row| row["scheduled_ts"].as_str().expect("effective timestamp"));
    let agreement = Agreement::of(Scoped::of(b"kalshi series", series.as_bytes()));
    let mut view = View::new();
    let receipt: Value = serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/kalshi/catalog/rest_series_fee_changes.receipt.json"
    ))
    .expect("original complete-inventory receipt");
    let received = instant(
        receipt["fetched_at_utc"]
            .as_str()
            .expect("original receipt UTC"),
    );
    take(&mut view, 1, &received, "rest/series_fee_changes", bytes);
    assert!(
        view.agreement_term_parameters_at(&agreement, &instant("2020-01-01T00:00:00Z"))
            .is_none(),
        "later acquisition must not fabricate the schedule before the first revision"
    );
    for row in revisions {
        let at = instant(row["scheduled_ts"].as_str().expect("effective timestamp"));
        let revision = view
            .agreement_terms_revision_at(&agreement, &at)
            .expect("applicable native revision");
        assert_eq!(
            revision.record_id,
            row["id"].as_str().expect("native change identity")
        );
        assert_eq!(
            fee_type(&revision.params),
            row["fee_type"].as_str().expect("native type").as_bytes()
        );
        assert!(view.has_retained_source(&revision.source));
        assert_eq!(view.agreement_term_parameter_names(&agreement).len(), 2);
    }
}

#[test]
fn snapshot_metadata_remains_metadata_and_conflicting_original_observations_are_refused() {
    let fixture: Value = serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/kalshi/catalog/rest_series_list.json"
    ))
    .expect("actual public snapshot");
    let body = &fixture["payload"];
    let row = &body["series"][0];
    let agreement = Agreement::of(Scoped::of(
        b"kalshi series",
        row["ticker"].as_str().expect("series").as_bytes(),
    ));
    let metadata_at = instant(
        row["last_updated_ts"]
            .as_str()
            .expect("original metadata update time"),
    );
    let mut view = View::new();
    let received = instant(
        fixture["captured_utc"]
            .as_str()
            .expect("original receipt UTC"),
    );
    take(
        &mut view,
        1,
        &received,
        "rest/series",
        &serde_json::to_vec(body).expect("native body"),
    );
    assert!(
        view.agreement_term_parameters_at(&agreement, &metadata_at)
            .is_none()
    );
    let observed = view
        .agreement_terms_observed_at(&agreement, 1)
        .expect("original observed fees");
    assert_eq!(
        fee_type(observed.params),
        row["fee_type"].as_str().expect("native type").as_bytes()
    );
    assert!(
        view.agreement_parameters(&agreement)
            .iter()
            .any(
                |parameter| parameter.quantity.id().code() == b"last_updated_ts"
                    && matches!(&parameter.value,
            ParamValue::Instant { value } if value == &metadata_at)
            ),
        "the original metadata timestamp remains available without becoming fee law"
    );
    let mut changed = body.clone();
    changed["series"][0]["fee_multiplier"] = serde_json::json!(2);
    take(
        &mut view,
        1,
        &received,
        "rest/series",
        &serde_json::to_vec(&changed).expect("adverse native body"),
    );
    assert!(
        view.agreement_terms_observed_at(&agreement, 1).is_none(),
        "receipt order cannot choose between conflicting values at the same original cut"
    );
    assert!(
        view.agreement_term_parameters_at(&agreement, &metadata_at)
            .is_none()
    );
}
