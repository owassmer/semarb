//! An agreement that is not a listing (a series, an event, a collection, a milestone) states its
//! terms through `View::agreement_params`, resolved as a listing's are. The control is Kalshi's
//! recorded milestone (rows/evidence/fixtures/kalshi/lifecycle_milestone_updated.json), served on
//! the REST channel its reader declares (`rest/milestones`, kalshi.milestones), whose declared
//! title comes back as the inline passage it is.
use exact::name::{Agreement, Scoped};
use exact::schema::ParamValue;
use serde_json::{json, Value};
use view::Stamp;

fn recorded_milestone() -> Value {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../rows/evidence/fixtures/kalshi/lifecycle_milestone_updated.json");
    let fixture: Value =
        serde_json::from_slice(&std::fs::read(path).expect("recorded fixture")).expect("JSON");
    fixture["payload"]["msg"]["milestone"].clone()
}

#[test]
fn an_agreement_that_is_not_a_listing_states_its_terms() {
    let milestone = recorded_milestone();
    let id = milestone["id"].as_str().expect("milestone id").to_owned();
    let title = milestone["title"].as_str().expect("milestone title").to_owned();
    let page = serde_json::to_vec(&json!({ "milestones": [milestone] })).expect("JSON");
    let events =
        codec::declared_frame("kalshi", "rest/milestones", "", 1, &page).expect("declared reader");
    let mut view = view::Folded::default();
    let stamp = Stamp {
        wall_ns: 1_796_608_723_046_855_000,
        monotonic_ns: 1,
    };
    for event in &events {
        view.apply(0, stamp, event);
    }
    let agreement = Agreement::of(Scoped::of(b"kalshi milestone", id.as_bytes()));
    assert!(view.listing(&agreement).is_none(), "a milestone is not a listing");
    let params = view.agreement_params(&agreement).expect("terms stated on the milestone");
    let inline: Vec<&[u8]> = params
        .iter()
        .filter_map(|p| {
            if let ParamValue::Inline { text, .. } = &p.value {
                Some(text.bytes())
            } else {
                None
            }
        })
        .collect();
    assert!(
        inline.contains(&title.as_bytes()),
        "its recorded title comes back as an inline passage"
    );
    let unstated = Agreement::of(Scoped::of(b"kalshi milestone", b"never-stated"));
    assert!(view.agreement_params(&unstated).is_none());
}
