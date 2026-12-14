//! Declarations recorded by earlier releases, read in this build's grammar (`codec::superseded`):
//! IBKR's source declaration as release 64fc5d55 compiled it in and recorded it (tape 0436Z; its
//! measured awards name their series in words), and as release b8c89f05 did (tape 0536Z; its
//! awards state observations and no threshold). Each fixture is that release's
//! `rows/sources/ibkr.json`, the bytes it recorded.

use codec::superseded::{change, read_now};
use codec::terms::decode_venue_terms;
use codec::Codecs;
use serde_json::{json, Value};

fn fixture(name: &str) -> Vec<u8> {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("fixtures")
        .join("declarations")
        .join(name);
    std::fs::read(&path).expect("the recorded declaration is read")
}

/// The measured awards a declaration's terms state.
fn measured(declaration: &[u8]) -> Vec<Value> {
    let doc: Value = serde_json::from_slice(declaration).expect("a declaration is JSON");
    doc["terms"]
        .as_array()
        .expect("a declaration states terms")
        .iter()
        .filter_map(|term| term["rule"].get("measured").cloned())
        .collect()
}

fn binds_tws(declaration: &[u8]) {
    let mut codecs = Codecs::default();
    codecs.declare(declaration).expect("its readers bind");
    assert!(codecs.reader("ibkr", "tws/v228").is_ok());
}

#[test]
fn this_build_refuses_both_recorded_declarations_as_they_are() {
    assert!(decode_venue_terms(&fixture("ibkr_64fc5d55.json")).is_err());
    assert!(decode_venue_terms(&fixture("ibkr_b8c89f05.json")).is_err());
}

#[test]
fn a_declaration_from_before_the_observation_form_reads_without_its_measured_rules() {
    let recorded = fixture("ibkr_64fc5d55.json");
    assert_eq!(measured(&recorded).len(), 4);
    let now = read_now(&recorded, change("46ce4c2b").expect("a stated change"))
        .expect("the declaration reads now");
    assert!(measured(&now).is_empty());
    assert!(!decode_venue_terms(&now)
        .expect("every term reads")
        .is_empty());
    binds_tws(&now);
}

#[test]
fn a_declaration_from_before_the_named_threshold_binds_its_knot_at_the_strike() {
    let recorded = fixture("ibkr_b8c89f05.json");
    assert_eq!(measured(&recorded).len(), 4);
    let now = read_now(&recorded, change("b569f5ff").expect("a stated change"))
        .expect("the declaration reads now");
    let awards = measured(&now);
    assert_eq!(awards.len(), 4);
    for award in &awards {
        assert_eq!(award["threshold"], json!({ "from_listing": "strike" }));
    }
    assert!(!decode_venue_terms(&now)
        .expect("every term reads")
        .is_empty());
    binds_tws(&now);
}

#[test]
fn a_later_change_alone_does_not_read_an_earlier_form() {
    let recorded = fixture("ibkr_64fc5d55.json");
    let now = read_now(&recorded, change("b569f5ff").expect("a stated change"))
        .expect("the declaration reads now");
    assert!(decode_venue_terms(&now).is_err());
}

#[test]
fn a_change_no_history_states_is_none() {
    assert_eq!(change("00000000"), None);
    assert!(read_now(b"{}", codec::superseded::CHANGES.len() + 1).is_err());
}
