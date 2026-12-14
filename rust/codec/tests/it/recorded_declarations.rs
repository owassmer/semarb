//! Every declaration a recorder wrote on a recorded tape reads as this build reads a recorded
//! declaration (codec::superseded::read_recorded). The fixtures are each distinct declaration the
//! recorders rows/recorders.json names wrote, by the digest of its bytes, with the recorders that
//! wrote each. None states its grammar, so each is read through every change; a change to the
//! declaration grammar that leaves one of them unread is a change whose reading of the earlier
//! form superseded::CHANGES does not state.
use codec::Codecs;
use serde_json::Value;

fn fixtures() -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/declarations")
}

fn reads(declaration: &[u8]) -> bool {
    codec::terms::decode_venue_terms(declaration).is_ok() && Codecs::default().declare(declaration).is_ok()
}

#[test]
fn every_recorded_declaration_reads_as_this_build_reads_a_recorded_declaration() {
    let index: Value = serde_json::from_slice(&std::fs::read(fixtures().join("recorded.json")).expect("index")).expect("json");
    let declarations = index["declarations"].as_array().expect("declarations");
    assert!(declarations.len() == 92);
    // Each recorder, and whether it wrote a declaration today's grammar alone does not read.
    let mut needs_reading: std::collections::BTreeMap<String, bool> = std::collections::BTreeMap::new();
    for entry in declarations {
        let name = entry["digest"].as_str().expect("digest");
        let bytes = std::fs::read(fixtures().join("recorded").join(format!("{name}.json"))).expect("fixture");
        assert!(hex_of(view::source::sha256_digest(&bytes).bytes()) == name, "{name} is its digest");
        let read_as_recorded = reads(&bytes);
        let declaration = codec::superseded::read_recorded(&bytes).expect("the recorded grammar reads");
        assert!(reads(&declaration), "{name} ({})", entry["origin"]);
        for recorder in entry["recorders"].as_array().expect("recorders") {
            let recorder = recorder.as_str().expect("a recorder's digest");
            let unread = needs_reading.entry(recorder.to_owned()).or_insert(false);
            *unread = *unread || !read_as_recorded;
        }
    }
    // The reading is what reads them: every one of these recorders wrote a declaration that today's
    // grammar alone does not read.
    assert!(!needs_reading.is_empty() && needs_reading.values().all(|unread| *unread));
}

fn hex_of(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}
