//! Every declaration a recorder wrote on a recorded tape reads through that recorder's row in
//! rows/recorders.json. The fixtures are each distinct declaration the recorders the rows name
//! wrote, by the digest of its bytes; a change to the declaration grammar that leaves one of them
//! unread is a change without the row its recorder needs (codec::superseded).
use codec::Codecs;
use serde_json::Value;

fn fixtures() -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/declarations")
}

/// A recorder binary's digest, from its lowercase hex.
fn digest(hex: &str) -> [u8; 32] {
    let mut out = [0u8; 32];
    for (i, byte) in out.iter_mut().enumerate() {
        *byte = u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).expect("hex");
    }
    out
}

fn reads(declaration: &[u8]) -> bool {
    codec::terms::decode_venue_terms(declaration).is_ok() && Codecs::default().declare(declaration).is_ok()
}

#[test]
fn every_recorded_declaration_reads_through_its_recorders_row() {
    let index: Value = serde_json::from_slice(&std::fs::read(fixtures().join("recorded.json")).expect("index")).expect("json");
    let declarations = index["declarations"].as_array().expect("declarations");
    assert!(declarations.len() == 92);
    // Each recorder, and whether it wrote a declaration today's grammar alone does not read.
    let mut needs_its_row: std::collections::BTreeMap<String, bool> = std::collections::BTreeMap::new();
    for entry in declarations {
        let name = entry["digest"].as_str().expect("digest");
        let bytes = std::fs::read(fixtures().join("recorded").join(format!("{name}.json"))).expect("fixture");
        assert!(hex_of(view::source::sha256_digest(&bytes).bytes()) == name, "{name} is its digest");
        let read_as_recorded = reads(&bytes);
        for recorder in entry["recorders"].as_array().expect("recorders") {
            let recorder = recorder.as_str().expect("a recorder's digest");
            let unread = needs_its_row.entry(recorder.to_owned()).or_insert(false);
            *unread = *unread || !read_as_recorded;
            let declaration = match Codecs::declarations_as_of(&digest(recorder)).expect("the rows parse") {
                Some(first) => codec::superseded::read_now(&bytes, first).expect("the recorded grammar reads"),
                None => bytes.clone(),
            };
            assert!(reads(&declaration), "{name} ({}) as recorder {recorder} wrote it", entry["origin"]);
        }
    }
    // The rows are what reads them: every one of these recorders wrote a declaration that today's
    // grammar alone does not read.
    assert!(!needs_its_row.is_empty() && needs_its_row.values().all(|unread| *unread));
}

fn hex_of(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}
