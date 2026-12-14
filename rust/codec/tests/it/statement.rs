//! What reads an inbound frame, and whether it is public, as the session states it for every step
//! (`SessionDecoder::statement`), under this build's declarations.

use std::path::Path;

use codec::{declared, SessionDecoder, StatedBy, DECLARATIONS};

fn session() -> SessionDecoder {
    SessionDecoder::with_codecs(declared().expect("this build's declarations"))
}

/// A file of the checkout, from the workspace root.
fn checkout(path: &str) -> Vec<u8> {
    let at = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").join(path);
    std::fs::read(&at).expect("the file is read")
}

/// A declaration an earlier release recorded (`tests/fixtures/declarations`).
fn recorded(name: &str) -> Vec<u8> {
    checkout(&format!("rust/codec/tests/fixtures/declarations/{name}"))
}

/// A recorder binary's digest, from its lowercase hex.
fn recorder(hex: &str) -> [u8; 32] {
    let mut out = [0u8; 32];
    for (k, byte) in out.iter_mut().enumerate() {
        *byte = u8::from_str_radix(&hex[2 * k..2 * k + 2], 16).expect("hex");
    }
    out
}

/// IBKR's declaration as release 64fc5d55 recorded it on tape 0436Z, and as b8c89f05 recorded it
/// on 0536Z, each with the digest of the binary that recorded it (`rows/recorders.json`).
const RECORDED: [(&str, &str); 2] = [
    ("ibkr_64fc5d55.json", "ad331282c609b7f884c50aa45a88312356dfde9ed61b0b7d5e9a134e77f1b0f0"),
    ("ibkr_b8c89f05.json", "169e1f77a753e55e024b78b59bc4b74f90aba81d0a18ad0de48a9222be3bfa9d"),
];

/// A declaration an earlier release recorded is judged as that release wrote it. Read in this
/// build's grammar through its recorder's row, each of IBKR's states 24 terms whose 55 citations
/// are all documents of the issuers' archives: public. Its bytes are not this build's, which a
/// judgement by this build's bundle took for private. Without its recorder's row it does not read
/// in this build's grammar, and a declaration that does not read is not public.
#[test]
fn a_declaration_an_earlier_release_recorded_is_public_by_what_its_terms_cite() {
    for (name, binary) in RECORDED {
        let declaration = recorded(name);
        let mut session = SessionDecoder::new();
        session.began(&recorder(binary)).expect("its recorder's row");
        let (by, public) = session
            .statement("ibkr", DECLARATIONS, 200, &declaration)
            .expect("stated");
        assert_eq!(by, None);
        assert!(public, "{name}");
        let (_, unread) = SessionDecoder::new()
            .statement("ibkr", DECLARATIONS, 200, &declaration)
            .expect("stated");
        assert!(!unread, "{name}");
    }
}

/// A document a source bundle records is public in a run that has taken a term citing it in the
/// issuers' archives, and not in a run that has not: the CME rule the first term of IBKR's
/// recorded declaration cites, as the archives hold it.
#[test]
fn a_bundled_document_is_public_where_a_term_the_run_took_cites_it() {
    let declaration = recorded("ibkr_64fc5d55.json");
    let doc: serde_json::Value = serde_json::from_slice(&declaration).expect("a declaration");
    let citation = &doc["terms"][0]["provenance"][0];
    let key = citation["doc_key"].as_str().expect("a document key");
    let file = citation["file"].as_str().expect("an archived file");
    let document = checkout(&format!("rows/evidence/{file}"));
    let binds = checkout("rows/sources/governing-document.json");

    let mut took = SessionDecoder::new();
    took.decode_inbound("governing-document", DECLARATIONS, "", 0, &binds)
        .expect("the document channels bind");
    took.began(&recorder(RECORDED[0].1)).expect("its recorder's row");
    took.decode_inbound("ibkr", DECLARATIONS, "", 0, &declaration)
        .expect("IBKR's terms read through its recorder's grammar");
    let (_, public) = took
        .statement("governing-document", key, 200, &document)
        .expect("stated");
    assert!(public);
    let (_, other) = took
        .statement("governing-document", key, 200, b"not that document")
        .expect("stated");
    assert!(!other);

    let mut not_taken = SessionDecoder::new();
    not_taken
        .decode_inbound("governing-document", DECLARATIONS, "", 0, &binds)
        .expect("the document channels bind");
    let (by, public) = not_taken
        .statement("governing-document", key, 200, &document)
        .expect("stated");
    assert!(by.is_some());
    assert!(!public);
}

#[test]
fn a_public_catalog_page_is_stated_by_its_binding_and_public() {
    let (by, public) = session()
        .statement("kalshi", "rest/markets", 200, b"{}")
        .expect("stated");
    assert_eq!(
        by,
        Some(StatedBy {
            origin: "kalshi".to_owned(),
            grammar: "rest/markets".to_owned(),
            reader: "kalshi.markets_or_events".to_owned(),
        })
    );
    assert!(public);
}

#[test]
fn an_account_page_is_stated_by_its_binding_and_not_public() {
    let (by, public) = session()
        .statement("kalshi", "rest/balance", 200, b"{}")
        .expect("stated");
    assert!(by.is_some());
    assert!(!public);
}

#[test]
fn a_channel_no_declaration_binds_is_stated_by_none_and_not_public() {
    let (by, public) = session()
        .statement("kalshi", "rest/nothing_declared", 200, b"{}")
        .expect("stated");
    assert_eq!(by, None);
    assert!(!public);
}
