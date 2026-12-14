//! What reads an inbound frame, and whether it is public, as the session states it for every step
//! (`SessionDecoder::statement`), under this build's declarations.

use codec::{declared, SessionDecoder, StatedBy};

fn session() -> SessionDecoder {
    SessionDecoder::with_codecs(declared().expect("this build's declarations"))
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
