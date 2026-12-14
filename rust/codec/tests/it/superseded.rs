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

fn digest(hex: &str) -> [u8; 32] {
    let mut out = [0u8; 32];
    for (byte, pair) in out.iter_mut().zip(hex.as_bytes().chunks(2)) {
        *byte = u8::from_str_radix(std::str::from_utf8(pair).expect("hex"), 16).expect("hex");
    }
    out
}

#[test]
fn the_recorders_rows_name_the_grammar_each_binary_wrote_its_declarations_in() {
    // tape-20261214T0436Z's recorder, capture built at 64fc5d55.
    let before_observations =
        digest("ad331282c609b7f884c50aa45a88312356dfde9ed61b0b7d5e9a134e77f1b0f0");
    // tape-20261214T0536Z's and 0615Z's recorder, capture built at b8c89f05.
    let before_thresholds =
        digest("169e1f77a753e55e024b78b59bc4b74f90aba81d0a18ad0de48a9222be3bfa9d");
    assert_eq!(
        Codecs::declarations_as_of(&before_observations).expect("the rows parse"),
        change("46ce4c2b")
    );
    assert_eq!(
        Codecs::declarations_as_of(&before_thresholds).expect("the rows parse"),
        change("b569f5ff")
    );
    // The operating tape's recorder from seq 140,597, which no CI build matches.
    let operating =
        digest("81448dff48561d3ede676858e5c67de173c408d435d9249e393cac4ee277e129");
    assert_eq!(
        Codecs::declarations_as_of(&operating).expect("the rows parse"),
        change("46ce4c2b")
    );
    // tape-20261214T1557Z's recorder, capture built at 23b3c437.
    let before_declared_subscriptions =
        digest("0e0e9ec9d63fb4c7d06b0af176b6b72901d99bcc5ba3683d4ca9a746151ee763");
    assert_eq!(
        Codecs::declarations_as_of(&before_declared_subscriptions).expect("the rows parse"),
        change("ws-subscribe-declared")
    );
    // Release 9a0a3dcb's recorder, the last capture built before the declared subscribe messages.
    let last_before_declared_subscriptions = digest("b57f9a1549c5c3f0dbd05ac9dda9a9050cbfdb148354fb05aced4e771e04bfcd");
    assert_eq!(
        Codecs::declarations_as_of(&last_before_declared_subscriptions).expect("the rows parse"),
        change("ws-subscribe-declared")
    );
    // Release daf22f25's recorder (tape-20261214T1737Z) and release 29cd6034's recorder:
    // declared subscribe messages, before history-streams.
    for hex in [
        "fc5cd99d60c52421e8c0e3b9454385237efc1622b053141b4130df14aa942f80",
        "8387fd2011b1d5e5938627cd35f2c1a514e7303273823af298fa42abfd68c5a3",
    ] {
        let before_history_streams = digest(hex);
        assert_eq!(
            Codecs::declarations_as_of(&before_history_streams).expect("the rows parse"),
            change("history-streams")
        );
    }
    assert_eq!(
        Codecs::declarations_as_of(&[7u8; 32]).expect("the rows parse"),
        None
    );
}

#[test]
fn a_change_no_history_states_is_none() {
    assert_eq!(change("00000000"), None);
    assert!(read_now(b"{}", codec::superseded::CHANGES.len() + 1).is_err());
}

/// The feed manifest a declaration states, as this build's grammar reads it.
fn ws_streams(declaration: &[u8]) -> Vec<view::WsStreamSpec> {
    decode_venue_terms(declaration)
        .expect("the declaration reads")
        .iter()
        .filter_map(|event| {
            let view::Event::VenueTermDeclared(term) = event else {
                return None;
            };
            let view::VenueTermRule::FeedManifest(manifest) = &term.rule else {
                return None;
            };
            Some(manifest.ws_streams.clone())
        })
        .flatten()
        .collect()
}

/// Release 23b3c437 declared each socket's subscription as one of four envelope grammars and the
/// channels to put in them. Read now, each of its seven socket-bearing declarations states the
/// subscription today's checked-in declaration states, message for message: the envelope
/// grammars read as the messages capture wrote from them.
#[test]
fn a_subscription_declared_as_an_envelope_grammar_reads_as_its_messages() {
    let first = change("ws-subscribe-declared").expect("a stated change");
    for origin in ["kalshi", "kalshi-margin", "polymarket-us", "coinbase", "deribit", "okx", "polymarket-intl"] {
        let recorded = fixture(&format!("23b3c437/{origin}.json"));
        assert!(decode_venue_terms(&recorded).is_err(), "{origin}: this build's grammar has no envelope grammars");
        let now = ws_streams(&read_now(&recorded, first).expect("the declaration reads now"));
        let today = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("../../rows/sources/{origin}.json"));
        let today = ws_streams(&std::fs::read(today).expect("today's declaration"));
        assert!(!now.is_empty(), "{origin} declares sockets");
        assert_eq!(now.len(), today.len(), "{origin}");
        for (then, today) in now.iter().zip(&today) {
            // A message is its JSON, whatever order its members were written in.
            let messages = |texts: &[String]| -> Vec<Value> {
                texts.iter().map(|text| serde_json::from_str(text).expect("a message is JSON")).collect()
            };
            assert_eq!(then.channel, today.channel);
            assert_eq!(messages(&then.subscribe.connect), messages(&today.subscribe.connect), "{origin} {}", then.channel);
            assert_eq!(messages(&then.subscribe.symbols), messages(&today.subscribe.symbols), "{origin} {}", then.channel);
            assert_eq!(messages(&then.subscribe.fixed_topics), messages(&today.subscribe.fixed_topics));
            // Today's OKX declaration no longer subscribes the mark price (8ed7bf6f), a change
            // to what is subscribed and not to the grammar: every topic declared today was
            // declared then.
            let then_topics = messages(&then.subscribe.symbol_topics);
            let today_topics = messages(&today.subscribe.symbol_topics);
            assert!(today_topics.iter().all(|topic| then_topics.contains(topic)), "{origin} {}", then.channel);
            assert!(!today_topics.is_empty() || then_topics.is_empty(), "{origin} {}", then.channel);
            assert_eq!(
                then.subscribe.remove.as_deref().map(|text| serde_json::from_str::<Value>(text).expect("JSON")),
                today.subscribe.remove.as_deref().map(|text| serde_json::from_str::<Value>(text).expect("JSON"))
            );
            assert_eq!(then.subscribe.symbols_need_auth, today.subscribe.symbols_need_auth);
            assert_eq!(then.subscribe.numbered, today.subscribe.numbered);
            assert_eq!(then.subscribe.refused, today.subscribe.refused);
            assert_eq!(then.subscribe.keepalive, today.subscribe.keepalive);
        }
    }
}
