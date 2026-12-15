//! Declarations recorded by earlier releases, read in this build's grammar (`codec::superseded`).
//! The early fixtures are releases' `rows/sources` files, written before declarations stated
//! their grammar: IBKR's as release
//! 64fc5d55 recorded it (tape 0436Z; its measured awards name their series in words), IBKR's as
//! b8c89f05 did (tape 0536Z; its awards state observations and no threshold), every
//! socket-bearing source as 23b3c437 did (tape 1557Z; each subscription an envelope grammar), and
//! every source with a history declaration as 29cd6034 did (the custody write-ahead release; its
//! history names `required_streams` and `stamp_genesis`). Coinbase 0757Z states its own grammar.

use std::path::{Path, PathBuf};

use codec::superseded::{change, read_recorded, stated, CHANGES, STATEMENT};
use codec::terms::decode_venue_terms;
use codec::{declared, Codecs, SessionDecoder, DECLARATIONS};
use serde_json::{json, Value};

fn fixture(name: &str) -> Vec<u8> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("fixtures")
        .join("declarations")
        .join(name);
    std::fs::read(&path).expect("the recorded declaration is read")
}

/// This build's checked-in declarations (`rows/sources`), each path with its bytes.
fn todays() -> Vec<(PathBuf, Vec<u8>)> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    let mut out: Vec<(PathBuf, Vec<u8>)> = std::fs::read_dir(&dir)
        .expect("rows/sources")
        .map(|entry| entry.expect("an entry").path())
        .filter(|path| path.extension().is_some_and(|extension| extension == "json"))
        .map(|path| {
            let bytes = std::fs::read(&path).expect("a checked-in declaration");
            (path, bytes)
        })
        .collect();
    out.sort();
    assert!(!out.is_empty());
    out
}

/// Every declaration a recorder wrote before this build's grammar, with how many of the changes
/// of [`CHANGES`] its grammar carried.
fn recorded() -> Vec<(String, usize)> {
    let mut out = vec![("ibkr_64fc5d55.json".to_owned(), 0), ("ibkr_b8c89f05.json".to_owned(), 1)];
    for origin in ["kalshi", "kalshi-margin", "polymarket-us", "coinbase", "deribit", "okx", "polymarket-intl"] {
        out.push((format!("23b3c437/{origin}.json"), 2));
    }
    for origin in ["coinbase", "ibkr", "kalshi", "polymarket-intl", "polymarket-us"] {
        out.push((format!("29cd6034/{origin}.json"), 3));
    }
    out
}

/// `declaration`, stating the grammar of a build that carried the first `carried` changes.
fn stating(declaration: &[u8], carried: usize) -> Vec<u8> {
    let mut doc: Value = serde_json::from_slice(declaration).expect("a declaration is JSON");
    let names: Vec<Value> = CHANGES
        .iter()
        .take(carried)
        .map(|change| Value::String(change.commit.to_owned()))
        .collect();
    doc.as_object_mut()
        .expect("a declaration is an object")
        .insert(STATEMENT.to_owned(), Value::Array(names));
    serde_json::to_vec(&doc).expect("JSON")
}

/// A declaration as JSON, whatever order its members were written in.
fn json_of(bytes: &[u8]) -> Value {
    serde_json::from_slice(bytes).expect("JSON")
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
fn recorded_conversion_status_is_supplied_only_when_the_earlier_writer_omitted_it() {
    // tape-20261215T0757Z, ledger 0, sequence 5. The next writer added the field under the same grammar.
    let recorded = fixture("coinbase_0757Z.json");
    let mut expected = json_of(&recorded);
    let grammar = expected.as_object_mut().unwrap().remove(STATEMENT).unwrap();
    let endpoint = expected["terms"]
        .as_array().unwrap().iter()
        .position(|term| term["rule"]["kind"] == "conversion_endpoint")
        .expect("recorded conversion route");
    let quote = json_of(include_bytes!("../fixtures/convert.json"));
    expected["terms"][endpoint]["rule"]["quote_status"] = quote["reply"]["trade"]["status"].clone();
    let read = read_recorded(&recorded).unwrap();
    assert_eq!(json_of(&read), expected);
    let mut session = SessionDecoder::new();
    session.decode_inbound("coinbase", DECLARATIONS, "", 0, &recorded).unwrap();

    let current = stated(&recorded).unwrap();
    assert!(session.decode_inbound("coinbase", DECLARATIONS, "", 0, &current).is_err());
    for status in [quote["reply"]["trade"]["status"].clone(), json!("OTHER"), Value::Null] {
        expected["terms"][endpoint]["rule"]["quote_status"] = status;
        let mut written = expected.clone();
        written[STATEMENT] = grammar.clone();
        let bytes = serde_json::to_vec(&written).unwrap();
        assert_eq!(json_of(&read_recorded(&bytes).unwrap()), expected);
    }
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
    let now = read_recorded(&recorded).expect("the declaration reads now");
    assert!(measured(&now).is_empty());
    assert!(!decode_venue_terms(&now).expect("every term reads").is_empty());
    binds_tws(&now);
}

#[test]
fn a_declaration_from_before_the_named_threshold_binds_its_knot_at_the_strike() {
    let recorded = fixture("ibkr_b8c89f05.json");
    assert_eq!(measured(&recorded).len(), 4);
    let now = read_recorded(&recorded).expect("the declaration reads now");
    let awards = measured(&now);
    assert_eq!(awards.len(), 4);
    for award in &awards {
        assert_eq!(award["threshold"], json!({ "from_listing": "strike" }));
    }
    assert!(!decode_venue_terms(&now).expect("every term reads").is_empty());
    binds_tws(&now);
}

/// A declaration that states no grammar is read through every change. Each change made before
/// declarations stated their grammar reads one already in its later form as it is, so on the
/// declaration every earlier grammar recorded, reading through every change is reading through
/// the changes from its own grammar on, member for member, and it reads in this build's grammar.
/// Today's declarations, in this build's grammar, every change reads as they are.
#[test]
fn every_change_reads_a_declaration_of_a_later_grammar_as_it_is() {
    for (name, carried) in recorded() {
        let bytes = fixture(&name);
        let through_every = read_recorded(&bytes).expect("it reads through every change");
        let from_its_own = read_recorded(&stating(&bytes, carried)).expect("it reads from its grammar");
        assert_eq!(json_of(&through_every), json_of(&from_its_own), "{name}");
        if let Err(why) = decode_venue_terms(&through_every) {
            panic!("{name}: its terms do not read now: {}", why.detail);
        }
        if let Err(why) = Codecs::default().declare(&through_every) {
            panic!("{name}: its readers do not bind now: {}", why.detail);
        }
    }
    for (path, bytes) in todays() {
        let now = read_recorded(&bytes).expect("today's declaration reads");
        assert_eq!(json_of(&now), json_of(&bytes), "{}", path.display());
    }
}

/// A declaration that states its grammar is read through the changes that grammar does not
/// carry, and no other. Today's, stated, reads as it is; b8c89f05's IBKR declaration stated as
/// b8c89f05 wrote it binds its knots at the strike; stated as if it carried the named threshold, it
/// is read without that change, and its awards with no threshold do not read.
#[test]
fn a_declaration_is_read_through_the_changes_its_grammar_does_not_carry() {
    for (path, bytes) in todays() {
        let now = read_recorded(&stated(&bytes).expect("stated")).expect("it reads");
        assert_eq!(json_of(&now), json_of(&bytes), "{}", path.display());
    }
    let recorded = fixture("ibkr_b8c89f05.json");
    let as_written = read_recorded(&stating(&recorded, 1)).expect("it reads");
    for award in measured(&as_written) {
        assert_eq!(award["threshold"], json!({ "from_listing": "strike" }));
    }
    let misstated = read_recorded(&stating(&recorded, 2)).expect("it parses");
    assert!(measured(&misstated).iter().all(|award| award.get("threshold").is_none()));
    assert!(decode_venue_terms(&misstated).is_err());
}

/// A declaration whose statement names a change this build does not state was written in a later
/// grammar than this build's, and is refused by that change; a statement that is no list of
/// changes is refused. Neither is read, so neither is public.
#[test]
fn a_declaration_in_a_later_grammar_is_refused_by_the_change_it_names() {
    let (_, today) = todays().into_iter().next().expect("a declaration");
    let mut later = json_of(&stated(&today).expect("stated"));
    later[STATEMENT]
        .as_array_mut()
        .expect("a list of changes")
        .push(Value::String("a-later-change".to_owned()));
    let later = serde_json::to_vec(&later).expect("JSON");
    let refusal = read_recorded(&later).expect_err("a later grammar");
    assert_eq!(
        refusal.detail,
        "written in a later declaration grammar than this build's: change a-later-change"
    );
    let (_, public) = SessionDecoder::new()
        .statement("kalshi", DECLARATIONS, 200, &later)
        .expect("stated");
    assert!(!public);
    let mut garbled = json_of(&today);
    garbled[STATEMENT] = json!("history-streams");
    assert!(read_recorded(&serde_json::to_vec(&garbled).expect("JSON")).is_err());
    assert_eq!(change("00000000"), None);
}

/// Every writer of this build states its grammar: the source bundle a recorder records, and the
/// declaration a tool records for an origin's readers. Each, read back, binds what it declares.
#[test]
fn every_writer_of_this_build_states_its_grammar() {
    let names: Vec<Value> = CHANGES
        .iter()
        .map(|change| Value::String(change.commit.to_owned()))
        .collect();
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    let bundle = codec::provenance::load_scoped_bundle(&dir, |_| false).expect("the public bundle");
    let mut declarations = 0;
    for frame in bundle.frames.iter().filter(|frame| frame.channel == DECLARATIONS) {
        declarations += 1;
        assert_eq!(json_of(&frame.payload)[STATEMENT], Value::Array(names.clone()), "{}", frame.origin);
        let mut session = SessionDecoder::new();
        if let Err(why) = session.decode_inbound(&frame.origin, DECLARATIONS, "", 0, &frame.payload) {
            panic!("{}: its declaration does not read back: {}", frame.origin, why.detail);
        }
    }
    assert!(declarations > 1);
    let kalshi = declared()
        .expect("this build's declarations")
        .declaration("kalshi")
        .expect("kalshi is bound");
    assert_eq!(json_of(&kalshi)[STATEMENT], Value::Array(names));
    let mut session = SessionDecoder::new();
    session
        .decode_inbound("kalshi", DECLARATIONS, "", 0, &kalshi)
        .expect("its readers bind");
    assert!(session.codecs().reader("kalshi", "rest/markets").is_ok());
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
    for origin in ["kalshi", "kalshi-margin", "polymarket-us", "coinbase", "deribit", "okx", "polymarket-intl"] {
        let recorded = fixture(&format!("23b3c437/{origin}.json"));
        assert!(decode_venue_terms(&recorded).is_err(), "{origin}: this build's grammar has no envelope grammars");
        let now = ws_streams(&read_recorded(&recorded).expect("the declaration reads now"));
        let today = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("../../rows/sources/{origin}.json"));
        let today = ws_streams(&std::fs::read(today).expect("today's declaration"));
        assert!(!now.is_empty(), "{origin} declares sockets");
        // Today's declaration may state streams added since (Deribit's ticker); every stream
        // declared then is declared today, in its place.
        assert!(now.len() <= today.len(), "{origin}");
        for (then, today) in now.iter().zip(&today) {
            // A message is its JSON, whatever order its members were written in.
            let messages = |texts: &[String]| -> Vec<Value> {
                texts.iter().map(|text| serde_json::from_str(text).expect("a message is JSON")).collect()
            };
            assert_eq!(then.channel, today.channel);
            assert_eq!(messages(&then.subscribe.connect), messages(&today.subscribe.connect), "{origin} {}", then.channel);
            assert_eq!(messages(&then.subscribe.symbols), messages(&today.subscribe.symbols), "{origin} {}", then.channel);
            // Today's Deribit declaration also subscribes every option's mark price by index
            // (markprice.options), a change to what is subscribed and not to the grammar: every
            // fixed topic declared then is declared today.
            let then_fixed = messages(&then.subscribe.fixed_topics);
            let today_fixed = messages(&today.subscribe.fixed_topics);
            assert!(then_fixed.iter().all(|topic| today_fixed.contains(topic)), "{origin} {}", then.channel);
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

/// The contract specs a declaration recorded on Dec 11 (the Ashburn recording, schema 1, terms
/// alone) states, as this build reads them: each reads with every member this build's spec of the
/// same id states and it does not (Coinbase's spot spec gains which product fields are its base,
/// its fee asset and its quote increment; PMUS's gains its settlement currency and its trading
/// close), and every member it states keeps its recorded value.
#[test]
fn a_contract_spec_recorded_before_its_members_reads_with_this_builds() {
    for origin in ["coinbase", "polymarket-us"] {
        let recorded = fixture(&format!("ashburn_20261211/{origin}.json"));
        let read: Value = serde_json::from_slice(&read_recorded(&recorded).expect("reads")).expect("json");
        let before: Value = serde_json::from_slice(&recorded).expect("json");
        let today: Value = serde_json::from_slice(
            &std::fs::read(Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("../../rows/sources/{origin}.json"))).expect("today's"),
        )
        .expect("json");
        let spec = |doc: &Value, id: &str| -> Option<serde_json::Map<String, Value>> {
            doc["terms"].as_array()?.iter().find(|term| term["id"] == id)?["rule"].as_object().cloned()
        };
        let mut filled = 0;
        for term in before["terms"].as_array().expect("terms") {
            if term["rule"]["kind"] != "contract_spec" {
                continue;
            }
            let id = term["id"].as_str().expect("an id");
            let (then, now, ours) = (spec(&before, id).expect("recorded"), spec(&read, id).expect("read"), spec(&today, id).expect("today's"));
            for (member, value) in &then {
                assert!(now.get(member) == Some(value), "{origin} {id}: {member} keeps its recorded value");
            }
            for (member, value) in &ours {
                if matches!(member.as_str(), "exchange" | "trading_close" | "settlement_currency") && !then.contains_key(member) {
                    assert!(now.get(member) == Some(value), "{origin} {id}: {member} reads as this build states it");
                    filled += 1;
                }
            }
        }
        assert!(filled > 0, "{origin}: Dec 11's contract specs predate members this build states");
    }
}
