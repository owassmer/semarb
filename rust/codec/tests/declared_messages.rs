//! Controls for messages read by their declaration, on recorded payloads.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use codec::message::scan::{Doc, Value as Token};
use codec::message::{self, Frame, Message};
use exact::schema::{Param, ParamValue};
use serde_json::Value;
use view::Event;

fn fixtures() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/evidence/fixtures")
}

fn json_files(dir: &Path, out: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(dir).expect("listing") {
        let path = entry.expect("entry").path();
        if path.is_dir() {
            json_files(&path, out);
        } else if path.extension().is_some_and(|x| x == "json") {
            out.push(path);
        }
    }
}

/// One scanned value against the same value as `serde_json` parsed it, and its span against
/// the bytes. Returns how many values were compared.
fn same(token: Token<'_>, value: &Value, bytes: &[u8], at: &str) -> usize {
    let (start, stop) = token.span();
    match value {
        Value::Null => {
            assert!(token.is_null(), "{at}");
            assert_eq!(&bytes[start..stop], b"null", "{at}");
            1
        }
        Value::Bool(flag) => {
            assert_eq!(token.flag(), Some(*flag), "{at}");
            1
        }
        Value::Number(number) => {
            assert_eq!(token.number(), Some(number.as_str()), "{at}");
            assert_eq!(&bytes[start..stop], number.as_str().as_bytes(), "{at}");
            1
        }
        Value::String(text) => {
            assert_eq!(token.text().as_deref(), Some(text.as_str()), "{at}");
            assert_eq!((bytes[start - 1], bytes[stop]), (b'"', b'"'), "{at}");
            1
        }
        Value::Array(items) => {
            let elements: Vec<Token<'_>> = token.elements().collect();
            assert_eq!(elements.len(), items.len(), "{at}");
            assert_eq!((bytes[start], bytes[stop - 1]), (b'[', b']'), "{at}");
            let mut compared = 1;
            for (index, (element, item)) in elements.into_iter().zip(items).enumerate() {
                compared += same(element, item, bytes, &format!("{at}[{index}]"));
            }
            compared
        }
        Value::Object(map) => {
            let members: Vec<Token<'_>> = token.members().collect();
            assert_eq!(members.len(), map.len(), "{at}");
            assert_eq!((bytes[start], bytes[stop - 1]), (b'{', b'}'), "{at}");
            let mut compared = 1;
            for member in members {
                let name = member.name().expect("a member has a name");
                let held = map.get(&*name).expect("the member serde_json read");
                compared += same(member, held, bytes, &format!("{at}.{name}"));
            }
            compared
        }
    }
}

/// The scanner and `serde_json` are two readers of one grammar. On every recorded fixture they
/// hold the same values, and every span the scanner reports is the token's own bytes.
#[test]
fn the_scanner_reads_every_recorded_fixture_as_serde_json_does() {
    let mut paths = Vec::new();
    json_files(&fixtures(), &mut paths);
    paths.sort();
    assert!(!paths.is_empty());
    let mut compared = 0usize;
    for path in paths {
        let bytes = std::fs::read(&path).expect("read");
        let parsed: Value = serde_json::from_slice(&bytes).expect("a fixture is JSON");
        let doc = match Doc::scan(&bytes) {
            Ok(doc) => doc,
            Err(why) => panic!("{}: {why}", path.display()),
        };
        let held = same(doc.root(), &parsed, &bytes, &path.display().to_string());
        assert_eq!(held, doc.len(), "{}", path.display());
        compared += held;
    }
    assert!(compared > paths_floor());
}

/// More values than there are fixtures, so the comparison above cannot pass on empty files.
fn paths_floor() -> usize {
    let mut paths = Vec::new();
    json_files(&fixtures(), &mut paths);
    paths.len()
}

fn name(param: &Param) -> String {
    String::from_utf8_lossy(param.quantity.id().code()).into_owned()
}

fn listings(events: &[Event]) -> BTreeMap<Vec<u8>, Vec<Param>> {
    events
        .iter()
        .filter_map(|event| {
            if let Event::ListingDeclared { listing, params, .. } = event {
                Some((listing.id().code().to_vec(), params.clone()))
            } else {
                None
            }
        })
        .collect()
}

fn catalog_page() -> Vec<u8> {
    let fixture: Value = serde_json::from_slice(
        &std::fs::read(fixtures().join("kalshi/rest_market_catalog.json")).expect("fixture"),
    )
    .expect("json");
    serde_json::to_vec(&fixture["payload"]).expect("payload")
}

const FRAME: Frame<'static> = Frame { origin: "kalshi", channel: "rest/markets" };

fn page_message() -> Message {
    Message::named("kalshi.catalog_page").expect("declared in rows/sources/kalshi.json")
}

/// What the hand-written reader computes and a record does not state: the least step over the
/// price bands, the least fill it types from a flag, the payout and currency it copies from
/// the notional, the sides it infers from two subtitles; and the legs it keeps as one text.
const NOT_STATED_BY_THE_RECORD: [&str; 6] = [
    "price_tick",
    "least_fill",
    "full_payout",
    "quote_currency",
    "payoff sides",
    "mve_selected_legs",
];

/// On a recorded page of Kalshi markets the reader `build.rs` writes from the declaration
/// states every parameter the hand-written reader states, value for value, apart from the
/// ones that reader computes. A member of `custom_strike` is stated under the same name; its
/// text is a source named by the path, where the hand reader named it another way.
#[test]
fn the_declared_kalshi_market_states_what_the_hand_reader_states() {
    let payload = catalog_page();
    let hand = codec::declared_frame("kalshi", "rest/markets", "", 1, &payload).expect("hand");
    let stated = message::read(page_message(), FRAME, &payload).expect("declared");
    let (hand, declared) = (listings(&hand), listings(&stated.events));
    assert!(!hand.is_empty());
    assert_eq!(hand.len(), declared.len());
    let mut compared = 0usize;
    for (ticker, hand_params) in &hand {
        let ticker_text = String::from_utf8_lossy(ticker);
        let params = declared.get(ticker).expect("the same listing");
        for param in hand_params {
            let name = name(param);
            if NOT_STATED_BY_THE_RECORD.contains(&name.as_str()) {
                continue;
            }
            if name.split('.').next() == Some("custom_strike") {
                assert!(params.iter().any(|p| p.quantity == param.quantity), "{ticker_text} {name}");
                continue;
            }
            assert!(params.contains(param), "{ticker_text}: {name} differs or is missing");
            compared += 1;
        }
        // What the record states and the hand reader folded away or left as one text.
        for stated in ["leg market[0]", "leg event[0]", "leg side[0]", "price range step[1]"] {
            assert!(params.iter().any(|p| name(p) == stated), "{ticker_text} {stated}");
        }
        assert!(params.iter().all(|p| !NOT_STATED_BY_THE_RECORD.contains(&name(p).as_str())));
    }
    assert!(compared > hand.len());
}

/// Every parameter is cited to the bytes it was read from: slicing the payload at its span
/// gives the token that parameter's value is the reading of.
#[test]
fn every_declared_parameter_cites_its_own_token() {
    let payload = catalog_page();
    let stated = message::read(page_message(), FRAME, &payload).expect("declared");
    assert_eq!(stated.events.len(), stated.cited.len());
    let mut cited = 0usize;
    for (event, citation) in stated.events.iter().zip(&stated.cited) {
        assert_eq!((citation.origin.as_str(), citation.venue), ("kalshi", "kalshi"));
        assert_eq!(citation.channel, "rest/markets");
        let Event::ListingDeclared { params, .. } = event else {
            continue;
        };
        assert_eq!(params.len(), citation.spans.len());
        for (param, spans) in params.iter().zip(&citation.spans) {
            let [(start, stop)] = spans.as_slice() else {
                panic!("{} is read from one token", name(param));
            };
            let token = &payload[*start..*stop];
            let at = name(param);
            match &param.value {
                ParamValue::Scalar { value } => {
                    assert!(codec::num::read_q(token).as_ref() == Some(value), "{at}");
                }
                ParamValue::Flag { value } => {
                    let written = if *value { b"true".as_slice() } else { b"false".as_slice() };
                    assert_eq!(token, written, "{at}");
                }
                ParamValue::Agreement { agreement } => {
                    assert_eq!(token, agreement.id().code(), "{at}");
                }
                ParamValue::Quantity { quantity } => assert_eq!(token, quantity.id().code(), "{at}"),
                ParamValue::Source { source } => assert_eq!(token, source.id().code(), "{at}"),
                ParamValue::Inline { text, .. } => {
                    // A text holding an escape is cited as written, which is not its text.
                    if !token.contains(&b'\\') {
                        assert_eq!(token, text.bytes(), "{at}");
                    }
                }
                ParamValue::Instant { .. } => assert!(!token.is_empty(), "{at}"),
                ParamValue::Asset { .. } | ParamValue::Legs { .. } => {
                    panic!("{at}: no declared Kalshi market field is an asset or a leg list")
                }
            }
            cited += 1;
        }
    }
    assert!(cited > stated.events.len());
}

/// A token that is not encoded as declared is kept as it is written, under the declared name.
/// A member the declaration does not name is kept under its path. A withheld member, a null
/// and an empty text state nothing. A payload with none of the message's places, and a record
/// that names no subject, are refused.
#[test]
fn what_a_record_holds_is_kept_as_written_or_refused_never_guessed() {
    let read = |payload: &[u8]| message::read(page_message(), FRAME, payload);
    let stated = read(br#"{"markets":[{"ticker":"T","floor_strike":"abc","cap_strike":null,"new_field":{"a":[2,true,"x",null,""]},"status":"open","title":"","close_time":"soon"}]}"#)
        .expect("read");
    let params = listings(&stated.events).remove(b"T".as_slice()).expect("listing T");
    let mut names: Vec<String> = params.iter().map(name).collect();
    names.sort();
    assert_eq!(
        names,
        ["close time", "floor strike", "new_field.a[0]", "new_field.a[1]", "new_field.a[2]"]
    );
    for param in &params {
        let kept_as_text = matches!(&param.value, ParamValue::Inline { .. });
        let written_as_text = ["close time", "floor strike", "new_field.a[2]"].contains(&name(param).as_str());
        assert_eq!(kept_as_text, written_as_text, "{}", name(param));
    }
    assert!(read(br#"{"error":"not found"}"#).is_err());
    assert!(read(br#"{"markets":[{"title":"no ticker"}]}"#).is_err());
    assert!(read(br#"{"markets":[{"ticker":""}]}"#).is_err());
    assert!(read(br#"{"markets":[{"ticker":"T","ticker":"U"}]}"#).is_err());
    assert!(read(br#"{"markets":[]}"#).expect("an empty page").events.is_empty());
    // A market listed under its event takes the event's key where it does not state its own.
    let nested = read(br#"{"events":[{"event_ticker":"E","mutually_exclusive":true,"markets":[{"ticker":"T"},{"ticker":"U","event_ticker":"E2"}]}]}"#)
        .expect("read");
    assert_eq!(nested.events.len(), 3);
    let by_listing = listings(&nested.events);
    let event_of = |ticker: &[u8]| {
        by_listing[ticker]
            .iter()
            .find_map(|param| match &param.value {
                ParamValue::Agreement { agreement } if name(param) == "event" => {
                    Some(agreement.id().code().to_vec())
                }
                ParamValue::Agreement { .. }
                | ParamValue::Scalar { .. }
                | ParamValue::Instant { .. }
                | ParamValue::Asset { .. }
                | ParamValue::Quantity { .. }
                | ParamValue::Flag { .. }
                | ParamValue::Legs { .. }
                | ParamValue::Source { .. }
                | ParamValue::Inline { .. } => None,
            })
            .expect("an event")
    };
    assert_eq!(event_of(b"T"), b"E");
    assert_eq!(event_of(b"U"), b"E2");
}
