//! Controls for messages read by their declaration, on recorded payloads.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use codec::message::scan::{Doc, Value as Token};
use codec::message::{self, Frame, Message, Stated};
use exact::name::{Agreement, Quantity, Scoped};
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

const FRAME: Frame<'static> = Frame { origin: "kalshi", channel: "rest/markets", account: "", stream_id: 1 };

fn page_message() -> Message {
    Message::named("kalshi.markets_or_events").expect("declared in rows/sources/kalshi.json")
}

/// The coarsest of the steps a market's price bands state, which every band's step divides.
fn coarsest_step(market: &Value) -> Option<exact::num::Q> {
    let mut coarsest: Option<exact::num::Q> = None;
    for band in market["price_ranges"].as_array()? {
        let step = codec::num::read_q(band["step"].as_str()?.as_bytes())?;
        coarsest = match coarsest {
            Some(c) if !matches!(step.compare(&c), exact::num::Cmp::Greater) => Some(c),
            Some(_) | None => Some(step),
        };
    }
    coarsest
}

/// Every Kalshi catalog channel is read by the declared message, and on the recorded catalog
/// page each market states what its page states plus the rules its declaration names: the tick
/// is the coarsest step of its own bands, the notional's FixedPointDollars type states USD, and
/// each selected leg is its own event, market and side. Nothing the page does not state is
/// stated: no least fill, no payout copied from the notional, no payoff sides, no leg list as
/// one text.
#[test]
fn the_kalshi_catalog_is_read_by_its_declaration() {
    let codecs = codec::declared().expect("declarations");
    for channel in ["rest/markets", "rest/events", "rest/events_settled", "rest/historical_markets"] {
        let (reader, _) = codecs.reader("kalshi", channel).expect("bound");
        assert_eq!(reader.name(), "kalshi.markets_or_events", "{channel}");
    }
    let payload = catalog_page();
    let page: Value = serde_json::from_slice(&payload).expect("json");
    let stated = message::read(page_message(), FRAME, &payload).expect("declared");
    let declared = listings(&stated.events);
    let markets = page["markets"].as_array().expect("markets");
    assert_eq!(declared.len(), markets.len());
    for market in markets {
        let ticker = market["ticker"].as_str().expect("ticker");
        let params = declared.get(ticker.as_bytes()).expect("the market's listing");
        let scalar = |code: &str| {
            params.iter().find_map(|p| match &p.value {
                ParamValue::Scalar { value } if name(p) == code => Some(value.clone()),
                ParamValue::Scalar { .. }
                | ParamValue::Instant { .. }
                | ParamValue::Asset { .. }
                | ParamValue::Quantity { .. }
                | ParamValue::Flag { .. }
                | ParamValue::Legs { .. }
                | ParamValue::Agreement { .. }
                | ParamValue::Source { .. }
                | ParamValue::Inline { .. } => None,
            })
        };
        assert!(coarsest_step(market).is_some_and(|step| scalar("price_tick") == Some(step)), "{ticker}");
        let notional = codec::num::read_q(market["notional_value_dollars"].as_str().expect("notional").as_bytes());
        assert!(scalar("notional value") == notional, "{ticker}");
        assert!(params.iter().any(|p| name(p) == "quote_currency"
            && matches!(&p.value, ParamValue::Asset { asset } if *asset == codec::num::usd_asset())));
        let legs = match market["mve_selected_legs"].as_array() {
            Some(legs) => legs.len(),
            None => 0,
        };
        for index in 0..legs {
            for role in ["leg event", "leg market", "leg side"] {
                let stated = format!("{role}[{index}]");
                assert!(params.iter().any(|p| name(p) == stated), "{ticker} {stated}");
            }
        }
        // A market Kalshi states as a combination declares its legs: each selected market held
        // long where its side is yes and short where it is no, one of each to one combination.
        let declared_legs = stated
            .events
            .iter()
            .find_map(|event| {
                if let Event::ListingDeclared { listing, legs, .. } = event {
                    (listing.id().code() == ticker.as_bytes()).then(|| legs.clone())
                } else {
                    None
                }
            })
            .expect("the market's declaration");
        assert!(declared_legs.len() == legs, "{ticker}");
        for (leg, selected) in declared_legs.iter().zip(market["mve_selected_legs"].as_array().into_iter().flatten()) {
            assert!(leg.instrument.id().registry() == b"kalshi market", "{ticker}");
            assert!(leg.instrument.id().code() == selected["market_ticker"].as_str().expect("leg market").as_bytes(), "{ticker}");
            let long = match selected["side"].as_str() {
                Some("yes") => true,
                Some("no") => false,
                other => panic!("{ticker}: a recorded leg side {other:?}"),
            };
            assert!(matches!(leg.sign, exact::num::Sign::Pos) == long, "{ticker}");
            assert!(leg.ratio == exact::num::PosQ::one(), "{ticker}");
        }
        for unstated in ["least_fill", "full_payout", "payoff sides", "mve_selected_legs"] {
            assert!(params.iter().all(|p| name(p) != unstated), "{ticker} {unstated}");
        }
    }
}

/// A market's page states its lifecycle and its determination from its own status, result
/// and settlement fields, by the declared tables: a determined market is a preliminary
/// determination and no lifecycle signal, a finalized one both, a closed one a closed signal
/// only. A status the tables do not name states neither.
#[test]
fn a_market_page_states_its_lifecycle_and_determination_by_declared_tables() {
    let page = |status: &str| {
        format!(r#"{{"markets":[{{"ticker":"KX-T","market_type":"binary","status":"{status}","result":"yes","settlement_value_dollars":"1.0000","settlement_ts":"2026-12-11T03:16:02Z","expiration_value":"0.1682450"}}]}}"#)
    };
    let read = |status: &str| message::read(page_message(), FRAME, page(status).as_bytes()).expect("read");
    let kinds = |stated: &Stated| -> Vec<&'static str> {
        stated
            .events
            .iter()
            .map(|event| {
                if let Event::ListingDeclared { .. } = event {
                    "listing"
                } else if let Event::LifecycleSignal { .. } = event {
                    "lifecycle"
                } else if let Event::Determination { .. } = event {
                    "determination"
                } else {
                    "other"
                }
            })
            .collect()
    };
    let determined = read("determined");
    assert_eq!(kinds(&determined), ["listing", "determination"]);
    let Event::Determination { value, preliminary, label, stated_underlying, unit, .. } = &determined.events[1] else {
        panic!("a determination");
    };
    assert!(*preliminary && label == "yes" && *value == exact::num::Q::one());
    assert!(*unit == codec::num::usd_per_contract());
    assert!(stated_underlying.as_ref().is_some_and(|stated| stated.text == "0.1682450"
        && stated.value == codec::num::read_q(b"0.168245")));
    let finalized = read("finalized");
    assert_eq!(kinds(&finalized), ["listing", "lifecycle", "determination"]);
    let Event::LifecycleSignal { kind, detail, effective_at, .. } = &finalized.events[1] else {
        panic!("a lifecycle signal");
    };
    assert!(*kind == view::LifecycleKind::Finalized && detail == "yes");
    assert!(*effective_at == codec::num::parse_rfc3339("kalshi", "2026-12-11T03:16:02Z"));
    assert!(matches!(&finalized.events[2], Event::Determination { preliminary: false, .. }));
    assert_eq!(kinds(&read("closed")), ["listing", "lifecycle"]);
    assert_eq!(kinds(&read("active")), ["listing"]);
    // Every event is cited beside the listing it states.
    assert_eq!(finalized.events.len(), finalized.cited.len());
}

/// A market's WebSocket lifecycle declaration is read by its own declared record: the
/// recorded created message states the market's schedule, bands, rules and strike under the same
/// names the catalog page uses, and the event's lifecycle message states its series.
#[test]
fn a_kalshi_lifecycle_message_is_read_by_its_declaration() {
    let created = recorded_payload("kalshi/lifecycle_created.json");
    let events = codec::declared_frame("kalshi", "ws/v2", "", 1, &created).expect("created");
    let [Event::ListingDeclared { params, .. }] = events.as_slice() else {
        panic!("one listing declaration");
    };
    for stated in ["title", "primary rules", "secondary rules", "floor strike", "event", "close time", "custom_strike.basketball_team"] {
        assert!(params.iter().any(|p| name(p) == stated), "{stated}");
    }
    let doc: Value = serde_json::from_slice(&created).expect("json");
    if let Some(step) = coarsest_step(&doc["msg"]) {
        assert!(params.iter().any(|p| name(p) == "price_tick"
            && matches!(&p.value, ParamValue::Scalar { value } if *value == step)));
    }
    let event = recorded_payload("kalshi/lifecycle_event_lifecycle.json");
    let events = codec::declared_frame("kalshi", "ws/v2", "", 1, &event).expect("event");
    let [Event::AgreementTerms { params, .. }] = events.as_slice() else {
        panic!("one event's terms");
    };
    assert!(params.iter().any(|p| name(p) == "series"));
}

/// The parameters an event states, where it states its terms as parameters.
fn stated_params(event: &Event) -> Option<&Vec<Param>> {
    if let Event::ListingDeclared { params, .. }
    | Event::AgreementTerms { params, .. }
    | Event::AccountTerms { params, .. }
    | Event::BalanceAttested { params, .. } = event
    {
        Some(params)
    } else {
        None
    }
}

/// Every parameter of every statement is cited to the bytes it was read from: slicing the
/// payload at its span gives the token that parameter's value is the reading of. Returns how
/// many parameters were checked.
fn each_parameter_cites_its_own_token(payload: &[u8], stated: &Stated, frame: Frame<'_>) -> usize {
    assert_eq!(stated.events.len(), stated.cited.len());
    let mut cited = 0usize;
    for (event, citation) in stated.events.iter().zip(&stated.cited) {
        assert_eq!((citation.origin.as_str(), citation.channel.as_str()), (frame.origin, frame.channel));
        let params = stated_params(event).expect("a declared record states parameters");
        assert_eq!(params.len(), citation.spans.len());
        for (param, spans) in params.iter().zip(&citation.spans) {
            let at = name(param);
            if let [_, _, ..] = spans.as_slice() {
                // A reduction cites every value it is the coarsest of.
                let mut coarsest: Option<exact::num::Q> = None;
                for (start, stop) in spans {
                    let step = codec::num::read_q(&payload[*start..*stop]).expect("a decimal token");
                    coarsest = match coarsest {
                        Some(c) if !matches!(step.compare(&c), exact::num::Cmp::Greater) => Some(c),
                        Some(_) | None => Some(step),
                    };
                }
                assert!(matches!(&param.value, ParamValue::Scalar { value } if Some(value) == coarsest.as_ref()), "{at}");
                cited += 1;
                continue;
            }
            let [(start, stop)] = spans.as_slice() else {
                panic!("{at} is read from one token");
            };
            let token = &payload[*start..*stop];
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
                // A role names another field of the record: it is cited by that field's own token,
                // which the same statement states.
                ParamValue::Quantity { quantity } if quantity.id().registry() == b"declared parameter" => {
                    let named = params
                        .iter()
                        .zip(&citation.spans)
                        .find(|(p, _)| p.quantity == Quantity::of(Scoped::of(b"term", quantity.id().code())));
                    assert!(named.is_some_and(|(_, cited)| cited == spans), "{at}");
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
                // A denomination is stated by the figure its schema types; it cites that figure.
                ParamValue::Asset { .. } => assert!(codec::num::read_q(token).is_some(), "{at}"),
                ParamValue::Legs { .. } => panic!("{at}: no field declared here is a leg list"),
            }
            cited += 1;
        }
    }
    cited
}

#[test]
fn every_declared_parameter_cites_its_own_token() {
    let payload = catalog_page();
    let stated = message::read(page_message(), FRAME, &payload).expect("declared");
    assert!(stated.events.iter().all(|event| matches!(event, Event::ListingDeclared { .. })));
    let cited = each_parameter_cites_its_own_token(&payload, &stated, FRAME);
    assert!(cited > stated.events.len());
}

/// A page of archived positions, written the way the cited schema (kalshi_openapi c0d6c41f,
/// MarketPosition and EventPosition) states it; constructed, not recorded, because the
/// recorded pages are an account's. The tape's pages are compared with the hand reader they
/// replace by the census, not here.
const ARCHIVED_POSITIONS: &[u8] = br#"{"cursor":"","market_positions":[{"ticker":"KXHIGHNY-26DEC12-B45.5","exchange_index":1,"total_traded_dollars":"12.3400","position_fp":"0.00","market_exposure_dollars":"0.0000","realized_pnl_dollars":"-1.2500","fees_paid_dollars":"0.1700","last_updated_ts":"2026-12-12T21:05:00.123456Z","netting_enabled":true}],"event_positions":[{"event_ticker":"KXHIGHNY-26DEC12","total_cost_dollars":"12.3400","total_cost_shares_fp":"20.00","event_exposure_dollars":"0.0000","realized_pnl_dollars":"-1.2500","fees_paid_dollars":"0.1700"}]}"#;

fn decimal(name: &str, written: &str) -> Param {
    Param {
        quantity: Quantity::of(Scoped::of(b"term", name.as_bytes())),
        value: ParamValue::Scalar { value: codec::num::read_q(written.as_bytes()).expect("decimal") },
    }
}

/// The archived positions page is read by the declared message its channel is bound to, as
/// account terms of the frame's account, each record the venue's whole statement of its
/// position, every field the schema defines stated and cited.
#[test]
fn archived_positions_are_account_terms_stating_every_field_of_the_schema() {
    let frame = Frame { origin: "kalshi", channel: "rest/historical_positions", account: "acct", stream_id: 1 };
    let codecs = codec::declared().expect("declarations");
    let (reader, _) = codecs.reader(frame.origin, frame.channel).expect("bound");
    assert_eq!(reader.name(), "kalshi.archived_positions");
    let message = Message::named("kalshi.archived_positions").expect("declared");
    let stated = message::read(message, frame, ARCHIVED_POSITIONS).expect("read");
    assert_eq!(each_parameter_cites_its_own_token(ARCHIVED_POSITIONS, &stated, frame), 13);
    let [market, event] = stated.events.as_slice() else {
        panic!("one market position and one event position");
    };
    let Event::AccountTerms { replace_scope, origin, account, scope, params } = market else {
        panic!("a market position is account terms");
    };
    assert!(*replace_scope);
    assert_eq!((origin.as_str(), account.as_str()), ("kalshi", "acct"));
    assert!(*scope == Agreement::of(Scoped::of(b"kalshi archived position", b"KXHIGHNY-26DEC12-B45.5")));
    for expected in [
        decimal("position", "0.00"),
        decimal("exposure", "0.0000"),
        decimal("realized_pnl", "-1.2500"),
        decimal("fees_paid", "0.1700"),
        decimal("total_traded", "12.3400"),
        decimal("exchange_index", "1"),
    ] {
        assert!(params.contains(&expected), "{}", name(&expected));
    }
    let mut names: Vec<String> = params.iter().map(name).collect();
    names.sort();
    assert_eq!(
        names,
        [
            "exchange_index",
            "exposure",
            "fees_paid",
            "last_updated",
            "netting_enabled",
            "position",
            "realized_pnl",
            "total_traded"
        ]
    );
    let Event::AccountTerms { replace_scope, scope, params, .. } = event else {
        panic!("an event position is account terms");
    };
    assert!(*replace_scope);
    assert!(*scope == Agreement::of(Scoped::of(b"kalshi archived event", b"KXHIGHNY-26DEC12")));
    for expected in [
        decimal("exposure", "0.0000"),
        decimal("realized_pnl", "-1.2500"),
        decimal("fees_paid", "0.1700"),
        decimal("total_cost", "12.3400"),
        decimal("total_cost_shares", "20.00"),
    ] {
        assert!(params.contains(&expected), "{}", name(&expected));
    }
    assert_eq!(params.len(), 5);
    // Through the bindings, as a tape is read: the same statements.
    let decoded = codec::declared_frame(frame.origin, frame.channel, frame.account, 1, ARCHIVED_POSITIONS)
        .expect("decoded");
    let terms: Vec<&Event> =
        decoded.iter().filter(|event| matches!(event, Event::AccountTerms { .. })).collect();
    assert_eq!(terms.len(), 2);
    assert!(message::read(message, frame, br#"{"cursor":""}"#).is_err());
}

/// Every record and every message a declaration states cites a passage of an archived document:
/// the file is there, its bytes have the cited digest, and the passage's first text is in it
/// with its last text after it.
#[test]
fn every_declared_record_and_message_cites_a_passage_of_an_archived_document() {
    let rows = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows");
    let mut checked = 0usize;
    for entry in std::fs::read_dir(rows.join("sources")).expect("listing") {
        let path = entry.expect("entry").path();
        if path.extension().is_none_or(|x| x != "json") {
            continue;
        }
        let doc: Value = serde_json::from_slice(&std::fs::read(path).expect("read")).expect("json");
        // A relay cites the passage that says which publisher its channel carries, as a record
        // and a message cite theirs. The bindings a tape records ahead of its frames restate
        // the publisher alone, so the citation is held here, on the declarations as written.
        let stated = ["records", "messages", "relays"]
            .iter()
            .filter_map(|key| doc.get(*key).and_then(Value::as_object))
            .flat_map(|map| map.iter());
        for (name, statement) in stated {
            let citations = statement["provenance"].as_array().expect("provenance");
            assert!(!citations.is_empty(), "{name}");
            for citation in citations {
                let field = |key: &str| citation[key].as_str().expect("a citation's text");
                let bytes = std::fs::read(rows.join("evidence").join(field("file"))).expect("cited file");
                let digest = String::from_utf8(view::source::sha256_digest(&bytes).lower_hex())
                    .expect("hex");
                assert_eq!(digest, field("sha256"), "{name}");
                let at = |text: &str, from: usize| {
                    bytes[from..]
                        .windows(text.len())
                        .position(|window| window == text.as_bytes())
                        .map(|offset| from + offset)
                };
                let first = at(field("from"), 0).expect("the passage's first text");
                assert!(at(field("through"), first).is_some(), "{name}: the passage's last text");
                checked += 1;
            }
        }
    }
    assert!(checked > 0);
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
    assert_eq!(event_of(b"T".as_slice()), b"E");
    assert_eq!(event_of(b"U".as_slice()), b"E2");
}

/// The terms the build's declarations state are the terms its checkout's rows/sources state,
/// file by file: the compiled-in declarations are those files.
#[test]
fn the_declared_terms_are_the_checkouts_declarations() {
    let dir = codec::terms::locate_sources_dir().expect("rows/sources");
    let mut paths: Vec<PathBuf> = std::fs::read_dir(dir)
        .expect("listing")
        .map(|entry| entry.expect("entry").path())
        .filter(|path| path.extension().is_some_and(|x| x == "json"))
        .collect();
    paths.sort();
    let mut from_disk = Vec::new();
    for path in paths {
        from_disk.extend(codec::terms::decode_venue_terms(&std::fs::read(path).expect("read")).expect("terms"));
    }
    let declared = codec::terms::declared_terms().expect("declared");
    assert!(!declared.is_empty());
    assert!(declared == from_disk.as_slice());
}

fn recorded_payload(fixture: &str) -> Vec<u8> {
    let fixture: Value =
        serde_json::from_slice(&std::fs::read(fixtures().join(fixture)).expect("fixture")).expect("json");
    serde_json::to_vec(&fixture["payload"]).expect("payload")
}

/// The recorded PMUS balances page (a live read-only capture) is read by the declared message its
/// channel is bound to. Collateralized cash is `currentBalance - marginRequirement` (matching
/// `ACTIVITY_TYPE_TRADE` costs and `PositionResolution` payouts even when short positions carry
/// marginRequirement > 0), buyingPower what may be used, openOrders what is held. The venue wrote
/// lastUpdated null, so the balance has no instant. Every other figure the page states is a
/// parameter.
#[test]
fn pmus_balances_state_the_figures_the_page_states_and_compute_none() {
    let payload = recorded_payload("polymarket-us/account/rest_account_balances.json");
    let frame = Frame { origin: "polymarket-us", channel: "rest/balances", account: "acct", stream_id: 1 };
    let codecs = codec::declared().expect("declarations");
    let (reader, _) = codecs.reader(frame.origin, frame.channel).expect("bound");
    assert_eq!(reader.name(), "polymarket-us.balances");
    let message = Message::named("polymarket-us.balances").expect("declared");
    let stated = message::read(message, frame, &payload).expect("read");
    let [Event::BalanceAttested {
        origin,
        account,
        asset,
        total_cash,
        available,
        hold,
        net_liquidation,
        as_of,
        includes,
        params,
    }] = stated.events.as_slice()
    else {
        panic!("one balance");
    };
    assert_eq!((origin.as_str(), account.as_str()), ("polymarket-us", "acct"));
    assert!(*asset == codec::num::asset("USD"));
    let q = |written: &str| codec::num::read_q(written.as_bytes());
    assert!(*total_cash == q("155.4499"));
    assert!(*available == q("155.4499"));
    assert!(*hold == q("0"));
    assert!(net_liquidation.is_none() && as_of.is_none() && includes.is_none());
    let names: Vec<String> = params.iter().map(name).collect();
    for figure in ["availableToWithdraw", "unsettledFunds", "displayedCash"] {
        assert!(names.iter().any(|n| n == figure), "{figure}");
    }
    for slot in ["currentBalance", "marginRequirement", "buyingPower", "openOrders", "currency", "lastUpdated"] {
        assert!(names.iter().all(|n| n != slot), "{slot} fills a slot, not a parameter");
    }
    let [cited] = stated.cited.as_slice() else {
        panic!("one statement");
    };
    let mut slots: Vec<&str> = cited.slots.iter().map(|(slot, _)| *slot).collect();
    slots.sort_unstable();
    assert_eq!(slots, ["asset", "available", "hold", "total_cash", "total_cash"]);
    for (slot, (start, stop)) in &cited.slots {
        assert!(start < stop, "{slot}");
    }
    assert_eq!(each_parameter_cites_its_own_token(&payload, &stated, frame), params.len());

    // Positive control (exact recorded 2038Z payloads with open short positions):
    // BUY_SHORT credits currentBalance by +q*p_yes and increases marginRequirement by +q*$1, so
    // currentBalance - marginRequirement drops by exactly -cost (-0.033 on fermen).
    let seq_155 = br#"{"balances":[{"currentBalance":154.5534,"currency":"USD","lastUpdated":null,"buyingPower":130.9234,"assetNotional":0,"assetAvailable":0,"pendingCredit":0,"openOrders":0,"unsettledFunds":0,"pendingWithdrawals":[],"marginRequirement":23.63,"balanceReservation":0,"depositReservation":0,"bonusReservation":0,"displayedBonus":0,"displayedAvailableSoon":0,"displayedCash":130.9234,"availableToWithdraw":130.92,"bonusHold":0,"bonusPositions":null}]}"#;
    let seq_22694408 = br#"{"balances":[{"currentBalance":154.5704,"currency":"USD","lastUpdated":null,"buyingPower":130.8904,"assetNotional":0,"assetAvailable":0,"pendingCredit":0,"openOrders":0,"unsettledFunds":0,"pendingWithdrawals":[],"marginRequirement":23.68,"balanceReservation":0,"depositReservation":0,"bonusReservation":0,"displayedBonus":0,"displayedAvailableSoon":0,"displayedCash":130.8904,"availableToWithdraw":130.89,"bonusHold":0,"bonusPositions":null}]}"#;
    for (raw, expected_cash) in [(seq_155.as_slice(), "130.9234"), (seq_22694408.as_slice(), "130.8904")] {
        let evs = codec::declared_frame("polymarket-us", "rest/balances", "acct", 1, raw).expect("2038Z balance");
        let balances: Vec<&Event> = evs
            .iter()
            .filter(|e| matches!(e, Event::BalanceAttested { .. }))
            .collect();
        let [Event::BalanceAttested { total_cash, available, .. }] = balances.as_slice() else {
            panic!("one balance");
        };
        assert!(*total_cash == q(expected_cash));
        assert!(*available == q(expected_cash));
    }

    // Adversarial control: omitting marginRequirement while stating currentBalance fails closed
    // instead of silently fabricating marginRequirement = 0.
    let missing_margin = br#"{"balances":[{"currentBalance":154.5704,"currency":"USD","buyingPower":130.8904}]}"#;
    assert!(
        codec::declared_frame("polymarket-us", "rest/balances", "acct", 1, missing_margin).is_err(),
        "rest/balances omitting marginRequirement must fail closed"
    );
}

/// The WS balance snapshot is read by the same declared message (`balance_snapshot` record):
/// PMUS's WS balance schema omits `marginRequirement`, so it attests `available` (`buyingPower`)
/// and keeps `currentBalance` as a parameter without fabricating un-deducted `total_cash`.
/// The payload is the documented example (pmus_ws_private 4ddf75e5), not a recording.
#[test]
fn a_pmus_balance_snapshot_is_read_by_the_same_declaration() {
    let payload = recorded_payload("polymarket-us/account/ws_account_balances_snapshot.json");
    let events = codec::declared_frame("polymarket-us", "ws/private", "acct", 1, &payload).expect("read");
    let balances: Vec<&Event> =
        events.iter().filter(|event| matches!(event, Event::BalanceAttested { .. })).collect();
    let [Event::BalanceAttested { total_cash, available, hold, as_of, params, .. }] = balances.as_slice() else {
        panic!("one balance");
    };
    let q = |written: &str| codec::num::read_q(written.as_bytes());
    assert!(total_cash.is_none());
    assert!(*available == q("850.0"));
    assert!(hold.is_none() && as_of.is_none());
    assert!(params.iter().any(|p| name(p) == "currentBalance"));
}

/// The recorded Coinbase accounts page (a live read-only capture) is read by the declared
/// message its channel is bound to. Each account's cash is available plus hold, the identity its
/// schema states ("hold: amount being held for pending transfers against the available
/// balance"), summed exactly; its instant is updated_at, the last change, on Coinbase's clock.
#[test]
fn coinbase_accounts_state_available_hold_and_their_sum() {
    let payload = recorded_payload("coinbase/account/rest_accounts.json");
    let frame = Frame { origin: "coinbase", channel: "rest/accounts", account: "acct", stream_id: 1 };
    let codecs = codec::declared().expect("declarations");
    assert_eq!(codecs.reader(frame.origin, frame.channel).expect("bound").0.name(), "coinbase.accounts");
    let stated = message::read(Message::named("coinbase.accounts").expect("declared"), frame, &payload)
        .expect("read");
    let doc: Value = serde_json::from_slice(&payload).expect("json");
    let accounts = doc["accounts"].as_array().expect("accounts");
    assert_eq!(stated.events.len(), accounts.len());
    for (event, account) in stated.events.iter().zip(accounts) {
        let Event::BalanceAttested { asset, total_cash, available, hold, as_of, includes, .. } = event else {
            panic!("an account is a balance");
        };
        let q = |value: &Value| codec::num::read_q(value.as_str().expect("decimal text").as_bytes());
        let (stated_available, stated_hold) =
            (q(&account["available_balance"]["value"]), q(&account["hold"]["value"]));
        assert!(*asset == codec::num::asset(account["currency"].as_str().expect("currency")));
        assert!(*available == stated_available && *hold == stated_hold);
        let sum = stated_available.expect("available").add(&stated_hold.expect("hold"));
        assert!(*total_cash == Some(sum));
        let updated = account["updated_at"].as_str().expect("updated_at");
        assert!(*as_of == codec::num::parse_rfc3339("coinbase", updated));
        assert!(as_of.is_some() && includes.is_none());
    }
}

/// A PMUS balance change on the private stream is an attestation of the balance after it, at
/// the change's instant; the posting it describes is the activities page's, so no posting comes
/// of it. The payload is the documented example (pmus_ws_private 4ddf75e5), not a recording.
#[test]
fn a_pmus_balance_change_attests_the_balance_after_it_and_posts_nothing() {
    let payload = recorded_payload("polymarket-us/account/ws_account_balances_update.json");
    let events = codec::declared_frame("polymarket-us", "ws/private", "acct", 1, &payload).expect("read");
    assert!(events.iter().all(|event| !matches!(event, Event::CashPosting { .. })));
    let balances: Vec<&Event> =
        events.iter().filter(|event| matches!(event, Event::BalanceAttested { .. })).collect();
    let [Event::BalanceAttested { total_cash, available, hold, as_of, params, .. }] = balances.as_slice() else {
        panic!("one balance");
    };
    let q = |written: &str| codec::num::read_q(written.as_bytes());
    assert!(total_cash.is_none() && *available == q("849.445") && hold.is_none());
    assert!(*as_of == codec::num::parse_rfc3339("polymarket-us", "2024-01-15T10:30:00Z"));
    let names: Vec<String> = params.iter().map(name).collect();
    for stated in [
        "afterBalance.currentBalance",
        "beforeBalance.currentBalance",
        "beforeBalance.buyingPower",
        "entryType",
    ] {
        assert!(names.iter().any(|n| n == stated), "{stated}");
    }
}

/// A cash transfer the venue records is stated by its declaration (kalshi.json, records
/// deposit, deposit_fee, withdrawal and credit, cited to Kalshi's Deposit, Withdrawal and
/// CreditHistory schemas): its posting signed by its direction and the inputs of its declared
/// term, only once its status says the cash moved, under either spelling the schema gives
/// "applied", and its fee only where the venue charged one.
#[test]
fn kalshi_cash_transfers_are_stated_by_their_declarations() {
    fn postings(events: &[Event]) -> Vec<(String, exact::num::Q, String)> {
        events
            .iter()
            .filter_map(|event| {
                let Event::CashPosting { posting_id, amount, kind, .. } = event else {
                    return None;
                };
                Some((posting_id.clone(), amount.clone(), kind.clone()))
            })
            .collect()
    }
    fn inputs(events: &[Event]) -> Vec<(String, Vec<(String, exact::num::Q)>)> {
        events
            .iter()
            .filter_map(|event| {
                let Event::AccountEvidence { fact: view::AccountFact::PostingInputs { posting }, .. } = event else {
                    return None;
                };
                Some((posting.posting_id.clone(), posting.inputs.clone()))
            })
            .collect()
    }
    let q = |text: &str| exact::decimal::read(text.as_bytes(), exact::decimal::Exponents::None).expect("decimal");
    let deposits = br#"{"deposits":[
        {"id":"d1","status":"applied","type":"ach","amount_cents":12500,"fee_cents":0,"created_ts":1796000000,"finalized_ts":1796000600},
        {"id":"d2","status":"DepositStatusApplied","type":"debit","amount_cents":5000,"fee_cents":150,"created_ts":1796001000,"finalized_ts":1796001060},
        {"id":"d3","status":"pending","type":"ach","amount_cents":9900,"fee_cents":0,"created_ts":1796002000,"finalized_ts":null}
    ],"cursor":""}"#;
    let events = codec::declared_frame("kalshi", "rest/deposits", "kalshi-member", 1, deposits).expect("deposits");
    assert!(
        postings(&events) ==
        [
            ("dep:d1".to_owned(), q("125.00"), "deposit".to_owned()),
            ("dep:d2".to_owned(), q("50.00"), "deposit".to_owned()),
            ("dep_fee:d2".to_owned(), q("-1.50"), "deposit_fee".to_owned()),
        ]
    );
    assert!(
        inputs(&events) ==
        [
            ("dep:d1".to_owned(), vec![("instructed_amount".to_owned(), q("125.00")), ("direction".to_owned(), q("1"))]),
            ("dep:d2".to_owned(), vec![("instructed_amount".to_owned(), q("50.00")), ("direction".to_owned(), q("1"))]),
            ("dep_fee:d2".to_owned(), vec![("instructed_amount".to_owned(), q("1.50")), ("direction".to_owned(), q("-1"))]),
        ]
    );
    // The deposit's own facts the schema states beside the transfer are its terms, not dropped.
    assert!(events.iter().any(|event| matches!(event,
        Event::AccountTerms { scope, params, .. }
            if scope.id().code() == b"d1" && params.iter().any(|p| p.quantity.id().code() == b"payment type"))));
    // Posting times are the venue's finalized instants.
    assert!(events.iter().any(|event| matches!(event,
        Event::CashPosting { posting_id, effective_at: Some(at), .. }
            if posting_id == "dep:d1" && *at == codec::num::unix_secs_instant("kalshi", 1_796_000_600))));

    // A withdrawal debits its amount and its fee, at its finalized instant, or its creation where
    // the venue has not finalized it.
    let withdrawals = br#"{"withdrawals":[
        {"id":"w1","status":"WithdrawalStatusApplied","type":"ach","amount_cents":2000,"fee_cents":25,"created_ts":1796003000,"finalized_ts":null},
        {"id":"w2","status":"failed","type":"ach","amount_cents":700,"fee_cents":0,"created_ts":1796004000,"finalized_ts":1796004100}
    ]}"#;
    let events = codec::declared_frame("kalshi", "rest/withdrawals", "kalshi-member", 1, withdrawals).expect("withdrawals");
    assert!(postings(&events) == [("wd:w1".to_owned(), q("-20.25"), "withdrawal".to_owned())]);
    assert!(events.iter().any(|event| matches!(event,
        Event::CashPosting { effective_at: Some(at), .. } if *at == codec::num::unix_secs_instant("kalshi", 1_796_003_000))));

    let credits = br#"{"credits":[
        {"credit_id":"c1","type":"promotion","status":"applied","amount_dollars":"3.0000","reason":"KXTEST-1 refund","created_time":"2026-12-10T12:00:00Z"},
        {"credit_id":"c2","type":"promotion","status":"pending","amount_dollars":"9.0000","reason":"x","created_time":"2026-12-10T12:00:00Z"}
    ],"cursor":""}"#;
    let events = codec::declared_frame("kalshi", "rest/credit_history", "kalshi-member", 1, credits).expect("credits");
    assert!(postings(&events) == [("credit:c1".to_owned(), q("3.0000"), "credit".to_owned())]);

    // A page that holds no list of the declared records is refused, never read as empty.
    assert!(codec::declared_frame("kalshi", "rest/deposits", "kalshi-member", 1, br#"{"items":[]}"#).is_err());
}

/// A settlement is stated by its declaration (kalshi.json, record settlement, cited to Kalshi's
/// Settlement schema), as the recorded page states it: the revenue and the redemption of each YES
/// and NO pair as postings with their terms' inputs, the position it closes, and the
/// determination at the YES side's payout; a payout stated only in cents is read in cents.
#[test]
fn a_kalshi_settlement_is_stated_by_its_declaration() {
    let q = |text: &str| exact::decimal::read(text.as_bytes(), exact::decimal::Exponents::None).expect("decimal");
    let recorded: Value = serde_json::from_slice(
        &std::fs::read(fixtures().join("kalshi/account/rest_portfolio_settlements.json")).expect("fixture"),
    )
    .expect("json");
    let page = &recorded["payload"];
    let events = codec::declared_frame("kalshi", "rest/settlements", "kalshi-member", 1, &serde_json::to_vec(page).expect("page"))
        .expect("settlements");
    let ticker = "KXETH15M-26DEC031515-15";
    let posting = |id: &str| {
        events.iter().find_map(|event| {
            let Event::CashPosting { posting_id, amount, kind, .. } = event else {
                return None;
            };
            (posting_id == id).then(|| (amount.clone(), kind.clone()))
        })
    };
    assert!(posting(&format!("settle:{ticker}")) == Some((q("0"), "settlement_revenue".to_owned())));
    assert!(posting(&format!("pair:{ticker}")) == Some((q("10.37"), "pair_redemption".to_owned())));
    let revenue_inputs = events.iter().find_map(|event| {
        let Event::AccountEvidence { fact: view::AccountFact::PostingInputs { posting }, .. } = event else {
            return None;
        };
        (posting.posting_id == format!("settle:{ticker}")).then(|| posting.inputs.clone())
    });
    assert!(
        revenue_inputs ==
        Some(vec![
            ("yes_count".to_owned(), q("10.37")),
            ("yes_payout".to_owned(), q("1")),
            ("no_count".to_owned(), q("11.00")),
            ("no_payout".to_owned(), q("0")),
        ])
    );
    assert!(events.iter().any(|event| matches!(event,
        Event::PositionEvidence { fact: view::PositionFact::Posting { posting_id, quantity, .. }, .. }
            if *posting_id == format!("resolution:{ticker}") && *quantity == q("0.63"))));
    assert!(events.iter().any(|event| matches!(event,
        Event::Determination { value, label, preliminary: false, .. } if *value == q("1.0000") && label == "yes")));
    // The fee and the cost bases the venue states are the settlement's terms.
    assert!(events.iter().any(|event| matches!(event,
        Event::AccountTerms { params, .. } if params.iter().any(|p| p.quantity.id().code() == b"fee cost"))));

    // A scalar payout written only in cents is read in cents.
    let cents_only = br#"{"settlements":[{"ticker":"KXT-1","market_result":"scalar","yes_count_fp":"4.00","no_count_fp":"0.00","revenue":148,"value":37,"settled_time":"2026-12-03T20:15:04Z"}]}"#;
    let events = codec::declared_frame("kalshi", "rest/settlements", "kalshi-member", 1, cents_only).expect("cents");
    assert!(events.iter().any(|event| matches!(event, Event::Determination { value, .. } if *value == q("0.37"))));
    assert!(events.iter().any(|event| matches!(event,
        Event::CashPosting { posting_id, amount, .. } if posting_id == "settle:KXT-1" && *amount == q("1.48"))));
    // A result the schema does not name is refused.
    let odd = br#"{"settlements":[{"ticker":"KXT-2","market_result":"void","yes_count_fp":"1.00","no_count_fp":"0.00","revenue_dollars":"0","settled_time":"2026-12-03T20:15:04Z"}]}"#;
    assert!(codec::declared_frame("kalshi", "rest/settlements", "kalshi-member", 1, odd).is_err());
}

/// Kalshi's reply to a transfer between exchange shards is one record that is the whole payload:
/// the id Kalshi gave the transfer, stated for the account that asked, in the shape its OpenAPI
/// schema states (IntraExchangeInstanceTransferResponse); a body without the id is refused. The
/// replies Kalshi gave the transfers of 2026-12-14 are read in tests/incentive_messages.rs.
#[test]
fn a_kalshi_transfer_reply_states_the_transfers_id() {
    let reply = br#"{"transfer_id":"3f2b7c0e-5d1a-4c8e-9b6f-0a1d2e3f4a5b"}"#;
    let events = codec::declared_frame("kalshi", "rest/intra_exchange_instance_transfer", "kalshi-member", 1, reply)
        .expect("reply");
    let [Event::AccountTerms { account, scope, .. }] = events.as_slice() else {
        panic!("one statement about the transfer");
    };
    assert!(account == "kalshi-member");
    assert!(scope.id().registry() == b"kalshi exchange transfer");
    assert!(scope.id().code() == b"3f2b7c0e-5d1a-4c8e-9b6f-0a1d2e3f4a5b");
    assert!(codec::declared_frame("kalshi", "rest/intra_exchange_instance_transfer", "kalshi-member", 1, br#"{"error":{"code":"insufficient_balance"}}"#).is_err());
}

/// A pagination states only the members its kind reads: one more, as a renamed or misspelled
/// member would be, is refused rather than left unread.
#[test]
fn a_pagination_member_its_kind_does_not_read_is_refused() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources/polymarket-intl.json");
    let mut stated: serde_json::Value = serde_json::from_slice(&std::fs::read(path).expect("declaration")).expect("json");
    let read = |stated: &serde_json::Value| codec::terms::decode_venue_terms(&serde_json::to_vec(stated).expect("bytes"));
    assert!(read(&stated).is_ok());
    let pagination = stated["terms"]
        .as_array_mut()
        .expect("terms")
        .iter_mut()
        .find(|term| term["rule"]["kind"] == "feed_manifest")
        .expect("a feed manifest")["rule"]["rest_endpoints"][0]["pagination"]
        .as_object_mut()
        .expect("a pagination");
    pagination.insert("stamp_genesis".to_owned(), serde_json::Value::Bool(true));
    match read(&stated) {
        Ok(_) => panic!("a pagination member its kind does not read was read"),
        Err(why) => assert_eq!(why.detail, "cursor pagination states \"stamp_genesis\", which it does not read"),
    }
}

#[test]
fn a_position_total_is_distinct_from_unit_price_and_fees() {
    let payload = recorded_payload("kalshi/account/ws_market_position.json");
    let events = codec::declared_frame("kalshi", "ws/v2", "acct", 1, &payload).expect("market position");
    let q = |written: &str| codec::num::read_q(written.as_bytes()).expect("decimal");
    let [Event::PositionAttested { qty, basis, realized_pnl, .. }] = events.as_slice() else {
        panic!("one position");
    };
    assert!(*qty == q("100") && basis.principal == Some(q("50")));
    assert!(basis.entry_price.is_none() && basis.average_cost.is_none());
    assert!(basis.position_fee_cost == Some(q("0.5")) && basis.fees_paid == Some(q("1")));
    assert!(*realized_pnl == Some(q("10")));

    let rest = codec::declared_frame("kalshi", "rest/positions", "acct", 1, ARCHIVED_POSITIONS)
        .expect("position exposure");
    let basis = rest.iter().find_map(|event| {
        if let Event::PositionAttested { basis, .. } = event { Some(basis) } else { None }
    }).expect("REST position");
    assert!(basis.principal == Some(q("0")) && basis.position_fee_cost.is_none());
    assert!(basis.fees_paid == Some(q("0.17")));
}

/// A structured strike may supply the only bound, or a different precision
/// from the top-level price. Each number cites the token at its own path.
#[test]
fn nested_strikes_preserve_both_precisions_and_empty_caps() {
    let payload = include_bytes!("../fixtures/kalshi_custom_strike.json");
    let stated = message::read(page_message(), FRAME, payload).expect("settled market");
    let Event::ListingDeclared { params, .. } = &stated.events[0] else { panic!("listing") };
    assert!(params.contains(&decimal("custom_strike.floor_strike", "0.1349999")));
    assert!(params.contains(&decimal("custom_strike.round_digits", "7")));
    assert!(!params.iter().any(|p| matches!(name(p).as_str(), "floor strike" | "cap strike" | "custom_strike.cap_strike")));
    let index = params.iter().position(|p| name(p) == "custom_strike.floor_strike").expect("floor");
    let [(start, end)] = stated.cited[0].spans[index].as_slice() else { panic!("one token") };
    assert_eq!(&payload[*start..*end], b"0.1349999");

    // The two prices recorded for KXDOGE15M-26DEC030615-15 on 20261205T0700Z.
    let mut frame: Value = serde_json::from_slice(payload).expect("market");
    frame["markets"][0]["floor_strike"] = serde_json::json!(0.054105);
    frame["markets"][0]["custom_strike"]["floor_strike"] = serde_json::json!("0.0541052");
    let bytes = serde_json::to_vec(&frame).expect("two statements");
    let both = message::read(page_message(), FRAME, &bytes).expect("distinct bounds");
    let Event::ListingDeclared { params, .. } = &both.events[0] else { panic!("listing") };
    assert!(params.contains(&decimal("floor strike", "0.054105")));
    assert!(params.contains(&decimal("custom_strike.floor_strike", "0.0541052")));
}

#[test]
fn created_and_updated_lifecycle_messages_bind_the_same_structured_bounds() {
    for (file, nested) in [("kalshi/lifecycle_created.json", true), ("kalshi/lifecycle_metadata_updated.json", false)] {
        let mut frame: Value = serde_json::from_slice(&recorded_payload(file)).expect("lifecycle");
        let msg = &mut frame["msg"];
        let metadata = if nested { &mut msg["additional_metadata"] } else { msg };
        metadata["custom_strike"]["floor_strike"] = metadata["floor_strike"].clone();
        metadata["custom_strike"]["cap_strike"] = serde_json::json!("0");
        let bytes = serde_json::to_vec(&frame).expect("structured bounds");
        let events = codec::declared_frame("kalshi", "ws/v2", "", 1, &bytes).expect("lifecycle");
        let [Event::ListingDeclared { params, .. }] = events.as_slice() else { panic!("listing") };
        assert_eq!(params.iter().filter(|p| name(p) == "floor strike").count(), 1);
        assert_eq!(params.iter().filter(|p| name(p) == "custom_strike.floor_strike").count(), 1);
        assert!(params.contains(&decimal("custom_strike.cap_strike", "0")));
    }
}

/// Signed 2026-12-15 07:50Z responses. The fee maps retain one FX market with the
/// original decimal spelling. Zero settled cash and zero buying power are separate facts.
#[test]
fn margin_reads_private_account_snapshots_without_rounding_ticker_rates() {
    let balance = br#"{"settled_funds":"0.000000","subaccount_balances":[{"account_equity":"0.000000","available_balance":"0.000000","initial_margin":"0.0000","maintenance_margin":"0.0000","position_value":"0.000000","resting_orders_margin":"0.0000","subaccount":0,"subaccount_type":"cross"}]}"#;
    let risk = br#"{"positions":[],"total_maintenance_margin":"0.0000","total_position_notional":"0.0000"}"#;
    let fees = br#"{"maker_fee_rates":{"KXAUDUSDPERP":0.000029999999999999997},"taker_fee_rates":{"KXAUDUSDPERP":0.00017999999999999998}}"#;
    let codecs = codec::declared().expect("declarations");
    let origin = "kalshi-margin";
    let read = |channel: &str, payload: &[u8]| {
        assert!(codecs.plane(origin, channel, payload).unwrap() == codec::Place::one(codec::Plane::Custody));
        assert!(!codecs.broadcast(origin, channel, 1, payload).unwrap());
        codecs.decode(origin, channel, "member", 1, payload).unwrap()
    };
    let enabled = read("rest/margin_enabled", br#"{"enabled":true}"#);
    assert!(matches!(&enabled[..], [Event::AccountTerms { params, .. }]
        if matches!(params[0].value, ParamValue::Flag { value: true })));
    let balances = read("rest/margin_balance", balance);
    let [Event::BalanceAttested { total_cash, available: None, .. },
        Event::BalanceAttested { account, asset, total_cash: None, available, hold: None, net_liquidation, params, .. }]
        = &balances[..2] else { panic!("one account total and one subaccount") };
    assert!(matches!(balances[2], Event::AccountSourceServed { .. }));
    let zero = codec::num::read_q(b"0");
    assert!(*total_cash == zero && *available == zero && *net_liquidation == zero);
    assert!(account == "member" && *asset == codec::num::asset("USD"));
    assert!(params.contains(&decimal("resting_orders_margin", "0")));
    let risks = read("rest/margin_risk", risk);
    assert!(matches!(&risks[..], [Event::AccountTerms { scope, params, replace_scope: true, .. }]
        if scope.id().code() == b"risk" && params.contains(&decimal("total_position_notional", "0"))));
    let rates = read("rest/margin_fee_tiers", fees);
    let [Event::AccountTerms { account, scope, params, replace_scope: true, .. }] = rates.as_slice()
        else { panic!("one whole fee schedule") };
    assert!(account == "member" && scope.id().registry() == b"account" && scope.id().code() == b"fee_tiers");
    assert!(params.contains(&decimal("maker_rate.KXAUDUSDPERP", "0.000029999999999999997")));
    assert!(params.contains(&decimal("taker_rate.KXAUDUSDPERP", "0.00017999999999999998")));
    let frame = Frame { origin, channel: "rest/margin_fee_tiers", account: "member", stream_id: 1 };
    let message = Message::named("kalshi-margin.fee_tiers").unwrap();
    let cited = message::read(message, frame, fees).unwrap();
    assert_eq!(each_parameter_cites_its_own_token(fees, &cited, frame), 2);
    for broken in [
        r#"{"maker_fee_rates":{"x":1,"x":0},"taker_fee_rates":{}}"#,
        r#"{"maker_fee_rates":{"x":null},"taker_fee_rates":{}}"#,
        r#"{"maker_fee_rates":{"x":"bad"},"taker_fee_rates":{}}"#,
        r#"{"maker_fee_rates":[],"taker_fee_rates":{}}"#,
        r#"{"maker_fee_rates":{},"taker_fee_rates":{},"maker_rate.x":0}"#,
        r#"{"maker_fee_rates":{}}"#,
    ] {
        assert!(message::read(message, frame, broken.as_bytes()).is_err());
    }

    let mut folded = view::Folded::default();
    let stamp = view::Stamp { monotonic_ns: 1, wall_ns: 1 };
    folded.apply(0, stamp, &rates[0]);
    let rate = |f: &view::Folded| f.view.account_term_scalar(origin, "member", scope, b"maker_rate.KXAUDUSDPERP");
    assert!(rate(&folded) == codec::num::read_q(b"0.000029999999999999997"));
    let withdrawn = read("rest/margin_fee_tiers", br#"{"maker_fee_rates":{},"taker_fee_rates":{}}"#);
    folded.apply(1, stamp, &withdrawn[0]);
    assert!(rate(&folded).is_none());

    let mut positioned: Value = serde_json::from_slice(risk).unwrap();
    positioned["positions"] = serde_json::json!([{
        "subaccount":64,"subaccount_type":"isolated","market_ticker":"KXAUDUSDPERP",
        "position":"-1.00","mark_price":"0.6100","position_notional":"0.6100",
        "is_portfolio":true,"position_leverage":null
    }]);
    positioned["total_position_notional"] = "0.6100".into();
    let exposure = read("rest/margin_risk", &serde_json::to_vec(&positioned).unwrap());
    assert!(matches!(&exposure[1], Event::AccountTerms { account, scope, params, .. }
        if account == "member:sub:64" && scope.id().code() == b"KXAUDUSDPERP"
            && params.contains(&decimal("position", "-1")) && !params.iter().any(|p| name(p) == "position_leverage")));

    let mut restricted: Value = serde_json::from_slice(balance).unwrap();
    restricted.as_object_mut().unwrap().remove("settled_funds");
    let sub = &mut restricted["subaccount_balances"][0];
    sub["subaccount"] = 64.into();
    sub["available_balance"] = "12.0351".into();
    let restricted_events = read("rest/margin_balance", &serde_json::to_vec(&restricted).unwrap());
    assert!(matches!(&restricted_events[..], [Event::BalanceAttested { total_cash: None, .. },
        Event::AccountSourceServed { .. }, Event::AccountEvidence { .. }]));
    assert!(restricted_events.iter().any(|event| matches!(event,
        Event::BalanceAttested { account, available, .. }
        if account == "member:sub:64" && *available == codec::num::read_q(b"12.0351"))));
    restricted["subaccount_balances"][0]["subaccount"] = (-1).into();
    assert!(codecs.decode(origin, "rest/margin_balance", "member", 1, &serde_json::to_vec(&restricted).unwrap()).is_err());
}
