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

const FRAME: Frame<'static> = Frame { origin: "kalshi", channel: "rest/markets", account: "" };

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
                    panic!("{at}: no field declared here is an asset or a leg list")
                }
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
    let frame = Frame { origin: "kalshi", channel: "rest/historical_positions", account: "acct" };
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
        let stated = ["records", "messages"]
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
/// channel is bound to. The page's own figures fill the slots: currentBalance the cash,
/// buyingPower what may be used, openOrders what is held. The venue wrote lastUpdated null, so
/// the balance has no instant. Every other figure the page states is a parameter, and nothing
/// is computed.
#[test]
fn pmus_balances_state_the_figures_the_page_states_and_compute_none() {
    let payload = recorded_payload("polymarket-us/account/rest_account_balances.json");
    let frame = Frame { origin: "polymarket-us", channel: "rest/balances", account: "acct" };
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
    for figure in ["availableToWithdraw", "marginRequirement", "unsettledFunds", "displayedCash"] {
        assert!(names.iter().any(|n| n == figure), "{figure}");
    }
    for slot in ["currentBalance", "buyingPower", "openOrders", "currency", "lastUpdated"] {
        assert!(names.iter().all(|n| n != slot), "{slot} fills a slot, not a parameter");
    }
    let [cited] = stated.cited.as_slice() else {
        panic!("one statement");
    };
    let mut slots: Vec<&str> = cited.slots.iter().map(|(slot, _)| *slot).collect();
    slots.sort_unstable();
    assert_eq!(slots, ["asset", "available", "hold", "total_cash"]);
    for (slot, (start, stop)) in &cited.slots {
        assert!(start < stop, "{slot}");
    }
    assert_eq!(each_parameter_cites_its_own_token(&payload, &stated, frame), params.len());
}

/// The WS balance snapshot is the same declared message, reached through the private stream's
/// reader; its record states no openOrders and no lastUpdated, so the balance states no hold and
/// no instant. The payload is the documented example (pmus_ws_private 4ddf75e5), not a recording.
#[test]
fn a_pmus_balance_snapshot_is_read_by_the_same_declaration() {
    let payload = recorded_payload("polymarket-us/account/ws_account_balances_snapshot.json");
    let events = codec::declared_frame("polymarket-us", "ws/private", "acct", 1, &payload).expect("read");
    let balances: Vec<&Event> =
        events.iter().filter(|event| matches!(event, Event::BalanceAttested { .. })).collect();
    let [Event::BalanceAttested { total_cash, available, hold, as_of, .. }] = balances.as_slice() else {
        panic!("one balance");
    };
    let q = |written: &str| codec::num::read_q(written.as_bytes());
    assert!(*total_cash == q("1000.0"));
    assert!(*available == q("850.0"));
    assert!(hold.is_none() && as_of.is_none());
}

/// The recorded Coinbase accounts page (a live read-only capture) is read by the declared
/// message its channel is bound to. Each account's cash is available plus hold, the identity its
/// schema states ("hold: amount being held for pending transfers against the available
/// balance"), summed exactly; its instant is updated_at, the last change, on Coinbase's clock.
#[test]
fn coinbase_accounts_state_available_hold_and_their_sum() {
    let payload = recorded_payload("coinbase/account/rest_accounts.json");
    let frame = Frame { origin: "coinbase", channel: "rest/accounts", account: "acct" };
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
    assert!(*total_cash == q("999.445") && *available == q("849.445") && hold.is_none());
    assert!(*as_of == codec::num::parse_rfc3339("polymarket-us", "2024-01-15T10:30:00Z"));
    let names: Vec<String> = params.iter().map(name).collect();
    for stated in ["beforeBalance.currentBalance", "beforeBalance.buyingPower", "entryType"] {
        assert!(names.iter().any(|n| n == stated), "{stated}");
    }
}
