//! Where a recorded frame goes ([`codec::Codecs::plane`]), held to what the frame states: a frame
//! whose events are an account's goes to custody, one whose events are a book, a trade or a tick
//! goes to the market, each as its origin's declaration places the frame's channel. A catalog
//! fact may arrive in any plane, which holds the listings it touches. Run on every venue frame
//! among the fixtures that this build reads, under this build's declarations.
use codec::{declared, Place, Plane};
use serde_json::Value;
use view::Event;

/// The planes of which a frame stating `event` has to reach at least one.
fn required(event: &Event) -> &'static [Plane] {
    use Plane::{Catalog, Custody, Market};
    match event {
        Event::AccountTerms { .. }
        | Event::AccountLifecycle { .. }
        | Event::BalanceAttested { .. }
        | Event::PositionAttested { .. }
        | Event::CashPosting { .. }
        | Event::AccountEvidence { .. }
        | Event::PositionEvidence { .. }
        | Event::Fill { .. }
        | Event::OrderState { .. }
        | Event::AccountSourceServed { .. }
        | Event::WordStated { .. }
        | Event::OrderSubmitted { .. }
        | Event::OrderDispatched { .. } => &[Custody],
        Event::BookSnapshot { .. }
        | Event::BookUpdates { .. }
        | Event::TradePrint { .. }
        | Event::StreamTick { .. } => &[Market],
        // Custody must be able to reconstruct the request as well as our reply.
        Event::RfqSignal { .. } => &[Custody],
        Event::ListingDeclared { .. }
        | Event::AgreementTerms { .. }
        | Event::VenueTermDeclared(_)
        | Event::Determination { .. }
        | Event::SettlementFinalized { .. }
        | Event::OfficialRelease { .. }
        | Event::LifecycleSignal { .. }
        | Event::SourceServed { .. }
        | Event::SourceUnavailable { .. }
        | Event::Maintenance { .. }
        | Event::ClockReading { .. }
        | Event::ForecastIssued { .. } => &[Custody, Market, Catalog],
    }
}

/// The declared channel a fixture's frame was recorded on: its own, where a declaration binds
/// it, or the channel the endpoint or socket it names is declared under.
fn channel(origin: &str, recorded: &str) -> Option<&'static str> {
    let named = [
        ("kalshi", "kalshi/trade-api/ws/v2", "ws/v2"),
        ("kalshi", "kalshi.predictions.sbe.v1", "ws/v2"),
        ("kalshi", "external-api.kalshi.com/trade-api/v2/events", "rest/events"),
        ("kalshi", "external-api.kalshi.com/trade-api/v2/markets", "rest/markets"),
        ("kalshi", "external-api.kalshi.com/trade-api/v2/series", "rest/series"),
        ("kalshi", "external-api.kalshi.com/trade-api/v2/portfolio/balance", "rest/balance"),
        ("kalshi", "external-api.kalshi.com/trade-api/v2/portfolio/fills", "rest/fills"),
        ("kalshi", "external-api.kalshi.com/trade-api/v2/portfolio/orders", "rest/orders"),
        ("kalshi", "external-api.kalshi.com/trade-api/v2/portfolio/positions", "rest/positions"),
        ("kalshi", "external-api.kalshi.com/trade-api/v2/portfolio/settlements", "rest/settlements"),
        ("polymarket-us", "polymarket-us/v1/ws/markets", "ws/markets"),
        ("polymarket-us", "polymarket-us/v1/ws/private", "ws/private"),
        ("polymarket-us", "api.polymarket.us/v1/account/balances", "rest/balances"),
        ("polymarket-us", "api.polymarket.us/v1/portfolio/activities", "rest/activities"),
        ("polymarket-us", "api.polymarket.us/v1/portfolio/positions", "rest/positions"),
        ("polymarket-us", "api.polymarket.us/v1/orders/open", "rest/orders"),
        ("polymarket-us", "api.polymarket.us/v1/markets", "rest/markets"),
        ("polymarket-us", "gateway.polymarket.us/v1/events", "rest/events"),
        ("polymarket-us", "gateway.polymarket.us/v1/markets/{slug}/book", "rest/book"),
        ("coinbase", "coinbase/advanced-trade/ws/public", "ws/advanced"),
        ("coinbase", "coinbase/advanced-trade/ws/user", "ws/user"),
        ("coinbase", "api.coinbase.com/api/v3/brokerage/accounts", "rest/accounts"),
        ("coinbase", "api.coinbase.com/api/v3/brokerage/cfm/balance_summary", "rest/balance_summary"),
        ("coinbase", "api.coinbase.com/api/v3/brokerage/cfm/positions", "rest/cfm_positions"),
        ("coinbase", "api.coinbase.com/api/v3/brokerage/transaction_summary", "rest/transaction_summary"),
        ("coinbase", "api.coinbase.com/api/v3/brokerage/market/products/{product_id}", "rest/product"),
    ];
    named
        .iter()
        .find(|(o, r, _)| *o == origin && *r == recorded)
        .map(|(_, _, declared)| *declared)
}

fn base64(text: &str) -> Vec<u8> {
    const ALPHABET: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut bits: u32 = 0;
    let mut held = 0;
    let mut out = Vec::new();
    for byte in text.bytes().filter(|byte| *byte != b'=') {
        let Some(sextet) = ALPHABET.iter().position(|letter| *letter == byte) else {
            panic!("{byte} is no base64 letter");
        };
        bits = (bits << 6) | u32::try_from(sextet).expect("a sextet");
        held += 6;
        if held >= 8 {
            held -= 8;
            out.push(u8::try_from((bits >> held) & 0xff).expect("a byte"));
        }
    }
    out
}

fn fixtures(dir: &std::path::Path, found: &mut Vec<std::path::PathBuf>) {
    for entry in std::fs::read_dir(dir).expect("a fixture directory") {
        let path = entry.expect("an entry").path();
        if path.is_dir() {
            fixtures(&path, found);
        } else if path.extension().is_some_and(|ext| ext == "json") {
            found.push(path);
        }
    }
}

#[test]
fn a_recorded_frame_goes_to_the_plane_whose_facts_it_states() {
    let codecs = declared().expect("checked-in declarations");
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/evidence/fixtures");
    let mut paths = Vec::new();
    fixtures(&root, &mut paths);
    paths.sort();
    let mut checked = std::collections::BTreeMap::<(String, String, Plane), usize>::new();
    for path in &paths {
        let Ok(fixture) = serde_json::from_slice::<Value>(&std::fs::read(path).expect("a fixture")) else {
            continue;
        };
        let (Some(origin), Some(recorded)) = (
            fixture.get("origin").and_then(Value::as_str),
            fixture.get("channel").and_then(Value::as_str),
        ) else {
            continue;
        };
        let declared_channel = if codecs.binding(origin, recorded).is_ok() {
            recorded
        } else if let Some(named) = channel(origin, recorded) {
            named
        } else {
            continue;
        };
        let payload = match (fixture.get("payload"), fixture.get("payload_b64")) {
            (Some(Value::String(text)), _) => text.clone().into_bytes(),
            (Some(value), _) => serde_json::to_vec(value).expect("a JSON text"),
            (None, Some(Value::String(encoded))) => base64(encoded),
            (None, _) => continue,
        };
        let Ok(events) = codecs.decode(origin, declared_channel, "", 1, &payload) else {
            continue;
        };
        let place = match codecs.plane(origin, declared_channel, &payload) {
            Ok(place) => place,
            Err(why) => panic!("{}: a frame this build reads goes nowhere: {why}", path.display()),
        };
        for (at, event) in events.iter().enumerate() {
            let planes = required(event);
            assert!(
                planes.iter().any(|plane| place.has(*plane)),
                "{}: {origin} {declared_channel} goes to {place:?}, and its event {at} is {planes:?}'s",
                path.display()
            );
        }
        for plane in place.planes() {
            *checked
                .entry((origin.to_owned(), declared_channel.to_owned(), plane))
                .or_default() += 1;
        }
    }
    // The socket that carries all three planes' messages, and both of its encodings.
    let has = |origin: &str, channel: &str, plane: Plane| {
        checked
            .get(&(origin.to_owned(), channel.to_owned(), plane))
            .is_some_and(|count| *count > 0)
    };
    for plane in [Plane::Market, Plane::Custody, Plane::Catalog] {
        assert!(has("kalshi", "ws/v2", plane), "no Kalshi socket frame went to {plane:?}");
    }
    assert!(has("ibkr", "ibkr/tws-api", Plane::Custody));
    assert!(has("polymarket-us", "ws/private", Plane::Custody));
    assert!(has("polymarket-us", "ws/markets", Plane::Market));
    assert!(has("kalshi", "rest/fills", Plane::Custody));
    assert!(has("kalshi", "rest/markets", Plane::Catalog));
}

#[test]
fn pmus_requests_reach_market_and_custody() {
    let codecs = declared().expect("checked-in declarations");
    let both = Place::of(&[Plane::Custody, Plane::Market]);
    for name in ["rfq_created", "rfq_closed", "rfq_trade"] {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../rows/evidence/fixtures/polymarket-us")
            .join(format!("{name}.json"));
        let frame: Value = serde_json::from_slice(&std::fs::read(path).expect("fixture")).expect("json");
        let body = serde_json::to_vec(&frame["payload"]).expect("payload");
        assert!(matches!(codecs.plane("polymarket-us", "ws/private", &body), Ok(place) if place == both), "{name}");
    }
    assert!(matches!(codecs.plane("polymarket-us", "rest/rfqs", b"{}"), Ok(place) if place == both));
}

#[test]
fn a_recorders_request_goes_where_the_channel_it_asks_goes() {
    let codecs = declared().expect("checked-in declarations");
    let request = |origin: &str, channel: &str| {
        serde_json::json!({"schema": 1, "origin": origin, "channel": channel, "target": "/x", "page": 1})
            .to_string()
            .into_bytes()
    };
    let placed = |payload: Vec<u8>| codecs.plane("capture", "history/request", &payload);
    let one = |plane: Plane| Place::one(plane);
    assert!(matches!(placed(request("kalshi", "rest/fills")), Ok(place) if place == one(Plane::Custody)));
    assert!(matches!(placed(request("kalshi", "rest/events_open")), Ok(place) if place == one(Plane::Catalog)));
    let every = Place::of(&[Plane::Custody, Plane::Market, Plane::Catalog]);
    assert!(matches!(placed(request("polymarket-us", "rest/book")), Ok(place) if place == every));
    // A series that settles contracts is the market's and the catalog's.
    let weather = Place::of(&[Plane::Market, Plane::Catalog]);
    assert!(matches!(placed(request("kalshi", "rest/weather/{city}")), Ok(place) if place == weather));
    // A session on a socket that carries several planes' messages is each of those planes'.
    let session = serde_json::json!({"schema": 1, "origin": "kalshi", "account": "a", "host": "h",
        "tls_verified": true, "authenticated": true, "channel": "ws/v2"});
    assert!(matches!(
        codecs.plane("capture", "session/environment", session.to_string().as_bytes()),
        Ok(place) if place == every
    ));
    assert!(placed(request("kalshi", "rest/no_such_walk")).is_err());
    assert!(matches!(codecs.plane("kalshi", codec::DECLARATIONS, b"{}"), Ok(place) if place == every));
}

#[test]
fn maintenance_and_restated_terms_reach_each_reader_of_the_contract() {
    let codecs = declared().expect("declarations");
    let all = |origin: &str, channel: &str, frame: &[u8]| {
        let place = codecs.plane(origin, channel, frame).expect("declared frame");
        assert!(place.has(Plane::Custody) && place.has(Plane::Market) && place.has(Plane::Catalog));
    };
    all("kalshi-margin", "rest/margin_exchange_status", b"{}");
    all("kalshi-margin", "ws/margin", br#"{"type":"exchange_status"}"#);
    all("polymarket-us", "rest/book", b"{}");
    for kind in ["corporate_actions", "market_lifecycle_v2"] {
        let frame = serde_json::to_vec(&serde_json::json!({"type":kind})).expect("frame");
        let place = codecs.plane("kalshi-margin", "ws/margin", &frame).expect("declared frame");
        assert!(place.has(Plane::Catalog) && !place.has(Plane::Market) && !place.has(Plane::Custody));
    }
}

#[test]
fn recorded_market_close_reaches_catalog_and_market_without_settling_the_contract() {
    let codecs = declared().expect("checked-in declarations");
    let fixture: Value = serde_json::from_str(include_str!(
        "../../../../rows/evidence/fixtures/polymarket-us/book_closed_tier1.json"
    )).unwrap();
    let mut frame = fixture["payload"].clone();
    let payload = serde_json::to_vec(&frame).unwrap();
    let place = codecs.plane("polymarket-us", "ws/markets", &payload).unwrap();
    assert_eq!(place, Place::of(&[Plane::Custody, Plane::Market, Plane::Catalog]));
    for channel in ["ws/markets", "rest/book"] {
        let events = codecs.decode("polymarket-us", channel, "", 1, &payload).unwrap();
        assert!(events.iter().any(|event| matches!(event,
            Event::LifecycleSignal { kind: view::LifecycleKind::Closed, target, .. }
                if target.id().code() == b"cpc-btc-above-hr-2026-12-06-0900z-40300"
        )));
        assert!(!events.iter().any(|event| matches!(event, Event::Determination { .. })));
    }
    frame["marketData"]["state"] = "MARKET_STATE_UNRECOGNIZED".into();
    let unknown = serde_json::to_vec(&frame).unwrap();
    assert!(codecs.plane("polymarket-us", "ws/markets", &unknown).is_err());
}
