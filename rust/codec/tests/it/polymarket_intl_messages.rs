//! Polymarket's public market channel and its CLOB market walk, read by their declarations
//! (rows/sources/polymarket-intl.json) from bytes recorded off wss://ws-subscriptions-clob.polymarket.com
//! and https://clob.polymarket.com. A market is a condition, and each of its outcome tokens is a
//! listing with the condition's question and tick. On the socket a frame is told apart by its
//! event type; the books sent on subscription arrive as one JSON array of frames; a price change
//! sets the level it names; and the keepalive's "PONG" states nothing.
use exact::num::Q;
use serde_json::Value;
use view::{Event, LevelOp};

fn fixture(name: &str) -> Value {
    let file = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../rows/evidence/fixtures/polymarket-intl")
        .join(format!("{name}.json"));
    let mut frame: Value = serde_json::from_slice(&std::fs::read(file).expect("fixture")).expect("json");
    frame["payload"].take()
}

fn read(name: &str) -> Result<Vec<Event>, codec::DecodeError> {
    let payload = fixture(name);
    codec::declared_frame("polymarket-intl", "ws/market", "", 1, &serde_json::to_vec(&payload).expect("payload"))
}

/// The decimal a venue writes as a JSON string.
fn q(value: &Value) -> Q {
    let text = value.as_str().expect("a decimal written as text");
    exact::decimal::read(text.as_bytes(), exact::decimal::Exponents::UpTo { greatest: 64 }).expect("decimal")
}

fn token(id: &str) -> exact::name::Agreement {
    exact::name::Agreement::of(exact::name::Scoped::of(b"polymarket-intl token", id.as_bytes()))
}

#[test]
fn the_books_sent_on_subscription_are_each_a_whole_book() {
    let frame = fixture("ws_books");
    let stated = frame.as_array().expect("a list of frames").clone();
    let events = read("ws_books").expect("books");
    assert!(events.len() == stated.len() && stated.len() > 1);
    for (event, book) in events.iter().zip(&stated) {
        let Event::BookSnapshot { listing, extent, bids, asks, sequence, .. } = event else {
            panic!("a book snapshot");
        };
        assert!(*listing == token(book["asset_id"].as_str().expect("token")));
        assert!(matches!(extent, exact::schema::BookExtent::Full));
        // The subscribe snapshot comes from a cache and is unsequenced.
        assert!(sequence.is_none());
        let levels = |side: &str| book[side].as_array().expect("levels").clone();
        assert!(bids.len() == levels("bids").len() && asks.len() == levels("asks").len());
        for (level, stated) in bids.iter().zip(levels("bids")).chain(asks.iter().zip(levels("asks"))) {
            assert!(level.price == q(&stated["price"]) && level.qty == q(&stated["size"]));
        }
    }
}

#[test]
fn a_price_change_sets_the_level_it_names_on_its_token_with_its_sequence_where_it_has_one() {
    for (name, sequenced) in [("ws_price_change", false), ("ws_price_change_sequenced", true)] {
        let frame = fixture(name);
        let changes = frame["price_changes"].as_array().expect("changes").clone();
        let events = read(name).expect(name);
        let updates: Vec<_> = events
            .iter()
            .flat_map(|event| {
                let Event::BookUpdates { listing, updates, sequence, .. } = event else {
                    panic!("{name}: level updates");
                };
                updates.iter().map(move |update| (listing.clone(), update.clone(), *sequence))
            })
            .collect();
        assert!(updates.len() == changes.len() && !changes.is_empty(), "{name}");
        for ((listing, update, sequence), change) in updates.iter().zip(&changes) {
            assert!(*listing == token(change["asset_id"].as_str().expect("token")), "{name}");
            let side = match change["side"].as_str() {
                Some("BUY") => exact::schema::Side::Buy,
                Some("SELL") => exact::schema::Side::Sell,
                other => panic!("{name}: a recorded side {other:?}"),
            };
            assert!(update.side == side && update.price == q(&change["price"]) && update.qty == q(&change["size"]), "{name}");
            assert!(matches!(update.op, LevelOp::SetLevel));
            assert!(*sequence == change["seq"].as_u64() && sequence.is_some() == sequenced, "{name}");
        }
    }
}

/// A trade as the venue sends it: the taker's side, price and size on the token, at the venue's
/// instant. The venue names no trade (its transaction_hash is empty), so the print has no id.
#[test]
fn a_last_trade_is_a_print_on_its_token_and_the_venue_names_no_trade() {
    let payload = fixture("ws_last_trade");
    assert!(payload["transaction_hash"] == "");
    let events = read("ws_last_trade").expect("a last trade reads");
    assert!(events.len() == 1);
    let Event::TradePrint { origin, listing, side, price, qty, trade_id, event_ts, sending_ts } = &events[0] else {
        panic!("a last trade is a trade print");
    };
    assert!(origin == "polymarket-intl");
    assert!(*listing == token(payload["asset_id"].as_str().expect("asset")));
    assert!(*side == Some(exact::schema::Side::Buy) && payload["side"] == "BUY");
    assert!(*price == q(&payload["price"]) && *qty == q(&payload["size"]));
    assert!(trade_id.is_empty());
    assert!(event_ts.is_some() && sending_ts.is_none());
}

#[test]
fn the_keepalives_reply_states_nothing() {
    assert!(codec::declared_frame("polymarket-intl", "ws/market", "", 1, b"PONG").expect("PONG").is_empty());
}

#[test]
fn each_outcome_token_is_a_listing_under_its_condition_with_the_question_and_tick() {
    let page = std::fs::read(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../rows/evidence/sources/e07cf967aae33b7a5a796530ea83f19e3ad3447852d0903f61429ff1aeefa5f4.json"),
    )
    .expect("the archived last page of the sampling-markets walk");
    let stated: Value = serde_json::from_slice(&page).expect("json");
    assert!(stated["next_cursor"] == "LTE=", "the last page states the end cursor");
    let markets = stated["data"].as_array().expect("data").clone();
    let events = codec::declared_frame("polymarket-intl", "rest/sampling_markets", "", 1, &page).expect("markets");
    let listings: Vec<_> = events
        .iter()
        .filter_map(|event| {
            let Event::ListingDeclared { listing, params, .. } = event else {
                return None;
            };
            Some((listing.clone(), params.clone()))
        })
        .collect();
    let tokens: Vec<(&Value, &Value)> = markets
        .iter()
        .flat_map(|market| market["tokens"].as_array().expect("tokens").iter().map(move |token| (market, token)))
        .collect();
    assert!(listings.len() == tokens.len() && !tokens.is_empty());
    for ((listing, params), (market, stated_token)) in listings.iter().zip(&tokens) {
        assert!(*listing == token(stated_token["token_id"].as_str().expect("token id")));
        let param = |code: &str| params.iter().find(|p| p.quantity.id().code() == code.as_bytes()).map(|p| p.value.clone());
        let condition = exact::name::Agreement::of(exact::name::Scoped::of(
            b"polymarket-intl condition",
            market["condition_id"].as_str().expect("condition").as_bytes(),
        ));
        assert!(matches!(param("condition"), Some(exact::schema::ParamValue::Agreement { agreement }) if agreement == condition));
        assert!(matches!(param("question"), Some(exact::schema::ParamValue::Inline { .. })));
        let tick = exact::decimal::read(market["minimum_tick_size"].to_string().as_bytes(), exact::decimal::Exponents::UpTo { greatest: 64 })
            .expect("tick");
        assert!(matches!(param("tick size"), Some(exact::schema::ParamValue::Scalar { value }) if value == tick));
    }
}

/// A page of the Gamma API's keyset walk states its markets under `markets` as the offset walk
/// states them in a list: the first page of the walk by 24h volume and the same two markets fetched
/// by id at the same moment read to equal events. Its next page's cursor states nothing of a
/// market, and a member the page's declaration does not name is refused.
#[test]
fn a_keyset_page_of_markets_reads_as_the_offset_walk_reads_them() {
    let page = fixture("rest_markets_keyset");
    let listed = fixture("rest_markets_ids");
    assert!(page["next_cursor"].as_str().is_some_and(|cursor| !cursor.is_empty()), "a full page states the next one's cursor");
    let markets = page["markets"].as_array().expect("markets").len();
    assert!(markets > 1 && listed.as_array().map(Vec::len) == Some(markets));
    let bytes = |value: &Value| serde_json::to_vec(value).expect("payload");
    let keyset = codec::global_discovery::decode_polymarket_intl_keyset("rest/markets_active", &bytes(&page)).expect("a keyset page");
    let offset = codec::global_discovery::decode_polymarket_intl("rest/markets_active", &bytes(&listed)).expect("a list");
    assert!(!keyset.is_empty() && keyset == offset);
    // The declaration in force reads the channel as a keyset page.
    assert!(codec::declared_frame("polymarket-intl", "rest/markets_active", "", 1, &bytes(&page)).expect("bound") == keyset);
    let mut added = page.clone();
    added["total"] = Value::from(markets);
    assert!(codec::global_discovery::decode_polymarket_intl_keyset("rest/markets_active", &bytes(&added)).is_err());
}
