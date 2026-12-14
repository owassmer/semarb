//! OKX's public WebSocket pushes and its swap instrument list, read by their declarations
//! (rows/sources/okx.json) from frames recorded byte for byte off wss://ws.okx.com. One socket
//! carries every channel, and a push is told apart by the channel its `arg` names: a book's first
//! push is the whole book and each later one the changed levels, every trade is a print, and the
//! index price and funding rate are ticks of their series. A frame of the session's
//! own (a reply to the subscription, the keepalive's "pong") states nothing, and a push of a
//! channel the declaration does not read is refused.
use exact::num::Q;
use serde_json::Value;
use view::{Event, LevelOp};

fn fixture(name: &str) -> Value {
    let file = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../rows/evidence/fixtures/okx")
        .join(format!("{name}.json"));
    let mut frame: Value = serde_json::from_slice(&std::fs::read(file).expect("fixture")).expect("json");
    frame["payload"].take()
}

fn read_on(channel: &str, name: &str) -> Result<Vec<Event>, codec::DecodeError> {
    let payload = fixture(name);
    codec::declared_frame("okx", channel, "", 1, &serde_json::to_vec(&payload).expect("payload"))
}

fn read(name: &str) -> Result<Vec<Event>, codec::DecodeError> {
    read_on("ws/v5/public", name)
}

/// The decimal a venue writes as a JSON string.
fn q(value: &Value) -> Q {
    let text = value.as_str().expect("a decimal written as text");
    exact::decimal::read(text.as_bytes(), exact::decimal::Exponents::UpTo { greatest: 64 }).expect("decimal")
}

fn instrument(name: &str) -> exact::name::Agreement {
    exact::name::Agreement::of(exact::name::Scoped::of(b"okx instrument", name.as_bytes()))
}

fn stated_levels(data: &Value) -> Vec<(exact::schema::Side, Value)> {
    let side = |name: &str, side: exact::schema::Side| {
        data[name].as_array().expect("levels").iter().map(move |level| (side, level.clone())).collect::<Vec<_>>()
    };
    let mut levels = side("bids", exact::schema::Side::Buy);
    levels.extend(side("asks", exact::schema::Side::Sell));
    levels
}

#[test]
fn a_book_snapshot_is_the_whole_book_at_its_sequence() {
    let frame = fixture("ws_book_snapshot");
    let data = &frame["data"][0];
    let events = read("ws_book_snapshot").expect("snapshot");
    let [Event::BookSnapshot { listing, extent, bids, asks, sequence, stream_id, .. }] = events.as_slice() else {
        panic!("one book snapshot");
    };
    assert!(*listing == instrument(frame["arg"]["instId"].as_str().expect("name")));
    assert!(matches!(extent, exact::schema::BookExtent::Full));
    assert!(*stream_id == 1);
    assert!(*sequence == data["seqId"].as_u64());
    let levels = |side: &str| data[side].as_array().expect("levels").clone();
    assert!(bids.len() == levels("bids").len() && asks.len() == levels("asks").len());
    assert!(!bids.is_empty() && !asks.is_empty());
    for (level, stated) in bids.iter().zip(levels("bids")).chain(asks.iter().zip(levels("asks"))) {
        assert!(level.price == q(&stated[0]) && level.qty == q(&stated[1]));
    }
}

#[test]
fn a_book_update_sets_each_level_it_names_and_a_removed_level_to_zero() {
    let frame = fixture("ws_book_update");
    let data = &frame["data"][0];
    let events = read("ws_book_update").expect("update");
    let [Event::BookUpdates { listing, updates, sequence, .. }] = events.as_slice() else {
        panic!("one atomic batch of level updates");
    };
    assert!(*listing == instrument(frame["arg"]["instId"].as_str().expect("name")));
    assert!(*sequence == data["seqId"].as_u64());
    let stated = stated_levels(data);
    assert!(updates.len() == stated.len());
    let mut removed = 0;
    for (update, (side, level)) in updates.iter().zip(&stated) {
        assert!(update.side == *side && update.price == q(&level[0]) && update.qty == q(&level[1]));
        assert!(matches!(update.op, LevelOp::SetLevel));
        if update.qty == Q::zero() {
            removed += 1;
        }
    }
    assert!(removed > 0, "the recorded update removes a level");
}

#[test]
fn every_trade_of_a_push_is_a_print_with_the_takers_side() {
    let frame = fixture("ws_trades");
    let stated = frame["data"].as_array().expect("trades").clone();
    let events = read("ws_trades").expect("trades");
    assert!(events.len() == stated.len() && !events.is_empty());
    for (event, trade) in events.iter().zip(&stated) {
        let Event::TradePrint { listing, side: taker, price, qty, trade_id, event_ts, .. } = event else {
            panic!("a trade print");
        };
        assert!(*listing == instrument(trade["instId"].as_str().expect("name")));
        assert!(*price == q(&trade["px"]) && *qty == q(&trade["sz"]));
        let side = match trade["side"].as_str() {
            Some("buy") => exact::schema::Side::Buy,
            Some("sell") => exact::schema::Side::Sell,
            other => panic!("an undeclared side {other:?}"),
        };
        assert!(*taker == Some(side));
        assert!(trade_id == trade["tradeId"].as_str().expect("id"));
        assert!(event_ts.is_some());
    }
}

#[test]
fn the_index_and_funding_are_ticks_of_their_series() {
    for (name, measure, member, count) in [
        ("ws_index_ticker", "okx index", "idxPx", 1),
        ("ws_funding_rate", "okx funding rate", "fundingRate", 2),
    ] {
        let frame = fixture(name);
        let stated = &frame["data"][0];
        let events = read(name).expect(name);
        assert!(events.len() == count, "{name}");
        let Some(Event::StreamTick { quantity, value, valid_at, .. }) = events.iter().find(|event| {
            matches!(event, Event::StreamTick { quantity, .. } if quantity.id().registry() == measure.as_bytes())
        }) else {
            panic!("{name}: a tick of {measure}");
        };
        assert!(quantity.id().code() == stated["instId"].as_str().expect("series").as_bytes());
        assert!(*value == q(&stated[member]));
        assert!(valid_at.is_some());
    }
    // The funding push also states the premium the rate is computed from, a series of its own.
    let frame = fixture("ws_funding_rate");
    let events = read("ws_funding_rate").expect("funding");
    assert!(events.iter().any(|event| matches!(event, Event::StreamTick { quantity, value, .. }
        if quantity.id().registry() == b"okx funding premium" && *value == q(&frame["data"][0]["premium"]))));
}

#[test]
fn the_sessions_own_frames_state_nothing_and_an_undeclared_channel_is_refused() {
    assert!(read("ws_subscribe_reply").expect("a reply").is_empty());
    assert!(codec::declared_frame("okx", "ws/v5/public", "", 1, b"pong").expect("the keepalive's reply").is_empty());
    assert!(read("ws_tickers_undeclared").is_err());
    // The mark price is read from OKX's REST poll and is not subscribed: it pushed 56% of the
    // socket's frames when measured, for a value the poll states every five seconds.
    assert!(read("ws_mark_price").is_err());
}

#[test]
fn each_swap_is_a_listing_with_its_contract_value_and_tick() {
    let frame = fixture("rest_instruments_swap");
    // A swap OKX lists before its opening states its contract as empty text, and is no listing
    // until OKX states it.
    let all = frame["data"].as_array().expect("data").clone();
    let stated: Vec<Value> = all.iter().filter(|swap| swap["ctVal"] != "").cloned().collect();
    assert!(stated.len() < all.len(), "the recorded list holds a swap not yet opened");
    let events = read_on("rest/instruments_swap", "rest_instruments_swap").expect("instruments");
    let listings: Vec<_> = events
        .iter()
        .filter_map(|event| {
            let Event::ListingDeclared { listing, params, .. } = event else {
                return None;
            };
            Some((listing.clone(), params.clone()))
        })
        .collect();
    assert!(listings.len() == stated.len() && !listings.is_empty());
    for ((listing, params), swap) in listings.iter().zip(&stated) {
        assert!(*listing == instrument(swap["instId"].as_str().expect("name")));
        let param = |code: &str| params.iter().find(|p| p.quantity.id().code() == code.as_bytes()).map(|p| p.value.clone());
        assert!(matches!(param("contract value"), Some(exact::schema::ParamValue::Scalar { value }) if value == q(&swap["ctVal"])));
        assert!(matches!(param("tick size"), Some(exact::schema::ParamValue::Scalar { value }) if value == q(&swap["tickSz"])));
    }
}
