//! Deribit's public WebSocket notifications and its instrument list, read by their declarations
//! (rows/sources/deribit.json) from frames recorded byte for byte off wss://www.deribit.com. One
//! socket carries every channel in one JSON-RPC envelope, and a frame is told apart by the first
//! token of its channel name: a book's first notification is the whole book and each later one
//! the changed levels, every trade is a print, and the price and volatility indices are ticks of
//! their series. A frame that names no channel (a reply to the subscription) states nothing, and
//! one of a channel the declaration does not read is refused.
use exact::num::Q;
use serde_json::Value;
use view::{Event, LevelOp};

fn fixture(name: &str) -> Value {
    let file = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../rows/evidence/fixtures/deribit")
        .join(format!("{name}.json"));
    let mut frame: Value = serde_json::from_slice(&std::fs::read(file).expect("fixture")).expect("json");
    frame["payload"].take()
}

fn read_on(channel: &str, name: &str) -> Result<Vec<Event>, codec::DecodeError> {
    let payload = fixture(name);
    codec::declared_frame("deribit", channel, "", 1, &serde_json::to_vec(&payload).expect("payload"))
}

fn read(name: &str) -> Result<Vec<Event>, codec::DecodeError> {
    read_on("ws/api/v2", name)
}

fn q(value: &Value) -> Q {
    let text = value.to_string();
    exact::decimal::read(text.as_bytes(), exact::decimal::Exponents::UpTo { greatest: 64 }).expect("decimal")
}

fn instrument(name: &str) -> exact::name::Agreement {
    exact::name::Agreement::of(exact::name::Scoped::of(b"deribit instrument", name.as_bytes()))
}

#[test]
fn a_book_snapshot_is_the_whole_book_at_its_change_id() {
    let frame = fixture("ws_book_snapshot");
    let data = &frame["params"]["data"];
    let events = read("ws_book_snapshot").expect("snapshot");
    let [Event::BookSnapshot { listing, extent, bids, asks, sequence, stream_id, .. }] = events.as_slice() else {
        panic!("one book snapshot");
    };
    assert!(*listing == instrument(data["instrument_name"].as_str().expect("name")));
    assert!(matches!(extent, exact::schema::BookExtent::Full));
    assert!(*stream_id == 1);
    assert!(*sequence == data["change_id"].as_u64());
    let levels = |side: &str| data[side].as_array().expect("levels").clone();
    assert!(bids.len() == levels("bids").len() && asks.len() == levels("asks").len());
    for (level, stated) in bids.iter().zip(levels("bids")).chain(asks.iter().zip(levels("asks"))) {
        assert!(level.price == q(&stated[1]) && level.qty == q(&stated[2]));
    }
}

#[test]
fn a_book_change_sets_each_level_it_names_and_a_deleted_level_to_zero() {
    let frame = fixture("ws_book_change");
    let data = &frame["params"]["data"];
    let events = read("ws_book_change").expect("change");
    let [Event::BookUpdates { listing, updates, sequence, .. }] = events.as_slice() else {
        panic!("one atomic batch of level updates");
    };
    assert!(*listing == instrument(data["instrument_name"].as_str().expect("name")));
    assert!(*sequence == data["change_id"].as_u64());
    let stated: Vec<(exact::schema::Side, Value)> = data["bids"]
        .as_array()
        .expect("bids")
        .iter()
        .map(|level| (exact::schema::Side::Buy, level.clone()))
        .chain(data["asks"].as_array().expect("asks").iter().map(|level| (exact::schema::Side::Sell, level.clone())))
        .collect();
    assert!(updates.len() == stated.len());
    let mut deleted = 0;
    for (update, (side, level)) in updates.iter().zip(&stated) {
        assert!(update.side == *side && update.price == q(&level[1]) && update.qty == q(&level[2]));
        assert!(matches!(update.op, LevelOp::SetLevel));
        if level[0] == "delete" {
            assert!(update.qty == Q::zero());
            deleted += 1;
        }
    }
    assert!(deleted > 0, "the recorded change deletes a level");
}

#[test]
fn an_option_book_is_read_as_a_future_book_is() {
    let events = read("ws_book_snapshot_option").expect("option snapshot");
    assert!(matches!(events.as_slice(), [Event::BookSnapshot { .. }]));
}

#[test]
fn every_trade_of_a_notification_is_a_print_with_the_takers_side() {
    let frame = fixture("ws_trades_future");
    let trades = frame["params"]["data"].as_array().expect("trades").clone();
    let events = read("ws_trades_future").expect("trades");
    assert!(events.len() == trades.len() && !trades.is_empty());
    for (event, trade) in events.iter().zip(&trades) {
        let Event::TradePrint { listing, side, price, qty, trade_id, event_ts, .. } = event else {
            panic!("a trade print");
        };
        assert!(*listing == instrument(trade["instrument_name"].as_str().expect("name")));
        let taker = match trade["direction"].as_str() {
            Some("buy") => exact::schema::Side::Buy,
            Some("sell") => exact::schema::Side::Sell,
            other => panic!("a recorded direction {other:?}"),
        };
        assert!(*side == Some(taker));
        assert!(*price == q(&trade["price"]) && *qty == q(&trade["amount"]));
        assert!(trade_id == trade["trade_id"].as_str().expect("id"));
        assert!(event_ts.is_some());
    }
}

#[test]
fn the_indices_are_ticks_of_their_series() {
    for (name, measure, field) in [
        ("ws_price_index", "deribit price index", "price"),
        ("ws_volatility_index", "deribit volatility index", "volatility"),
    ] {
        let frame = fixture(name);
        let data = &frame["params"]["data"];
        let events = read(name).expect("tick");
        let [Event::StreamTick { party, quantity, value, valid_at, .. }] = events.as_slice() else {
            panic!("{name}: one tick");
        };
        assert!(party.id().code() == b"deribit");
        assert!(quantity.id().registry() == measure.as_bytes());
        assert!(quantity.id().code() == data["index_name"].as_str().expect("index").as_bytes());
        assert!(*value == q(&data[field]));
        assert!(valid_at.is_some());
    }
}

#[test]
fn a_reply_states_nothing_and_an_undeclared_channel_is_refused() {
    assert!(read("ws_subscribe_reply").expect("a reply").is_empty());
    // The ticker recorded before its channel was declared now reads; the same notification
    // under a channel the declaration does not read (Deribit's quote channel) is refused.
    assert!(!read("ws_ticker_undeclared").expect("a ticker").is_empty());
    let mut quote = fixture("ws_ticker_undeclared");
    quote["params"]["channel"] = serde_json::json!("quote.BTC-PERPETUAL");
    assert!(codec::declared_frame("deribit", "ws/api/v2", "", 1, &serde_json::to_vec(&quote).expect("payload")).is_err());
}

#[test]
fn each_instrument_is_a_listing_with_its_contract_size_and_expiry() {
    let frame = fixture("rest_instruments_btc_future");
    let stated = frame["result"].as_array().expect("result").clone();
    let events = read_on("rest/instruments_btc", "rest_instruments_btc_future").expect("instruments");
    let listings: Vec<_> = events
        .iter()
        .filter_map(|event| {
            let Event::ListingDeclared { listing, params, .. } = event else {
                return None;
            };
            Some((listing.clone(), params.clone()))
        })
        .collect();
    assert!(listings.len() == stated.len());
    for ((listing, params), instrument_stated) in listings.iter().zip(&stated) {
        assert!(*listing == instrument(instrument_stated["instrument_name"].as_str().expect("name")));
        let param = |code: &str| params.iter().find(|p| p.quantity.id().code() == code.as_bytes()).map(|p| p.value.clone());
        assert!(matches!(param("contract size"), Some(exact::schema::ParamValue::Scalar { value }) if value == q(&instrument_stated["contract_size"])));
        assert!(matches!(param("expiration"), Some(exact::schema::ParamValue::Instant { .. })));
    }
}

/// The values a ticker notification's ticks state, by their measure.
fn ticker(name: &str) -> (Value, Vec<(String, Q)>) {
    let data = fixture(name)["params"]["data"].take();
    let series = data["instrument_name"].as_str().expect("instrument").to_owned();
    let events = read(name).expect("ticker");
    let ticks = events
        .iter()
        .map(|event| {
            let Event::StreamTick { party, quantity, value, valid_at, .. } = event else {
                panic!("a ticker states ticks");
            };
            assert!(party.id().code() == b"deribit");
            assert!(quantity.id().code() == series.as_bytes());
            assert!(valid_at.is_some());
            (String::from_utf8_lossy(quantity.id().registry()).into_owned(), value.clone())
        })
        .collect();
    (data, ticks)
}

/// An option's ticker states its mark, bid and ask implied volatility, the underlying price they
/// are computed on and its mark price, each a tick of the option's own series. A perpetual's
/// ticker states no implied volatility and no underlying, so it states its mark price alone. A
/// ticker with a member the declaration does not name is refused.
#[test]
fn an_options_ticker_states_its_implied_volatility_and_a_futures_only_its_mark() {
    let (data, ticks) = ticker("ws_ticker_option");
    let mut stated: Vec<(String, Q)> = [
        ("deribit mark iv", "mark_iv"),
        ("deribit bid iv", "bid_iv"),
        ("deribit ask iv", "ask_iv"),
        ("deribit underlying price", "underlying_price"),
        ("deribit mark price", "mark_price"),
    ]
    .iter()
    .map(|(measure, member)| ((*measure).to_owned(), q(&data[*member])))
    .collect();
    let mut read_ticks = ticks;
    stated.sort_by(|a, b| a.0.cmp(&b.0));
    read_ticks.sort_by(|a, b| a.0.cmp(&b.0));
    assert!(read_ticks == stated);
    let (data, ticks) = ticker("ws_ticker_perpetual");
    assert!(data.get("mark_iv").is_none());
    assert!(ticks == [("deribit mark price".to_owned(), q(&data["mark_price"]))]);
    let mut odd = fixture("ws_ticker_option");
    odd["params"]["data"]["a_member_deribit_adds"] = serde_json::json!(1);
    assert!(codec::declared_frame("deribit", "ws/api/v2", "", 1, &serde_json::to_vec(&odd).expect("payload")).is_err());
}
