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

/// The unit a tick of `measure` is in, by its declaration, for the series `series`: what its
/// role says it is, and the dimension and scale of the unit the reading states.
fn hundredth() -> exact::num::PosQ {
    exact::num::PosQ::unit_fraction(exact::num::PosMag::from_u64(100).expect("100"))
}

/// Every Deribit series is in the unit its declaration states: a ticker's implied volatility is
/// a percent (its 80 is 0.8 of a year's volatility), a price is an amount of the currency the
/// instrument states as its quote or counter currency, named by reference to the instrument, and
/// each series is of the instrument its code names, by the registry the declaration states.
#[test]
fn every_deribit_series_is_in_its_declared_unit() {
    use exact::num::Sign;
    use exact::unit::Dimension;
    let data = fixture("ws_ticker_option")["params"]["data"].take();
    let series = data["instrument_name"].as_str().expect("instrument").to_owned();
    let mut kinds = Vec::new();
    for event in read("ws_ticker_option").expect("ticker") {
        let Event::StreamTick { quantity, value, unit, stream_label, .. } = event else {
            panic!("a ticker states ticks");
        };
        let measure = String::from_utf8_lossy(quantity.id().registry()).into_owned();
        let meaning = codec::message::series_meaning("deribit", &measure).expect("a declared meaning");
        let subject = meaning.subject_of(&stream_label).expect("a declared subject");
        assert!(subject.id().registry() == b"deribit instrument" && subject.id().code() == series.as_bytes());
        let kind = meaning.role("kind").expect("a role states its kind");
        match kind {
            "implied volatility" => {
                assert!(matches!(unit.numerator(), Dimension::Ratio), "{measure}");
                assert!(meaning.role("basis") == Some("annual"));
                assert!(unit.quantity(&value) == value.scaled(Sign::Pos, &hundredth()), "{measure}: a percent");
            }
            "underlying price" | "mark price" => {
                let parameter = if kind == "mark price" { "quote_currency" } else { "counter currency" };
                let Dimension::Asset { asset } = unit.numerator() else {
                    panic!("{measure}: a price is an amount of an asset");
                };
                assert!(asset.id().registry() == format!("deribit instrument {parameter}").as_bytes(), "{measure}");
                assert!(asset.id().code() == series.as_bytes(), "{measure}");
                assert!(unit.quantity(&value) == value, "{measure}");
            }
            other => panic!("{measure}: a ticker states no {other}"),
        }
        kinds.push(measure);
    }
    kinds.sort();
    assert!(kinds == ["deribit ask iv", "deribit bid iv", "deribit mark iv", "deribit mark price", "deribit underlying price"]);
}

/// The markprice channel states every option of an index at every expiry, each its mark implied
/// volatility as a fraction (the channel's own example: 0.9) and its mark price in the option's
/// quote currency; the frame is the channel's documented example.
#[test]
fn the_markprice_channel_states_every_options_mark_volatility_as_a_fraction() {
    use exact::unit::Dimension;
    let frame = serde_json::json!({"jsonrpc": "2.0", "method": "subscription", "params": {
        "channel": "markprice.options.btc_usd",
        "data": [
            {"timestamp": 1_622_470_378_005_u64, "mark_price": 0.0333, "iv": 0.9, "instrument_name": "BTC-2JUN21-37000-P"},
            {"timestamp": 1_622_470_378_005_u64, "mark_price": 0.117, "iv": 0.9, "instrument_name": "BTC-4JUN21-40500-P"}
        ]
    }});
    let events = codec::declared_frame("deribit", "ws/api/v2", "", 1, &serde_json::to_vec(&frame).expect("frame")).expect("markprice");
    let mut stated = Vec::new();
    for event in &events {
        let Event::StreamTick { quantity, value, unit, stream_label, .. } = event else {
            panic!("the markprice channel states ticks");
        };
        let measure = String::from_utf8_lossy(quantity.id().registry()).into_owned();
        match measure.as_str() {
            "deribit options mark iv" => {
                assert!(matches!(unit.numerator(), Dimension::Ratio));
                assert!(unit.quantity(value) == q(&serde_json::json!(0.9)));
            }
            "deribit options mark price" => {
                let Dimension::Asset { asset } = unit.numerator() else {
                    panic!("a mark price is an amount of an asset");
                };
                assert!(asset.id().registry() == b"deribit instrument quote_currency" && asset.id().code() == stream_label.as_bytes());
            }
            other => panic!("the markprice channel states no {other}"),
        }
        stated.push((measure, stream_label.clone()));
    }
    stated.sort();
    assert!(stated.len() == 4);
    assert!(stated[0] == ("deribit options mark iv".to_owned(), "BTC-2JUN21-37000-P".to_owned()));
}

/// A socket's tick reader states each series value as the quantity its unit makes of the venue's
/// figure, in the digits a cell holds: a percent of the ticker becomes its fraction.
#[test]
fn the_tick_reader_holds_a_percent_as_its_fraction() {
    let codecs = codec::declared().expect("declarations");
    let mut reader = codecs.tick_reader("deribit", "ws/api/v2", "", 1).expect("a socket that states ticks");
    let payload = serde_json::to_vec(&fixture("ws_ticker_option")).expect("payload");
    let data = fixture("ws_ticker_option")["params"]["data"].take();
    let ticks = reader.read(&payload).expect("ticks");
    let mark_iv = ticks
        .iter()
        .find(|tick| tick.quantity.id().registry() == b"deribit mark iv")
        .expect("the mark iv");
    let stated = q(&data["mark_iv"]).scaled(exact::num::Sign::Pos, &hundredth());
    assert!(mark_iv.value == view::Decimal64::of(&stated));
    // The unit the value is in: a ratio, at scale one, since the percent is already applied.
    assert!(matches!(mark_iv.unit.numerator(), exact::unit::Dimension::Ratio));
    assert!(mark_iv.unit.quantity(&stated) == stated);
    assert!(mark_iv.valid_ns.is_some());
    assert!(ticks.len() == 5);
}

/// First observed combination of combo state and IV presence in each case on
/// 20261215T0501Z seg_00000000. Combo state is distinct from book state.
/// Implied quotes carry no executable size and are separate from bid/ask IV.
#[test]
fn combo_ticker_metadata_preserves_the_instruments_ticks_without_creating_depth() {
    let rows = include_str!("../fixtures/deribit_combo_tickers.jsonl");
    let codecs = codec::declared().expect("declarations");
    let mut reader = codecs.tick_reader("deribit", "ws/api/v2", "", 1).expect("ticker");
    assert_eq!(rows.lines().count(), 5);
    for row in rows.lines() {
        let mut frame: Value = serde_json::from_str(row).expect("recorded ticker");
        let data = frame["params"]["data"].as_object_mut().expect("data");
        let events = codecs.decode("deribit", "ws/api/v2", "", 1, row.as_bytes()).expect("ticker");
        let ticks = reader.read(row.as_bytes()).expect("socket ticks");
        assert_eq!(events.len(), if data.contains_key("mark_iv") { 5 } else { 1 });
        assert_eq!(events.len(), ticks.len());
        for (event, tick) in events.iter().zip(ticks) {
            let Event::StreamTick { quantity, value, unit, .. } = event else { panic!("only ticks") };
            assert!(*quantity == tick.quantity);
            assert!(tick.value.is_some() && tick.value == view::Decimal64::of(&unit.quantity(value)));
        }
        data.remove("combo_state");
        data.remove("implied_bid").expect("implied bid");
        data.remove("implied_ask").expect("implied ask");
        let bare = serde_json::to_vec(&frame).expect("plain ticker");
        assert!(events == codecs.decode("deribit", "ws/api/v2", "", 1, &bare).expect("plain ticks"));
        frame["params"]["data"]["implied_extra"] = serde_json::json!(1);
        assert!(reader.read(&serde_json::to_vec(&frame).expect("unknown member")).is_err());
    }
}
