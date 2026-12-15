//! A series Kalshi relays from its publisher is that publisher's by key. kalshi.json's `relays`
//! says its cfbenchmarks_value channels carry CF Benchmarks, so a relayed BRTI value is stated by
//! party ("publisher", "cf benchmarks") of series ("cf benchmarks", "BRTI"): the keys PMUS's BRTI
//! terms name their published series by, so a tick and a fixing join on equality. Kalshi's own
//! averages of the ticks it received (over [T - 60 s, T) on each tick, and over the minute before
//! a quarter-hour close) are Kalshi's statements about that series, each under its own label so
//! they never overwrite the value. Read from frames Kalshi sent (rows/evidence/fixtures/kalshi).
use serde_json::Value;
use view::Event;

fn payload(name: &str) -> Vec<u8> {
    let file = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../rows/evidence/fixtures/kalshi")
        .join(format!("{name}.json"));
    let mut frame: Value = serde_json::from_slice(&std::fs::read(file).expect("fixture")).expect("json");
    serde_json::to_vec(&frame["payload"].take()).expect("payload")
}

fn q(text: &str) -> exact::num::Q {
    exact::decimal::read(text.as_bytes(), exact::decimal::Exponents::None).expect("decimal")
}

/// A tick as its keys' bytes: the party's registry and code, the quantity's registry and code,
/// its label and its value.
type Tick = (Vec<u8>, Vec<u8>, Vec<u8>, Vec<u8>, String, exact::num::Q);

fn ticks(events: &[Event]) -> Vec<Tick> {
    events
        .iter()
        .filter_map(|event| {
            let Event::StreamTick { party, quantity, stream_label, value, .. } = event else {
                return None;
            };
            Some((
                party.id().registry().to_vec(),
                party.id().code().to_vec(),
                quantity.id().registry().to_vec(),
                quantity.id().code().to_vec(),
                stream_label.clone(),
                value.clone(),
            ))
        })
        .collect()
}

#[test]
fn a_relayed_cf_benchmarks_value_is_the_publishers_and_kalshis_average_is_kalshis() {
    let events = codec::declared_frame("kalshi", "ws/v2", "", 1, &payload("cfbenchmarks_1hz")).expect("1 Hz frame");
    let stated = ticks(&events);
    assert!(stated.len() == 2, "the value and Kalshi's trailing average");
    let (party_registry, party, registry, series, label, value) = &stated[0];
    assert!(party_registry.as_slice() == b"publisher" && party.as_slice() == b"cf benchmarks");
    assert!(registry.as_slice() == b"cf benchmarks" && series.as_slice() == b"SHIBUSD_RTI");
    assert!(label == "SHIBUSD_RTI" && *value == q("0.000003236"));
    let (party_registry, party, registry, series, label, value) = &stated[1];
    assert!(party_registry.as_slice() == b"party" && party.as_slice() == b"kalshi");
    assert!(registry.as_slice() == b"cf benchmarks" && series.as_slice() == b"SHIBUSD_RTI");
    assert!(label == codec::relay::TRAILING_60_CLOSED_OPEN && *value == q("0.00000324"));
    let Event::StreamTick { valid_at: Some(at), .. } = &events[1] else {
        panic!("the average is stated at its window's end");
    };
    assert!(*at == codec::num::unix_millis_instant("cfbenchmarks", 1_796_608_721_000));

    let five = codec::declared_frame("kalshi", "ws/v2", "", 1, &payload("cfbenchmarks_5hz")).expect("5 Hz frame");
    let stated = ticks(&five);
    assert!(stated.len() == 1);
    let (_, party, registry, series, _, value) = &stated[0];
    assert!(party.as_slice() == b"cf benchmarks" && registry.as_slice() == b"cf benchmarks");
    assert!(series.as_slice() == b"DOGEUSD_RTI" && *value == q("0.04958800"));
}

#[test]
fn a_channel_no_declaration_names_a_publisher_for_stays_relayed() {
    let mut codecs = codec::Codecs::default();
    codecs
        .declare(br#"{"schema_version":1,"origin":"kalshi","readers":{"ws/v2":"kalshi.ws"},"terms":[]}"#)
        .expect("declaration");
    let events = codecs.decode("kalshi", "ws/v2", "", 1, &payload("cfbenchmarks_5hz")).expect("5 Hz frame");
    let stated = ticks(&events);
    let (party_registry, party, registry, _, _, _) = &stated[0];
    assert!(party_registry.as_slice() == codec::relay::RELAY && party.as_slice() == b"cfbenchmarks_value_5hz");
    assert!(registry.as_slice() == b"cfbenchmarks_value_5hz");
}

/// The bindings a tape records ahead of an origin's frames restate each relay's publisher, and a
/// fold that reads them back holds the same bindings: a tape seeded from the declarations decodes
/// as the build that seeded it does.
#[test]
fn the_bindings_a_tape_records_restate_each_relay() {
    let declared = codec::declared().expect("declarations");
    let recorded = declared.declaration("kalshi").expect("kalshi is bound");
    let mut again = codec::Codecs::default();
    again.declare(&recorded).expect("the recorded bindings are read");
    assert!(again.declaration("kalshi") == Some(recorded));
}

/// Kalshi's average over the minute before a quarter-hour close accumulates through that minute,
/// one tick a second: the close tick's, of 60, is the minute's average, and every earlier one is
/// the average so far, stated under its own count so that no running average reads as the
/// minute's. A count the minute cannot hold is refused.
#[test]
fn a_quarter_hour_average_is_stated_by_its_own_count() {
    let with_quarter = |ticks: u64| -> Vec<u8> {
        let file = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/evidence/fixtures/kalshi/cfbenchmarks_1hz.json");
        let mut frame: Value = serde_json::from_slice(&std::fs::read(file).expect("fixture")).expect("json");
        let mut payload = frame["payload"].take();
        payload["msg"]["last_60s_windowed_average_15min"] = serde_json::json!({
            "value": "0.00000325",
            "window_size": ticks,
            "window_start_ts_ms": 1_796_608_660_000_u64,
            "window_end_ts_exclusive": 1_796_608_721_000_u64
        });
        serde_json::to_vec(&payload).expect("payload")
    };
    let labels = |ticks: u64| -> Vec<String> {
        let events = codec::declared_frame("kalshi", "ws/v2", "", 1, &with_quarter(ticks)).expect("a CF value");
        ticks_of(&events)
    };
    let whole = labels(60);
    assert!(whole.iter().any(|label| label == codec::relay::QUARTER_HOUR_60_OPEN_CLOSED), "{whole:?}");
    let partial = labels(14);
    assert!(partial.iter().any(|label| label == "trailing_mean 14 start_open_end_closed quarter_hour round 8"), "{partial:?}");
    assert!(!partial.iter().any(|label| label == codec::relay::QUARTER_HOUR_60_OPEN_CLOSED));
    assert!(codec::declared_frame("kalshi", "ws/v2", "", 1, &with_quarter(61)).is_err());
}

fn ticks_of(events: &[Event]) -> Vec<String> {
    ticks(events).into_iter().map(|(_, _, _, _, label, _)| label).collect()
}

/// Kalshi 20261215T0501Z receipts 12001 and 10537. The SBE field valueUsd
/// carries CAD per USD and US cents respectively. Compare the equivalent JSON
/// encoding to the original frame through the same publisher binding.
#[test]
fn relayed_values_keep_their_quoted_units_in_both_encodings() {
    use exact::unit::Dimension;
    for (binary, symbol, wire, currency, amount) in [
        (include_bytes!("../fixtures/pyth_cad.sbe").as_slice(), "FX.USD/CAD", "1.44304000", "CAD", "1.44304"),
        (include_bytes!("../fixtures/pyth_corn.sbe").as_slice(), "Commodities.Index.RCORN/USc", "444.87500000", "USD", "4.44875"),
    ] {
        let timestamp = i64::from_le_bytes(binary[40..48].try_into().expect("source timestamp"));
        let frame = serde_json::json!({"type":"pyth_value","msg":{
            "underlying_ticker":symbol, "value_usd":wire, "source_ts_ms":timestamp
        }});
        let json = serde_json::to_vec(&frame).expect("text");
        for bytes in [binary, json.as_slice()] {
            let events = codec::declared_frame("kalshi", "ws/v2", "", 1, bytes).expect("relay");
            let [Event::StreamTick { party, quantity, value, unit, valid_at: Some(at), .. }] = events.as_slice() else {
                panic!("one publisher tick")
            };
            assert!(party.id().code() == b"pyth" && quantity.id().registry() == b"pyth");
            assert!(quantity.id().code() == symbol.as_bytes());
            assert!(*at == codec::num::unix_millis_instant("pyth", timestamp));
            assert!(matches!(unit.numerator(), Dimension::Asset { asset } if asset == &codec::num::asset(currency)));
            assert!(*value == q(wire) && unit.quantity(value) == q(amount));
        }
    }
}

/// Kalshi AsyncAPI's 4.25% example. The same Treasury's price has a quote suffix.
#[test]
fn treasury_yields_are_percentages_and_bond_prices_are_quoted_assets() {
    use exact::unit::Dimension;
    // Kalshi 20261214T2002Z receipt 10833, 10-year yield in percent.
    let binary = include_bytes!("../fixtures/pyth_yield.sbe");
    let recorded = codec::declared_frame("kalshi", "ws/v2", "", 1, binary).expect("yield frame");
    let [Event::StreamTick { quantity, value, unit, .. }] = recorded.as_slice() else { panic!("one yield") };
    assert!(quantity.id().code() == b"InterestRate.US10Y" && *value == q("4.859649"));
    assert!(matches!(unit.numerator(), Dimension::Ratio) && unit.quantity(value) == q("0.04859649"));

    let read = |symbol: &str| {
        let frame = serde_json::json!({"type":"pyth_value","msg":{
            "underlying_ticker":symbol,"value_usd":"4.25000000","source_ts_ms":1796680910000_i64
        }});
        codec::declared_frame("kalshi", "ws/v2", "", 1, &serde_json::to_vec(&frame).expect("text"))
    };
    for symbol in ["InterestRate.US2Y", "InterestRate.US5Y", "InterestRate.US7Y", "InterestRate.US10Y", "InterestRate.US30Y"] {
        let events = read(symbol).expect("yield");
        let [Event::StreamTick { value, unit, .. }] = events.as_slice() else { panic!("one yield") };
        assert!(matches!(unit.numerator(), Dimension::Ratio) && unit.quantity(value) == q("0.0425"));
        let prices = read(&format!("{symbol}/USD")).expect("bond price");
        let [Event::StreamTick { value, unit, .. }] = prices.as_slice() else { panic!("one price") };
        assert!(*unit == codec::num::usd_unit() && unit.quantity(value) == q("4.25"));
    }
    for malformed in ["FX.USD", "FX.USD/", "/USD", "FX.USD/CAD/USD"] {
        assert!(read(malformed).is_err());
    }
}
