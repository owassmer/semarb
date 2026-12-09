//! The public market data the learned state learns from, as the catalog the desk reads makes
//! entries of it: each row's outputs on its publisher's own captured frames, and beside each law
//! the same frame changed where the law turns, which fails it for its stated reason.
//!
//! (This file makes an `Arrived` outside `intake`, as `catalog.rs` does, because the frames and
//! the catalog that reads them are both here.)

use std::fs;
use std::path::{Path, PathBuf};

use codec::rows_description::LoadedCatalog;
use exact::evidence::{Arrived, BootClock, Establishes, Flow, Projected, Reading, Stamp, Writer};
use exact::history::{Occurrence, ReportEntry, Reported, Side, VenueEntry, Written};
use exact::num::{Int, Mag, PosMag, Sign, Q};
use exact::opt::Opt;
use exact::text::Text;
use exact::tree::Segment;
use serde_json::Value;

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// The catalog the desk reads (`rows/compile_schemas.py --mode full`).
fn full_catalog() -> LoadedCatalog {
    let path = root().join("rows/compiled/full.json");
    let bytes = fs::read(&path).expect("rows/compiled/full.json is in the tree");
    match LoadedCatalog::from_json_bytes(&bytes) {
        Ok(loaded) => loaded,
        Err(err) => panic!("{} is not in force: {err}", path.display()),
    }
}

/// The writer of a record nothing here reads by.
fn a_writer() -> Writer {
    Writer {
        run: Mag::from_u64(0),
        clock: BootClock {
            host: Text::from_bytes(b"a host"),
            boot: Text::from_bytes(b"a boot"),
            clock: Text::from_bytes(b"a clock"),
        },
    }
}

/// A frame as its publisher sent it, captured with the channel it came on.
fn fixture(name: &str) -> Value {
    let path = root()
        .join("rows/evidence/fixtures")
        .join(format!("{name}.json"));
    let bytes = fs::read(&path).expect("the fixture is in the tree");
    serde_json::from_slice(&bytes).expect("a fixture is JSON")
}

/// What a frame establishes on the channel its fixture was captured on: these bytes of its
/// payload, read by the grammar the channel's description states.
fn establishes(catalog: &LoadedCatalog, captured: &Value, payload: &Value) -> Establishes {
    let origin = captured["origin"]
        .as_str()
        .expect("the fixture names its origin");
    let channel = captured["channel"]
        .as_str()
        .expect("the fixture names its channel");
    let Some(meta) = catalog.received_channel(origin, channel) else {
        panic!("the catalog holds no channel {origin} | {channel}");
    };
    let bytes = serde_json::to_vec(payload).expect("a payload is JSON");
    let node = match codec::project_grammar_node(&meta.grammar, &bytes) {
        Ok(node) => node,
        Err(err) => panic!("not of the grammar {}: {err}", meta.grammar),
    };
    catalog.establishes(&Arrived::from_delivered(
        Mag::from_u64(7),
        Flow::Received {
            origin: Text::from_bytes(origin.as_bytes()),
            channel: Text::from_bytes(channel.as_bytes()),
        },
        // Nothing here reads when the record happened or which run wrote it, and nobody signed
        // it.
        Stamp {
            wall_ns: Mag::from_u64(0),
            monotonic_ns: Mag::from_u64(0),
        },
        a_writer(),
        Opt::None,
        Opt::None,
        Projected::Tree { root: node },
    ))
}

fn said(result: &Establishes) -> String {
    match result {
        Establishes::What { assertions } => format!("as described, {} entries", assertions.len()),
        Establishes::NotAsDescribed { of, place } => {
            let which = match of {
                Reading::Codec => "codec".to_owned(),
                Reading::Channel => "channel".to_owned(),
                Reading::Row { index } => format!("row {index}"),
                Reading::Statement => "statement".to_owned(),
            };
            let path: Vec<String> = place
                .iter()
                .map(|segment| match segment {
                    Segment::Key { name } => String::from_utf8_lossy(name.bytes()).into_owned(),
                    Segment::Position { position } => position.to_string(),
                })
                .collect();
            format!("not as described, of {which}, at {}", path.join("."))
        }
    }
}

/// The occurrences a frame establishes, where it is as described.
fn occurrences(result: &Establishes) -> Vec<&Occurrence> {
    match result {
        Establishes::What { assertions } => assertions.iter().map(|a| a.occurrence()).collect(),
        Establishes::NotAsDescribed { .. } => panic!("{}", said(result)),
    }
}

/// A trade a venue printed: its listing, the protocol it is a step of, its id, the aggressor's
/// side, its price and quantity, and whether it lists legs.
struct Printed<'a> {
    listing: &'a [u8],
    protocol: &'a [u8],
    trade_id: &'a [u8],
    aggressor: Side,
    price: &'a Q,
    qty: &'a Q,
    legs_said: bool,
}

/// The one trade among what a frame establishes.
fn the_trade<'a>(found: &[&'a Occurrence]) -> Printed<'a> {
    assert_eq!(found.len(), 1, "a trade print establishes one entry");
    let Written::Venue {
        listing,
        entry:
            VenueEntry::Trade {
                protocol,
                trade_id,
                aggressor_side,
                price,
                qty,
                legs,
            },
    } = &found[0].written
    else {
        panic!("the entry is not a venue's trade");
    };
    assert_eq!(listing.id().registry(), b"kalshi market");
    assert_eq!(trade_id.registry(), b"kalshi trade");
    Printed {
        listing: listing.id().code(),
        protocol: protocol.id().code(),
        trade_id: trade_id.code(),
        aggressor: *aggressor_side,
        price,
        qty,
        legs_said: matches!(legs, Opt::Some { .. }),
    }
}

fn hundredths(n: u64) -> Q {
    Q::from_ratio(
        Sign::Pos,
        Mag::from_u64(n),
        PosMag::from_u64(100).expect("a hundred is not zero"),
    )
}

/// Kalshi's public trade print (`kalshi.ws_v2.trade`) is a trade of the market it names, matched
/// on the book: the yes contract at the yes side's price, the count traded, the aggressor's side
/// from the side of the book the taker took (an ask sells the yes contract), filed under the
/// trade's id at the millisecond it was matched. The subscription's counter is no part of the
/// key: it counts deliveries, and one trade delivered twice is one trade.
#[test]
fn a_kalshi_trade_print_is_a_trade_of_its_market_on_the_book() {
    let catalog = full_catalog();
    let captured = fixture("kalshi/trade_print");
    let result = establishes(&catalog, &captured, &captured["payload"]);
    let found = occurrences(&result);
    let trade = the_trade(&found);
    assert_eq!(trade.listing, b"KXNBASPREAD-26DEC06LACMIN-MIN8");
    assert_eq!(trade.protocol, b"kalshi order");
    assert_eq!(trade.trade_id, b"072b76dc-b3e9-b038-60b5-055560572721");
    assert!(trade.aggressor == Side::Sell, "the taker took the ask");
    assert!(
        *trade.price == hundredths(20),
        "the yes side's price is 0.2000"
    );
    assert!(*trade.qty == Q::from_u64(96), "96.00 contracts traded");
    assert!(
        !trade.legs_said,
        "a print that lists no legs says nothing of them"
    );

    // A key is its parts, each after its length, so that no two lists of parts make one key.
    let key = &found[0].key;
    assert_eq!(key.id.registry(), b"kalshi trade");
    assert_eq!(key.id.code(), b"36:072b76dc-b3e9-b038-60b5-055560572721");
    assert!(
        matches!(key.seq, Opt::None),
        "the subscription's counter was filed in the trade's key"
    );
    let Opt::Some { value: at } = &key.at_utc else {
        panic!("the instant it was matched at was not read");
    };
    assert!(*at.ticks_ns() == Int::of(Sign::Pos, Mag::from_u64(1_796_608_720_161_000_000)));
    // A clock is its owner's: two owners' clocks are two clocks, each with its own offset.
    assert_eq!(at.clock().id().code(), b"kalshi");
    let Establishes::What { assertions } = &result else {
        panic!("{}", said(&result));
    };
    assert!(
        assertions[0].valid() == &key.at_utc,
        "a trade is valid at the instant it was matched"
    );
}

/// The same print changed where the law turns: a block trade, matched off the book, is no trade
/// of the book; a taker who took the bid bought; the market is the frame's; and the price is the
/// yes side's, which the no side's price does not move.
#[test]
fn a_kalshi_trade_print_turns_on_its_own_fields() {
    let catalog = full_catalog();
    let captured = fixture("kalshi/trade_print");

    let mut block = captured["payload"].clone();
    block["msg"]["is_block_trade"] = Value::Bool(true);
    let off_book = establishes(&catalog, &captured, &block);
    assert!(
        occurrences(&off_book).is_empty(),
        "a block trade, matched off the book, was read as a trade of the book"
    );

    let mut bid = captured["payload"].clone();
    bid["msg"]["taker_book_side"] = Value::from("bid");
    let bought = establishes(&catalog, &captured, &bid);
    assert!(
        the_trade(&occurrences(&bought)).aggressor == Side::Buy,
        "a taker who took the bid did not buy"
    );

    let mut elsewhere = captured["payload"].clone();
    elsewhere["msg"]["market_ticker"] = Value::from("KXOTHER-26DEC07-T1");
    let other = establishes(&catalog, &captured, &elsewhere);
    assert_eq!(
        the_trade(&occurrences(&other)).listing,
        b"KXOTHER-26DEC07-T1",
        "the market was not read from the frame"
    );

    let mut redelivered = captured["payload"].clone();
    redelivered["sid"] = Value::from(7);
    redelivered["seq"] = Value::from(42);
    let again = establishes(&catalog, &captured, &redelivered);
    let first = establishes(&catalog, &captured, &captured["payload"]);
    assert!(
        occurrences(&again)[0].key == occurrences(&first)[0].key,
        "the same trade delivered on another subscription was filed under another key"
    );

    let mut no_side = captured["payload"].clone();
    no_side["msg"]["no_price_dollars"] = Value::from("0.7500");
    let same = establishes(&catalog, &captured, &no_side);
    assert!(
        *the_trade(&occurrences(&same)).price == hundredths(20),
        "the no side's price moved the trade's price"
    );
    let mut yes_side = captured["payload"].clone();
    yes_side["msg"]["yes_price_dollars"] = Value::from("0.2500");
    let moved = establishes(&catalog, &captured, &yes_side);
    assert!(
        *the_trade(&occurrences(&moved)).price == hundredths(25),
        "the yes side's price did not reach the trade's price"
    );
}

/// A report of an index: who published it, which index, its value and its unit.
struct Report<'a> {
    party: &'a [u8],
    quantity: &'a [u8],
    value: &'a Q,
}

/// The one report among what a frame establishes.
fn the_report<'a>(found: &[&'a Occurrence]) -> Report<'a> {
    assert_eq!(found.len(), 1, "a tick establishes one entry");
    let Written::Publisher {
        party,
        quantity,
        entry:
            ReportEntry {
                reported: Reported::Number { value, unit: _ },
                revises,
            },
    } = &found[0].written
    else {
        panic!("the entry is not a publisher's report of a number");
    };
    assert_eq!(party.id().registry(), b"party");
    assert_eq!(quantity.id().registry(), b"cf benchmarks index");
    assert!(
        matches!(revises, Opt::None),
        "a tick revises nothing it names"
    );
    Report {
        party: party.id().code(),
        quantity: quantity.id().code(),
        value,
    }
}

/// A tick of CF Benchmarks' index that Kalshi relays on its 5Hz channel
/// (`kalshi.ws_v2.cfbenchmarks_5hz`) is CF Benchmarks' report of that index: its value in USD as
/// the channel states it, filed under the index at the millisecond its publisher stamped it, and
/// valid then.
#[test]
fn a_relayed_cf_benchmarks_tick_is_cf_benchmarks_report_of_its_index() {
    let catalog = full_catalog();
    let captured = fixture("kalshi/cfbenchmarks_5hz");
    let result = establishes(&catalog, &captured, &captured["payload"]);
    let found = occurrences(&result);
    let report = the_report(&found);
    assert_eq!(report.party, b"cf benchmarks");
    assert_eq!(report.quantity, b"DOGEUSD_RTI");
    assert!(
        *report.value
            == Q::from_ratio(
                Sign::Pos,
                Mag::from_u64(49_588),
                PosMag::from_u64(1_000_000).expect("a million is not zero"),
            ),
        "the value is 0.04958800 USD"
    );
    let key = &found[0].key;
    assert_eq!(key.id.registry(), b"cf benchmarks index");
    assert_eq!(key.id.code(), b"11:DOGEUSD_RTI");
    assert!(matches!(key.seq, Opt::None));
    let Opt::Some { value: at } = &key.at_utc else {
        panic!("the instant its publisher stamped it was not read");
    };
    assert!(*at.ticks_ns() == Int::of(Sign::Pos, Mag::from_u64(1_796_613_640_000_000_000)));
    assert_eq!(at.clock().id().code(), b"cf benchmarks");
    let Establishes::What { assertions } = &result else {
        panic!("{}", said(&result));
    };
    assert!(assertions[0].valid() == &key.at_utc);
}

/// The same tick changed where the law turns: the index and the value are the frame's, and a
/// tick delivered on another subscription is the same report.
#[test]
fn a_relayed_cf_benchmarks_tick_turns_on_its_own_fields() {
    let catalog = full_catalog();
    let captured = fixture("kalshi/cfbenchmarks_5hz");

    let mut other_index = captured["payload"].clone();
    other_index["msg"]["index_id"] = Value::from("BRTI");
    let brti = establishes(&catalog, &captured, &other_index);
    assert_eq!(
        the_report(&occurrences(&brti)).quantity,
        b"BRTI",
        "the index was not read from the frame"
    );

    let mut other_value = captured["payload"].clone();
    other_value["msg"]["value_usd"] = Value::from("0.05000000");
    let moved = establishes(&catalog, &captured, &other_value);
    assert!(
        *the_report(&occurrences(&moved)).value == hundredths(5),
        "the value was not read from the frame"
    );

    let mut redelivered = captured["payload"].clone();
    redelivered["sid"] = Value::from(9);
    redelivered["seq"] = Value::from(77);
    let again = establishes(&catalog, &captured, &redelivered);
    let first = establishes(&catalog, &captured, &captured["payload"]);
    assert!(
        occurrences(&again)[0].key == occurrences(&first)[0].key,
        "the same tick delivered on another subscription was filed under another key"
    );
}
