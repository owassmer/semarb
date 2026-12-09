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
use exact::history::{
    BookExtent, BookLevel, Occurrence, ReportEntry, Reported, Side, VenueEntry, Written,
};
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
        // The stream it came on: the record that opened it is the tape's third.
        Opt::Some {
            value: Mag::from_u64(3),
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

fn ratio(numerator: u64, denominator: u64) -> Q {
    Q::from_ratio(
        Sign::Pos,
        Mag::from_u64(numerator),
        PosMag::from_u64(denominator).expect("a denominator is not zero"),
    )
}

// Kalshi's book, on the channel that reports both sides on the yes leg's scale. What every law of
// it here rests on, which no frame states:
//
// - The subscription is in real-time mode. That rests on the desk's act: its subscribes leave
//   `update_interval_ms` out, which Kalshi reads as 0 ("omitting it means `0`", a repeated
//   subscribe included), and its guarantees "apply to subscriptions created in real-time mode".
//   A conflated stream can send different net changes under one clock, so there the clock is no
//   key, and two such changes under one key are a conflict the view sees.
// - A clock places a change only within one exchange maintenance period: "A market's clock may
//   decrease during exchange maintenance, so don't compare clocks from before a maintenance
//   period with clocks after it". No frame says which period it is in, so these keys identify a
//   change within one, and the view has to tell the periods apart.
// - No decision reads a book folded from these entries until the view holds the continuity law:
//   a market's book is known over the span some subscription carried it unbroken in `seq` from a
//   snapshot (the same change sent on two connections is one entry, under one key), and a gap in
//   `seq` under a `sid` ends that subscription's span until its next snapshot of the market.

/// A book a venue wrote whole: its listing, the protocol whose resting orders it is, and its
/// two sides.
struct Book<'a> {
    listing: &'a [u8],
    protocol: &'a [u8],
    bids: &'a [BookLevel],
    asks: &'a [BookLevel],
}

/// The one book among what a frame establishes.
fn the_book<'a>(found: &[&'a Occurrence]) -> Book<'a> {
    assert_eq!(found.len(), 1, "a snapshot establishes one entry");
    let Written::Venue {
        listing,
        entry:
            VenueEntry::BookSnapshot {
                protocol,
                bids,
                asks,
                extent,
            },
    } = &found[0].written
    else {
        panic!("the entry is not a venue's book");
    };
    assert_eq!(listing.id().registry(), b"kalshi market");
    assert!(
        *extent == BookExtent::Whole,
        "Kalshi's snapshot is the complete view of the order book's aggregated price levels"
    );
    Book {
        listing: listing.id().code(),
        protocol: protocol.id().code(),
        bids,
        asks,
    }
}

/// A change of one level of a book: its listing, its protocol, the side and price of the level,
/// and the signed quantity it changed by.
struct Change<'a> {
    listing: &'a [u8],
    protocol: &'a [u8],
    side: Side,
    price: &'a Q,
    by: &'a Q,
}

/// The one change of a level among what a frame establishes.
fn the_change<'a>(found: &[&'a Occurrence]) -> Change<'a> {
    assert_eq!(found.len(), 1, "a delta establishes one entry");
    let Written::Venue {
        listing,
        entry:
            VenueEntry::LevelChange {
                protocol,
                side,
                price,
                by,
            },
    } = &found[0].written
    else {
        panic!("the entry is not a change of a level");
    };
    assert_eq!(listing.id().registry(), b"kalshi market");
    Change {
        listing: listing.id().code(),
        protocol: protocol.id().code(),
        side: *side,
        price,
        by,
    }
}

/// A snapshot of Kalshi's book on the channel that reports both sides on the yes leg's scale
/// (`kalshi.ws_v2.orderbook_snapshot`) is its market's whole book under its order protocol: the
/// yes levels are bids and the no levels, priced on the yes scale, are asks, each a price and a
/// count of contracts. It is filed under the market at the exchange clock of the newest change it
/// includes, which is the market's own sequence and the same on every connection; it states no
/// time. The subscription's counter is no part of it.
#[test]
fn a_kalshi_snapshot_is_its_market_s_book_of_yes_bids_and_yes_scale_asks() {
    let catalog = full_catalog();
    let captured = fixture("kalshi/orderbook_snapshot_populated");
    let result = establishes(&catalog, &captured, &captured["payload"]);
    let found = occurrences(&result);
    let book = the_book(&found);
    assert_eq!(book.listing, b"KXBTC15M-26DEC071715-15");
    assert_eq!(book.protocol, b"kalshi order");
    let msg = &captured["payload"]["msg"];
    let yes = msg["yes_dollars_fp"]
        .as_array()
        .expect("the yes levels are a list");
    let no = msg["no_dollars_fp"]
        .as_array()
        .expect("the no levels are a list");
    assert_eq!(
        book.bids.len(),
        yes.len(),
        "a yes level was not read as a bid"
    );
    assert_eq!(
        book.asks.len(),
        no.len(),
        "a no level was not read as an ask"
    );
    assert!(
        book.bids[0].price == ratio(1, 1000) && book.bids[0].qty == ratio(497_200_005, 100),
        "the first yes level is 4,972,000.05 contracts bid at 0.0010"
    );
    assert!(
        book.asks[0].price == ratio(999, 1000) && book.asks[0].qty == ratio(482_258_105, 100),
        "the first no level is 4,822,581.05 contracts offered at 0.9990 on the yes scale"
    );
    let key = &found[0].key;
    assert_eq!(key.id.registry(), b"kalshi orderbook snapshot");
    assert_eq!(key.id.code(), b"23:KXBTC15M-26DEC071715-15");
    assert!(
        matches!(&key.seq, Opt::Some { value } if *value == Mag::from_u64(34_123_693_355)),
        "the snapshot was not filed at the exchange clock it states"
    );
    assert!(matches!(key.at_utc, Opt::None), "a snapshot states no time");
}

/// A snapshot that names no levels is an empty book, by Kalshi's own statement that a side's key
/// "will not exist if there are no" offers on it: a side the frame leaves out is a side with no
/// levels, and not a side the frame did not speak of. Kalshi sends one for a market with no
/// recorded change, at clock 0, and for a market it has determined.
#[test]
fn a_kalshi_snapshot_without_levels_is_an_empty_book() {
    let catalog = full_catalog();
    let captured = fixture("kalshi/orderbook_snapshot");
    let result = establishes(&catalog, &captured, &captured["payload"]);
    let found = occurrences(&result);
    let book = the_book(&found);
    assert_eq!(
        book.listing,
        b"KXMVECROSSCATEGORY-S20262Q2RHJZS36MQ7R67-WUBFXHI3I"
    );
    assert!(book.bids.is_empty(), "a side left out was read as levels");
    assert!(book.asks.is_empty(), "a side left out was read as levels");
    assert!(matches!(&found[0].key.seq, Opt::Some { value } if *value == Mag::from_u64(0)));
}

/// The same snapshot changed where the law turns: a side left out is empty and the other side
/// stands; a level the frame moves moves the book; the market and the clock are the frame's; and
/// a snapshot delivered on another subscription is the same book under the same key.
#[test]
fn a_kalshi_snapshot_turns_on_its_own_fields() {
    let catalog = full_catalog();
    let captured = fixture("kalshi/orderbook_snapshot_populated");
    let first = establishes(&catalog, &captured, &captured["payload"]);
    let whole = the_book(&occurrences(&first));

    let mut no_asks = captured["payload"].clone();
    no_asks["msg"]
        .as_object_mut()
        .expect("msg is an object")
        .remove("no_dollars_fp");
    let bids_only = establishes(&catalog, &captured, &no_asks);
    let book = the_book(&occurrences(&bids_only));
    assert!(book.asks.is_empty(), "a side left out was read as levels");
    assert!(
        book.bids == whole.bids,
        "leaving out the no side moved the yes side"
    );

    let mut moved = captured["payload"].clone();
    moved["msg"]["yes_dollars_fp"][0][1] = Value::from("5.00");
    let changed = establishes(&catalog, &captured, &moved);
    let book = the_book(&occurrences(&changed));
    assert!(
        book.bids[0].qty == Q::from_u64(5),
        "the count at a level was not read from the frame"
    );

    let mut later = captured["payload"].clone();
    later["msg"]["clock"] = Value::from(34_123_693_402_u64);
    let at_later = establishes(&catalog, &captured, &later);
    assert!(
        occurrences(&at_later)[0].key != occurrences(&first)[0].key,
        "a snapshot at another clock was filed under the same key"
    );

    let mut redelivered = captured["payload"].clone();
    redelivered["sid"] = Value::from(4);
    redelivered["seq"] = Value::from(90);
    let again = establishes(&catalog, &captured, &redelivered);
    assert!(
        occurrences(&again)[0] == occurrences(&first)[0],
        "the same snapshot delivered on another subscription is another entry"
    );
}

/// A delta of Kalshi's book on the yes-scale channel (`kalshi.ws_v2.orderbook_delta`) is a change
/// of one level of its market's book by the signed count it states: a yes level is a bid, and a
/// no level, priced on the yes scale, is an ask. It is filed under the market, the side and the
/// price of its level, at the exchange clock as the market's own sequence, since one exchange
/// action can change several levels under one clock; and it is valid at the millisecond Kalshi
/// recorded the change.
///
/// Beside what every law of the book rests on (above), the key rests on two premises no frame
/// states: one exchange action changes a level at most once (where it changed one twice, the two
/// deltas share a key and the view sees a conflict, which is loud); and a level's price is its
/// bytes, which Kalshi's one serializer writes to four decimal places, so that "0.29" and
/// "0.2900" would be two keys.
#[test]
fn a_kalshi_delta_is_a_change_of_one_level_of_its_market_s_book() {
    let catalog = full_catalog();

    let captured = fixture("kalshi/orderbook_delta");
    let result = establishes(&catalog, &captured, &captured["payload"]);
    let found = occurrences(&result);
    let change = the_change(&found);
    assert_eq!(change.listing, b"KXBTC15M-26DEC071715-15");
    assert_eq!(change.protocol, b"kalshi order");
    assert!(change.side == Side::Buy, "a yes level is not a bid");
    assert!(*change.price == ratio(29, 100), "the level is at 0.2900");
    assert!(
        *change.by
            == Q::from_ratio(
                Sign::Neg,
                Mag::from_u64(6),
                PosMag::from_u64(100).expect("a hundred is not zero")
            ),
        "the bid at 0.2900 fell by 0.06 contracts"
    );
    let key = &found[0].key;
    assert_eq!(key.id.registry(), b"kalshi orderbook delta");
    assert!(
        matches!(&key.seq, Opt::Some { value } if *value == Mag::from_u64(34_123_693_402)),
        "the change was not filed at the exchange clock it states"
    );
    assert!(
        matches!(key.at_utc, Opt::None),
        "the time is no part of the change's key"
    );
    let Establishes::What { assertions } = &result else {
        panic!("{}", said(&result));
    };
    let Opt::Some { value: at } = assertions[0].valid() else {
        panic!("the change is valid at no instant");
    };
    assert!(*at.ticks_ns() == Int::of(Sign::Pos, Mag::from_u64(1_796_680_831_746_000_000)));
    assert_eq!(at.clock().id().code(), b"kalshi");

    let captured = fixture("kalshi/orderbook_delta_no");
    let result = establishes(&catalog, &captured, &captured["payload"]);
    let found = occurrences(&result);
    let change = the_change(&found);
    assert!(change.side == Side::Sell, "a no level is not an ask");
    assert!(
        *change.price == ratio(37, 100),
        "the no level's price is not read on the yes scale"
    );
    assert!(
        *change.by == Q::from_u64(1),
        "the ask at 0.3700 rose by one contract"
    );
}

/// The same delta changed where the law turns: delivered on another subscription it is the same
/// change; a change of another level under the same clock, as one exchange action makes, is
/// another entry; the other side is the other side of the book and another level; another count
/// at the same level and clock is the same change stated otherwise, filed under the same key for
/// the view to see the conflict; and the time moves when the change is valid and not its key.
#[test]
fn a_kalshi_delta_turns_on_its_own_fields() {
    let catalog = full_catalog();
    let captured = fixture("kalshi/orderbook_delta");
    let first = establishes(&catalog, &captured, &captured["payload"]);
    let first_found = occurrences(&first);
    let first_key = &first_found[0].key;

    let mut redelivered = captured["payload"].clone();
    redelivered["sid"] = Value::from(3);
    redelivered["seq"] = Value::from(41);
    let again = establishes(&catalog, &captured, &redelivered);
    assert!(
        occurrences(&again)[0] == occurrences(&first)[0],
        "the same change delivered on another subscription is another entry"
    );

    let mut other_level = captured["payload"].clone();
    other_level["msg"]["price_dollars"] = Value::from("0.3000");
    let sibling = establishes(&catalog, &captured, &other_level);
    assert!(
        occurrences(&sibling)[0].key != *first_key,
        "two levels changed under one clock were filed under one key"
    );
    assert!(*the_change(&occurrences(&sibling)).price == ratio(30, 100));

    let mut other_side = captured["payload"].clone();
    other_side["msg"]["side"] = Value::from("no");
    let flipped = establishes(&catalog, &captured, &other_side);
    assert!(
        the_change(&occurrences(&flipped)).side == Side::Sell,
        "a no level was read as a bid"
    );
    assert!(
        occurrences(&flipped)[0].key != *first_key,
        "the two sides at one price were filed under one key"
    );

    let mut other_count = captured["payload"].clone();
    other_count["msg"]["delta_fp"] = Value::from("-2.00");
    let restated = establishes(&catalog, &captured, &other_count);
    assert!(
        occurrences(&restated)[0].key == *first_key,
        "a change restated at its own level and clock was filed elsewhere"
    );
    assert!(
        occurrences(&restated)[0] != occurrences(&first)[0],
        "the count was not read from the frame"
    );

    let mut other_time = captured["payload"].clone();
    other_time["msg"]["ts_ms"] = Value::from(1_796_680_831_999_u64);
    let retimed = establishes(&catalog, &captured, &other_time);
    assert!(
        occurrences(&retimed)[0].key == *first_key,
        "the time was filed in the change's key"
    );
    let Establishes::What { assertions } = &retimed else {
        panic!("{}", said(&retimed));
    };
    let Opt::Some { value: at } = assertions[0].valid() else {
        panic!("the change is valid at no instant");
    };
    assert!(*at.ticks_ns() == Int::of(Sign::Pos, Mag::from_u64(1_796_680_831_999_000_000)));

    // Kalshi states ts_ms as optional: a change it sends without one is still the change of
    // its level, under the same key, valid at no instant.
    let mut untimed = captured["payload"].clone();
    let msg = untimed["msg"].as_object_mut().expect("msg is an object");
    msg.remove("ts_ms");
    msg.remove("ts");
    let without_time = establishes(&catalog, &captured, &untimed);
    assert!(
        occurrences(&without_time).len() == 1,
        "a change sent without its time was dropped"
    );
    assert!(occurrences(&without_time)[0].key == *first_key);
    let Establishes::What { assertions } = &without_time else {
        panic!("{}", said(&without_time));
    };
    assert!(
        matches!(assertions[0].valid(), Opt::None),
        "a change sent without its time was given one"
    );
}

/// A book as wide as its writer makes it is read whole on a small stack. Every walk across a
/// frame's lists recurses by halves, so a snapshot of 100,000 levels a side is read on a 2 MB
/// thread, where a walk that recursed once a level would overflow it many times over.
#[test]
fn a_book_as_wide_as_its_writer_makes_it_is_read_on_a_small_stack() {
    const WIDE: usize = 100_000;
    let catalog = full_catalog();
    let mut captured = fixture("kalshi/orderbook_snapshot_populated");
    for side in ["yes_dollars_fp", "no_dollars_fp"] {
        let level = captured["payload"]["msg"][side][0].clone();
        captured["payload"]["msg"][side] = Value::Array(vec![level; WIDE]);
    }
    let read = std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(move || {
            let result = establishes(&catalog, &captured, &captured["payload"]);
            let found = occurrences(&result);
            let book = the_book(&found);
            (book.bids.len(), book.asks.len())
        })
        .expect("a thread starts")
        .join()
        .expect("the snapshot is read on a 2 MB stack");
    assert_eq!(read, (WIDE, WIDE));
}

// Kalshi's ticker. Its page states that "Changes are combined and sent on a flush scheduled every
// second: each flush sends one message per changed market, carrying its current values, so
// intermediate values are not sent", and that every trade or book change is on the `trade` and
// `orderbook_delta` channels. So a ticker is Kalshi's statement of the top of a market's book as
// of the instant it names, which may be up to a second old when it is sent, and which numbers no
// deliveries: nothing on one connection shows a ticker missed, and the desk's two connections are
// each other's witness. On the run of 9 December from 08:25 UTC (about 1.35 million tickers on
// each connection, 71,300 markets, `.scratch/ticker_pairs.py`), every (market, instant) both
// connections stated showed one top but 9 in 1,304,968, each a market that changed twice within a
// millisecond; a ticker one connection skipped was followed by a later one on it in all but the
// tape's first and last seconds; and Kalshi queued a ticker 722 ms after its instant at the
// median and 1,204 ms at most.

/// The one statement of a book's top among what a frame establishes.
fn the_top<'a>(found: &[&'a Occurrence]) -> Book<'a> {
    assert_eq!(found.len(), 1, "a ticker establishes one entry");
    let Written::Venue {
        listing,
        entry:
            VenueEntry::BookSnapshot {
                protocol,
                bids,
                asks,
                extent,
            },
    } = &found[0].written
    else {
        panic!("the entry is not a venue's book");
    };
    assert_eq!(listing.id().registry(), b"kalshi market");
    assert!(
        *extent == BookExtent::Top,
        "Kalshi's ticker states the best level of each side, and no level beyond it"
    );
    Book {
        listing: listing.id().code(),
        protocol: protocol.id().code(),
        bids,
        asks,
    }
}

/// A millisecond since the Unix epoch, in nanoseconds.
fn millisecond(ms: u64) -> Int {
    Int::of(
        Sign::Pos,
        Mag::from_u64(
            ms.checked_mul(1_000_000)
                .expect("a millisecond of this era"),
        ),
    )
}

/// Kalshi's ticker (`kalshi.ws_v2.ticker`) is its market's statement of the top of its book under
/// its order protocol: the best yes bid and the contracts at it, and the best yes ask and the
/// contracts at it, each side at most one level, reaching no further than the top. It numbers no
/// deliveries, so it is filed under the market at the instant Kalshi says the update happened,
/// to the millisecond on Kalshi's clock, and nothing else places it.
#[test]
fn a_kalshi_ticker_is_its_market_s_top_of_book() {
    let catalog = full_catalog();
    let captured = fixture("kalshi/ticker_update");
    let result = establishes(&catalog, &captured, &captured["payload"]);
    let found = occurrences(&result);
    let top = the_top(&found);
    let market = "KXMVECROSSCATEGORY-S2026SNJCSRPXWLBVIRAU-QRN4EMD7Y";
    assert_eq!(top.listing, market.as_bytes());
    assert_eq!(top.protocol, b"kalshi order");
    assert!(
        top.bids.len() == 1
            && top.bids[0].price == ratio(5, 10_000)
            && top.bids[0].qty == ratio(50_827, 100),
        "the best bid is 508.27 contracts at 0.0005"
    );
    assert!(
        top.asks.len() == 1
            && top.asks[0].price == ratio(6_530, 10_000)
            && top.asks[0].qty == Q::from_u64(306),
        "the best ask is 306 contracts at 0.6530"
    );
    let key = &found[0].key;
    assert_eq!(key.id.registry(), b"kalshi ticker");
    assert_eq!(
        key.id.code(),
        format!("{}:{market}", market.len()).as_bytes(),
        "a ticker is filed under its market alone"
    );
    assert!(
        matches!(key.seq, Opt::None),
        "a ticker numbers no deliveries"
    );
    assert!(
        matches!(&key.at_utc, Opt::Some { value } if *value.ticks_ns() == millisecond(1_796_608_977_309)),
        "the ticker was not filed at the instant Kalshi says the update happened"
    );
}

/// PMUS's markets socket states a market's book in each `marketData` frame: both sides from the
/// best price through "the top levels of the order book", "sorted best-to-worst", each level a
/// price and the "Total quantity at this price", under PMUS's order protocol, at the instant of the
/// book's update (`transactTime`, to the nanosecond on PMUS's clock); it numbers no deliveries.
/// That instant is the update's, not a trade's, by the premise that the socket's `transactTime` is
/// the field PMUS's shared message reference defines as "Server timestamp of update" on
/// `MarketDataUpdate`, the message both its streams deliver book updates in, in its JSON spelling:
/// the book law orders a book's statements by it, so a trade's time would set an active book in
/// conflict with itself. A frame of 7 December 2026 states 31 bids from 11,741.78 at 0.76 down to 4,057.25 at
/// 0.01, and 14 offers from 2,829.58 at 0.77. The control changes the best bid's price, and the
/// book read changes with it.
#[test]
fn a_pmus_market_data_frame_is_its_market_s_top_levels() {
    let catalog = full_catalog();
    let captured = fixture("polymarket-us/book_open_no_settlement");
    let result = establishes(&catalog, &captured, &captured["payload"]);
    let found = occurrences(&result);
    assert_eq!(found.len(), 1, "a market data frame establishes one entry");
    let Written::Venue {
        listing,
        entry:
            VenueEntry::BookSnapshot {
                protocol,
                bids,
                asks,
                extent,
            },
    } = &found[0].written
    else {
        panic!("the entry is not a venue's book");
    };
    let market = "aadc-lmx-gua-cmf-2026-12-06-to-advance";
    assert_eq!(listing.id().registry(), b"polymarket-us market");
    assert_eq!(listing.id().code(), market.as_bytes());
    assert_eq!(protocol.id().code(), b"polymarket-us order");
    assert!(
        *extent == BookExtent::Top,
        "PMUS states the top levels of a market's book"
    );
    assert_eq!((bids.len(), asks.len()), (31, 14));
    assert!(
        bids[0].price == ratio(76, 100) && bids[0].qty == ratio(1_174_178, 100),
        "the best bid is 11,741.78 contracts at 0.76"
    );
    assert!(
        bids[30].price == ratio(1, 100) && bids[30].qty == ratio(405_725, 100),
        "the last bid stated is 4,057.25 contracts at 0.01"
    );
    assert!(
        asks[0].price == ratio(77, 100) && asks[0].qty == ratio(282_958, 100),
        "the best offer is 2,829.58 contracts at 0.77"
    );
    let key = &found[0].key;
    assert_eq!(key.id.registry(), b"polymarket-us book");
    assert_eq!(
        key.id.code(),
        format!("{}:{market}", market.len()).as_bytes(),
        "a book is filed under its market alone"
    );
    assert!(matches!(key.seq, Opt::None), "PMUS numbers no deliveries");
    assert!(
        matches!(&key.at_utc, Opt::Some { value } if *value.ticks_ns() == Int::of(Sign::Pos, Mag::from_u64(1_796_608_975_188_484_941))),
        "the book was not filed at the instant PMUS says it transacted"
    );

    let mut repriced = captured["payload"].clone();
    repriced["marketData"]["bids"][0]["px"]["value"] = Value::from("0.7550");
    let changed = establishes(&catalog, &captured, &repriced);
    let found = occurrences(&changed);
    let Written::Venue {
        entry: VenueEntry::BookSnapshot { bids, .. },
        ..
    } = &found[0].written
    else {
        panic!("the entry is not a venue's book");
    };
    assert!(
        bids[0].price == ratio(755, 1_000),
        "the bid's price was not read from the frame"
    );
}

/// A side with no contracts at its best price has no level, since then no order rests on it at
/// any price. Kalshi writes such a bid as 0.0000 and such an ask as 1.0000, each at 0.00
/// contracts: on the run above, a size of 0.00 came with exactly those prices, about 2 million
/// times, and never otherwise. The frame is one Kalshi sent at 08:24:35 UTC on 9 December.
#[test]
fn a_kalshi_ticker_side_with_no_contracts_at_its_best_price_has_no_level() {
    let catalog = full_catalog();
    let captured = fixture("kalshi/ticker_update_one_side");
    let result = establishes(&catalog, &captured, &captured["payload"]);
    let top = the_top(&occurrences(&result));
    assert!(
        top.bids.is_empty(),
        "a side with no contracts at its best price was read as a level"
    );
    assert!(
        top.asks.len() == 1
            && top.asks[0].price == ratio(75, 10_000)
            && top.asks[0].qty == Q::from_u64(1_000),
        "the best ask is 1,000 contracts at 0.0075"
    );
}

/// The same ticker changed where the law turns: the prices and counts are the frame's; a side
/// left with no contracts is no level and leaves the other side as it was; an update at another
/// millisecond is another statement; and what the ticker says of volume and open interest, its
/// subscription and when Kalshi queued it move nothing of the book or its key.
#[test]
fn a_kalshi_ticker_turns_on_its_own_fields() {
    let catalog = full_catalog();
    let captured = fixture("kalshi/ticker_update");
    let first = establishes(&catalog, &captured, &captured["payload"]);
    let found_first = occurrences(&first);

    let mut repriced = captured["payload"].clone();
    repriced["msg"]["yes_bid_dollars"] = Value::from("0.0100");
    repriced["msg"]["yes_ask_size_fp"] = Value::from("5.00");
    let changed = establishes(&catalog, &captured, &repriced);
    let top = the_top(&occurrences(&changed));
    assert!(
        top.bids[0].price == ratio(1, 100),
        "the bid's price was not read from the frame"
    );
    assert!(
        top.asks[0].qty == Q::from_u64(5),
        "the ask's count was not read from the frame"
    );

    let mut emptied = captured["payload"].clone();
    emptied["msg"]["yes_bid_dollars"] = Value::from("0.0000");
    emptied["msg"]["yes_bid_size_fp"] = Value::from("0.00");
    let one_sided = establishes(&catalog, &captured, &emptied);
    let top = the_top(&occurrences(&one_sided));
    assert!(
        top.bids.is_empty(),
        "a bid side with no contracts was read as a level"
    );
    assert!(
        top.asks.len() == 1 && top.asks[0].qty == Q::from_u64(306),
        "emptying the bid side moved the ask side"
    );

    let mut later = captured["payload"].clone();
    later["msg"]["ts_ms"] = Value::from(1_796_608_977_310_u64);
    let at_later = establishes(&catalog, &captured, &later);
    assert!(
        occurrences(&at_later)[0].key != found_first[0].key,
        "an update at another millisecond was filed under the same key"
    );

    let mut traded = captured["payload"].clone();
    traded["msg"]["volume_fp"] = Value::from("9999.00");
    traded["msg"]["open_interest_fp"] = Value::from("1.00");
    traded["msg"]["dollar_volume"] = Value::from(9_999);
    traded["sid"] = Value::from(7);
    traded["sending_ts_ms"] = Value::from(1_796_608_978_999_u64);
    let same = establishes(&catalog, &captured, &traded);
    assert!(
        occurrences(&same)[0] == found_first[0],
        "what the ticker says of volume, its subscription or when it was queued moved its book"
    );
}
