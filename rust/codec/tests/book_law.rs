//! The book law, on Kalshi's own captured frames read by the catalog the desk reads: a market's
//! book is the venue's snapshot of it and every change the venue states after it on one run of
//! its sequence (a stream, and the subscription Kalshi numbers within on it). A delivery missed
//! leaves the book unknown until the next snapshot; the stream's end ends what its runs say; of two
//! runs, the one folded through the later clock is the book and the other is behind, and only two
//! at one clock that differ want the venue's read-back; a clock that falls on a run leaves every
//! book it folded unknown; a change that would rest less than nothing is no book; and a relay's
//! statement of a book folds nothing. A book Kalshi states whole in every message (its ticker, each
//! market's best level on each side) is the latest statement by Kalshi's instant, carried by the
//! subscription it is delivered on, with the flush within which Kalshi combines a market's changes,
//! while that subscription's stream is open; two statements at one instant that differ want the
//! read-back. The two kinds of statement stand by their own positions: a run's fold at its last
//! change's instant, a statement of the top at its own, latest first where they compare, and at one
//! instant they agree or want the read-back. A reply to a read states its book at its instant and no
//! later, and the catalog says of every channel it receives on whether its frames answer requests.
//! Each law stands beside the same frames changed where it turns.
//!
//! (This file makes an `Arrived` outside `intake`, as `catalog.rs` does, because the frames and
//! the catalog that reads them are both here.)

use std::fs;
use std::path::{Path, PathBuf};

use codec::rows_description::LoadedCatalog;
use exact::evidence::{
    Arrived, BootClock, Descriptions, Ends, Flow, Projected, Stamp, Unframed, Writer,
};
use exact::history::{BookExtent, BookLevel, Occurrence, VenueEntry, Written};
use exact::name::{Agreement, Protocol};
use exact::num::{Int, Mag, PosMag, Sign, Q};
use exact::opt::Opt;
use exact::text::Text;
use exact::view::{writers, Advanced, Applied, Gave, Read, Reply, View, Wanted};
use serde_json::Value;

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn full_catalog() -> LoadedCatalog {
    let path = root().join("rows/compiled/full.json");
    let bytes = fs::read(&path).expect("rows/compiled/full.json is in the tree");
    match LoadedCatalog::from_json_bytes(&bytes) {
        Ok(loaded) => loaded,
        Err(err) => panic!("{} is not in force: {err}", path.display()),
    }
}

fn fixture(name: &str) -> Value {
    let path = root()
        .join("rows/evidence/fixtures")
        .join(format!("{name}.json"));
    let bytes = fs::read(&path).expect("the fixture is in the tree");
    serde_json::from_slice(&bytes).expect("a fixture is JSON")
}

const ORIGIN: &str = "kalshi";
const CHANNEL: &str = "kalshi/trade-api/ws/v2";

/// The run of the tape's appender that wrote every record here, the tape's first.
fn the_writer() -> Writer {
    Writer {
        run: Mag::from_u64(0),
        clock: BootClock {
            host: Text::from_bytes(b"a host"),
            boot: Text::from_bytes(b"a boot"),
            clock: Text::from_bytes(b"a clock"),
        },
    }
}

fn stamp(ns: u64) -> Stamp {
    Stamp {
        wall_ns: Mag::from_u64(ns),
        monotonic_ns: Mag::from_u64(ns),
    }
}

/// A view of the empty prefix under the catalog's descriptions and terms, and its writers or
/// none; and the grammar Kalshi's book channel is read in.
fn a_view(with_writers: bool) -> (View, codec::Grammar) {
    let catalog = full_catalog();
    let grammar = match catalog.received_channel(ORIGIN, CHANNEL) {
        Some(meta) => meta.grammar.clone(),
        None => panic!("the catalog holds no channel {ORIGIN} | {CHANNEL}"),
    };
    let (descriptions, known, terms) = catalog.into_view_parts();
    let known = if with_writers {
        known
    } else {
        writers(Vec::new()).expect("no statement is a table of writers")
    };
    (View::under(descriptions, known, terms), grammar)
}

/// A captured frame, with its subscription's number and its own number in the subscription
/// changed to these, and its change of quantity to this where it states one.
fn frame(name: &str, sid: u64, seq: u64, change: Option<&str>) -> Value {
    let mut payload = fixture(name)["payload"].clone();
    payload["sid"] = Value::from(sid);
    payload["seq"] = Value::from(seq);
    if let Some(change) = change {
        payload["msg"]["delta_fp"] = Value::from(change);
    }
    payload
}

fn snapshot(sid: u64, seq: u64) -> Value {
    frame("kalshi/orderbook_snapshot_populated", sid, seq, None)
}

/// Kalshi's change of the yes side at 0.29 (bids), by -0.06 as captured.
fn bid_change(sid: u64, seq: u64, change: Option<&str>) -> Value {
    frame("kalshi/orderbook_delta", sid, seq, change)
}

/// Kalshi's change of the no side at 0.37 on the yes scale (asks), by +1.00 as captured.
fn ask_change(sid: u64, seq: u64) -> Value {
    frame("kalshi/orderbook_delta_no", sid, seq, None)
}

/// A market of the captured frames' series other than theirs: the window a quarter of an hour
/// later.
const OTHER: &str = "KXBTC15M-26DEC071730-15";

/// A frame of another market, the same in all else.
fn of_market(mut payload: Value, ticker: &str) -> Value {
    payload["msg"]["market_ticker"] = Value::from(ticker);
    payload
}

/// A desk's view and the records it has taken, each record the next on the tape.
struct Tape {
    view: Option<View>,
    grammar: codec::Grammar,
    next: u64,
    listing: Option<(Agreement, Protocol)>,
    /// Every market and protocol a snapshot named, in the order first named.
    listings: Vec<(Agreement, Protocol)>,
}

impl Tape {
    fn new(with_writers: bool) -> Tape {
        let (view, grammar) = a_view(with_writers);
        Tape {
            view: Some(view),
            grammar,
            next: 0,
            listing: None,
            listings: Vec::new(),
        }
    }

    /// A frame arrived on a stream of the tape, applied to the view.
    fn received(&mut self, stream: u64, payload: &Value) {
        let bytes = serde_json::to_vec(payload).expect("a payload is JSON");
        let root = match codec::project_grammar_node(&self.grammar, &bytes) {
            Ok(node) => node,
            Err(err) => panic!("not of the grammar {}: {err}", self.grammar),
        };
        let arrived = Arrived::from_delivered(
            Mag::from_u64(self.next),
            Flow::Received {
                origin: Text::from_bytes(ORIGIN.as_bytes()),
                channel: Text::from_bytes(CHANNEL.as_bytes()),
            },
            Opt::Some {
                value: Mag::from_u64(stream),
            },
            stamp(1_000 + self.next),
            the_writer(),
            Opt::None,
            Opt::None,
            Projected::Tree { root },
        );
        let view = self.view.take().expect("the tape holds its view");
        match view.apply(arrived) {
            Applied::After { now, gave, .. } => {
                if let Gave::World { held } = &gave {
                    for one in held {
                        if let Written::Venue {
                            listing,
                            entry: VenueEntry::BookSnapshot { protocol, .. },
                        } = &one.stated().occurrence().written
                        {
                            self.listing = Some((listing.clone(), protocol.clone()));
                            if !self
                                .listings
                                .iter()
                                .any(|(named, under)| named == listing && under == protocol)
                            {
                                self.listings.push((listing.clone(), protocol.clone()));
                            }
                        }
                    }
                } else {
                    panic!("Kalshi's book frame was not as described");
                }
                self.view = Some(now);
            }
            Applied::NotAfter { .. } | Applied::Ahead { .. } => panic!("the record is the next"),
        }
        self.next += 1;
    }

    /// A record that is no frame, saying what has ended.
    fn ends(&mut self, ends: Ends) {
        let unframed = Unframed::from_delivered(
            Mag::from_u64(self.next),
            stamp(1_000 + self.next),
            the_writer(),
            false,
            ends,
        );
        let view = self.view.take().expect("the tape holds its view");
        match view.advance(unframed) {
            Advanced::After { now, .. } => self.view = Some(now),
            Advanced::NotAfter { .. } | Advanced::Ahead { .. } => panic!("the record is the next"),
        }
        self.next += 1;
    }

    /// The reply to a read of the market's book under the order protocol, as the first snapshot
    /// taken named them.
    fn book(&self) -> Reply {
        let (listing, protocol) = self
            .listing
            .clone()
            .expect("a snapshot named the market and its protocol");
        let view = self.view.as_ref().expect("the tape holds its view");
        view.reply(&Read::Book { listing, protocol })
    }

    /// The reply to a read of the book of the market a snapshot named at this place among those
    /// named, under the protocol it named.
    fn book_of(&self, at: usize) -> Reply {
        let (listing, protocol) = self.listings[at].clone();
        let view = self.view.as_ref().expect("the tape holds its view");
        view.reply(&Read::Book { listing, protocol })
    }
}

/// The latest statement a read of a book is answered with.
fn fixed(reply: &Reply) -> &Occurrence {
    match reply {
        Reply::Book { carried, now: _ } => &carried[0].entry,
        Reply::Fixed { .. } => panic!("a book was read as a log's entries"),
        Reply::NotFixed { .. } => panic!("the book was not read fixed"),
    }
}

fn sides(book: &Occurrence) -> (&[BookLevel], &[BookLevel]) {
    let Written::Venue {
        listing: _,
        entry: VenueEntry::BookSnapshot { bids, asks, .. },
    } = &book.written
    else {
        panic!("a book is read as a snapshot of it");
    };
    (bids, asks)
}

/// How many levels each side of the captured snapshot states: its yes side and its no side.
fn levels_captured() -> (usize, usize) {
    let payload = &fixture("kalshi/orderbook_snapshot_populated")["payload"]["msg"];
    let count = |side: &str| {
        payload[side]
            .as_array()
            .map(Vec::len)
            .expect("a side is a list")
    };
    (count("yes_dollars_fp"), count("no_dollars_fp"))
}

fn ratio(numer: u64, denom: u64) -> Q {
    Q::from_ratio(
        Sign::Pos,
        Mag::from_u64(numer),
        PosMag::from_u64(denom).expect("not zero"),
    )
}

/// What rests at a price on a side, or nothing where no level is there.
fn resting(side: &[BookLevel], price: &Q) -> Option<Q> {
    side.iter()
        .find(|level| level.price == *price)
        .map(|level| level.qty.clone())
}

fn wants_coverage(reply: &Reply) -> bool {
    matches!(
        reply,
        Reply::NotFixed {
            wants: Wanted::Coverage { .. }
        }
    )
}

/// A market's book is Kalshi's snapshot of it and every change after it on the run: the yes
/// side's levels are its bids and the no side's its asks on the yes scale, each change moves its
/// level by what it states, and the book is filed at the exchange's clock of the last change. The
/// levels come back by price, the least first.
#[test]
fn a_book_is_its_snapshot_and_every_change_after_it_on_one_run() {
    let mut tape = Tape::new(true);
    tape.received(3, &snapshot(1, 1));
    let first = tape.book();
    let (bids, asks) = sides(fixed(&first));
    let (yes_levels, no_levels) = levels_captured();
    assert_eq!(
        bids.len(),
        yes_levels,
        "the snapshot's yes levels are the bids"
    );
    assert_eq!(
        asks.len(),
        no_levels,
        "the snapshot's no levels are the asks"
    );
    assert!(resting(bids, &ratio(29, 100)) == Some(ratio(268_826, 100)));
    assert!(resting(asks, &ratio(37, 100)) == Some(ratio(1_189_530, 100)));
    assert!(bids
        .windows(2)
        .all(|pair| matches!(pair[0].price.compare(&pair[1].price), exact::num::Cmp::Less)));

    tape.received(3, &ask_change(1, 2));
    tape.received(3, &bid_change(1, 3, None));
    let after = tape.book();
    let book = fixed(&after);
    let (bids, asks) = sides(book);
    assert!(
        resting(asks, &ratio(37, 100)) == Some(ratio(1_189_630, 100)),
        "+1.00 at 0.37 on the asks"
    );
    assert!(
        resting(bids, &ratio(29, 100)) == Some(ratio(268_820, 100)),
        "-0.06 at 0.29 on the bids"
    );
    assert!(
        book.key.seq
            == Opt::Some {
                value: Mag::from_u64(34_123_693_402)
            },
        "the book is not filed at the exchange's clock of its last change"
    );
}

/// A number that is not the next is a delivery missed: the book is not known from there until
/// Kalshi's next snapshot of it on the run, which re-anchors it. The control: the same change
/// numbered next folds.
#[test]
fn a_delivery_missed_leaves_the_book_unknown_until_the_next_snapshot() {
    let mut tape = Tape::new(true);
    tape.received(3, &snapshot(1, 1));
    tape.received(3, &bid_change(1, 3, None));
    assert!(
        wants_coverage(&tape.book()),
        "a book was read across a delivery missed"
    );
    tape.received(3, &snapshot(1, 4));
    let anchored = tape.book();
    let (bids, _) = sides(fixed(&anchored));
    assert!(
        resting(bids, &ratio(29, 100)) == Some(ratio(268_826, 100)),
        "the next snapshot did not re-anchor the book as it stated it"
    );

    let mut control = Tape::new(true);
    control.received(3, &snapshot(1, 1));
    control.received(3, &bid_change(1, 2, None));
    let folded = control.book();
    let (bids, _) = sides(fixed(&folded));
    assert!(resting(bids, &ratio(29, 100)) == Some(ratio(268_820, 100)));
}

/// One subscription carries every market its command named, and Kalshi numbers its messages
/// across them all: the orderbook page says `seq` "counts messages on one subscription only". So
/// a delivery missed may be a change of any of its markets, and every market on the subscription
/// is unknown from the gap until its own next snapshot: the market of the frame after the gap,
/// and every other. A market's clock cannot narrow it, since clocks skip values and are not
/// compared across markets. The single-market laws above cannot tell this from a gap that drops
/// only the market of the frame after it; this one can.
#[test]
fn a_delivery_missed_leaves_every_market_of_its_subscription_unknown() {
    let mut tape = Tape::new(true);
    tape.received(3, &snapshot(1, 1));
    tape.received(3, &of_market(snapshot(1, 2), OTHER));
    tape.received(3, &bid_change(1, 3, None));
    fixed(&tape.book_of(0));
    fixed(&tape.book_of(1));
    // The fourth message is missed, and the fifth is a change of the other market.
    tape.received(3, &of_market(bid_change(1, 5, None), OTHER));
    assert!(
        wants_coverage(&tape.book_of(0)),
        "a delivery missed on the subscription left another of its markets' books read"
    );
    assert!(
        wants_coverage(&tape.book_of(1)),
        "a book was read across a delivery missed"
    );
    tape.received(3, &snapshot(1, 6));
    fixed(&tape.book_of(0));
    assert!(
        wants_coverage(&tape.book_of(1)),
        "one market's snapshot re-anchored another market's book"
    );
    tape.received(3, &of_market(snapshot(1, 7), OTHER));
    fixed(&tape.book_of(1));
}

/// A change Kalshi states before any snapshot of the market on the run folds into nothing, and
/// the snapshot after it is the book as it states it.
#[test]
fn a_change_before_a_snapshot_folds_nothing() {
    let mut tape = Tape::new(true);
    tape.received(3, &snapshot(1, 1));
    let mut other = Tape::new(true);
    other.listing = tape.listing.clone();
    other.received(3, &bid_change(1, 1, None));
    assert!(
        wants_coverage(&other.book()),
        "a change before any snapshot was read as a book"
    );
    other.received(3, &snapshot(1, 2));
    let book = other.book();
    let (bids, _) = sides(fixed(&book));
    assert!(resting(bids, &ratio(29, 100)) == Some(ratio(268_826, 100)));
}

/// The end of the stream a run comes on ends what it says, and so does the stop of the writer's
/// run that held it. The control: another stream's end leaves the book as it was.
#[test]
fn the_end_of_a_stream_ends_what_its_runs_say() {
    let mut tape = Tape::new(true);
    tape.received(3, &snapshot(1, 1));
    tape.ends(Ends::Stream {
        stream: Mag::from_u64(9),
    });
    fixed(&tape.book());
    tape.ends(Ends::Stream {
        stream: Mag::from_u64(3),
    });
    assert!(
        wants_coverage(&tape.book()),
        "a book was read past the end of its stream"
    );

    let mut stopped = Tape::new(true);
    stopped.received(3, &snapshot(1, 1));
    stopped.ends(Ends::Run {
        run: Mag::from_u64(0),
    });
    assert!(
        wants_coverage(&stopped.book()),
        "a book was read past its writer's stop"
    );
}

/// The same captured frame at another exchange clock.
fn with_clock(mut payload: Value, clock: u64) -> Value {
    payload["msg"]["clock"] = Value::from(clock);
    payload
}

/// The desk's two connections each carry a run of one book. Kalshi's clock is the same on every
/// connection, so a run that has folded a change the other has not yet is ahead, not in
/// disagreement: the fold through the later clock is the book, whichever connection is ahead.
/// Once the other folds the change too, they agree at it.
#[test]
fn a_run_behind_another_is_behind_and_not_in_disagreement() {
    for (ahead, behind) in [(3, 5), (5, 3)] {
        let mut tape = Tape::new(true);
        tape.received(ahead, &snapshot(1, 1));
        tape.received(behind, &snapshot(1, 1));
        fixed(&tape.book());
        tape.received(ahead, &bid_change(1, 2, None));
        let read = tape.book();
        assert!(
            is_fixed(&read),
            "a run one change behind another was read as disagreeing with it"
        );
        let (bids, _) = sides(fixed(&read));
        assert!(
            resting(bids, &ratio(29, 100)) == Some(ratio(268_820, 100)),
            "the book is not the fold through the later clock"
        );
        tape.received(behind, &bid_change(1, 2, None));
        let level = tape.book();
        let (bids, _) = sides(fixed(&level));
        assert!(resting(bids, &ratio(29, 100)) == Some(ratio(268_820, 100)));
    }
}

/// Two folds at one clock that show the book differently leave it not known, and what would fix
/// it is Kalshi's read-back of it; a change folded through a later clock fixes it again.
#[test]
fn two_runs_at_one_clock_that_show_differently_want_the_venue_s_read_back() {
    let mut tape = Tape::new(true);
    tape.received(3, &snapshot(1, 1));
    let mut other = snapshot(1, 1);
    other["msg"]["yes_dollars_fp"][0][1] = Value::from("5.00");
    tape.received(5, &other);
    assert!(
        matches!(
            tape.book(),
            Reply::NotFixed {
                wants: Wanted::ReadBack { .. }
            }
        ),
        "two folds at one clock that differ fixed the book"
    );
    tape.received(3, &bid_change(1, 2, None));
    assert!(
        is_fixed(&tape.book()),
        "a fold through a later clock did not fix the book"
    );
}

/// Kalshi's clocks never go down outside an exchange maintenance period, so a change stated at a
/// clock below its book's on a live run means one lies between them: every book the run folded is
/// of the period before, and unknown until its next snapshot. The control is the first law: a
/// change at a later clock folds.
#[test]
fn a_clock_that_falls_on_a_run_leaves_every_book_it_folded_unknown() {
    let mut tape = Tape::new(true);
    tape.received(3, &snapshot(1, 1));
    tape.received(3, &of_market(snapshot(1, 2), OTHER));
    fixed(&tape.book_of(0));
    fixed(&tape.book_of(1));
    tape.received(3, &with_clock(bid_change(1, 3, None), 34_123_693_000));
    assert!(
        wants_coverage(&tape.book_of(0)),
        "a book was read across a clock that fell"
    );
    assert!(
        wants_coverage(&tape.book_of(1)),
        "another book of the run was read across a clock that fell on it"
    );
    tape.received(3, &snapshot(1, 4));
    assert!(
        is_fixed(&tape.book_of(0)),
        "the next snapshot did not anchor the book again"
    );
}

/// A change that would leave less than nothing resting at a level is no book Kalshi keeps: the
/// book is not known until the next snapshot. The control: a change that leaves exactly nothing
/// removes the level.
#[test]
fn a_change_that_would_rest_less_than_nothing_is_no_book() {
    let mut tape = Tape::new(true);
    tape.received(3, &snapshot(1, 1));
    tape.received(3, &bid_change(1, 2, Some("-5000.00")));
    assert!(
        wants_coverage(&tape.book()),
        "a level resting less than nothing was read as a book"
    );

    let mut control = Tape::new(true);
    control.received(3, &snapshot(1, 1));
    control.received(3, &bid_change(1, 2, Some("-2688.26")));
    let emptied = control.book();
    let (bids, _) = sides(fixed(&emptied));
    assert!(
        resting(bids, &ratio(29, 100)).is_none(),
        "a level left with nothing still rests"
    );
    assert_eq!(bids.len(), levels_captured().0 - 1);
}

/// Only the venue's own statement of its book folds: under no statement of who writes Kalshi's
/// markets' logs, Kalshi's book frames are reportive and fold nothing. The control is every law
/// above, under the catalog's writers.
#[test]
fn a_book_no_writer_states_folds_nothing() {
    let mut tape = Tape::new(false);
    tape.received(3, &snapshot(1, 1));
    assert!(
        wants_coverage(&tape.book()),
        "a reportive statement of a book fixed it"
    );
    let mut stated = Tape::new(false);
    stated.received(3, &ticker(TICKED, None));
    assert!(
        wants_coverage(&stated.book()),
        "a reportive statement of a book's top fixed it"
    );
}

/// The market of the captured snapshot and deltas.
const MARKET: &str = "KXBTC15M-26DEC071715-15";

/// The instant Kalshi's captured ticker names, in milliseconds from the Unix epoch.
const TICKED: u64 = 1_796_608_977_309;

/// Kalshi's captured ticker (its market's best bid 508.27 contracts at 0.0005, its best ask 306 at
/// 0.6530), at this millisecond, with this many contracts at its best bid where given.
fn ticker(ms: u64, bid_size: Option<&str>) -> Value {
    let mut payload = fixture("kalshi/ticker_update")["payload"].clone();
    payload["msg"]["ts_ms"] = Value::from(ms);
    if let Some(size) = bid_size {
        payload["msg"]["yes_bid_size_fp"] = Value::from(size);
    }
    payload
}

fn is_fixed(reply: &Reply) -> bool {
    matches!(reply, Reply::Book { .. })
}

/// How far the book read reaches.
fn extent_of(book: &Occurrence) -> BookExtent {
    let Written::Venue {
        listing: _,
        entry: VenueEntry::BookSnapshot { extent, .. },
    } = &book.written
    else {
        panic!("a book is read as a snapshot of it");
    };
    *extent
}

/// Whether the book was read from a statement at this millisecond.
fn read_at(book: &Occurrence, ms: u64) -> bool {
    let at = Int::of(
        Sign::Pos,
        Mag::from_u64(
            ms.checked_mul(1_000_000)
                .expect("a millisecond of this era"),
        ),
    );
    matches!(&book.key.at_utc, Opt::Some { value } if *value.ticks_ns() == at)
}

/// A book Kalshi states whole in every message is the latest statement, filed at its instant, for
/// as long as a stream that stated it is open, since that stream would state its next change. The
/// end of another stream leaves it; the end of the stream that stated it, or the stop of its
/// writer's run, ends it.
#[test]
fn a_book_stated_whole_is_its_latest_statement_while_a_stream_that_stated_it_is_open() {
    let mut tape = Tape::new(true);
    tape.received(3, &ticker(TICKED, None));
    let read = tape.book();
    let book = fixed(&read);
    let (bids, asks) = sides(book);
    assert!(
        extent_of(book) == BookExtent::Top,
        "a ticker's book was read as reaching past its top"
    );
    assert!(resting(bids, &ratio(5, 10_000)) == Some(ratio(50_827, 100)));
    assert!(resting(asks, &ratio(6_530, 10_000)) == Some(Q::from_u64(306)));
    assert!(
        read_at(book, TICKED),
        "the book was not filed at the instant of the statement it was read from"
    );

    tape.received(3, &ticker(TICKED + 500, Some("100.00")));
    let later = tape.book();
    let book = fixed(&later);
    assert!(
        resting(sides(book).0, &ratio(5, 10_000)) == Some(Q::from_u64(100)),
        "a later statement did not replace the book"
    );
    assert!(read_at(book, TICKED + 500));

    tape.ends(Ends::Stream {
        stream: Mag::from_u64(9),
    });
    assert!(
        is_fixed(&tape.book()),
        "the end of a stream that never stated the book ended it"
    );
    tape.ends(Ends::Stream {
        stream: Mag::from_u64(3),
    });
    assert!(
        wants_coverage(&tape.book()),
        "a book was read past the end of every stream that stated it"
    );

    let mut stopped = Tape::new(true);
    stopped.received(3, &ticker(TICKED, None));
    stopped.ends(Ends::Run {
        run: Mag::from_u64(0),
    });
    assert!(
        wants_coverage(&stopped.book()),
        "a book was read past its writer's stop"
    );
}

/// The desk's two connections state one book, ordered by Kalshi's instant and not by arrival:
/// the latest statement is the book whichever connection gave it, an earlier statement arriving
/// after it changes nothing, and the book stands while either connection that stated it is open.
#[test]
fn two_connections_state_one_book_by_the_venue_s_instant() {
    let mut tape = Tape::new(true);
    tape.received(3, &ticker(TICKED, None));
    tape.received(5, &ticker(TICKED + 500, Some("100.00")));
    tape.received(3, &ticker(TICKED + 200, Some("50.00")));
    let read = tape.book();
    let book = fixed(&read);
    assert!(
        read_at(book, TICKED + 500),
        "an earlier statement that arrived later replaced the book"
    );
    assert!(resting(sides(book).0, &ratio(5, 10_000)) == Some(Q::from_u64(100)));

    tape.ends(Ends::Stream {
        stream: Mag::from_u64(5),
    });
    let after = tape.book();
    assert!(
        is_fixed(&after),
        "the latest statement went with its stream while another stream that stated the book is \
         open"
    );
    assert!(read_at(fixed(&after), TICKED + 500));
    tape.ends(Ends::Stream {
        stream: Mag::from_u64(3),
    });
    assert!(wants_coverage(&tape.book()));
}

/// Two statements at one instant that show the book differently leave it not known, and what
/// would fix it is Kalshi's read-back; a later statement fixes it again. On the run of 9 December
/// this was 9 of 1,304,968 instants both connections stated, each a market that changed twice
/// within a millisecond. The control: two statements at one instant that agree fix the book.
#[test]
fn statements_at_one_instant_that_differ_want_the_venue_s_read_back() {
    let mut tape = Tape::new(true);
    tape.received(3, &ticker(TICKED, None));
    tape.received(5, &ticker(TICKED, Some("100.00")));
    assert!(
        matches!(
            tape.book(),
            Reply::NotFixed {
                wants: Wanted::ReadBack { .. }
            }
        ),
        "two statements at one instant that differ fixed the book"
    );
    tape.received(3, &ticker(TICKED + 1, Some("100.00")));
    let read = tape.book();
    assert!(
        is_fixed(&read),
        "a later statement did not fix the book again"
    );
    assert!(read_at(fixed(&read), TICKED + 1));

    let mut control = Tape::new(true);
    control.received(3, &ticker(TICKED, None));
    control.received(5, &ticker(TICKED, None));
    assert!(
        is_fixed(&control.book()),
        "two statements at one instant that agree did not fix the book"
    );
}

/// Whether the descriptions in force say each frame of a channel received on answers a request
/// the desk sent.
fn answers(descriptions: &Descriptions, origin: &str, channel: &str) -> bool {
    descriptions.answers(&Flow::Received {
        origin: Text::from_bytes(origin.as_bytes()),
        channel: Text::from_bytes(channel.as_bytes()),
    })
}

/// A stream carries the books its frames state only where its channel's origin sends on it
/// unasked, since only such a stream would state a book's next change. Of every channel the
/// catalog receives on, the descriptions the desk reads say its frames answer a request exactly
/// where it is an exchange: a reply to a read, never a socket's message. Kalshi's socket is no
/// exchange.
#[test]
fn a_channel_s_frames_answer_requests_exactly_where_it_is_an_exchange() {
    let catalog = full_catalog();
    let received: Vec<(String, String, bool)> = catalog
        .channels
        .iter()
        .filter(|meta| meta.flow_kind == "received")
        .map(|meta| {
            let origin = meta
                .origin
                .clone()
                .expect("a channel received on names its origin");
            (origin, meta.channel.clone(), meta.http_exchange)
        })
        .collect();
    let (descriptions, _, _) = catalog.into_view_parts();
    let mut exchanges: usize = 0;
    let mut streams: usize = 0;
    for (origin, channel, exchange) in &received {
        assert_eq!(
            answers(&descriptions, origin, channel),
            *exchange,
            "{origin} | {channel}: its frames were read as answering requests where it is no \
             exchange, or as sent unasked where it is one"
        );
        if *exchange {
            exchanges += 1;
        } else {
            streams += 1;
        }
    }
    assert!(
        exchanges > 0 && streams > 0,
        "the catalog receives on {exchanges} exchanges and {streams} streams sent unasked"
    );
    assert!(
        !answers(&descriptions, ORIGIN, CHANNEL),
        "Kalshi's socket was read as answering requests"
    );
}

/// The instant Kalshi says the captured bid delta's change happened, in milliseconds from the
/// Unix epoch.
const CHANGED_AT: u64 = 1_796_680_831_746;

/// How far each statement a read of a book gives reaches, latest first.
fn reaches(reply: &Reply) -> Vec<BookExtent> {
    match reply {
        Reply::Book { carried, now: _ } => {
            carried.iter().map(|one| extent_of(&one.entry)).collect()
        }
        Reply::Fixed { .. } | Reply::NotFixed { .. } => Vec::new(),
    }
}

/// Kalshi's captured ticker at this millisecond, stating this top: the best bid and its size, the
/// best ask and its size.
fn ticker_top(ms: u64, bid: &str, bid_size: &str, ask: &str, ask_size: &str) -> Value {
    let mut payload = ticker(ms, Some(bid_size));
    payload["msg"]["yes_bid_dollars"] = Value::from(bid);
    payload["msg"]["yes_ask_dollars"] = Value::from(ask);
    payload["msg"]["yes_ask_size_fp"] = Value::from(ask_size);
    payload
}

/// The two kinds of statement of a book stand by their own positions in Kalshi's time: the run's
/// fold at the instant of its last change, where its frame states one, and a ticker at its own.
/// A fold of a snapshot alone stands at no instant, so the two do not compare and both are given;
/// a ticker after the fold's last change is the later and is given first, one before it after the
/// fold; and at the fold's instant a ticker that shows the top otherwise wants the venue's
/// read-back, where the fold's own top agrees.
#[test]
fn statements_of_two_kinds_stand_by_their_venue_positions() {
    use BookExtent::{Top, Whole};
    let run = || {
        let mut tape = Tape::new(true);
        tape.received(3, &snapshot(1, 1));
        tape
    };
    let mut apart = run();
    apart.received(5, &of_market(ticker(TICKED, None), MARKET));
    assert!(
        reaches(&apart.book()) == vec![Whole, Top],
        "a fold at no instant and a ticker were not both given"
    );

    let changed = || {
        let mut tape = run();
        tape.received(3, &bid_change(1, 2, None));
        tape
    };
    let mut later = changed();
    later.received(5, &of_market(ticker(CHANGED_AT + 1_000, None), MARKET));
    assert!(
        reaches(&later.book()) == vec![Top, Whole],
        "a ticker after the fold's last change was not given first"
    );
    let mut earlier = changed();
    earlier.received(5, &of_market(ticker(CHANGED_AT - 1_000, None), MARKET));
    assert!(
        reaches(&earlier.book()) == vec![Whole, Top],
        "a ticker before the fold's last change was given first"
    );
    let mut other = changed();
    other.received(5, &of_market(ticker(CHANGED_AT, None), MARKET));
    assert!(
        matches!(
            other.book(),
            Reply::NotFixed {
                wants: Wanted::ReadBack { .. }
            }
        ),
        "a ticker at the fold's instant showing another top did not want the read-back"
    );
    let mut same = changed();
    let shown = ticker_top(CHANGED_AT, "0.3200", "1794.75", "0.3300", "14441.57");
    same.received(5, &of_market(shown, MARKET));
    assert!(
        reaches(&same.book()) == vec![Whole, Top],
        "a ticker at the fold's instant showing the fold's own top was read as disagreeing"
    );
}

/// A captured frame delivered on this subscription.
fn with_sid(mut payload: Value, sid: u64) -> Value {
    payload["sid"] = Value::from(sid);
    payload
}

/// A reading the tests make, as the one word it is.
fn word(mag: &Mag) -> u64 {
    match mag {
        Mag::Small { value } => *value,
        Mag::Wide { .. } => panic!("a reading these tests make is one word"),
    }
}

/// A path as these tests read it: its stream, its subscription, the reading of its latest delivery,
/// and the step within which Kalshi combines changes on it, in nanoseconds.
type PathRead = (u64, Option<u64>, u64, Option<u64>);

/// The paths of the latest statement a read of a book gives, and the run's clock.
fn paths_of(reply: &Reply) -> (Vec<PathRead>, u64) {
    match reply {
        Reply::Book { carried, now } => {
            let paths = carried[0]
                .delivered
                .iter()
                .map(|path| {
                    let subscription = match &path.subscription {
                        Opt::Some { value } => Some(word(value)),
                        Opt::None => None,
                    };
                    let step = match &path.conflated {
                        Opt::Some { value } => Some(word(value.step_ns().as_mag())),
                        Opt::None => None,
                    };
                    (word(&path.stream), subscription, word(&path.reading), step)
                })
                .collect();
            (paths, word(now))
        }
        Reply::Fixed { .. } | Reply::NotFixed { .. } => panic!("the book was not carried"),
    }
}

/// Kalshi delivers its ticker on a subscription of its stream (`sid`) and combines a market's
/// changes of each second before sending them (its flush), so a ticker's statement is carried by
/// that subscription with the flush's step. Another subscription on the same stream is not its
/// path: a frame there is no delivery of it, where a later frame on its own subscription is. The
/// run's clock is the greatest reading of any record.
#[test]
fn a_ticker_is_carried_by_its_subscription_with_kalshi_s_flush() {
    let mut tape = Tape::new(true);
    tape.received(3, &with_sid(ticker(TICKED, None), 7));
    let (paths, now) = paths_of(&tape.book_of(0));
    assert!(
        paths == vec![(3, Some(7), 1_000, Some(1_000_000_000))],
        "the ticker was not carried by its subscription with Kalshi's flush"
    );
    assert_eq!(now, 1_000);
    tape.received(3, &with_sid(of_market(ticker(TICKED + 1, None), OTHER), 8));
    let (paths, now) = paths_of(&tape.book_of(0));
    assert!(
        paths[0].2 == 1_000,
        "a frame on another subscription was read as a delivery of this one"
    );
    assert_eq!(now, 1_001);
    tape.received(3, &with_sid(of_market(ticker(TICKED + 2, None), OTHER), 7));
    let (paths, _) = paths_of(&tape.book_of(0));
    assert!(
        paths[0].2 == 1_002,
        "a later frame on its own subscription was not read as its latest delivery"
    );
}
