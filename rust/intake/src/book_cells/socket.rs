//! Each socket's books, series values and prints, written to the market's cells and change feed
//! in shared memory by the thread that reads the socket, as it reads each frame. A frame the
//! declarations place on the market alone reaches nothing else: the exact fold never reads it
//! ([`crate::split`]).
//!
//! A socket's reader ([`BookReader`]) applies each frame the socket received to that socket's
//! books, by the rules the fold applies the frame by, as integers. The thread then writes every
//! book the frame changed to its cell and checks the guards on it, so a book's cell, and any
//! cancel its guards send, follow the wire with no fold between them. A cell is the socket's own
//! stream applied exactly: the socket's frames, replayed from the tape through the same reader,
//! give the same cell at every receipt. What a socket's frames do not state sits beside the cells
//! as marks with a writer of their own, the market lane: an origin's maintenance, and a
//! listing's end.
//!
//! Where sockets overlap, the freshest receipt supplies the book until it
//! retires. Each socket maintains its own ladder and shares the slot writer.

use std::collections::{BTreeSet, HashMap};
use std::sync::{Arc, Mutex};

use codec::message::books::BookReader;
use codec::{Codecs, Plane};
use crate::guards::GuardBook;
use tape::shm::cells::{BookWriters, Cells, NOT_INTEGER, NO_BOOK};
use tape::shm::changes::{Change, Level, Made, Top, Value};
use view::encoding::Encoded;
use view::{Event, OriginState};

struct Slot {
    id: u32,
    writers: Arc<Mutex<BookWriters>>,
}

#[derive(Default)]
struct Restatements {
    lifecycle: HashMap<view::Key, (u8, String)>,
    terms: HashMap<view::Key, Vec<exact::schema::Param>>,
}

/// What one socket writes to the market's cells: the books it holds, and the series values and
/// prints it reads.
pub struct SocketCells {
    /// The socket's integer book reader, where its channel states books.
    reader: Option<BookReader>,
    codecs: Arc<Codecs>,
    cells: Arc<Cells>,
    guards: Arc<GuardBook>,
    origin: String,
    origin_slot: u32,
    channel: String,
    account: String,
    stream_id: u64,
    /// By the reader's place of each book.
    slots: Vec<Option<Slot>>,
    changed: Vec<usize>,
    /// The receipt the socket last read, and its stamp: where a retirement is stamped.
    last: (u64, tape::clock::Stamp),
    refused: bool,
    /// The cells written for the receipt being read, published to the change feed as one run.
    run: Vec<Change>,
    /// Contract terms and lifecycle repeated inside market snapshots, by listing.
    catalog: Option<Restatements>,
    /// Material changes awaiting sequencing, with their source receipt.
    stated: Vec<(u64, Event)>,
}

impl SocketCells {
    /// A stream under the run's declarations, checking guards against every
    /// publication. A channel without a binding has no socket reader.
    pub fn of(
        cells: Arc<Cells>,
        codecs: Arc<Codecs>,
        guards: Arc<GuardBook>,
        origin: &str,
        channel: &str,
        account: &str,
        stream_id: u64,
    ) -> Option<Self> {
        if codecs.binding(origin, channel).is_err() {
            return None;
        }
        let origin_slot = match cells.origin_slot(origin) {
            Ok(slot) => slot,
            Err(error) => {
                eprintln!("capture: no origin cell for {origin}: {error}");
                return None;
            }
        };
        let reader = codecs.book_reader(origin, channel, account, stream_id);
        let restates = match codecs.restates_catalog(origin, channel) {
            Ok(restates) => restates,
            Err(error) => {
                eprintln!("capture: cannot route {origin}/{channel}: {error}");
                return None;
            }
        };
        Some(Self {
            reader,
            codecs,
            cells,
            guards,
            origin: origin.to_owned(),
            origin_slot,
            channel: channel.to_owned(),
            account: account.to_owned(),
            stream_id,
            slots: Vec::new(),
            changed: Vec::new(),
            last: (0, tape::clock::Stamp { wall_ns: 0, monotonic_ns: 0 }),
            refused: false,
            run: Vec::new(),
            catalog: restates.then(Restatements::default),
            stated: Vec::new(),
        })
    }

    /// One frame the socket received, sequenced as `receipt` stamped `stamp`. A frame the
    /// declarations place on the market goes to the cells: each book it changed, to its cell; a
    /// frame that changed no book is read by the decoder the fold reads frames by, and each series
    /// value it states goes to its series' cell and each print to the change feed. Everything the
    /// frame changed is published to the change feed as one run.
    pub fn frame(&mut self, payload: &[u8], receipt: u64, stamp: tape::clock::Stamp) {
        self.last = (receipt, stamp);
        match self.codecs.plane(&self.origin, &self.channel, payload) {
            Ok(place) if place.has(Plane::Market) => {}
            Ok(_) => return,
            Err(why) => {
                self.rejected(&why);
                return;
            }
        }
        self.changed.clear();
        let (epoch, in_maintenance) = self.cells.origin_state(self.origin_slot);
        let state = OriginState { epoch, in_maintenance };
        let decoded = if let Some(reader) = &mut self.reader {
            match reader.read(payload, state) {
                Ok(changed) => self.changed.extend_from_slice(changed),
                Err(why) => {
                    self.rejected(&why);
                    return;
                }
            }
            reader.take_events()
        } else {
            None
        };
        let events = match decoded {
            None if self.changed.is_empty() || self.catalog.is_some() => {
                match self.codecs.decode(&self.origin, &self.channel, &self.account, self.stream_id, payload) {
                    Ok(events) => Some(events),
                    Err(why) => {
                        self.rejected(&why);
                        return;
                    }
                }
            }
            events => events,
        };
        self.publish_changed();
        if let Some(events) = events {
            self.events(&events);
        }
        self.publish_run();
    }

    fn rejected(&mut self, why: &codec::DecodeError) {
        // As in Fold, an unreadable delivery invalidates this stream's
        // bases. Deltas cannot revive them before a new snapshot.
        self.close();
        if !self.refused {
            eprintln!("capture: market cells: {} {} could not read frame at {}: {why}", self.origin, self.channel, self.last.0);
            self.refused = true;
        }
    }

    /// The sequenced request for this connection. Subscriptions determine the
    /// identity, orientation and lifetime of subsequent book deliveries.
    pub fn outbound(&mut self, payload: &[u8], receipt: u64, stamp: tape::clock::Stamp) {
        let Some(reader) = &mut self.reader else { return };
        self.last = (receipt, stamp);
        self.changed.clear();
        self.changed.extend_from_slice(reader.outbound(payload));
        self.publish_changed();
        self.publish_run();
    }

    fn publish_changed(&mut self) {
        let changed = std::mem::take(&mut self.changed);
        for place in &changed {
            self.publish(*place);
        }
        self.changed = changed;
    }

    /// The terms and lifecycle events since the last call that differ from what this stream
    /// stated before, each with the receipt of its frame: the caller records each as
    /// `capture:catalog/restatement` ([`crate::lifecycle::encode_record`]).
    pub fn take_stated(&mut self) -> Vec<(u64, Event)> {
        std::mem::take(&mut self.stated)
    }

    /// Publish all values and prints, and retain each changed catalog fact.
    fn events(&mut self, events: &[Event]) {
        let (receipt, stamp) = self.last;
        for event in events {
            if let Event::AgreementTerms { agreement, params } = event {
                let Some(catalog) = self.catalog.as_mut() else { continue };
                let key = view::scoped_key(agreement.id());
                if catalog.terms.get(&key) != Some(params) {
                    catalog.terms.insert(key, params.clone());
                    self.stated.push((receipt, event.clone()));
                }
                continue;
            }
            if let Event::LifecycleSignal { target, kind, detail, .. } = event {
                let Some(catalog) = self.catalog.as_mut() else { continue };
                let states = &mut catalog.lifecycle;
                let mut tag = Vec::new();
                kind.encode(&mut tag);
                let Some(&kind_tag) = tag.first() else { continue };
                let id = target.id();
                let key = view::scoped_key(id);
                if states.get(&key).is_some_and(|(stated, said)| *stated == kind_tag && said == detail) {
                    continue;
                }
                states.insert(key, (kind_tag, detail.clone()));
                match self.cells.slot(&self.origin, id.registry(), id.code()) {
                    Ok(slot) => self.run.push(Change::Lifecycle { slot, kind: kind_tag }),
                    Err(why) => {
                        if !self.refused {
                            eprintln!("capture: market cells: {} {:?} has no cell for its lifecycle: {why}", self.origin, String::from_utf8_lossy(id.code()));
                            self.refused = true;
                        }
                    }
                }
                self.stated.push((receipt, event.clone()));
                continue;
            }
            if let Event::StreamTick { party, quantity, stream_label, value, unit, valid_at } = event {
                let (p, q) = (party.id(), quantity.id());
                // The cell holds the quantity (the venue's figure times the unit's scale), so what
                // one of its values is a quantity of is the unit at scale one: the tape's dimension.
                let mut held = Vec::new();
                exact::unit::UnitSpec::of(unit.numerator().clone(), unit.denominator().clone(), exact::num::PosQ::one()).encode(&mut held);
                let slot = match self.cells.series((p.registry(), p.code()), (q.registry(), q.code()), stream_label.as_bytes(), &held) {
                    Ok(slot) => slot,
                    Err(why) => {
                        if !self.refused {
                            eprintln!("capture: series cells: {:?} has no cell: {why}", String::from_utf8_lossy(q.code()));
                            self.refused = true;
                        }
                        continue;
                    }
                };
                let value_cell = crate::book_cells::series_value(value, unit, valid_at.as_ref(), receipt, stamp, self.stream_id);
                let cell_seq = self.cells.write_series(slot, &value_cell);
                let written = Value { units: value_cell.value, scale: value_cell.scale, flags: value_cell.flags, valid_ns: value_cell.valid_ns };
                self.run.push(Change::Series { slot, cell_seq, value: written });
                // A stream's guards are stated in the series' declared unit, as its cell holds it.
                if self.guards.guarded() > 0 {
                    self.guards.check_stream(party, quantity, &unit.quantity(value), receipt);
                }
            } else if let Event::TradePrint { listing, side, price, qty, .. } = event {
                let id = listing.id();
                let (Some(print), Ok(slot)) = (crate::book_cells::print_of(price, qty, side.as_ref()), self.cells.slot(&self.origin, id.registry(), id.code())) else {
                    if !self.refused {
                        eprintln!("capture: market cells: a print of {} {:?} at {receipt} is no 64-bit decimal or has no cell", self.origin, String::from_utf8_lossy(id.code()));
                        self.refused = true;
                    }
                    continue;
                };
                self.run.push(Change::Print { slot, print });
            }
        }
    }

    /// Publish the cells written for the receipt last read, as one run of the change feed.
    fn publish_run(&mut self) {
        let (receipt, stamp) = self.last;
        let made = Made { receipt, stream_id: self.stream_id, wall_ns: stamp.wall_ns, monotonic_ns: stamp.monotonic_ns };
        if let Err(why) = self.cells.changes().publish(made, &self.run) {
            if !self.refused {
                eprintln!("capture: change feed: {}'s changes at {receipt} were not published: {why}", self.origin);
                self.refused = true;
            }
        }
        self.run.clear();
    }

    /// Publish the newest live socket's state, retaining each overlapping
    /// socket's ladder in reusable buffers for the lifetime of the overlap.
    fn publish(&mut self, place: usize) {
        let Some((listing, book)) = self.reader.as_ref().and_then(|reader| reader.books().get(place)) else { return };
        if self.slots.len() <= place {
            self.slots.resize_with(place + 1, || None);
        }
        let handle = &mut self.slots[place];
        if handle.is_none() {
            let id = listing.id();
            match self.cells.slot(&self.origin, id.registry(), id.code()) {
                Ok(slot) => *handle = Some(Slot { id: slot, writers: self.cells.writers(slot) }),
                Err(why) => {
                    eprintln!("capture: book cells: {} {:?} has no cell: {why}", self.origin, String::from_utf8_lossy(id.code()));
                    return;
                }
            }
        }
        let Some(handle) = handle else { return };
        let slot = handle.id;
        let (receipt, stamp) = self.last;
        let mut writers = handle.writers.lock().expect("book slot writer poisoned");
        let stream = self.stream_id;
        let Some(current) = writers.update(stream, book.epoch, book.held, |out| {
            let cell = crate::book_cells::cell_of(book, receipt, stamp, stream, &mut out.bids, &mut out.asks);
            out.book_sequence = cell.book_sequence;
            out.receipt = receipt;
            out.epoch = cell.epoch;
            out.wall_ns = stamp.wall_ns;
            out.monotonic_ns = stamp.monotonic_ns;
            out.stream_id = stream;
            out.bid_scales = cell.bid_scales;
            out.ask_scales = cell.ask_scales;
            out.flags = cell.flags;
        }) else { return };
        let cell = current.as_book();
        let (flags, bid_scales, ask_scales) = (cell.flags, cell.bid_scales, cell.ask_scales);
        // The change and the depth descriptor carry the same epoch and price units.
        let level = |side: Option<&(i64, i64)>, scales: (u8, u8)| side.map(|(price, quantity)| Level { price: *price, quantity: *quantity, price_scale: scales.0, quantity_scale: scales.1 });
        let top = Top {
            epoch: cell.epoch,
            held: cell.flags & (NO_BOOK | NOT_INTEGER) == 0,
            bid: level(cell.bids.first(), cell.bid_scales),
            ask: level(cell.asks.first(), cell.ask_scales),
        };
        match self.cells.write(slot, &cell) {
            Ok(cell_seq) => self.run.push(Change::Book { slot, cell_seq, top }),
            Err(why) => {
                if !self.refused {
                    eprintln!("capture: book cells: {} {:?} was not written: {why}", self.origin, String::from_utf8_lossy(listing.id().code()));
                    self.refused = true;
                }
            }
        }
        // A book whose figures are no 64-bit decimals is checked by the lane on the fold's exact
        // ladder; every other book is checked here, at the receipt that moved it.
        if self.guards.guarded() > 0 && flags & NOT_INTEGER == 0 {
            let id = listing.id();
            let bid = cell.bids.first().map(|(price, _)| view::q_at(*price, bid_scales.0));
            let ask = cell.asks.first().map(|(price, _)| view::q_at(*price, ask_scales.0));
            self.guards.check_book(&self.origin, id.registry(), id.code(), bid.as_ref(), ask.as_ref(), flags & NO_BOOK == 0, receipt);
        }
    }

    /// The socket unsubscribed `symbols`: the books of the listings those codes name are no
    /// longer held, and their cells read as no book. A symbol that names no book of the socket's
    /// retires nothing.
    pub fn unsubscribed(&mut self, symbols: &BTreeSet<String>) {
        let Some(reader) = &self.reader else { return };
        let books = reader.books();
        let gone: Vec<usize> = (0..books.len())
            .filter(|place| {
                books.get(*place).is_some_and(|(listing, book)| book.held && match std::str::from_utf8(listing.id().code()) {
                    Ok(code) => symbols.contains(code),
                    Err(_) => false,
                })
            })
            .collect();
        for place in gone {
            if let Some(book) = self.reader.as_mut().and_then(|reader| reader.books_mut().book_mut(place)) {
                book.retire();
            }
            self.publish(place);
        }
        self.publish_run();
    }

    /// Withdraw only this socket's books. The slot may still hold another.
    pub fn close(&mut self) {
        if let Some(reader) = &mut self.reader {
            reader.books_mut().retire_all();
        }
        for place in 0..self.slots.len() {
            if self.slots[place].is_some() {
                self.publish(place);
            }
        }
        self.slots.clear();
        self.publish_run();
    }
}

impl Drop for SocketCells {
    fn drop(&mut self) {
        self.close();
    }
}

/// Market side of a recorded session. The socket writer sees the same requests,
/// deliveries and disconnections in tape order. The caller drives the exact
/// publisher and its origin and listing marks separately.
pub struct Replay {
    cells: Arc<Cells>,
    guards: Arc<GuardBook>,
    bindings: codec::SessionDecoder,
    sockets: HashMap<(String, u64, String), SocketCells>,
}

impl Replay {
    pub fn new(cells: Arc<Cells>, codecs: Arc<Codecs>) -> Self {
        let (guards, _breaches) = GuardBook::new();
        Self {
            cells,
            guards,
            bindings: codec::SessionDecoder::with_codecs(codecs),
            sockets: HashMap::new(),
        }
    }

    /// Return the catalog facts capture would sequence from this receipt.
    /// On an existing tape the original retained records are already sequenced.
    pub fn take(&mut self, env: &tape::record::Envelope) -> Result<Vec<tape::record::Record>, String> {
        use tape::record::{Direction, Record};
        match &env.record {
            Record::Began { binary_sha256, .. } => {
                self.sockets.clear();
                self.bindings.began(binary_sha256).map_err(|e| e.to_string())?;
            }
            Record::Stopped { .. } => self.sockets.clear(),
            Record::Frame { origin, channel, account, stream_id, direction, payload, .. } => {
                if channel == codec::DECLARATIONS {
                    self.bindings.decode_inbound(origin, channel, account, *stream_id, payload)
                        .map_err(|e| e.to_string())?;
                    return Ok(Vec::new());
                }
                let codecs = self.bindings.codecs();
                if let Some(own) = codecs.capture_record(origin, channel) {
                    if own == codec::CaptureRecord::StreamClosed {
                        let (name, id) = crate::fold::decode_capture_stream_closed(payload).map_err(|e| e.to_string())?;
                        self.sockets.retain(|(o, s, _), _| *s != id || o != &name);
                    }
                    return Ok(Vec::new());
                }
                use std::collections::hash_map::Entry;
                let socket = match self.sockets.entry((origin.clone(), *stream_id, channel.clone())) {
                    Entry::Occupied(entry) => entry.into_mut(),
                    Entry::Vacant(entry) => {
                        let Some(socket) = SocketCells::of(
                            Arc::clone(&self.cells), Arc::clone(codecs), Arc::clone(&self.guards),
                            origin, channel, account, *stream_id,
                        ) else { return Ok(Vec::new()) };
                        entry.insert(socket)
                    }
                };
                match direction {
                    Direction::In => socket.frame(payload, env.seq.0, env.stamp),
                    Direction::Out => socket.outbound(payload, env.seq.0, env.stamp),
                }
                return Ok(socket.take_stated().into_iter().map(|(source, event)| {
                    crate::lifecycle::encode_record(*stream_id, source, &event)
                }).collect());
            }
            Record::OrderIntent { .. } | Record::OrderOutcome { .. }
            | Record::Forecast { .. } | Record::EconomicDecision { .. } | Record::Word { .. } => {}
        }
        Ok(Vec::new())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use tape::shm::changes::ChangesReader;

    #[test]
    fn overlapping_sockets_publish_the_freshest_live_ladder() {
        let payload = std::fs::read(std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../rows/evidence/fixtures/coinbase/ws_l2_snapshot_spot.json")).expect("recorded Coinbase snapshot");
        let dir = std::env::temp_dir().join(format!("semarb-overlap-{}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("scratch");
        let ring = dir.join("run.ring");
        let cells = Arc::new(Cells::create(&ring.with_extension("cells"), 1).expect("cells"));
        let (guards, _) = GuardBook::new();
        let codecs = codec::declared().expect("the build's declarations");
        let socket = |stream| SocketCells::of(Arc::clone(&cells), Arc::clone(&codecs),
            Arc::clone(&guards), "coinbase", "ws/advanced", "", stream).expect("writer");
        let mut first = socket(81);
        let mut second = socket(87);
        let mut late = socket(92);
        let mut reader = crate::markets::Markets::open_oldest(&ring).expect("reader");
        let mut market = view::Market::default();
        let mut current = || {
            reader.overlay(&mut market, |_| {}).expect("overlay");
            market.books().next().map(|book| (book.stream_id, book.cut))
        };
        let stamp = |receipt| tape::clock::Stamp { wall_ns: receipt, monotonic_ns: receipt };
        first.frame(&payload, 87_126, stamp(87_126));
        assert_eq!(current(), Some((81, 87_126)));
        second.frame(&payload, 88_841, stamp(88_841));
        assert_eq!(current(), Some((87, 88_841)));
        late.frame(&payload, 87_125, stamp(87_125));
        assert_eq!(current(), Some((87, 88_841)));
        late.close();
        assert_eq!(current(), Some((87, 88_841)));
        let mut invalid: serde_json::Value = serde_json::from_slice(&payload).expect("snapshot");
        invalid["events"][0]["updates"][0]["new_quantity"] = serde_json::json!("invalid");
        second.frame(&serde_json::to_vec(&invalid).expect("wire"), 88_842, stamp(88_842));
        assert_eq!(current(), Some((81, 87_126)), "a refused batch retires only its own socket");
        second.frame(&payload, 88_843, stamp(88_843));
        assert_eq!(current(), Some((87, 88_843)));
        second.close();
        assert_eq!(current(), Some((81, 87_126)));
        first.frame(&payload[..payload.len() / 2], 88_844, stamp(88_844));
        assert_eq!(current(), None, "an unreadable envelope retires the last base");
        first.close();
        assert_eq!(current(), None);
        std::fs::remove_dir_all(dir).expect("remove scratch");
    }

    /// On a stream whose frames the declarations say restate a listing's lifecycle (PMUS's
    /// ws/markets, by `marketData.state`), the writer states each listing's lifecycle where it differs from the
    /// last the stream stated, the first included: the change on the feed, and the venue's own
    /// event for the caller to record. A restatement states nothing.
    #[test]
    fn a_socket_states_each_change_of_a_listings_lifecycle_once_with_its_frames_receipt() {
        let fixture: serde_json::Value = serde_json::from_slice(
            &std::fs::read(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/evidence/fixtures/polymarket-us/catalog/rest_market_book.json"))
                .expect("the recorded PMUS book"),
        )
        .expect("JSON");
        let frame = |state: &str| {
            let mut payload = fixture["payload"].clone();
            payload["marketData"]["state"] = serde_json::Value::String(state.to_owned());
            serde_json::to_vec(&payload).expect("wire JSON")
        };
        let dir = std::env::temp_dir().join(format!("semarb-lifecycle-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("scratch");
        let path = dir.join("t.cells");
        let cells = Arc::new(Cells::create(&path, 1).expect("cells"));
        let (guards, _) = GuardBook::new();
        let codecs = codec::declared().expect("the build's declarations");
        assert!(codecs.restates_catalog("polymarket-us", "ws/markets").expect("declared"), "PMUS's ws/markets frames restate a market's state");
        assert!(!codecs.restates_catalog("kalshi", "ws/v2").expect("declared"), "Kalshi's socket states lifecycles in frames of their own");
        let mut socket = SocketCells::of(Arc::clone(&cells), codecs, guards, "polymarket-us", "ws/markets", "", 5).expect("a writer");
        let mut feed = ChangesReader::open_oldest(&path.with_extension("changes")).expect("the feed");
        let mut stated = Vec::new();
        let mut on_feed = Vec::new();
        let mut terms = Vec::new();
        let mut taken = Vec::new();
        for (receipt, state) in [(100u64, "MARKET_STATE_OPEN"), (101, "MARKET_STATE_OPEN"), (102, "MARKET_STATE_SUSPENDED"), (103, "MARKET_STATE_OPEN")] {
            socket.frame(&frame(state), receipt, tape::clock::Stamp { wall_ns: receipt, monotonic_ns: receipt });
            for (source, event) in socket.take_stated() {
                let record = crate::lifecycle::encode_record(5, source, &event);
                let tape::record::Record::Frame { payload, .. } = record else { panic!("frame") };
                let decoded = crate::lifecycle::decode_payload(&payload).expect("catalog record");
                assert!(decoded.event == event);
                if let Event::LifecycleSignal { detail, .. } = event {
                    stated.push((source, detail));
                } else {
                    assert!(matches!(event, Event::AgreementTerms { .. }));
                    terms.push(source);
                }
            }
            while feed.next(&mut taken).expect("no gap") {
                on_feed.extend(taken.iter().filter(|change| matches!(change.change, Change::Lifecycle { .. })).map(|change| change.made.receipt));
            }
        }
        assert_eq!(
            stated,
            vec![(100, "MARKET_STATE_OPEN".to_owned()), (102, "MARKET_STATE_SUSPENDED".to_owned()), (103, "MARKET_STATE_OPEN".to_owned())],
            "the first state, each change, and no restatement"
        );
        assert_eq!(terms, vec![100], "the quote currency appeared once");
        assert_eq!(on_feed, vec![100, 102, 103], "each on the feed with its frame's receipt");
        drop(cells);
        let _ = std::fs::remove_dir_all(&dir);
    }
}
