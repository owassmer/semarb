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

use codec::message::books::{BookReader, Observation};
use codec::{Codecs, Plane};
use crate::guards::GuardBook;
use tape::shm::cells::{BookWriters, Cells, NOT_INTEGER, NO_BOOK};
use tape::shm::changes::{Change, Images, Made, Top, Value};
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
    images: Images,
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
                cells.changes().discontinue(format!("no origin cell for {origin}: {error}"));
                return None;
            }
        };
        let reader = codecs.book_reader(origin, channel, account, stream_id);
        let restates = match codecs.restates_catalog(origin, channel) {
            Ok(restates) => restates,
            Err(error) => {
                cells.changes().discontinue(format!("cannot route {origin}/{channel}: {error}"));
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
            images: Images::default(),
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
        let (epoch, in_maintenance) = self.cells.origin_state(self.origin_slot);
        let state = OriginState { epoch, in_maintenance };
        let result = if let Some(mut reader) = self.reader.take() {
            let result = reader.read_ordered(payload, state, |observation| match observation {
                Observation::Book { place, listing, book } => self.publish_at(place, listing, book),
                Observation::Event(event) => self.events(std::slice::from_ref(event)),
            }).map(|_| ());
            self.reader = Some(reader);
            result
        } else {
            self.codecs.decode(&self.origin, &self.channel, &self.account, self.stream_id, payload)
                .map(|events| self.events(&events))
        };
        if let Err(why) = result {
            self.rejected(&why);
            return;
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
                let [kind_tag] = tag.as_slice() else {
                    self.cells.changes().discontinue("invalid lifecycle kind encoding".into());
                    return;
                };
                let kind_tag = *kind_tag;
                let id = target.id();
                let key = view::scoped_key(id);
                if states.get(&key).is_some_and(|(stated, said)| *stated == kind_tag && said == detail) {
                    continue;
                }
                states.insert(key, (kind_tag, detail.clone()));
                match self.cells.slot(&self.origin, id.registry(), id.code()) {
                    Ok(slot) => self.run.push(Change::Lifecycle { slot, kind: kind_tag }),
                    Err(why) => {
                        self.cells.changes().discontinue(format!("capture: market cells: {} {:?} has no cell for its lifecycle: {why}", self.origin, String::from_utf8_lossy(id.code())));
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
                        self.cells.changes().discontinue(format!("capture: series cells: {:?} has no cell: {why}", String::from_utf8_lossy(q.code())));
                        continue;
                    }
                };
                let value_cell = crate::book_cells::series_value(value, unit, valid_at.as_ref(), receipt, stamp, self.stream_id);
                let cell_seq = self.cells.write_series(slot, &value_cell);
                let written = Value { units: value_cell.value, scale: value_cell.scale, flags: value_cell.flags, valid_ns: value_cell.valid_ns };
                let change = Change::Series { slot, cell_seq, value: written };
                if change.has_value() {
                    let mut bytes = Vec::new();
                    unit.quantity(value).encode(&mut bytes);
                    self.images.push_value(self.run.len(), &change, &bytes);
                }
                self.run.push(change);
                // A stream's guards are stated in the series' declared unit, as its cell holds it.
                if self.guards.guarded() > 0 {
                    self.guards.check_stream(party, quantity, &unit.quantity(value), receipt);
                }
            } else if let Event::TradePrint { listing, side, price, qty, .. } = event {
                let id = listing.id();
                let slot = match self.cells.slot(&self.origin, id.registry(), id.code()) {
                    Ok(slot) => slot,
                    Err(why) => {
                        self.cells.changes().discontinue(format!("trade at {receipt} has no cell: {why}"));
                        return;
                    }
                };
                let print = crate::book_cells::print_of(price, qty, side.as_ref());
                let change = Change::Print { slot, print };
                if change.has_value() {
                    let mut bytes = Vec::new();
                    price.encode(&mut bytes);
                    qty.encode(&mut bytes);
                    self.images.push_value(self.run.len(), &change, &bytes);
                }
                self.run.push(change);
            }
        }
    }

    /// Publish the cells written for the receipt last read, as one run of the change feed.
    fn publish_run(&mut self) {
        let (receipt, stamp) = self.last;
        let made = Made { receipt, stream_id: self.stream_id, wall_ns: stamp.wall_ns, monotonic_ns: stamp.monotonic_ns };
        if let Err(why) = self.cells.changes().publish_images(made, &self.run, &mut self.images) {
            self.cells.changes().discontinue(format!("capture: change feed: {}'s changes at {receipt} were not published: {why}", self.origin));
        }
        self.run.clear();
        self.images.clear();
    }

    /// Publish the newest live socket's state, retaining each overlapping
    /// socket's ladder in reusable buffers for the lifetime of the overlap.
    fn publish(&mut self, place: usize) {
        let Some(reader) = self.reader.take() else { return };
        if let Some((listing, book)) = reader.books().get(place) {
            self.publish_at(place, listing, book);
        }
        self.reader = Some(reader);
    }

    fn publish_at(&mut self, place: usize, listing: &exact::name::Agreement, book: &view::StreamBook) {
        if self.slots.len() <= place {
            self.slots.resize_with(place + 1, || None);
        }
        let handle = &mut self.slots[place];
        if handle.is_none() {
            let id = listing.id();
            match self.cells.slot(&self.origin, id.registry(), id.code()) {
                Ok(slot) => *handle = Some(Slot { id: slot, writers: self.cells.writers(slot) }),
                Err(why) => {
                    self.cells.changes().discontinue(format!("book cells: {} {:?} has no cell: {why}", self.origin, String::from_utf8_lossy(id.code())));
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
        let top = Top::of(&cell);
        match self.cells.write(slot, &cell) {
            Ok(cell_seq) => {
                self.images.push(self.run.len(), slot, cell_seq, &cell);
                self.run.push(Change::Book { slot, cell_seq, top });
            }
            Err(why) => {
                self.cells.changes().discontinue(format!("capture: book cells: {} {:?} was not written: {why}", self.origin, String::from_utf8_lossy(listing.id().code())));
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
    fn wide_trade_and_tick_recover_the_exact_rationals_in_order() {
        use crate::markets::{Markets, Observed};
        use exact::{
            name::{Party, Quantity, Scoped},
            num::{PosQ, Q},
            unit::{Denominator, Dimension, UnitSpec},
        };
        let wire: serde_json::Value = serde_json::from_slice(include_bytes!(
            "../../../../rows/evidence/fixtures/coinbase/ws_market_trades_update.json"
        )).unwrap();
        let codecs = codec::declared().unwrap();
        let mut events = codecs.decode("coinbase", "ws/advanced", "", 31,
            &serde_json::to_vec(&wire["payload"]).unwrap()).unwrap();
        events.truncate(1);
        // The trade, name and side are recorded. The widened size and the
        // associated observation exercise the exact-value representation.
        let wide = Q::from_u64(u64::MAX);
        let Event::TradePrint { qty, price, side, .. } = &mut events[0] else { panic!("recorded trade") };
        *qty = wide.clone();
        let (original_price, original_side) = (price.clone(), *side);
        events.push(Event::StreamTick {
            party: Party::of(Scoped::of(b"publisher", b"fixture")),
            quantity: Quantity::of(Scoped::of(b"quantity", b"traded")),
            stream_label: "size".into(),
            value: wide.clone(),
            unit: UnitSpec::of(Dimension::Ratio, Denominator::One, PosQ::one()),
            valid_at: None,
        });
        let dir = std::env::temp_dir().join(format!("semarb-exact-tick-{}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        let ring = dir.join("run.ring");
        let cells = Arc::new(Cells::with_change_capacity(&ring.with_extension("cells"), 47, 2).unwrap());
        cells.changes().record(&dir, |e| panic!("{e}")).unwrap();
        let (guards, _) = GuardBook::new();
        let mut socket = SocketCells::of(cells.clone(), codecs, guards, "coinbase", "ws/advanced", "", 31).unwrap();
        let mut current = Markets::ordered(&ring, &dir, 0).unwrap();
        let mut market = view::Market::default();
        let mut seen = Vec::new();
        let validate = |event: Observed<'_>, out: &mut Vec<_>| match event {
            Observed::Print {print, made, ..} => {
                assert!(print.quantity == wide && print.price == original_price && print.side == original_side);
                out.push((made.receipt,'p'));
            }
            Observed::Series(tick) => {
                assert!(tick.value == wide);
                out.push((tick.made.receipt,'s'));
            }
            Observed::Discontinuity {from,to,..} => assert_eq!(from,to),
            Observed::Book { .. } | Observed::Origin { .. }
            | Observed::Ended { .. } | Observed::Lifecycle { .. } => panic!("unexpected market event"),
        };
        for receipt in [11,12] {
            socket.last = (receipt, tape::clock::Stamp {wall_ns:receipt,monotonic_ns:receipt});
            socket.events(&events);
            assert!(socket.run.iter().all(Change::has_value));
            socket.publish_run();
            cells.changes().checkpoint_history().unwrap();
            let now = current.overlay(&mut market, |event| validate(event, &mut seen)).unwrap();
            assert_eq!(now.repaired,0);
            assert!(now.depth_pages >= 2);
        }
        let mut late = Markets::ordered(&ring, &dir, 0).unwrap();
        let mut restored = Vec::new();
        let saved = late.overlay(&mut view::Market::default(), |event| validate(event, &mut restored)).unwrap();
        assert_eq!(saved.repaired,2);
        assert_eq!(seen,[(11,'p'),(11,'s'),(12,'p'),(12,'s')]);
        assert_eq!(restored,seen);
        drop(socket);
        drop(cells);
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn every_snapshot_precedes_the_next_but_a_nine_level_update_stays_atomic() {
        use crate::markets::{Markets, Observed, PublicationRun};
        use tape::shm::cells::CellRead;
        let fixture = |name: &str| {
            let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../../rows/evidence/fixtures/coinbase").join(name);
            let mut wire: serde_json::Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
            wire["payload"].take()
        };
        let run = |changed: bool| {
            let mut wire = fixture("ws_l2_snapshot_cde.json");
            let final_book = wire["events"][0].clone();
            // Two snapshots in one envelope. Perturb only the size one
            // level below the touch of the first. The last cell is identical.
            if changed {
                assert_eq!(wire["events"][0]["updates"][1]["new_quantity"], "131");
                wire["events"][0]["updates"][1]["new_quantity"] = "130".into();
            }
            wire["events"].as_array_mut().unwrap().push(final_book);
            let dir = std::env::temp_dir().join(format!("semarb-depth-path-{}-{changed}", std::process::id()));
            std::fs::create_dir(&dir).unwrap();
            let ring = dir.join("run.ring");
            let cells = Arc::new(Cells::with_change_capacity(&ring.with_extension("cells"), 7, 2).unwrap());
            cells.changes().record(&dir, |why| panic!("{why}")).unwrap();
            let (guards, _) = GuardBook::new();
            let mut socket = SocketCells::of(Arc::clone(&cells), codec::declared().unwrap(),
                guards, "coinbase", "ws/advanced", "", 89).unwrap();
            let mut live = Markets::ordered(&ring, &dir, 0).unwrap();
            let mut market = view::Market::default();
            let stamp = |wall_ns| tape::clock::Stamp { wall_ns, monotonic_ns: wall_ns };
            socket.frame(&serde_json::to_vec(&wire).unwrap(), 301, stamp(500));
            cells.changes().checkpoint_history().unwrap();
            let mut levels = Vec::new();
            let snapshots = live.overlay(&mut market, |event| {
                if let Observed::Book { depth, .. } = event {
                    levels.push(depth.clone());
                }
            }).unwrap();
            assert_eq!(snapshots.runs, [PublicationRun(301, 89, 2)]);
            assert_eq!(snapshots.reads.len(), 1);
            assert_eq!(levels.len(), 2);
            assert_eq!(levels[0].bids[0], levels[1].bids[0]);
            assert_eq!(levels[0].bids[1] != levels[1].bids[1], changed);
            assert_eq!((levels[0].seq, levels[1].seq), (2, 4));
            assert_eq!(levels[0].bids.len() + levels[0].asks.len(), 1624);
            let update = fixture("ws_l2_update_cde.json");
            assert_eq!(update["events"][0]["updates"].as_array().unwrap().len(), 9);
            socket.frame(&serde_json::to_vec(&update).unwrap(), 302, stamp(501));
            let batch = live.overlay(&mut market, |event| {
                if let Observed::Book { depth, .. } = event {
                    levels.push(depth.clone());
                }
            }).unwrap();
            assert_eq!(batch.runs, [PublicationRun(302, 89, 1)]);
            assert_eq!(levels.len(), 3);
            assert_eq!(levels[2].seq, 6);
            let mut late = Markets::ordered(&ring, &dir, 0).unwrap();
            let mut replayed = Vec::<CellRead>::new();
            let history = late.overlay(&mut view::Market::default(), |event| {
                if let Observed::Book { depth, .. } = event {
                    replayed.push(depth.clone());
                }
            }).unwrap();
            assert_eq!(history.repaired, 2);
            assert_eq!(levels, replayed);
            cells.changes().checkpoint_history().unwrap();
            drop(socket);
            drop(cells);
            std::fs::remove_dir_all(&dir).unwrap();
            (snapshots, batch, history)
        };
        let (original, update, repaired) = run(false);
        let (perturbed, same_update, corrected) = run(true);
        assert_eq!(original.reads, perturbed.reads);
        assert_ne!(original.change_digest, perturbed.change_digest);
        assert_eq!(update, same_update);
        assert_eq!(repaired.reads, corrected.reads);
        assert_ne!(repaired.change_digest, corrected.change_digest);
    }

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
        let changes = ChangesReader::open(&ring.with_extension("changes")).unwrap();
        let before = changes.reserved();
        first.unsubscribed(&BTreeSet::from(["BTC-USD".into()]));
        assert_eq!(current(), None);
        assert_eq!(changes.reserved(), before + 1);
        first.close();
        assert_eq!(changes.reserved(), before + 1, "closing after removal cannot withdraw it twice");
        first.frame(&payload, 88_844, stamp(88_844));
        assert_eq!(current(), Some((81, 88_844)));
        first.frame(&payload[..payload.len() / 2], 88_845, stamp(88_845));
        assert_eq!(current(), None, "an unreadable envelope retires the last base");
        first.close();
        assert_eq!(current(), None);
        assert_eq!(changes.reserved(), before + 3, "a replacement can be withdrawn independently");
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
