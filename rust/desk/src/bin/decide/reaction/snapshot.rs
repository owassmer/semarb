//! Maintain the revisions and freshness clocks behind execution grants. The
//! market may advance while the portfolio worker solves. That changes the
//! exercise of a grant, never the publications used to price it.
use desk::{
    hot_path::market::{Dependency, Input, Publication},
    outcome::menu::Scoped,
};
use exact::name::{Agreement, Party, Quantity};
#[cfg(test)]
use intake::markets::Markets;
use std::{
    collections::{BTreeSet, HashMap},
    path::Path,
    sync::Arc,
};
use tape::shm::cells::CellsReader;
use view::{scoped_key, Cell, GuardSource, Key, Market, SocketBook};

// classified(measured_machine): 32-slot dense CoW chunks keep each book-price CoW copy to ~2 KB with zero Source key heap allocations on steady-state book ticks
const BOOK_PRICE_CHUNK: usize = 32;
// classified(measured_machine): 256-shard book-name-to-slot index only mutates when a brand-new book slot enters (zero CoW clones on steady-state price ticks)
const BOOK_INDEX_SHARDS: usize = 256;

fn book_index_shard(origin: &str, key: &Key) -> usize {
    use std::hash::{Hash as _, Hasher as _};
    let mut h = std::collections::hash_map::DefaultHasher::new();
    origin.hash(&mut h);
    key.hash(&mut h);
    let mask = u64::try_from(BOOK_INDEX_SHARDS - 1).expect("book index shard mask fits u64");
    usize::try_from(h.finish() & mask).expect("book index shard fits usize")
}

#[derive(Clone)]
struct Priced {
    slot: u32,
    stream_id: Option<u64>,
    cut: u64,
    stamp: view::Stamp,
    sequence: u64,
    input: Input,
}

/// Cached SHM slot and reusable BTree probe key for one `(party, quantity)` measurement series.
/// Within a single writer run, a `(party, quantity, stream_label)` maps to one immutable slot.
struct SeriesSlot {
    slot: u32,
    label: String,
    probe_key: (Key, Key, String),
}

type BookPriceEntry = Option<Result<Priced, &'static str>>;
type BookPriceChunk = Arc<[BookPriceEntry; BOOK_PRICE_CHUNK]>;
type BookIndexShard = Arc<HashMap<(String, Key), usize>>;
type SeriesPrices = Arc<HashMap<(Key, Key), Result<Priced, &'static str>>>;

fn empty_book_chunk() -> BookPriceChunk {
    Arc::new(std::array::from_fn(|_| None))
}

pub(crate) struct Snapshot {
    pub(super) tracker: super::wire::Tracker,
    pub(super) run: u64,
    pub(super) chain: Option<[u8; 32]>,
    pub(crate) clocks: Arc<view::market::MarketClocks>,
    menu: Option<(u64, [u8; 32])>,
    // Dense market-slot-indexed 32-slot CoW chunks for book prices (zero Source key allocations
    // on steady-state CoW copies while async search workers hold `publication()`).
    book_prices: Vec<BookPriceChunk>,
    // Sharded `(origin, listing_key) -> market_slot` index; mutates ONLY when a brand-new slot
    // enters for the first time during a market epoch (zero mutations on steady-state ticks).
    book_index: [BookIndexShard; BOOK_INDEX_SHARDS],
    // Tiny map of published measurement series (~30 entries total).
    series_prices: SeriesPrices,
    // The next cut is maintained beside the immutable priced cut. A
    // withdrawal is kept explicitly until that new cut becomes current.
    // A book is kept by its market slot, which names one book for the
    // market's life (a reset starts afresh), so its name and SHM cell slot
    // are resolved once per market epoch rather than allocated and hashed on
    // every drain.
    books: HashMap<usize, BookPriceEntry>,
    book_slots: Vec<Option<u32>>,
    book_indexed: Vec<bool>,
    series: HashMap<(Key, Key), Option<Result<Priced, &'static str>>>,
    series_slots: HashMap<(Key, Key), SeriesSlot>,
    reset: bool,
}

impl Snapshot {
    pub(super) fn open(ring: &Path, tracker: super::wire::Tracker) -> Result<Self, String> {
        Ok(Self {
            tracker,
            chain: None,
            run: CellsReader::open(&ring.with_extension("cells"))
                .map_err(|e| e.to_string())?
                .run(),
            book_prices: Vec::new(),
            book_index: std::array::from_fn(|_| Arc::default()),
            series_prices: Arc::default(),
            books: HashMap::new(),
            book_slots: Vec::new(),
            book_indexed: Vec::new(),
            series: HashMap::new(),
            series_slots: HashMap::new(),
            reset: false,
            clocks: Arc::default(),
            menu: None,
        })
    }

    /// The worker binds this exact menu even while a later drain updates
    /// the pending changes. It releases the shared index before completion.
    pub(crate) fn publication(&self) -> Self {
        Self {
            tracker: self.tracker.clone(),
            run: self.run,
            chain: self.chain,
            clocks: Arc::clone(&self.clocks),
            menu: self.menu,
            book_prices: self.book_prices.clone(),
            book_index: std::array::from_fn(|i| Arc::clone(&self.book_index[i])),
            series_prices: Arc::clone(&self.series_prices),
            books: HashMap::new(),
            book_slots: Vec::new(),
            book_indexed: Vec::new(),
            series: HashMap::new(),
            series_slots: HashMap::new(),
            reset: false,
        }
    }

    pub(crate) fn register(&self, orders: &[view::OrderRequest], record: &serde_json::Value) {
        self.tracker.register(orders, record);
    }

    pub(crate) fn refresh<S: intake::markets::CellSource>(
        &mut self,
        market: &Market,
        source: &mut S,
        clocks: &view::market::MarketClocks,
        changed: &BTreeSet<usize>,
    ) -> Result<(), String> {
        let profile = std::env::var_os("SEMARB_DESK_PROFILE").is_some();
        let t0 = profile.then(std::time::Instant::now);
        self.advance(market, source, clocks, changed)?;
        let t_adv = t0.map(|s| s.elapsed().as_secs_f64());
        self.menu = None;
        self.chain = None;
        let was_reset = std::mem::take(&mut self.reset);
        if was_reset {
            self.book_prices.clear();
            self.book_index = std::array::from_fn(|_| Arc::default());
            self.series_prices = Arc::default();
        }
        let books_drained = self.books.len();
        let mut new_indexed = 0usize;
        for (slot, value) in self.books.drain() {
            let chunk_idx = slot / BOOK_PRICE_CHUNK;
            let offset = slot % BOOK_PRICE_CHUNK;
            match value {
                Some(priced) => {
                    if slot >= self.book_indexed.len() {
                        self.book_indexed.resize(slot + 1, false);
                    }
                    if !self.book_indexed[slot] {
                        let cell = market
                            .cell(slot)
                            .ok_or("changed book outside the frozen market")?;
                        let key = scoped_key(cell.listing.id());
                        let shard = book_index_shard(&cell.origin, &key);
                        Arc::make_mut(&mut self.book_index[shard])
                            .insert((cell.origin.clone(), key), slot);
                        self.book_indexed[slot] = true;
                        new_indexed += 1;
                    }
                    if chunk_idx >= self.book_prices.len() {
                        self.book_prices
                            .resize_with(chunk_idx + 1, empty_book_chunk);
                    }
                    Arc::make_mut(&mut self.book_prices[chunk_idx])[offset] = Some(priced);
                }
                None => {
                    if let Some(chunk) = self.book_prices.get_mut(chunk_idx) {
                        if chunk[offset].is_some() {
                            Arc::make_mut(chunk)[offset] = None;
                        }
                    }
                }
            }
        }
        if !self.series.is_empty() {
            let series_map = Arc::make_mut(&mut self.series_prices);
            for (key, value) in self.series.drain() {
                match value {
                    Some(priced) => {
                        series_map.insert(key, priced);
                    }
                    None => {
                        series_map.remove(&key);
                    }
                }
            }
        }
        if let (Some(t0), Some(adv_s)) = (t0, t_adv) {
            let total_s = t0.elapsed().as_secs_f64();
            eprintln!(
                "snapshot_stage {}",
                serde_json::json!({
                    "clocks_rev": clocks.revision,
                    "was_reset": was_reset,
                    "books_drained": books_drained,
                    "new_indexed": new_indexed,
                    "advance_s": adv_s,
                    "drain_s": total_s - adv_s,
                    "total_s": total_s,
                })
            );
        }
        Ok(())
    }

    pub(crate) fn advance<S: intake::markets::CellSource>(
        &mut self,
        market: &Market,
        source: &mut S,
        clocks: &view::market::MarketClocks,
        changed: &BTreeSet<usize>,
    ) -> Result<(), String> {
        if self.run != source.run() {
            return Err("valuation and reaction use different writers".into());
        }
        if clocks.revision == 1 {
            self.reset = true;
            self.books.clear();
            self.book_slots.clear();
            self.book_indexed.clear();
            self.series.clear();
            let cells = market.cells();
            self.book_slots.resize(cells.len(), None);
            for (slot, cell) in cells.iter().enumerate() {
                // `self.reset` clears `prices` in `refresh()`, so retired/empty cells need no entry.
                if cell.book.is_some() {
                    self.book(slot, cell, source);
                }
            }
        } else {
            for &slot in changed {
                let cell = market
                    .cell(slot)
                    .ok_or("changed book outside the frozen market")?;
                self.book(slot, cell, source);
            }
        }
        for key in clocks.changed_series() {
            let value = Some(series_revision(market, source, &mut self.series_slots, key));
            match self.series.get_mut(key) {
                Some(held) => *held = value,
                None => {
                    self.series.insert(key.clone(), value);
                }
            }
        }
        Ok(())
    }

    /// The cell at `slot` is the one `(origin, listing)` names: the market finds a book by the
    /// same names its cell holds, so its book is read here, where the drain left it.
    fn book<S: intake::markets::CellSource>(&mut self, slot: usize, cell: &Cell, source: &mut S) {
        let value = cell.book.as_ref().map(|book| {
            if slot >= self.book_slots.len() {
                self.book_slots.resize(slot + 1, None);
            }
            book_revision(
                &cell.origin,
                &cell.listing,
                book,
                source,
                &mut self.book_slots[slot],
            )
        });
        self.books.insert(slot, value);
    }

    pub(crate) fn freeze(
        &mut self,
        scoped: &Scoped,
        menu: [u8; 32],
        clocks: Arc<view::market::MarketClocks>,
    ) -> Result<(), String> {
        if clocks.cut != scoped.cut {
            return Err("market clock and menu cite different custody cuts".into());
        }
        self.clocks = clocks;
        self.chain = Some(scoped.chain);
        self.menu = Some((scoped.cut, menu));
        Ok(())
    }

    pub(crate) fn priced(
        &self,
        source: &GuardSource,
        generation: u64,
        menu: [u8; 32],
        max_age_ns: u64,
    ) -> Result<Dependency, &'static str> {
        let entry = match source {
            GuardSource::Book { origin, listing } => {
                let key = scoped_key(listing.id());
                let shard = book_index_shard(origin, &key);
                let &slot = self.book_index[shard]
                    .get(&(origin.clone(), key))
                    .ok_or("order depends on a source outside the priced menu")?;
                self.book_prices
                    .get(slot / BOOK_PRICE_CHUNK)
                    .and_then(|chunk| chunk[slot % BOOK_PRICE_CHUNK].as_ref())
                    .ok_or("order depends on a source outside the priced menu")?
            }
            GuardSource::Stream { party, quantity } => {
                let key = (scoped_key(party.id()), scoped_key(quantity.id()));
                self.series_prices
                    .get(&key)
                    .ok_or("order depends on a source outside the priced menu")?
            }
        };
        let price = entry.as_ref().map_err(|e| *e)?;
        if self.menu != Some((generation, menu)) {
            return Err("order references a different priced menu");
        }
        Ok(Dependency {
            source: source.clone(),
            publication: Publication {
                run: self.run,
                generation,
                version: menu,
                slot: price.slot,
                stream_id: price.stream_id,
                cut: price.cut,
                stamp: price.stamp,
            },
            sequence: price.sequence,
            input: price.input.clone(),
            max_age_ns,
        })
    }
}

/// Labels for one publisher and quantity are contiguous. A guard names
/// neither label when there are two, so it must resolve uniquely.
pub(crate) fn measurement<'a>(
    market: &'a Market,
    party: &Party,
    quantity: &Quantity,
) -> Result<&'a view::StreamTickState, &'static str> {
    unique_tick(market, &scoped_key(party.id()), &scoped_key(quantity.id()))
}

fn unique_tick<'a>(
    market: &'a Market,
    party: &Key,
    quantity: &Key,
) -> Result<&'a view::StreamTickState, &'static str> {
    let probe = (party.clone(), quantity.clone(), String::new());
    unique_tick_by_probe(market, &probe)
}

fn unique_tick_by_probe<'a>(
    market: &'a Market,
    probe: &(Key, Key, String),
) -> Result<&'a view::StreamTickState, &'static str> {
    let mut ticks = market
        .stream_ticks()
        .range((std::ops::Bound::Included(probe), std::ops::Bound::Unbounded))
        .take_while(|((p, q, _), _)| p == &probe.0 && q == &probe.1)
        .map(|(_, tick)| tick);
    let tick = ticks.next().ok_or("missing priced measurement")?;
    if ticks.next().is_some() {
        return Err("ambiguous measurement label");
    }
    Ok(tick)
}

/// The overlay retains the exact seqlock read that materialized the view.
/// Reading the live ladder here would throw away every price that moved.
fn book_revision<S: intake::markets::CellSource>(
    origin: &str,
    listing: &Agreement,
    priced: &SocketBook,
    source: &mut S,
    cached_slot: &mut Option<u32>,
) -> Result<Priced, &'static str> {
    let slot = match *cached_slot {
        Some(slot) => slot,
        None => {
            let found = source
                .cells()
                .slot(origin, listing.id().registry(), listing.id().code())
                .ok_or("no market slot for priced book")?;
            *cached_slot = Some(found);
            found
        }
    };
    if source.revision(slot).map(|(_, made)| made.stream_id) != Some(priced.stream_id) {
        return Err("priced depth has a different stream");
    }
    published(source, slot, priced.cut, priced.updated_at, Input::Book { epoch: priced.epoch })
}

/// The measurement `party` publishes of `quantity`, by the keys the clocks name it by: the same
/// bytes its names hold. Within one writer run, each `(party, quantity, stream_label)` maps to a
/// single immutable SHM slot, so we resolve it once and reuse the slot + BTree probe key.
fn series_revision<S: intake::markets::CellSource>(
    market: &Market,
    source: &mut S,
    cache: &mut HashMap<(Key, Key), SeriesSlot>,
    key: &(Key, Key),
) -> Result<Priced, &'static str> {
    let (priced, slot) = if let Some(entry) = cache.get_mut(key) {
        let priced = unique_tick_by_probe(market, &entry.probe_key)?;
        if priced.stream_label == entry.label {
            (priced, entry.slot)
        } else {
            let slot = source
                .cells()
                .series(
                    (&key.0 .0, &key.0 .1),
                    (&key.1 .0, &key.1 .1),
                    priced.stream_label.as_bytes(),
                )
                .ok_or("no slot for priced measurement")?;
            entry.slot = slot;
            entry.label = priced.stream_label.clone();
            (priced, slot)
        }
    } else {
        let probe_key = (key.0.clone(), key.1.clone(), String::new());
        let priced = unique_tick_by_probe(market, &probe_key)?;
        let slot = source
            .cells()
            .series(
                (&key.0 .0, &key.0 .1),
                (&key.1 .0, &key.1 .1),
                priced.stream_label.as_bytes(),
            )
            .ok_or("no slot for priced measurement")?;
        cache.insert(
            key.clone(),
            SeriesSlot {
                slot,
                label: priced.stream_label.clone(),
                probe_key,
            },
        );
        (priced, slot)
    };
    if !source.series_unit_is(slot, &priced.unit) {
        return Err("measurement unit changed since valuation");
    }
    let input = Input::series(priced.stream_label.clone(), priced.valid_at.as_ref())?;
    published(source, slot, priced.cut, priced.stamp, input)
}

/// The publication at `slot` that the overlay applied: it must be the one the market priced.
fn published<S: intake::markets::CellSource>(
    source: &S,
    slot: u32,
    receipt: u64,
    stamp: view::Stamp,
    input: Input,
) -> Result<Priced, &'static str> {
    let (sequence, made) = source.revision(slot).ok_or("missing priced revision")?;
    if made.receipt != receipt
        || made.wall_ns != stamp.wall_ns
        || made.monotonic_ns != stamp.monotonic_ns
    {
        return Err("revision does not name the publication used for pricing");
    }
    Ok(Priced {
        slot,
        stream_id: (made.stream_id != 0).then_some(made.stream_id),
        cut: receipt.checked_add(1).ok_or("market receipt overflow")?,
        stamp,
        sequence,
        input,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use exact::{
        name::Scoped,
        num::{PosQ, Q},
        schema::BookExtent,
        unit::{Dimension, UnitSpec},
    };
    use std::path::PathBuf;
    use tape::shm::cells::Cells;
    use view::{encoding::Encoded, Event, Folded, Stamp};

    fn scratch(label: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!(
            "semarb-snapshot-test-{label}-{}-{}",
            std::process::id(),
            tape::clock::now().monotonic_ns
        ));
        std::fs::create_dir_all(&dir).expect("create scratch dir");
        dir
    }

    fn pure_unit() -> UnitSpec {
        UnitSpec::of(Dimension::Ratio, exact::unit::Denominator::One, PosQ::one())
    }

    #[test]
    fn slot_interned_book_and_series_revisions_match_cold_across_resets_and_ambiguity() {
        let dir = scratch("parity");
        let ring = dir.join("tape.ring");
        let cells_path = ring.with_extension("cells");
        let changes_path = ring.with_extension("changes");

        let run = 42u64;
        let writer = Cells::create(&cells_path, run).expect("cells writer");
        let _changes = tape::shm::changes::ChangesWriter::create(&changes_path, 256, run)
            .expect("changes writer");

        let origin = "kalshi";
        let listing = Agreement::of(Scoped::of(b"kalshi market", b"KXBTCD-TEST"));
        let book_slot = writer
            .slot(origin, b"kalshi market", b"KXBTCD-TEST")
            .expect("book slot");
        let empty_listing = Agreement::of(Scoped::of(b"kalshi market", b"KXBTCD-EMPTY"));

        let party = Party::of(Scoped::of(b"publisher", b"cf benchmarks"));
        let quantity = Quantity::of(Scoped::of(b"cf benchmarks", b"BRTI"));
        let unit = pure_unit();
        let mut unit_bytes = Vec::new();
        unit.encode(&mut unit_bytes);
        let series_slot = writer
            .series(
                (b"publisher", b"cf benchmarks"),
                (b"cf benchmarks", b"BRTI"),
                b"BRTI",
                &unit_bytes,
            )
            .expect("series slot");

        let stamp1 = Stamp { wall_ns: 1_797_500_000_000_000_000, monotonic_ns: 100 };
        let stamp2 = Stamp { wall_ns: 1_797_500_001_000_000_000, monotonic_ns: 200 };
        writer
            .write(
                book_slot,
                &tape::shm::cells::CellBook {
                    book_sequence: 1,
                    receipt: 10,
                    epoch: 1,
                    wall_ns: stamp1.wall_ns,
                    monotonic_ns: stamp1.monotonic_ns,
                    stream_id: 7,
                    bid_scales: (2, 0),
                    ask_scales: (2, 0),
                    flags: 0,
                    bids: &[],
                    asks: &[(50, 10)],
                },
            )
            .expect("write book 1");
        writer.write_series(
            series_slot,
            &tape::shm::cells::SeriesValue {
                value: 4_500_000,
                scale: 2,
                flags: 0,
                valid_ns: 0,
                receipt: 11,
                wall_ns: stamp1.wall_ns,
                monotonic_ns: stamp1.monotonic_ns,
                stream_id: 8,
                seq: 0,
            },
        );

        let mut source = Markets::open(&ring).expect("open Markets");
        let mut folded = Folded::default();
        // Empty cell (no full book): must be skipped on clocks.revision == 1 reset!
        folded.apply(
            1,
            stamp1,
            &Event::BookSnapshot {
                origin: origin.into(),
                stream_id: 7,
                listing: empty_listing.clone(),
                extent: BookExtent::Top,
                bids: vec![],
                asks: vec![],
                sequence: Some(1),
            },
        );
        source.overlay(&mut folded.market, |_| {}).expect("initial overlay");
        let mut series_buf = tape::shm::cells::SeriesValue::default();
        assert!(source.read_series(series_slot, &mut series_buf).expect("read series 1").is_some());
        folded.apply(
            11,
            stamp1,
            &Event::StreamTick {
                party: party.clone(),
                quantity: quantity.clone(),
                stream_label: "BRTI".into(),
                value: Q::from_u64(45_000),
                unit: unit.clone(),
                valid_at: None,
            },
        );

        let tracker = super::super::wire::Tracker::inert();
        let mut snap = Snapshot::open(&ring, tracker).expect("open Snapshot");

        let mut clock_index = view::market::MarketClockIndex::default();
        let changed = folded.market.take_changed_slots();
        let clocks = clock_index.freeze(&mut folded.market, 12, &changed);
        assert_eq!(clocks.revision, 1);
        snap.refresh(&folded.market, &mut source, &clocks, &changed).expect("initial refresh");
        assert_eq!(snap.book_slots.iter().flatten().count(), 1, "empty cell skipped on reset");
        assert_eq!(snap.series_slots.len(), 1);
        let menu_hash = [3u8; 32];
        snap.menu = Some((12, menu_hash));

        let book_guard = GuardSource::Book { origin: origin.into(), listing: listing.clone() };
        let series_guard = GuardSource::Stream { party: party.clone(), quantity: quantity.clone() };
        let dep_book1 = snap.priced(&book_guard, 12, menu_hash, 1_000).expect("priced book 1");
        let dep_ser1 = snap.priced(&series_guard, 12, menu_hash, 1_000).expect("priced series 1");
        assert_eq!(dep_book1.publication.slot, book_slot);
        assert_eq!(dep_book1.publication.cut, 11);
        assert_eq!(dep_ser1.publication.slot, series_slot);
        assert_eq!(dep_ser1.publication.cut, 12);

        // Steady-state tick 2: hits cached book_slots + book_sources + series_slots with zero lookup!
        writer
            .write(
                book_slot,
                &tape::shm::cells::CellBook {
                    book_sequence: 2,
                    receipt: 20,
                    epoch: 1,
                    wall_ns: stamp2.wall_ns,
                    monotonic_ns: stamp2.monotonic_ns,
                    stream_id: 7,
                    bid_scales: (2, 0),
                    ask_scales: (2, 0),
                    flags: 0,
                    bids: &[],
                    asks: &[(51, 10)],
                },
            )
            .expect("write book 2");
        writer.write_series(
            series_slot,
            &tape::shm::cells::SeriesValue {
                value: 4_510_000,
                scale: 2,
                flags: 0,
                valid_ns: 0,
                receipt: 21,
                wall_ns: stamp2.wall_ns,
                monotonic_ns: stamp2.monotonic_ns,
                stream_id: 8,
                seq: 0,
            },
        );
        // Re-open Markets to simulate fresh cell read populating source.revisions cleanly for book 2,
        // while keeping `snap` warm with cached `book_slots`, `book_sources`, and `series_slots`!
        let mut source2 = Markets::open(&ring).expect("open Markets 2");
        source2.overlay(&mut folded.market, |_| {}).expect("overlay 2");
        assert!(source2.read_series(series_slot, &mut series_buf).expect("read series 2").is_some());
        folded.apply(
            21,
            stamp2,
            &Event::StreamTick {
                party: party.clone(),
                quantity: quantity.clone(),
                stream_label: "BRTI".into(),
                value: Q::from_u64(45_100),
                unit: unit.clone(),
                valid_at: None,
            },
        );
        let changed2 = folded.market.take_changed_slots();
        let clocks2 = clock_index.freeze(&mut folded.market, 22, &changed2);
        assert!(clocks2.revision > 1);
        // Hold a concurrent `publication()` clone across `refresh` (matching live async search
        // workers) and verify steady-state book price updates leave ALL 256/256 `book_index` shards
        // `Arc::ptr_eq` (zero `Source` key cloning or index mutations) while keeping the held
        // publication's cuts intact!
        let held_pub = snap.publication();
        snap.refresh(&folded.market, &mut source2, &clocks2, &changed2).expect("steady refresh");
        snap.menu = Some((22, menu_hash));
        let unchanged_index_shards = held_pub
            .book_index
            .iter()
            .zip(&snap.book_index)
            .filter(|(a, b)| Arc::ptr_eq(a, b))
            .count();
        assert_eq!(
            unchanged_index_shards, BOOK_INDEX_SHARDS,
            "steady-state price refresh must leave all {BOOK_INDEX_SHARDS} book_index shards Arc::ptr_eq"
        );
        assert!(
            !Arc::ptr_eq(&held_pub.book_prices[0], &snap.book_prices[0]),
            "updated book chunk must CoW-clone cleanly without mutating held publication"
        );
        let dep_book1_held = held_pub.priced(&book_guard, 12, menu_hash, 1_000).expect("held pub book");
        assert_eq!(dep_book1_held.publication.cut, 11);
        let dep_book2 = snap.priced(&book_guard, 22, menu_hash, 1_000).expect("priced book 2");
        let dep_ser2 = snap.priced(&series_guard, 22, menu_hash, 1_000).expect("priced series 2");
        assert_eq!(dep_book2.publication.slot, book_slot);
        assert_eq!(dep_book2.publication.cut, 21);
        assert_eq!(dep_ser2.publication.slot, series_slot);
        assert_eq!(dep_ser2.publication.cut, 22);

        // Adversarial: adding a second stream label for the same (party, quantity) MUST still fail
        // closed with "ambiguous measurement label" even with series_slots cached!
        folded.apply(
            22,
            stamp2,
            &Event::StreamTick {
                party: party.clone(),
                quantity: quantity.clone(),
                stream_label: "BRTI_ALT".into(),
                value: Q::from_u64(45_100),
                unit,
                valid_at: None,
            },
        );
        let changed3 = folded.market.take_changed_slots();
        let clocks3 = clock_index.freeze(&mut folded.market, 23, &changed3);
        snap.refresh(&folded.market, &mut source2, &clocks3, &changed3).expect("ambiguous refresh");
        snap.menu = Some((23, menu_hash));
        assert!(matches!(
            snap.priced(&series_guard, 23, menu_hash, 1_000),
            Err("ambiguous measurement label")
        ));

        let _ = std::fs::remove_dir_all(&dir);
    }
}
