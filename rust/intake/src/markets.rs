//! The market as a process other than capture reads it: the cells' latest state, and every change
//! in the order its writers made them, a receipt's changes together.
//!
//! One reader for every consumer of the market: decide's tally, the hot path's executor, the
//! guards of another process. It hands over each receipt's run of changes whole
//! ([`tape::shm::changes`]), each change stating what it changed to, with the cells to read what
//! those changes name. When it has fallen behind what the feed holds it says so ([`Gap`]), and
//! every cell it holds is then to be read again. A new capture run is a new pair of files, which
//! a reader opens anew.

use std::collections::{BTreeSet, HashMap};
use std::io;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use exact::name::{Agreement, Scoped};
use exact::num::Q;
use exact::schema::BookExtent;
use exact::unit::UnitSpec;
use view::encoding::Encoded as _;
use tape::shm::cells::{BookName, CellRead, CellsReader, SeriesName, SeriesValue, NOT_INTEGER, NO_VALID_TIME};
use tape::shm::changes::{Change, ChangesReader, Gap, Journal, Made, Ordered, Print, Taken, Top, VisitError};

/// The market of one capture run, read beside its ring.
pub struct Markets {
    ring: PathBuf,
    cells: CellsReader,
    changes: ChangesReader,
    run: u64,
    taken: Vec<Taken>,
    ordered: Ordered,
    journal: Option<Journal>,
    replay: Option<Vec<(u32, CellRead)>>,
    // The socket decoder can be several drains ahead. Advance this copy of
    // the origin marks only when their publications actually reach replay.
    replay_origins: Option<Box<view::Lane>>,
    /// Whether [`Markets::overlay`] has read every cell into its market since this run's files
    /// were opened or the feed last gapped.
    whole: bool,
    /// The position a consumer's own state already covers, when it attached to these cells
    /// ([`Markets::open_after`]): the first overlay's discontinuity starts there, not at 0.
    covered: Option<u64>,
    /// The books changed since the overlay last applied them, each applied once, at its latest.
    changed: BTreeSet<u32>,
    read: CellRead,
    ladders: LadderHashes,
    /// Revisions that produced the overlay, independent of subsequent cell writes.
    revisions: HashMap<u32, (u64, Made)>,
    /// Each book slot's origin and listing, read once: a slot's name never changes.
    named: HashMap<u32, (Arc<str>, Arc<Agreement>)>,
    /// The writer binds one immutable name and unit to each series slot for this run.
    series_names: HashMap<u32, (Arc<SeriesName>, Arc<UnitSpec>)>,
    /// Each book slot's descriptor, hashed once: its name never changes within the run.
    book_ids: HashMap<u32, [u8; 32]>,
    /// Each series slot's descriptor, hashed once: its name and unit never change within the run.
    series_ids: HashMap<u32, [u8; 32]>,
    /// Each series slot's unit, decoded once, where its bytes are the encoding of what they
    /// decode to; `None` where they are not, so no unit is ever the slot's.
    series_units: HashMap<u32, Option<UnitSpec>>,
}

/// The change cursor and exact versions delivered to the paired market.
/// A later value in the same physical cell cannot stand in for an issued read.
#[derive(serde::Serialize, serde::Deserialize)]
pub struct MarketCursor {
    run: u64,
    end: u64,
    revisions: Vec<SlotRevision>,
}

#[derive(serde::Serialize, serde::Deserialize)]
struct SlotRevision {
    slot: u32,
    sequence: u64,
    receipt: u64,
    stream_id: u64,
    wall_ns: u64,
    monotonic_ns: u64,
}

impl MarketCursor {
    pub fn position(&self) -> (u64, u64) {
        (self.run, self.end)
    }
}

/// One trade has one pair of exact economic quantities regardless of
/// the representation the shared feed used for it.
#[derive(Clone)]
pub struct Trade {
    pub price: Q,
    pub quantity: Q,
    pub side: Option<exact::schema::Side>,
}

/// A change of the market as [`Markets::overlay`] hands it over before it
/// applies the books: in the feed's order, each with the receipt and both stamps that made it.
#[derive(Clone)]
pub enum Observed<'a> {
    /// A book's cell changed, to the top of book `top` (held, best bid, best ask) as the writer
    /// stated it with the change: every change in order, the book at each receipt's time, before
    /// the overlay applies each book once at its latest.
    Book {
        slot: u32, origin: Arc<str>, listing: Arc<Agreement>, top: Top, made: Made,
        /// Every level at this change, even if the live cell has moved. A
        /// restored overlapping socket keeps its own receipt and timestamps.
        depth: &'a CellRead,
    },
    /// A series' new value, as its cell holds it: the quantity in the series' declared unit.
    Series(SeriesTick),
    /// A trade print on `listing`'s book.
    Print { origin: String, listing: Agreement, print: Trade, made: Made },
    /// `origin` entered maintenance (`halted`) or left it. While it is in maintenance no book of
    /// its is held.
    Origin { origin: String, halted: bool, made: Made },
    /// `listing` ended: its book goes, and no later frame of it changes anything.
    Ended { origin: String, listing: Agreement, made: Made },
    /// `origin`'s socket stated `listing`'s lifecycle state, of the venue's kind `kind`, where it
    /// differs from the last that socket stated. The venue's whole event (its detail and time) is
    /// the `capture:catalog/lifecycle` record beside it on the tape, which the exact fold reads.
    Lifecycle { origin: String, listing: Agreement, kind: view::LifecycleKind, made: Made },
    /// The changes at positions `from` up to `to` of run `run`'s feed were not taken: the feed
    /// overwrote them first, or they came before this reader opened the run's files (the first
    /// overlay of a run, from 0, or from the position its consumer already covers
    /// ([`Markets::open_after`]), and then empty when nothing was published since). What they changed is unknown, so a history kept from the feed (a
    /// fixing's whole seconds) is unestablished across them unless read back from the tape. Every
    /// cell is read again after this.
    Discontinuity { run: u64, from: u64, to: u64 },
}

/// A single committed changes publication (receipt, stream, entry count).
/// Receipts can repeat across publications. Never merge adjacent runs.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct PublicationRun(pub u64, pub u64, pub u64);

/// One stable direct observation. Distinct reads of a slot are never
/// collapsed into its final revision. The descriptor binds run and unit.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct CellWitness {
    pub slot: u32,
    pub stream_id: u64,
    pub epoch: Option<u64>,
    pub identity: [u8; 32],
    pub sequence: u64,
    pub receipt: u64,
    pub monotonic_ns: u64,
    pub digest: [u8; 32],
}

/// The descriptor of the book at `slot`, named `origin` and `listing`: hashed the first time the
/// slot is named, and the same bytes every time after, since a slot's name never changes.
fn book_identity(ids: &mut HashMap<u32, [u8; 32]>, run: u64, slot: u32, origin: &str, listing: &Agreement) -> [u8; 32] {
    *ids.entry(slot).or_insert_with(|| {
        descriptor(run, &[b"book", origin.as_bytes(), listing.id().registry(), listing.id().code()])
    })
}

/// The descriptor of the series at `slot`, from its name and unit as the cells hold them: hashed
/// the first time the slot is read, since the writer binds both once for the run.
fn series_identity(
    ids: &mut HashMap<u32, [u8; 32]>, cells: &mut CellsReader, run: u64, slot: u32,
) -> Result<[u8; 32], &'static str> {
    if let Some(identity) = ids.get(&slot) {
        return Ok(*identity);
    }
    let name = cells.series_name(slot).ok_or("series lacks its descriptor")?;
    let unit = cells.series_unit(slot).ok_or("series lacks its unit")?;
    let identity = descriptor(run, &[b"series", &name.party.0, &name.party.1,
        &name.quantity.0, &name.quantity.1, &name.label, unit]);
    ids.insert(slot, identity);
    Ok(identity)
}

fn descriptor(run: u64, parts: &[&[u8]]) -> [u8; 32] {
    let mut hash = tape::sha256::Sha256::new();
    hash.update(b"semarb:cell:descriptor:v3");
    hash.update(&run.to_le_bytes());
    for part in parts {
        hash.update(&(u64::try_from(part.len()).expect("length fits u64")).to_le_bytes());
        hash.update(part);
    }
    hash.finalize()
}

// classified(wire_fact): v4 commitments split each side at 128-level boundaries from the tail.
const LEVELS: usize = 128;
type Level = (i64, i64);

struct Block {
    levels: [Level; LEVELS],
    digest: [u8; 32],
}

/// A direct-mapped memo of canonical full blocks. The candidate address
/// can collide. Only byte-for-byte equal logical levels reuse the digest.
#[derive(Default)]
struct LadderHashes {
    entries: Vec<Option<Box<Block>>>,
}

// Hash one short prefix or one complete leaf. Keep the v4 little-endian
// words explicit, independent of native byte order and tuple layout.
fn level_bytes(hash: &mut tape::sha256::Sha256, levels: &[Level]) {
    if levels.is_empty() {
        return;
    }
    let mut buffer = [[[0; size_of::<i64>()]; 2]; LEVELS];
    let used = &mut buffer[..levels.len()];
    for (pair, &(price, quantity)) in used.iter_mut().zip(levels) {
        *pair = [price.to_le_bytes(), quantity.to_le_bytes()];
    }
    hash.update(used.as_flattened().as_flattened());
}

impl LadderHashes {
    fn append(&mut self, root: &mut tape::sha256::Sha256, side: &[Level]) {
        use std::hash::{DefaultHasher, Hash, Hasher};
        let (head, blocks) = side.as_rchunks::<LEVELS>();
        level_bytes(root, head);
        for block in blocks {
            // classified(measured_machine): 32 MiB of full levels; eviction changes cost only.
            const ENTRIES: usize = 16_384;
            if self.entries.is_empty() {
                self.entries.resize_with(ENTRIES, || None);
            }
            let mut index = DefaultHasher::new();
            block[0].hash(&mut index);
            block[LEVELS - 1].hash(&mut index);
            let address = usize::try_from(index.finish() % u64::try_from(ENTRIES).expect("table size")).expect("bounded index");
            let entry = &mut self.entries[address];
            if let Some(hit) = entry.as_ref().filter(|hit| hit.levels == *block) {
                root.update(&hit.digest);
                continue;
            }
            let mut leaf = tape::sha256::Sha256::new();
            leaf.update(b"semarb:cell:levels:v4");
            level_bytes(&mut leaf, block);
            let digest = leaf.finalize();
            root.update(&digest);
            let fresh = Block { levels: *block, digest };
            match entry {
                Some(old) => **old = fresh,
                None => *entry = Some(Box::new(fresh)),
            }
        }
    }
}

fn book_digest(book: &CellRead, hashes: &mut LadderHashes) -> [u8; 32] {
    let mut hash = tape::sha256::Sha256::new();
    hash.update(b"semarb:cell:book:v4");
    for word in [book.book_sequence, book.receipt, book.epoch, book.wall_ns,
        book.monotonic_ns, book.stream_id, u64::try_from(book.bids.len()).expect("length fits u64"), u64::try_from(book.asks.len()).expect("length fits u64")] {
        hash.update(&word.to_le_bytes());
    }
    hash.update(&[book.bid_scales.0, book.bid_scales.1, book.ask_scales.0, book.ask_scales.1, book.flags]);
    hashes.append(&mut hash, &book.bids);
    hashes.append(&mut hash, &book.asks);
    hash.finalize()
}

fn series_digest(value: &SeriesValue) -> [u8; 32] {
    let mut hash = tape::sha256::Sha256::new();
    hash.update(b"semarb:cell:series:v3");
    for word in [value.value.cast_unsigned(), value.valid_ns, value.receipt, value.wall_ns,
        value.monotonic_ns, value.stream_id] {
        hash.update(&word.to_le_bytes());
    }
    hash.update(&[value.scale, value.flags]);
    hash.finalize()
}

/// What one [`Markets::overlay`] did.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Overlaid {
    pub reads: Vec<CellWitness>,
    /// Entries restored from the recorded publication order, counted once.
    pub repaired: u64,
    /// Commits the individual economic observations in publication order,
    /// independently of any later cell reread or archive repair.
    pub change_digest: Option<[u8; 32]>,
    pub depth_pages: u64,
    /// Whole receipts' changes taken from the feed.
    pub runs: Vec<PublicationRun>,
    /// Books applied to the market, each once, at its latest.
    pub books: usize,
    /// Whether every cell was read again: the first overlay of a run, or after a gap.
    pub reread: bool,
}

/// A series' value as one change wrote it, as a tally reads it: the series' name; the value, an
/// exact quantity with the unit's scale already applied, as codec's tick reader states it; its
/// unit, as the tape's event states it at scale one (its dimension: an amount of USD, a ratio, a
/// probability, a count), so `unit.quantity(&value) == value` and a reader can rebuild the very
/// `view::Event::StreamTick` the frame stated up to its scale; the publisher's own time for it
/// where it states one; and the receipt that carried it.
#[derive(Clone, PartialEq, Eq)]
pub struct SeriesTick {
    pub name: Arc<SeriesName>,
    pub value: Q,
    pub unit: Arc<UnitSpec>,
    pub valid_ns: Option<u64>,
    pub made: Made,
}

/// One receipt's changes, whole, with the cells they name.
pub struct Receipt<'a> {
    /// The capture run that wrote them.
    pub run: u64,
    pub changes: &'a [Taken],
    pub cells: &'a mut CellsReader,
}

impl Markets {
    /// The market beside the ring at `ring` (`<ring>.cells`, `<ring>.changes`), from the changes
    /// published from now on.
    pub fn open(ring: &Path) -> io::Result<Self> {
        Self::opened(ring, ChangesReader::open)
    }

    /// The market beside the ring at `ring`, from the newest change, for a consumer whose own
    /// state already covers run `run` through the exclusive position `end`. The first overlay
    /// reads every cell and states only what the consumer missed: [`Observed::Discontinuity`]
    /// from `end`, which is empty when nothing was published since.
    pub fn open_after(ring: &Path, run: u64, end: u64) -> io::Result<Self> {
        let mut markets = Self::open(ring)?;
        if markets.run != run || end > markets.position() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("no position {end} of run {run} precedes run {}'s {}", markets.run, markets.position()),
            ));
        }
        markets.covered = Some(end);
        Ok(markets)
    }

    /// The market beside the ring at `ring`, from the oldest change the feed still holds.
    pub fn open_oldest(ring: &Path) -> io::Result<Self> {
        Self::opened(ring, ChangesReader::open_oldest)
    }

    /// Capture between whole overlays, paired with the installed Market.
    /// Cold caches and mutable writer-side cell contents are excluded.
    pub fn checkpoint(&self) -> Result<MarketCursor, String> {
        if !self.whole || !self.cells.current() || !self.changed.is_empty() {
            return Err("cannot checkpoint a partial market overlay".into());
        }
        let mut revisions: Vec<_> = self.revisions.iter().map(|(&slot, &(sequence, made))| {
            SlotRevision {
                slot, sequence, receipt: made.receipt, stream_id: made.stream_id,
                wall_ns: made.wall_ns, monotonic_ns: made.monotonic_ns,
            }
        }).collect();
        revisions.sort_unstable_by_key(|entry| entry.slot);
        Ok(MarketCursor { run: self.run, end: self.position(), revisions })
    }

    /// Pair only with the market bound to this cursor by the consumer's
    /// authenticated state. Reopen slot names from this same immutable run.
    /// Never copy current depth or introduce an artificial discontinuity.
    pub fn resume(ring: &Path, cursor: MarketCursor) -> Result<Self, VisitError<String>> {
        Self::restore(ring, cursor, None)
    }

    /// Continue an authenticated statistical checkpoint even after either
    /// the fixed feed or the depth pages have wrapped.
    pub fn resume_recorded(ring: &Path, tape: &Path, cursor: MarketCursor) -> Result<Self, VisitError<String>> {
        let journal = Journal::at(tape, cursor.run);
        Self::restore(ring, cursor, Some(journal))
    }

    /// Reattach a verified replay to the original writer. Decoder order
    /// can assign another physical slot to the same immutable descriptor.
    /// Translate those names without touching current prices or advancing
    /// the statistical cursor. A changed unit or run breaks the proof.
    pub fn rejoin(&mut self, ring: &Path, tape: &Path) -> Result<Self, VisitError<String>> {
        let mut cursor = self.checkpoint().map_err(VisitError::Rejected)?;
        let mut live = Self::open(ring).map_err(|e| VisitError::Rejected(e.to_string()))?;
        if cursor.run != live.run {
            return Err(VisitError::Rejected("replay and publisher runs differ".into()));
        }
        for revision in &mut cursor.revisions {
            let slot = revision.slot;
            let absent = || VisitError::Rejected(format!("missing publisher identity for replay slot {slot}"));
            revision.slot = if let Some(name) = self.cells.book_name(slot) {
                live.cells.slot(&name.origin, &name.registry, &name.code).ok_or_else(absent)?
            } else {
                let name = self.cells.series_name(slot).ok_or_else(absent)?;
                let target = live.cells.series(
                    (&name.party.0, &name.party.1), (&name.quantity.0, &name.quantity.1), &name.label,
                ).ok_or_else(absent)?;
                let unit = self.cells.series_unit(slot).ok_or_else(absent)?;
                if live.cells.series_unit(target) != Some(unit) {
                    return Err(VisitError::Rejected(format!("changed unit at replay slot {slot}")));
                }
                target
            };
        }
        cursor.revisions.sort_unstable_by_key(|entry| entry.slot);
        if !self.cells.current() || !live.cells.current() {
            return Err(VisitError::Rejected("publisher replaced while joining replay".into()));
        }
        let journal = Journal::at(tape, cursor.run);
        live.install(cursor, Some(journal))
    }

    /// Start a statistical reader at its own bound. A mature reader restores
    /// its full checkpoint through resume_recorded and requires no reread.
    pub fn ordered(ring: &Path, tape: &Path, next: u64) -> Result<Self, VisitError<String>> {
        let mut source = Self::open(ring).map_err(|e| VisitError::Rejected(e.to_string()))?;
        source.journal = Some(Journal::at(tape, source.run));
        source.seek(source.run, next)?;
        Ok(source)
    }

    fn seek(&mut self, run: u64, next: u64) -> Result<(), VisitError<String>> {
        match &mut self.journal {
            Some(history) => history.seek(&mut self.changes, next),
            None => self.changes.seek(run, next),
        }
    }

    fn restore(ring: &Path, cursor: MarketCursor, journal: Option<Journal>) -> Result<Self, VisitError<String>> {
        let source = Self::open(ring).map_err(|e| VisitError::Rejected(e.to_string()))?;
        source.install(cursor, journal)
    }

    fn install(self, cursor: MarketCursor, journal: Option<Journal>) -> Result<Self, VisitError<String>> {
        let mut source = self;
        source.journal = journal;
        source.seek(cursor.run, cursor.end)?;
        let mut previous = None;
        for entry in cursor.revisions {
            if previous.is_some_and(|last| last >= entry.slot) {
                return Err(VisitError::Rejected("unordered retained market slots".into()));
            }
            previous = Some(entry.slot);
            if source.named(entry.slot).is_none() && source.cells.series_name(entry.slot).is_none() {
                return Err(VisitError::Rejected(format!("missing retained market slot {}", entry.slot)));
            }
            source.revisions.insert(entry.slot, (entry.sequence, Made {
                receipt: entry.receipt,
                stream_id: entry.stream_id,
                wall_ns: entry.wall_ns,
                monotonic_ns: entry.monotonic_ns,
            }));
        }
        // Name resolution can race an overwrite. Check the exact position
        // again before letting any caller reuse a retained read.
        source.seek(cursor.run, cursor.end)?;
        if !source.cells.current() {
            return Err(VisitError::Rejected("market cells replaced during attachment".into()));
        }
        source.whole = true;
        Ok(source)
    }

    fn opened(ring: &Path, changes: fn(&Path) -> io::Result<ChangesReader>) -> io::Result<Self> {
        let cells = CellsReader::open(&ring.with_extension("cells"))?;
        let changes = changes(&ring.with_extension("changes"))?;
        if cells.run() != changes.run() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("the cells are run {}'s and the change feed run {}'s", cells.run(), changes.run()),
            ));
        }
        Ok(Self {
            ring: ring.to_owned(),
            run: cells.run(),
            cells,
            changes,
            taken: Vec::new(),
            ordered: Ordered::default(),
            journal: None,
            replay: None,
            replay_origins: None,
            whole: false,
            covered: None,
            changed: BTreeSet::new(),
            read: CellRead::default(),
            ladders: LadderHashes::default(),
            revisions: HashMap::new(),
            named: HashMap::new(),
            series_names: HashMap::new(),
            book_ids: HashMap::new(),
            series_ids: HashMap::new(),
            series_units: HashMap::new(),
        })
    }

    /// The capture run whose market this is.
    pub fn run(&self) -> u64 {
        self.run
    }

    /// Sequence and publication of the value delivered to the overlay.
    /// This is the priced revision even if its writer has already moved.
    pub fn revision(&self, slot: u32) -> Option<(u64, Made)> {
        self.revisions.get(&slot).copied()
    }

    /// Include the initial or post-gap series image in the same revision
    /// index as incremental ticks. Its sequence comes from this very read.
    pub fn read_series(&mut self, slot: u32, out: &mut SeriesValue) -> Result<Option<CellWitness>, String> {
        if !self.cells.read_series(slot, out) {
            self.revisions.remove(&slot);
            return Ok(None);
        }
        let made = Made {
            receipt: out.receipt,
            wall_ns: out.wall_ns,
            monotonic_ns: out.monotonic_ns,
            stream_id: out.stream_id,
        };
        if out.flags & NOT_INTEGER == 0 {
            self.revisions.insert(slot, (out.seq, made));
        } else {
            self.revisions.remove(&slot);
        }
        let identity = series_identity(&mut self.series_ids, &mut self.cells, self.run, slot)?;
        Ok(Some(CellWitness {
            slot, stream_id: out.stream_id, epoch: None, identity,
            sequence: out.seq, receipt: out.receipt, monotonic_ns: out.monotonic_ns,
            digest: series_digest(out),
        }))
    }

    /// Whether `unit` encodes to the unit bytes the writer bound to series `slot`. Those bytes
    /// never change within the run, so they are decoded once. Where they are the encoding of what
    /// they decode to, a unit encodes to them exactly when it is that unit (encoding is one to
    /// one); where they are not, no unit encodes to them.
    pub fn series_unit_is(&mut self, slot: u32, unit: &UnitSpec) -> bool {
        if let Some(bound) = self.series_units.get(&slot) {
            return bound.as_ref() == Some(unit);
        }
        let Some(bytes) = self.cells.series_unit(slot) else { return false };
        let bound = match view::encoding::decode_all::<UnitSpec>(bytes) {
            Ok(decoded) => {
                let mut canonical = Vec::new();
                decoded.encode(&mut canonical);
                (canonical == bytes).then_some(decoded)
            }
            // Bytes that decode to no unit: no unit encodes to them.
            Err(_) => None,
        };
        let same = bound.as_ref() == Some(unit);
        self.series_units.insert(slot, bound);
        same
    }

    /// The position this reader takes next in the change feed: one past the last change it took.
    /// [`Markets::poll`], [`Markets::poll_one`] and [`Markets::overlay`] all take from it.
    pub fn position(&self) -> u64 {
        self.changes.position()
    }

    /// Hand `each` the next whole receipt's run of changes, if one is published: `Ok(true)` when
    /// one was handed, `Ok(false)` when none is whole yet, and `Err` as [`Markets::poll`]'s. A
    /// reader that must be able to stop between any two receipts (to revoke what it acts on while
    /// a burst would keep [`Markets::poll`] from returning) takes them one at a time here.
    pub fn poll_one(&mut self, each: impl FnOnce(Receipt<'_>)) -> Result<bool, Gap> {
        if !self.changes.next(&mut self.taken)? {
            return Ok(false);
        }
        each(Receipt { run: self.run, changes: &self.taken, cells: &mut self.cells });
        Ok(true)
    }

    /// Install the exclusive predecessor's origin states before replay.
    /// Descriptor-only ends and marks are checked when each image is pinned.
    pub fn seed_replay(&mut self, custody: &view::View) -> io::Result<()> {
        if self.journal.is_some() || self.whole || self.replay_origins.is_some()
            || self.replay.is_some() || self.changes.position() != 0 || !self.cells.current()
        {
            return Err(io::Error::other("replay seed requires a fresh market reader"));
        }
        self.replay_origins = Some(Box::new(view::Lane::of(view::Market::default(), custody)));
        Ok(())
    }

    /// Replay only: pin one exact image for each book in the next
    /// overlay. The decoder may already be ahead of an earlier cell read.
    /// Ordered live readers always take their own cell reads.
    pub fn replay_books(&mut self, images: Vec<(u32, CellRead)>) -> io::Result<()> {
        if self.journal.is_some() || self.replay_origins.is_none() || self.replay.is_some() || !self.cells.current() {
            return Err(io::Error::other("not a fresh replay overlay"));
        }
        self.replay = Some(images);
        Ok(())
    }

    /// Keep `market` as the cells hold it, and first hand `each` every other change, in order.
    ///
    /// It takes the feed up to the last change reserved when it is called (so a writer that keeps
    /// publishing never holds it), a receipt's changes whole, in the feed's order. Every series
    /// value, print, origin's state and listing's end goes to `each` as it comes ([`Observed`]).
    /// A book's changes are kept to its latest, and once the feed is taken each changed book is
    /// applied to `market` once, by the fold's own transitions: the cell's book as a full snapshot
    /// at the receipt and stamps that last changed it ([`crate::liquidity::apply_cell`]);
    /// a book its socket no longer holds, or holds in no 64-bit decimal, retired; an origin's
    /// maintenance retiring its books; a listing's end retiring its cell. The first overlay of a
    /// run, and the first after a gap, says so ([`Observed::Discontinuity`]), clears `market`'s
    /// books and reads every cell again. When capture has begun a new run (a new pair of files),
    /// the reader opens it and does the same.
    ///
    /// Capture's exact fold publishes no step of the market's ([`crate::split`]), so a follower's
    /// market ([`crate::bus::Follower::market_mut`]) has this as its one writer.
    pub fn overlay(&mut self, market: &mut view::Market, mut each: impl FnMut(Observed)) -> io::Result<Overlaid> {
        let replay = self.replay.take();
        let mut done = Overlaid::default();
        let mut prefix = 0;
        if !self.cells.current() {
            if self.journal.is_some() || replay.is_some() {
                return Err(io::Error::new(io::ErrorKind::Interrupted, "ordered reader requires a new capture run"));
            }
            let ring = self.ring.clone();
            *self = Self::open_oldest(&ring)?;
        }
        if !self.whole {
            let to = self.changes.position();
            // An authenticated compact seed covers observations before
            // its cursor. Only a snapshot attachment lacks that prefix.
            let from = match (&self.journal, self.covered.take()) {
                (Some(_), _) => to,
                (None, Some(end)) => end,
                (None, None) => 0,
            };
            each(Observed::Discontinuity { run: self.run, from, to });
            prefix = self.invalidate(market);
            done.reread = true;
        }
        let mut commitment = None;
        let bound = self.changes.reserved();
        while self.changes.position() < bound {
            let from = self.changes.position();
            let found = match self.ordered.next(&mut self.changes, self.journal.as_mut()) {
                Ok(found) => found,
                // A live reader keeps no journal and never repairs from disk. The feed
                // overwrote what it had not taken: it says so, goes on from the newest
                // change, and reads every cell as it is now.
                Err(error) if error.kind() == io::ErrorKind::NotFound
                    && self.journal.is_none() && replay.is_none() =>
                {
                    self.ordered = Ordered::default();
                    self.changes = ChangesReader::open(&self.ring.with_extension("changes"))?;
                    if self.changes.run() != self.run {
                        return Err(io::Error::new(io::ErrorKind::Interrupted, "capture restarted during overlay"));
                    }
                    let to = self.changes.position();
                    each(Observed::Discontinuity { run: self.run, from, to });
                    prefix = self.invalidate(market);
                    done.reread = true;
                    break;
                }
                Err(error) => return Err(error),
            };
            if !found {
                break;
            }
            let made = self.ordered.entries.first().ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "empty market publication")
            })?.made;
            let count = self.changes.position() - from;
            if self.ordered.repaired {
                done.repaired += count;
            }
            done.runs.push(PublicationRun(made.receipt, made.stream_id, count));
            let hash = commitment.get_or_insert_with(|| {
                let mut hash = tape::sha256::Sha256::new();
                hash.update(b"semarb:market:ordered-changes:v1");
                hash.update(&self.run.to_le_bytes());
                hash.update(&from.to_le_bytes());
                hash
            });
            for word in [count, made.receipt, made.stream_id, made.wall_ns, made.monotonic_ns] {
                hash.update(&word.to_le_bytes());
            }
            for book in self.ordered.books() {
                done.depth_pages = done.depth_pages.checked_add(tape::shm::changes::Images::pages_for(book))
                    .ok_or_else(|| io::Error::other("market image count overflow"))?;
            }
            for value in self.ordered.values() {
                done.depth_pages = done.depth_pages.checked_add(tape::shm::changes::Images::value_pages(value))
                    .ok_or_else(|| io::Error::other("market image count overflow"))?;
            }
            self.take(market, &mut each, hash, prefix)?;
        }
        done.change_digest = commitment.map(|hash| hash.finalize());
        done.books = match replay {
            None => self.apply_changed(market, prefix, &mut done.reads),
            Some(images) => {
                let mut applied = 0;
                let mut changed = std::mem::take(&mut self.changed);
                // apply_changed also visits the initial named prefix. A
                // cited cell can be initialized before its first publication.
                // Remove each slot once below, including these earlier reads.
                if prefix != 0 {
                    changed.extend(images.iter().map(|(slot, _)| *slot).filter(|slot| *slot < prefix));
                }
                for (slot, image) in images {
                    if !changed.remove(&slot) || image.seq == 0 || image.seq & 1 != 0 {
                        return Err(io::Error::other(format!("unexpected replay book {slot} at {}", image.receipt)));
                    }
                    let (origin, listing) = self.named(slot).ok_or_else(|| io::Error::other("unnamed replay book"))?;
                    self.revisions.remove(&slot);
                    self.read = image;
                    let state = self.replay_origins.as_ref().ok_or_else(|| io::Error::other("missing replay seed"))?.origin(&origin);
                    if market.is_retired(&listing) || state.in_maintenance || self.read.epoch != state.epoch {
                        self.read.flags |= tape::shm::cells::NO_BOOK;
                        self.read.bids.clear();
                        self.read.asks.clear();
                    }
                    applied += self.apply_read(market, slot, origin, listing, &mut done.reads);
                }
                if !changed.is_empty() {
                    return Err(io::Error::other(format!("missing {} replay books", changed.len())));
                }
                applied
            }
        };
        if !self.cells.current() {
            return Err(io::Error::new(io::ErrorKind::Interrupted, "capture restarted during overlay"));
        }
        Ok(done)
    }

    /// Only a new publication run retires the prior image. Repair of
    /// missing changes within this run preserves every continuous trial.
    fn invalidate(&mut self, market: &mut view::Market) -> u32 {
        let _ = market.retire_all();
        self.changed.clear();
        self.revisions.clear();
        self.whole = true;
        self.cells.named()
    }

    /// One receipt's changes: a book's is kept to apply at its latest, every other is applied
    /// and handed to `each`.
    fn take(
        &mut self, market: &mut view::Market, each: &mut impl FnMut(Observed),
        hash: &mut tape::sha256::Sha256, prefix: u32,
    ) -> io::Result<()> {
        let ordered = std::mem::take(&mut self.ordered);
        let mut depths = ordered.books().iter();
        let mut values = ordered.values().iter();
        let run = self.run;
        for change in &ordered.entries {
            change.change.commit_payload(hash);
            let exact = if change.change.has_value() {
                let bytes = values.next().ok_or_else(|| invalid_change(change, "missing exact value"))?;
                hash.update(&u64::try_from(bytes.len()).expect("market value fits u64").to_le_bytes());
                hash.update(bytes);
                Some(bytes.as_slice())
            } else {
                None
            };
            match change.change {
                Change::Book { slot, top, .. } => {
                    self.changed.insert(slot);
                    let (origin, listing) = self.named(slot).ok_or_else(|| invalid_change(change, "book name"))?;
                    let depth = depths.next().ok_or_else(|| invalid_change(change, "missing depth"))?;
                    hash.update(&book_identity(&mut self.book_ids, run, slot, &origin, &listing));
                    hash.update(&book_digest(depth, &mut self.ladders));
                    // Late frames of an ended listing cannot create new trials.
                    let top = Top { held: top.held && !market.is_retired(&listing), ..top };
                    each(Observed::Book { slot, origin, listing, top, made: change.made, depth });
                }
                Change::Series { slot, cell_seq, .. } => {
                    let tick = self.series_tick(change, exact).ok_or_else(|| invalid_change(change, "series value or unit"))?;
                    let identity = series_identity(&mut self.series_ids, &mut self.cells, run, slot)
                        .map_err(|why| invalid_change(change, why))?;
                    hash.update(&identity);
                    self.revisions.insert(slot, (cell_seq, tick.made));
                    each(Observed::Series(tick));
                }
                Change::Print { slot, print } => {
                    let name = self.cells.book_name(slot).ok_or_else(|| invalid_change(change, "print name"))?;
                    let listing = listing_of(&name);
                    hash.update(&book_identity(&mut self.book_ids, run, slot, &name.origin, &listing));
                    let (price, quantity, side) = match print {
                        Print::Decimal { price, quantity, price_scale, quantity_scale, side } =>
                            (view::q_at(price, price_scale), view::q_at(quantity, quantity_scale), side),
                        Print::Exact { side } => {
                            let bytes = exact.ok_or_else(|| invalid_change(change, "missing trade"))?;
                            let (price, quantity) = view::encoding::decode_all::<(Q, Q)>(bytes)
                                .map_err(|_| invalid_change(change, "trade rationals"))?;
                            (price, quantity, side)
                        }
                    };
                    let side = match side {
                        tape::shm::changes::Side::Buy => Some(exact::schema::Side::Buy),
                        tape::shm::changes::Side::Sell => Some(exact::schema::Side::Sell),
                        tape::shm::changes::Side::Unstated => None,
                    };
                    let print = Trade { price, quantity, side };
                    market.print();
                    each(Observed::Print { origin: name.origin, listing, print, made: change.made });
                }
                Change::Origin { slot, halted, .. } => {
                    let name = self.cells.book_name(slot).ok_or_else(|| invalid_change(change, "origin"))?;
                    hash.update(&descriptor(run, &[b"origin", name.origin.as_bytes()]));
                    if let Some(origins) = &mut self.replay_origins {
                        origins.apply_op(change.made.receipt, view::Stamp {
                            wall_ns: change.made.wall_ns,
                            monotonic_ns: change.made.monotonic_ns,
                        }, &view::Op::Apply {
                            event: view::Event::Maintenance { origin: name.origin.clone(), active: halted },
                            sequenced: false,
                            sending_wall_ns: None,
                        });
                    }
                    if halted {
                        self.revisions.retain(|key, _| {
                            self.named.get(key).is_none_or(|(origin, _)| origin.as_ref() != name.origin)
                        });
                        market.retire_origin(&name.origin);
                    }
                    each(Observed::Origin { origin: name.origin, halted, made: change.made });
                }
                Change::Lifecycle { slot, kind } => {
                    let name = self.cells.book_name(slot).ok_or_else(|| invalid_change(change, "lifecycle name"))?;
                    let kind = view::encoding::decode_all::<view::LifecycleKind>(&[kind])
                        .map_err(|_| invalid_change(change, "lifecycle kind"))?;
                    let listing = listing_of(&name);
                    hash.update(&book_identity(&mut self.book_ids, run, slot, &name.origin, &listing));
                    each(Observed::Lifecycle { origin: name.origin, listing, kind, made: change.made });
                }
                Change::Ended { slot } => {
                    // First attachment visits all initialized book cells, including
                    // withdrawals in the named prefix.
                    if slot >= prefix { self.changed.remove(&slot); }
                    self.revisions.remove(&slot);
                    let name = self.cells.book_name(slot).ok_or_else(|| invalid_change(change, "ending name"))?;
                    let listing = listing_of(&name);
                    hash.update(&book_identity(&mut self.book_ids, run, slot, &name.origin, &listing));
                    market.retire_ended_listing(&listing);
                    each(Observed::Ended { origin: name.origin, listing, made: change.made });
                }
            }
        }
        self.ordered = ordered;
        Ok(())
    }

    /// Apply each changed book to `market` once, as its cell holds it now. Say how many were held.
    fn apply_changed(&mut self, market: &mut view::Market, prefix: u32, reads: &mut Vec<CellWitness>) -> usize {
        let mut applied = 0;
        // Visit the named prefix at the last gap once, then any new slots
        // published since. Resolve names first to preserve series revisions.
        let changed = std::mem::take(&mut self.changed);
        for slot in (0..prefix).chain(changed.range(prefix..).copied()) {
            let Some((origin, listing)) = self.named(slot) else { continue };
            self.revisions.remove(&slot);
            if !self.cells.read(slot, &mut self.read) {
                continue;
            }
            applied += self.apply_read(market, slot, origin, listing, reads);
        }
        applied
    }

    fn apply_read(&mut self, market: &mut view::Market, slot: u32, origin: Arc<str>,
        listing: Arc<Agreement>, reads: &mut Vec<CellWitness>) -> usize {
        let mut applied = 0;
        reads.push(CellWitness {
            slot, stream_id: self.read.stream_id, epoch: Some(self.read.epoch),
            identity: book_identity(&mut self.book_ids, self.run, slot, &origin, &listing),
            sequence: self.read.seq, receipt: self.read.receipt, monotonic_ns: self.read.monotonic_ns,
            digest: book_digest(&self.read, &mut self.ladders),
        });
        if market.is_retired(&listing) {
            return 0;
        }
        // The cell has already selected among its live sockets. Retaining
        // a superseded socket here would resurrect it on a later close.
        if let Some(old) = market.book(&origin, &listing) {
            if old.stream_id != self.read.stream_id {
                market.retire_subscription(&origin, old.stream_id, &listing, BookExtent::Full, self.read.epoch);
            }
        }
        match crate::liquidity::apply_cell(market, &origin, &listing, &self.read) {
            Ok(()) => {
                let made = Made {
                    receipt: self.read.receipt,
                    stream_id: self.read.stream_id,
                    wall_ns: self.read.wall_ns,
                    monotonic_ns: self.read.monotonic_ns,
                };
                self.revisions.insert(slot, (self.read.seq, made));
                applied += 1;
            }
            // No book the market can hold: the socket closed or retired it, the origin is in
            // maintenance, or its figures are no 64-bit decimal (their exact form is the
            // socket's frame on the tape). Whatever the market held of it goes.
            Err(_) => market.retire_subscription(&origin, self.read.stream_id, &listing, BookExtent::Full, self.read.epoch),
        }
        applied
    }

    /// The origin and listing of the book at `slot`, read once and shared.
    fn named(&mut self, slot: u32) -> Option<(Arc<str>, Arc<Agreement>)> {
        if let Some((origin, listing)) = self.named.get(&slot) {
            return Some((Arc::clone(origin), Arc::clone(listing)));
        }
        let name = self.cells.book_name(slot)?;
        if name.is_origin() {
            return None;
        }
        let listing = Arc::new(listing_of(&name));
        let origin: Arc<str> = Arc::from(name.origin);
        self.named.insert(slot, (Arc::clone(&origin), Arc::clone(&listing)));
        Some((origin, listing))
    }

    /// Hand `each` every whole receipt's run of changes published since the last call, in the
    /// feed's order, and say how many. `Err` with the positions missed where the feed overwrote
    /// changes this reader had not taken: it goes on after them, and every cell it holds is then
    /// to be read again.
    pub fn poll(&mut self, mut each: impl FnMut(Receipt<'_>)) -> Result<usize, Gap> {
        let mut handed = 0;
        while self.changes.next(&mut self.taken)? {
            each(Receipt { run: self.run, changes: &self.taken, cells: &mut self.cells });
            handed += 1;
        }
        Ok(handed)
    }

    /// A complete tick with the name, quantity and unit at this change.
    /// A low-level caller may already have lost a referenced value. The
    /// ordered overlay stages it before the first effect of the receipt.
    pub fn tick(&mut self, taken: &Taken) -> Option<SeriesTick> {
        if !taken.change.has_value() {
            return self.series_tick(taken, None);
        }
        let mut bytes = Vec::new();
        if self.changes.value_image(taken, &mut bytes).is_err() {
            return None;
        }
        self.series_tick(taken, Some(&bytes))
    }

    fn series_tick(&mut self, taken: &Taken, exact: Option<&[u8]>) -> Option<SeriesTick> {
        let Change::Series { slot, value, .. } = taken.change else { return None };
        let quantity = match exact {
            Some(bytes) => {
                let Ok(quantity) = view::encoding::decode_all::<Q>(bytes) else { return None };
                quantity
            }
            None => crate::book_cells::series_quantity(value.units, value.scale, value.flags)?,
        };
        let (name, unit) = match self.series_names.entry(slot) {
            std::collections::hash_map::Entry::Occupied(entry) => entry.into_mut(),
            std::collections::hash_map::Entry::Vacant(entry) => {
                let name = self.cells.series_name(slot)?;
                let Ok(unit) = view::encoding::decode_all::<UnitSpec>(self.cells.series_unit(slot)?) else {
                    return None;
                };
                entry.insert((Arc::new(name), Arc::new(unit)))
            }
        };
        Some(SeriesTick {
            name: Arc::clone(name),
            value: quantity,
            unit: Arc::clone(unit),
            valid_ns: (value.flags & NO_VALID_TIME == 0).then_some(value.valid_ns),
            made: taken.made,
        })
    }

    /// The cells, to read what a change names.
    pub fn cells(&mut self) -> &mut CellsReader {
        &mut self.cells
    }

    /// The book of `listing` from `origin` as its cell holds it now, into `out`: `false` where no
    /// cell holds it.
    pub fn book(&mut self, origin: &str, listing: &Agreement, out: &mut CellRead) -> bool {
        let id = listing.id();
        match self.cells.slot(origin, id.registry(), id.code()) {
            Some(slot) => self.cells.read(slot, out),
            None => false,
        }
    }

    /// That book as a single-listing market, for a reader written against a fold's market
    /// ([`crate::liquidity::cell_read_to_market`]). A reader that keeps a whole market takes it
    /// from [`Markets::overlay`].
    pub fn project(&mut self, origin: &str, listing: &Agreement) -> Result<view::Market, String> {
        let mut out = CellRead::default();
        if !self.book(origin, listing, &mut out) {
            return Err(format!("no cell holds {origin}'s book of {:?}", String::from_utf8_lossy(listing.id().code())));
        }
        crate::liquidity::cell_read_to_market(origin, listing, &out)
    }

    /// The series `party` publishes of `quantity` under `label`, as its cell holds it now, into
    /// `out`: `false` where no cell holds it.
    pub fn series(&mut self, party: (&[u8], &[u8]), quantity: (&[u8], &[u8]), label: &[u8], out: &mut SeriesValue) -> bool {
        match self.cells.series(party, quantity, label) {
            Some(slot) => self.cells.read_series(slot, out),
            None => false,
        }
    }
}

fn invalid_change(taken: &Taken, why: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData,
        format!("invalid {why} at market position {}, receipt {}", taken.position, taken.made.receipt))
}

/// The listing a book's name names.
fn listing_of(name: &BookName) -> Agreement {
    Agreement::of(Scoped::of(&name.registry, &name.code))
}

#[cfg(test)]
mod tests {
    use super::*;
    use exact::name::Scoped;
    use tape::shm::cells::{CellBook, Cells};
    use tape::shm::changes::{Change, Made, Top, Value};

    // The original v4 word stream without any memo or native tuple bytes.
    fn per_word_digest(book: &CellRead) -> [u8; 32] {
        use tape::sha256::Sha256;
        let mut root = Sha256::new();
        root.update(b"semarb:cell:book:v4");
        for word in [book.book_sequence, book.receipt, book.epoch, book.wall_ns,
            book.monotonic_ns, book.stream_id, u64::try_from(book.bids.len()).unwrap(),
            u64::try_from(book.asks.len()).unwrap()] {
            root.update(&word.to_le_bytes());
        }
        root.update(&[book.bid_scales.0, book.bid_scales.1, book.ask_scales.0, book.ask_scales.1, book.flags]);
        for side in [&book.bids, &book.asks] {
            let (head, tail) = side.split_at(side.len() % 128);
            for &(price, quantity) in head {
                root.update(&price.to_le_bytes());
                root.update(&quantity.to_le_bytes());
            }
            for block in tail.as_chunks::<128>().0 {
                let mut leaf = Sha256::new();
                leaf.update(b"semarb:cell:levels:v4");
                for &(price, quantity) in block {
                    leaf.update(&price.to_le_bytes());
                    leaf.update(&quantity.to_le_bytes());
                }
                root.update(&leaf.finalize());
            }
        }
        root.finalize()
    }

    #[test]
    fn recorded_ladder_hash_reuses_only_whole_equal_blocks() {
        let fixture: serde_json::Value = serde_json::from_slice(include_bytes!(
            "../../../rows/evidence/fixtures/deribit/ws_book_snapshot.json"
        )).unwrap();
        let dir = std::env::temp_dir().join(format!("ladder-proof-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let ring = dir.join("publisher.ring");
        let cells = Arc::new(Cells::create(&ring.with_extension("cells"), 1).unwrap());
        let (guards, _) = crate::guards::GuardBook::new();
        let mut socket = crate::book_cells::SocketCells::of(
            cells, codec::declared().unwrap(), guards,
            fixture["origin"].as_str().unwrap(), fixture["channel"].as_str().unwrap(), "", 1,
        ).unwrap();
        let mut reader = Markets::open_oldest(&ring).unwrap();
        socket.frame(&serde_json::to_vec(&fixture["payload"]).unwrap(), 1,
            tape::clock::Stamp { wall_ns: 1, monotonic_ns: 1 });
        let overlay = reader.overlay(&mut view::Market::default(), |_| {}).unwrap();
        let original = overlay.reads[0].digest;
        let mut book = reader.read.clone();
        assert!(book.bids.len() > LEVELS);
        assert_eq!(original, book_digest(&book, &mut reader.ladders));
        assert_eq!(original, per_word_digest(&book));
        assert!(!book.asks.is_empty());
        let lengths = [0, 127, 128, 129, 256, 385];
        let mut varied = book.clone();
        varied.bid_scales = (1, 2);
        varied.ask_scales = (3, 4);
        for bids in lengths {
            varied.bids = book.bids.iter().copied().cycle().take(bids).collect();
            for asks in lengths {
                varied.asks = book.asks.iter().copied().cycle().take(asks).collect();
                let expected = per_word_digest(&varied);
                assert_eq!(expected, book_digest(&varied, &mut reader.ladders));
                assert_eq!(expected, book_digest(&varied, &mut reader.ladders));
            }
        }
        // Force identical cache addresses and changed internal bytes.
        assert_eq!(original, book_digest(&book, &mut reader.ladders));
        let middle = book.bids.len() - LEVELS / 2;
        book.bids[middle].1 += 1;
        let changed = book_digest(&book, &mut reader.ladders);
        assert_ne!(original, changed);
        assert_eq!(changed, book_digest(&book, &mut LadderHashes::default()));
        assert_eq!(changed, per_word_digest(&book));
        assert_eq!(changed, book_digest(&book, &mut reader.ladders));
        book.bids[middle].1 -= 1;
        assert_eq!(original, book_digest(&book, &mut reader.ladders));
        assert_eq!(original, per_word_digest(&book));
        book.bids.remove(0);
        assert_eq!(book_digest(&book, &mut reader.ladders), book_digest(&book, &mut LadderHashes::default()));
        std::fs::remove_dir_all(dir).unwrap();
    }

    /// A reader in another mapping takes each receipt's changes whole, in order, with what each
    /// changed to, reads the books and series they name, and projects a book as a market.
    #[test]
    fn a_reader_takes_each_receipts_changes_whole_and_reads_the_cells_they_name() {
        let ring = std::env::temp_dir().join(format!("semarb-markets-test-{}.ring", std::process::id()));
        let cells = Cells::create(&ring.with_extension("cells"), 5).expect("cells");
        let listing = Agreement::of(Scoped::of(b"kalshi market", b"KXA"));
        let slot = cells.slot("kalshi", listing.id().registry(), listing.id().code()).expect("slot");
        let mut markets = Markets::open_oldest(&ring).expect("open");
        assert_eq!(markets.run(), 5);
        let book = CellBook {
            book_sequence: 3,
            receipt: 40,
            epoch: 1,
            wall_ns: 40_000,
            monotonic_ns: 40,
            stream_id: 9,
            bid_scales: (2, 0),
            ask_scales: (2, 0),
            flags: 0,
            bids: &[(48, 10), (47, 5)],
            asks: &[(50, 7)],
        };
        let cell_seq = cells.write(slot, &book).expect("write");
        let made = Made { receipt: 40, stream_id: 9, wall_ns: 40_000, monotonic_ns: 40 };
        let top = Top { epoch: 0, held: true, bid: None, ask: None };
        cells.changes().publish(made, &[Change::Book { slot, cell_seq, top }]).expect("publish");
        let ratio = exact::unit::UnitSpec::of(exact::unit::Dimension::Ratio, exact::unit::Denominator::One, exact::num::PosQ::one());
        let mut held = Vec::new();
        view::encoding::Encoded::encode(&ratio, &mut held);
        let brti = cells.series((b"party", b"cf benchmarks"), (b"quantity", b"BRTI"), b"BRTI", &held).expect("series");
        let series = SeriesValue { value: 10_123_456, scale: 2, flags: 0, valid_ns: 7, receipt: 41, wall_ns: 41_000, monotonic_ns: 41, stream_id: 9, seq: 0 };
        let series_seq = cells.write_series(brti, &series);
        let value = Value { units: series.value, scale: series.scale, flags: series.flags, valid_ns: series.valid_ns };
        cells.changes().publish(Made { receipt: 41, ..made }, &[Change::Series { slot: brti, cell_seq: series_seq, value }]).expect("publish");
        let mut seen = Vec::new();
        let handed = markets
            .poll(|receipt| {
                assert_eq!(receipt.run, 5);
                let mut out = CellRead::default();
                for taken in receipt.changes {
                    if let Change::Book { slot, .. } = taken.change {
                        assert!(receipt.cells.read(slot, &mut out), "the book a change names");
                        assert_eq!(out.bids, vec![(48, 10), (47, 5)]);
                    }
                }
                seen.push((receipt.changes[0].made.receipt, receipt.changes.len()));
            })
            .expect("no gap");
        assert_eq!((handed, seen), (2, vec![(40, 1), (41, 1)]));
        // The series change read back as a tick: its name, its exact value, its time.
        let mut oldest = Markets::open_oldest(&ring).expect("open again");
        let mut ticks = Vec::new();
        let mut runs: Vec<Vec<Taken>> = Vec::new();
        oldest.poll(|receipt| runs.push(receipt.changes.to_vec())).expect("no gap");
        for taken in runs.iter().flatten() {
            if let Some(tick) = oldest.tick(taken) {
                ticks.push(tick);
            }
        }
        assert_eq!(ticks.len(), 1, "one series change");
        assert_eq!(ticks[0].name.label, b"BRTI".to_vec());
        assert!(ticks[0].value == view::q_at(10_123_456, 2) && ticks[0].valid_ns == Some(7) && ticks[0].made.receipt == 41);
        // Its unit is the one its writer stated, at scale one: the value is the quantity.
        assert!(*ticks[0].unit == ratio && ticks[0].unit.quantity(&ticks[0].value) == ticks[0].value);
        let mut next = runs[1][0];
        next.made.receipt = 42;
        let Change::Series { value, .. } = &mut next.change else { panic!("second receipt is a series") };
        value.units += 1;
        let later = oldest.tick(&next).expect("second value");
        assert!(Arc::ptr_eq(&ticks[0].name, &later.name) && Arc::ptr_eq(&ticks[0].unit, &later.unit));
        assert!(later.value == view::q_at(10_123_457, 2) && later.made.receipt == 42);
        if let Change::Series { value, .. } = &mut next.change {
            value.flags |= NOT_INTEGER;
        }
        assert!(oldest.tick(&next).is_none(), "a cached unit cannot make an invalid value valid");
        assert_eq!(markets.poll(|_| {}), Ok(0), "nothing more");
        let market = markets.project("kalshi", &listing).expect("the book as a market");
        let projected = market.cell_of("kalshi", &listing).and_then(|cell| cell.book.as_ref()).expect("a book");
        assert_eq!(projected.bids.len(), 2);
        let mut out = SeriesValue::default();
        assert!(markets.series((b"party", b"cf benchmarks"), (b"quantity", b"BRTI"), b"BRTI", &mut out));
        assert_eq!(out.value, 10_123_456);
        assert!(markets.project("kalshi", &Agreement::of(Scoped::of(b"kalshi market", b"NONE"))).is_err());
        drop(cells);
        for path in [ring.with_extension("cells"), ring.with_extension("changes")] {
            let _ = std::fs::remove_file(path);
        }
        for kind in ['d', 'n', 'l'] {
            let _ = std::fs::remove_file(format!("{}.{kind}0", ring.with_extension("cells").display()));
        }
    }

    /// The book of `listing` from `origin` in `market`, and the same cell's book as one snapshot
    /// projects it: the overlay holds the cell's latest book, built as the fold builds it.
    fn same_book(market: &view::Market, markets: &mut Markets, origin: &str, listing: &Agreement) -> bool {
        let projected = markets.project(origin, listing).expect("the cell's book");
        let (held, cell) = (market.book(origin, listing), projected.book(origin, listing));
        held.is_some() && held.map(|book| (&book.bids, &book.asks, book.cut)) == cell.map(|book| (&book.bids, &book.asks, book.cut))
    }

    fn kind(observed: &Observed) -> String {
        match observed {
            Observed::Book { listing, .. } => format!("book {}", String::from_utf8_lossy(listing.id().code())),
            Observed::Series(tick) => format!("series {}", String::from_utf8_lossy(&tick.name.label)),
            Observed::Print { origin, .. } => format!("print {origin}"),
            Observed::Origin { origin, halted, .. } => format!("origin {origin} {halted}"),
            Observed::Ended { listing, .. } => format!("ended {}", String::from_utf8_lossy(listing.id().code())),
            Observed::Lifecycle { listing, .. } => format!("lifecycle {}", String::from_utf8_lossy(listing.id().code())),
            Observed::Discontinuity { run, from, .. } => format!("discontinuity {run} {from}"),
        }
    }

    /// A live reader keeps no journal. When the feed overwrites changes it had not taken, its next
    /// overlay states exactly the positions it missed, goes on from the newest change and holds
    /// every book as its cell does now: no error, and nothing read from disk.
    #[test]
    fn a_lapped_live_reader_states_its_gap_and_reads_the_cells_as_they_are() {
        let ring = std::env::temp_dir().join(format!("semarb-lapped-test-{}.ring", std::process::id()));
        let cells = Cells::with_change_capacity(&ring.with_extension("cells"), 3, 4).expect("cells");
        let a = Agreement::of(Scoped::of(b"kalshi market", b"KXA"));
        let slot = cells.slot("kalshi", a.id().registry(), a.id().code()).expect("slot");
        let publish = |receipt: u64, bid: i64| {
            let bids = [(bid, 10)];
            let image = CellBook {
                book_sequence: receipt, receipt, epoch: 1, wall_ns: receipt * 1_000, monotonic_ns: receipt,
                stream_id: 9, bid_scales: (2, 0), ask_scales: (2, 0), flags: 0, bids: &bids, asks: &[(90, 1)],
            };
            let made = Made { receipt, stream_id: 9, wall_ns: receipt * 1_000, monotonic_ns: receipt };
            let seq = cells.write(slot, &image).expect("write");
            cells.changes().publish_book(made, slot, seq, &image).expect("publish");
        };
        let gaps = |live: &mut Markets, market: &mut view::Market| {
            let mut stated = Vec::new();
            let done = live.overlay(market, |observed| {
                if let Observed::Discontinuity { from, to, .. } = observed {
                    stated.push((from, to));
                }
            }).expect("a live reader goes on");
            (done.reread, stated)
        };
        publish(10, 40);
        let mut live = Markets::open(&ring).expect("open");
        let mut market = view::Market::default();
        gaps(&mut live, &mut market);
        // Taken in order while the feed still holds them: no discontinuity.
        publish(11, 41);
        assert_eq!(gaps(&mut live, &mut market), (false, Vec::new()));
        let covered = live.position();
        // Lap the four-entry feed several times over.
        for (receipt, bid) in (12..40).zip(42..) {
            publish(receipt, bid);
        }
        let head = Markets::open(&ring).expect("head").position();
        assert!(head > covered + 4);
        assert_eq!(gaps(&mut live, &mut market), (true, vec![(covered, head)]));
        assert_eq!(live.position(), head);
        assert!(same_book(&market, &mut live, "kalshi", &a));
        // From the head on it takes changes in order again.
        publish(40, 70);
        assert_eq!(gaps(&mut live, &mut market), (false, Vec::new()));
        assert!(same_book(&market, &mut live, "kalshi", &a));
        // Lapped in the middle of an overlay, after it took one publication: the
        // publication taken stays recorded as taken, the gap starts at the first
        // one it did not take, and the books are the cells' as they are now.
        let before = live.position();
        publish(41, 71);
        publish(42, 72);
        let mut stated = Vec::new();
        let mut lapped = false;
        let done = live.overlay(&mut market, |observed| {
            if let Observed::Discontinuity { from, to, .. } = observed {
                stated.push((from, to));
            } else if !lapped && matches!(observed, Observed::Book { .. }) {
                lapped = true;
                for (receipt, bid) in (43..60).zip(73..) {
                    publish(receipt, bid);
                }
            }
        }).expect("a live reader lapped mid-overlay goes on");
        let head = live.position();
        assert!(lapped && done.reread);
        assert_eq!(done.runs, [PublicationRun(41, 9, 1)]);
        assert!(done.change_digest.is_some());
        assert_eq!(stated, vec![(before + 1, head)]);
        assert_eq!(head, Markets::open(&ring).expect("head").position());
        assert!(same_book(&market, &mut live, "kalshi", &a));
        assert_eq!(gaps(&mut live, &mut market), (false, Vec::new()));
        drop(cells);
        let _ = std::fs::remove_file(ring.with_extension("cells"));
        let _ = std::fs::remove_file(ring.with_extension("changes"));
    }

    /// A consumer that already covers part of a run attaches to the live cells and is told exactly
    /// what it missed: nothing when no change was published since its position, the changes
    /// after it otherwise. Another run's position, or one past the newest change, is refused.
    #[test]
    fn an_attachment_after_a_covered_position_states_only_what_it_missed() {
        let ring = std::env::temp_dir().join(format!("semarb-after-test-{}.ring", std::process::id()));
        let cells = Cells::create(&ring.with_extension("cells"), 3).expect("cells");
        let a = Agreement::of(Scoped::of(b"kalshi market", b"KXA"));
        let slot = cells.slot("kalshi", a.id().registry(), a.id().code()).expect("slot");
        let publish = |receipt: u64, bid: i64| {
            let bids = [(bid, 10)];
            let image = CellBook {
                book_sequence: receipt, receipt, epoch: 1, wall_ns: receipt * 1_000, monotonic_ns: receipt,
                stream_id: 9, bid_scales: (2, 0), ask_scales: (2, 0), flags: 0, bids: &bids, asks: &[(60, 1)],
            };
            let made = Made { receipt, stream_id: 9, wall_ns: receipt * 1_000, monotonic_ns: receipt };
            let seq = cells.write(slot, &image).expect("write");
            cells.changes().publish_book(made, slot, seq, &image).expect("publish");
        };
        let gap = |markets: &mut Markets| {
            let mut stated = Vec::new();
            markets.overlay(&mut view::Market::default(), |observed| {
                if let Observed::Discontinuity { from, to, .. } = observed {
                    stated.push((from, to));
                }
            }).expect("overlay");
            stated
        };
        publish(10, 48);
        let live = Markets::open(&ring).expect("open");
        let (run, covered) = (live.run(), live.position());
        assert!(covered > 0);
        // Nothing was published since the covered position: an empty discontinuity.
        let mut attached = Markets::open_after(&ring, run, covered).expect("attach");
        assert_eq!(gap(&mut attached), vec![(covered, covered)]);
        // Changes after it: exactly those are stated as missed, never the run's whole prefix.
        publish(11, 49);
        let mut behind = Markets::open_after(&ring, run, covered).expect("attach behind");
        let head = behind.position();
        assert!(head > covered);
        assert_eq!(gap(&mut behind), vec![(covered, head)]);
        // Without a covered position the whole prefix is stated, as before.
        assert_eq!(gap(&mut Markets::open(&ring).expect("open")), vec![(0, head)]);
        // Adversarial: another run's position, or one past the newest change.
        assert!(Markets::open_after(&ring, run ^ 1, covered).is_err());
        assert!(Markets::open_after(&ring, run, head + 1).is_err());
        drop(cells);
        let _ = std::fs::remove_file(ring.with_extension("cells"));
        let _ = std::fs::remove_file(ring.with_extension("changes"));
    }

    /// A reader's first overlay of a run reads every book its cells hold. A later one hands over
    /// every change but a book's in the feed's order, and applies each changed book once, at its
    /// latest: an origin's maintenance takes its books away, a listing's end takes its book away
    /// for good. A new run of capture is opened anew, said, and read whole.
    #[test]
    fn an_overlay_keeps_a_market_as_the_cells_hold_it_and_hands_over_every_other_change_in_order() {
        let ring = std::env::temp_dir().join(format!("semarb-overlay-test-{}.ring", std::process::id()));
        let cells = Cells::create(&ring.with_extension("cells"), 5).expect("cells");
        let (a, b) = (Agreement::of(Scoped::of(b"kalshi market", b"KXA")), Agreement::of(Scoped::of(b"kalshi market", b"KXB")));
        let c = Agreement::of(Scoped::of(b"polymarket-us market", b"PMC"));
        let slot = |origin: &str, listing: &Agreement| cells.slot(origin, listing.id().registry(), listing.id().code()).expect("slot");
        let (sa, sb, sc) = (slot("kalshi", &a), slot("kalshi", &b), slot("polymarket-us", &c));
        let book = |receipt: u64, bids: &'static [(i64, i64)], asks: &'static [(i64, i64)]| CellBook {
            book_sequence: receipt,
            receipt,
            epoch: 1,
            wall_ns: receipt * 1_000,
            monotonic_ns: receipt,
            stream_id: 9,
            bid_scales: (2, 0),
            ask_scales: (2, 0),
            flags: 0,
            bids,
            asks,
        };
        let made = |receipt: u64| Made { receipt, stream_id: 9, wall_ns: receipt * 1_000, monotonic_ns: receipt };
        let publish = |slot, image: CellBook<'_>| {
            let seq = cells.write(slot, &image).expect("write");
            cells.changes().publish_book(made(image.receipt), slot, seq, &image).expect("publish");
        };
        // Written before the reader opens: the first overlay reads them from the cells.
        cells.write(sa, &book(10, &[(48, 10)], &[(50, 7)])).expect("write");
        cells.write(sb, &book(11, &[(30, 1)], &[(35, 2)])).expect("write");
        let mut markets = Markets::open(&ring).expect("open");
        let mut market = view::Market::default();
        let mut seen = Vec::new();
        let done = markets.overlay(&mut market, |observed| seen.push(kind(&observed))).expect("overlay");
        assert_eq!((done.reread, done.books, done.runs.len()), (true, 2, 0));
        let first = done.reads.iter().find(|r| r.slot == sa).unwrap().clone();
        assert_eq!((first.sequence, first.receipt), (2, 10));
        assert_eq!(markets.revision(sa), Some((2, made(10))));
        assert_eq!(markets.revision(sb), Some((2, made(11))));
        assert_eq!(seen, vec!["discontinuity 5 0".to_owned()]);
        assert!(same_book(&market, &mut markets, "kalshi", &a) && same_book(&market, &mut markets, "kalshi", &b));
        let before = markets.checkpoint().expect("paired market cursor");
        let mut after_restart = market.clone();

        // A changes twice and is applied once, at its latest; a series' value and an origin's
        // maintenance are handed over in order; the halted origin's book is not held.
        for (receipt, bids) in [(12, &[(49, 3)][..]), (13, &[(49, 4)][..])] {
            publish(sa, book(receipt, bids, &[(51, 1)]));
        }
        let mut held = Vec::new();
        view::encoding::Encoded::encode(&exact::unit::UnitSpec::of(exact::unit::Dimension::Ratio, exact::unit::Denominator::One, exact::num::PosQ::one()), &mut held);
        let brti = cells.series((b"party", b"cf benchmarks"), (b"cf benchmarks", b"BRTI"), b"BRTI", &held).expect("series");
        let value = SeriesValue { value: 10_123_456, scale: 2, flags: 0, valid_ns: 7, receipt: 14, wall_ns: 14_000, monotonic_ns: 14, stream_id: 9, seq: 0 };
        let cell_seq = cells.write_series(brti, &value);
        let stated = Value { units: value.value, scale: value.scale, flags: value.flags, valid_ns: value.valid_ns };
        cells.changes().publish(made(14), &[Change::Series { slot: brti, cell_seq, value: stated }]).expect("publish");
        assert_eq!(markets.revision(sa), Some((2, made(10))), "the issued view still owns its price");
        let series_seq = cell_seq;
        publish(sc, book(15, &[(60, 5)], &[(62, 5)]));
        let (pmus, cell_seq) = cells.origin("polymarket-us", 1, true).expect("origin");
        cells.changes().publish(made(16), &[Change::Origin { slot: pmus, cell_seq, halted: true }]).expect("publish");
        seen.clear();
        let done = markets.overlay(&mut market, |observed| seen.push(kind(&observed))).expect("overlay");
        assert_eq!((done.reread, done.books, done.runs.len()), (false, 1, 5));
        let mut attached = Markets::resume(&ring, before).expect("resume at first unseen run");
        assert_eq!(attached.revision(sa), Some((2, made(10))), "pin the prior read even when the writer moved");
        let mut resumed = Vec::new();
        let suffix = attached.overlay(&mut after_restart, |event| resumed.push(kind(&event))).unwrap();
        assert!(!suffix.reread);
        assert_eq!(suffix.runs, done.runs);
        assert_eq!(suffix.reads, done.reads);
        assert_eq!(resumed, seen);
        assert_eq!(attached.revisions, markets.revisions);
        let encoded = |state: &view::Market| {
            let mut bytes = Vec::new();
            view::encoding::Encoded::encode(state, &mut bytes);
            bytes
        };
        assert_eq!(encoded(&market), encoded(&after_restart));
        let latest = done.reads.iter().find(|r| r.slot == sa).unwrap();
        assert_eq!((latest.sequence, latest.receipt), (6, 13));
        assert_eq!(first.identity, latest.identity);
        assert_ne!(first.digest, latest.digest);
        assert_eq!(markets.revision(sa), Some((6, made(13))));
        assert_eq!(markets.revision(brti), Some((series_seq, made(14))));
        assert_eq!(markets.revision(sc), None);
        assert_eq!(
            seen,
            ["book KXA", "book KXA", "series BRTI", "book PMC", "origin polymarket-us true"].map(str::to_owned).to_vec(),
            "every change in the feed's order, each book's as it came"
        );
        assert!(same_book(&market, &mut markets, "kalshi", &a), "A at its latest");
        assert!(market.book("kalshi", &a).is_some_and(|held| held.cut == 13));
        assert!(market.book("polymarket-us", &c).is_none(), "a book of an origin in maintenance is held");

        // B ends: its book goes, and a frame of it after changes nothing.
        for ended in cells.end_listing(b"kalshi market", b"KXB") {
            cells.changes().publish(made(17), &[Change::Ended { slot: ended }]).expect("publish");
        }
        publish(sb, book(18, &[(31, 1)], &[(36, 2)]));
        seen.clear();
        let done = markets.overlay(&mut market, |observed| seen.push(kind(&observed))).expect("overlay");
        assert_eq!(seen, ["ended KXB", "book KXB"].map(str::to_owned).to_vec());
        assert_eq!(done.books, 0);
        assert!(market.book("kalshi", &b).is_none() && market.is_retired(&b));
        assert_eq!(markets.revision(sb), None);
        assert_eq!(markets.overlay(&mut market, |_| {}).expect("overlay"), Overlaid::default(), "nothing more");

        // Replay four consecutive BRTI prints through a two-entry ring. The
        // fourth arrives during recovery, overwriting the next unread tick.
        let writer = tape::shm::changes::ChangesWriter::create(&ring.with_extension("changes"), 2, 5).unwrap();
        let tape = ring.with_extension("tape");
        writer.record(&tape, |e| panic!("{e}")).unwrap();
        let mut markets = Markets::ordered(&ring, &tape, 0).unwrap();
        let mut unattached = Markets::open(&ring).unwrap();
        let mut comparison = view::Market::default();
        markets.overlay(&mut comparison, |_| {}).unwrap();
        let cursor = markets.checkpoint().unwrap();
        let expected = std::cell::RefCell::new(Vec::new());
        let csv = include_str!("../../../rows/evidence/fixtures/kalshi/cfbenchmarks_brti_0436Z.csv");
        let mut ticks = csv.lines().filter(|line| line.as_bytes().first().is_some_and(u8::is_ascii_digit));
        let mut publish = |receipt| {
            let mut row = ticks.next().unwrap().split(',');
            let valid_ns = row.next().unwrap().parse::<u64>().unwrap() * 1_000_000;
            let units = row.next().unwrap().replace('.', "").parse().unwrap();
            let stamp = made(receipt);
            let state = SeriesValue {
                receipt, value: units, valid_ns,
                wall_ns: stamp.wall_ns, monotonic_ns: stamp.monotonic_ns,
                ..value
            };
            let cell_seq = cells.write_series(brti, &state);
            let value = Value { units, valid_ns, ..stated };
            writer.publish(stamp, &[Change::Series { slot: brti, cell_seq, value }]).unwrap();
            writer.checkpoint_history().unwrap();
            expected.borrow_mut().push((receipt, valid_ns, units));
            cell_seq
        };
        publish(19);
        publish(20);
        let retained = publish(21);
        let mut restarted = Markets::resume_recorded(&ring, &tape, cursor).unwrap();
        let mut seen_ticks = Vec::new();
        let mut latest = 0;
        let done = markets.overlay(&mut market, |observed| {
            let Observed::Series(tick) = observed else { panic!("spurious gap or change") };
            if tick.made.receipt == 19 {
                latest = publish(22);
            }
            seen_ticks.push(tick);
        }).unwrap();
        assert_eq!(done.repaired, 2);
        assert_eq!(done.runs, [PublicationRun(19, 9, 1), PublicationRun(20, 9, 1), PublicationRun(21, 9, 1)]);
        assert_eq!(markets.revision(brti), Some((retained, made(21))));
        assert!(same_book(&market, &mut markets, "kalshi", &a));
        assert!(market.is_retired(&b) && market.book("kalshi", &b).is_none());
        markets.overlay(&mut market, |change| {
            let Observed::Series(tick) = change else { panic!("expected a tick") };
            seen_ticks.push(tick);
        }).unwrap();
        assert_eq!(markets.revision(brti), Some((latest, made(22))));
        let mut restored = Vec::new();
        let after = restarted.overlay(&mut comparison, |change| {
            let Observed::Series(tick) = change else { panic!("unexpected reset") };
            restored.push(tick);
        }).unwrap();
        assert_eq!(after.repaired, 2);
        assert!(seen_ticks == restored);
        assert_eq!(seen_ticks.len(), 4);

        // The replay and the writer encountered different names first.
        // A later live tick cannot replace the exact revision at rejoin.
        let replay_ring = tape.join("replayed.ring");
        let replay_cells = Cells::with_change_capacity(&replay_ring.with_extension("cells"), 5, 8).unwrap();
        let series_slot = |writer: &Cells, unit: &[u8]| writer.series(
            (b"party", b"cf benchmarks"), (b"cf benchmarks", b"BRTI"), b"BRTI", unit,
        ).unwrap();
        let local = series_slot(&replay_cells, &held);
        assert_ne!(brti, local);
        // The first live example preceded the exported interval.
        replay_cells.write_series(local, &value);
        for &(receipt, valid_ns, units) in expected.borrow().iter().take(3) {
            let stamp = made(receipt);
            let cell_seq = replay_cells.write_series(local, &SeriesValue {
                receipt, value: units, valid_ns, wall_ns: stamp.wall_ns, monotonic_ns: stamp.monotonic_ns, ..value
            });
            replay_cells.changes().publish(stamp, &[Change::Series { slot: local, cell_seq,
                value: Value { units, valid_ns, ..stated } }]).unwrap();
        }
        let mut replayed = Markets::ordered(&replay_ring, &tape, 0).unwrap();
        let mut replayed_view = view::Market::default();
        let mut recovered_ticks = Vec::new();
        replayed.overlay(&mut replayed_view, |observed| {
            if let Observed::Series(tick) = observed { recovered_ticks.push(tick) }
        }).unwrap();
        let mut live = replayed.rejoin(&ring, &tape).unwrap();
        assert_eq!(live.position(), 3);
        assert_eq!(live.revision(brti), Some((retained, made(21))));
        assert_eq!(live.revision(local), None);
        let tail = live.overlay(&mut replayed_view, |observed| {
            let Observed::Series(tick) = observed else { panic!("spurious reset on rejoin") };
            recovered_ticks.push(tick);
        }).unwrap();
        assert_eq!(tail.runs, [PublicationRun(22, 9, 1)]);
        assert!(recovered_ticks == seen_ticks);
        let other = tape.join("wrong.ring");
        let changed = Cells::with_change_capacity(&other.with_extension("cells"), 5, 8).unwrap();
        assert!(replayed.rejoin(&other, &tape).is_err());
        let mut different = held.clone();
        different.push(0);
        series_slot(&changed, &different);
        assert!(matches!(replayed.rejoin(&other, &tape), Err(VisitError::Rejected(reason))
            if reason == format!("changed unit at replay slot {local}")));
        drop(changed);
        let _replacement = Cells::with_change_capacity(&other.with_extension("cells"), 6, 8).unwrap();
        assert!(replayed.rejoin(&other, &tape).is_err());
        for (tick, &(receipt, valid_ns, units)) in seen_ticks.iter().zip(expected.borrow().iter()) {
            assert_eq!(tick.made, made(receipt));
            assert_eq!(tick.valid_ns, Some(valid_ns));
            let entry = Taken {
                made: tick.made, change: Change::Series { slot: brti,
                    cell_seq: 0, value: Value { units, valid_ns, ..stated } },
                position: 0, image: None,
            };
            assert!(markets.tick(&entry).as_ref() == Some(tick));
        }
        // A live reader keeps no journal: it states the overwritten changes as
        // missed, goes on from the newest one and reads every cell, never the archive.
        let mut missed = Vec::new();
        let snapped = unattached.overlay(&mut view::Market::default(), |observed| {
            if let Observed::Discontinuity { from, to, .. } = observed {
                missed.push((from, to));
            }
        }).expect("a lapped live reader goes on");
        let head = unattached.position();
        assert!(snapped.reread && head > 0);
        assert_eq!(missed.last(), Some(&(0, head)));

        // Overwrite the publication during the consumer callback, as
        // happens when the writer laps a busy pricing reader.
        publish(23);
        let accepted = markets.overlay(&mut market, |observed| {
            if let Observed::Series(tick) = observed {
                assert_eq!(tick.made, made(23));
                publish(24);
                publish(25);
            }
        }).unwrap();
        assert_eq!(accepted.runs, [PublicationRun(23, 9, 1)]);
        let following = markets.overlay(&mut market, |_| {}).unwrap();
        assert_eq!(following.runs, [PublicationRun(24, 9, 1), PublicationRun(25, 9, 1)]);
        let mut copied = SeriesValue::default();
        let witness = markets.read_series(brti, &mut copied).unwrap().unwrap();
        assert_eq!(witness.receipt, 25);
        assert_eq!(witness.sequence, copied.seq);
        assert_eq!(witness.digest, series_digest(&copied));
        copied.valid_ns += 1;
        assert_ne!(witness.digest, series_digest(&copied));

        // A previous run's archive cannot be applied to a new mapping.
        drop(writer);
        let mut markets = Markets::open(&ring).unwrap();
        drop(cells);
        let cells = Cells::create(&ring.with_extension("cells"), 6).expect("a new run's cells");
        let slot = cells.slot("kalshi", a.id().registry(), a.id().code()).expect("slot");
        assert!(restarted.overlay(&mut comparison, |_| {}).is_err());
        std::fs::remove_dir_all(tape).unwrap();
        cells.write(slot, &book(3, &[(20, 1)], &[(25, 1)])).expect("write");
        seen.clear();
        let done = markets.overlay(&mut market, |observed| seen.push(kind(&observed))).expect("overlay");
        assert_eq!((markets.run(), done.reread, done.books), (6, true, 1));
        assert_ne!(done.reads[0].identity, first.identity);
        let mut replacement = CellRead::default();
        assert!(markets.book("kalshi", &a, &mut replacement));
        assert_eq!(done.reads[0].digest, book_digest(&replacement, &mut LadderHashes::default()));
        replacement.asks[0].1 += 1;
        assert_ne!(done.reads[0].digest, book_digest(&replacement, &mut LadderHashes::default()));
        assert_eq!(markets.revision(brti), None);
        assert_eq!(markets.revision(slot), Some((2, made(3))));
        assert_eq!(seen, vec!["discontinuity 6 0".to_owned()]);
        assert!(same_book(&market, &mut markets, "kalshi", &a), "A as the new run's cell holds it");
        assert!(market.book("kalshi", &b).is_none());
        drop(cells);
        for path in [ring.with_extension("cells"), ring.with_extension("changes")] {
            let _ = std::fs::remove_file(path);
        }
        for kind in ['d', 'n', 'l'] {
            let _ = std::fs::remove_file(format!("{}.{kind}0", ring.with_extension("cells").display()));
        }
    }
}

#[cfg(test)]
mod recorded;
#[cfg(test)]
mod replay_visibility;
