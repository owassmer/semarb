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
use tape::shm::cells::{BookName, CellRead, CellsReader, SeriesName, SeriesValue, NOT_INTEGER, NO_VALID_TIME};
use tape::shm::changes::{Change, ChangesReader, Gap, Made, Print, Taken, Top, VisitError};

/// The market of one capture run, read beside its ring.
pub struct Markets {
    ring: PathBuf,
    cells: CellsReader,
    changes: ChangesReader,
    run: u64,
    taken: Vec<Taken>,
    /// Whether [`Markets::overlay`] has read every cell into its market since this run's files
    /// were opened or the feed last gapped.
    whole: bool,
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

/// A change of the market as [`Markets::overlay`] hands it over before it
/// applies the books: in the feed's order, each with the receipt and both stamps that made it.
#[derive(Clone)]
pub enum Observed {
    /// A book's cell changed, to the top of book `top` (held, best bid, best ask) as the writer
    /// stated it with the change: every change in order, the book at each receipt's time, before
    /// the overlay applies each book once at its latest.
    Book { slot: u32, origin: Arc<str>, listing: Arc<Agreement>, top: Top, made: Made },
    /// A series' new value, as its cell holds it: the quantity in the series' declared unit.
    Series(SeriesTick),
    /// A trade print on `listing`'s book.
    Print { origin: String, listing: Agreement, print: Print, made: Made },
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
    /// overlay of a run, from 0). What they changed is unknown, so a history kept from the feed (a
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

impl LadderHashes {
    fn append(&mut self, root: &mut tape::sha256::Sha256, side: &[Level]) {
        use std::hash::{DefaultHasher, Hash, Hasher};
        let (head, blocks) = side.as_rchunks::<LEVELS>();
        for &(price, quantity) in head {
            root.update(&price.to_le_bytes());
            root.update(&quantity.to_le_bytes());
        }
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
            for &(price, quantity) in block {
                leaf.update(&price.to_le_bytes());
                leaf.update(&quantity.to_le_bytes());
            }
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
        let mut source = Self::open(ring).map_err(|e| VisitError::Rejected(e.to_string()))?;
        source.changes.seek(cursor.run, cursor.end)?;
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
        source.changes.seek(cursor.run, cursor.end)?;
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
            whole: false,
            changed: BTreeSet::new(),
            read: CellRead::default(),
            ladders: LadderHashes::default(),
            revisions: HashMap::new(),
            named: HashMap::new(),
            series_names: HashMap::new(),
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
        let name = self.cells.series_name(slot).ok_or("series lacks its descriptor")?;
        let unit = self.cells.series_unit(slot).ok_or("series lacks its unit")?;
        let identity = descriptor(self.run, &[b"series", &name.party.0, &name.party.1,
            &name.quantity.0, &name.quantity.1, &name.label, unit]);
        Ok(Some(CellWitness {
            slot, stream_id: out.stream_id, epoch: None, identity,
            sequence: out.seq, receipt: out.receipt, monotonic_ns: out.monotonic_ns,
            digest: series_digest(out),
        }))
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
        let mut done = Overlaid::default();
        let mut prefix = 0;
        if !self.cells.current() {
            let ring = self.ring.clone();
            *self = Self::open_oldest(&ring)?;
        }
        if !self.whole {
            each(Observed::Discontinuity { run: self.run, from: 0, to: self.changes.position() });
            prefix = self.invalidate(market, false);
            done.reread = true;
        }
        let bound = self.changes.reserved();
        while self.changes.position() < bound {
            let from = self.changes.position();
            match self.changes.next(&mut self.taken) {
                Ok(true) => {
                    let made = self.taken.first().ok_or_else(|| {
                        io::Error::new(io::ErrorKind::InvalidData, "empty market publication")
                    })?.made;
                    done.runs.push(PublicationRun(
                        made.receipt,
                        made.stream_id,
                        self.changes.position() - from,
                    ));
                    self.take(market, &mut each);
                }
                Ok(false) => break,
                Err(gap) => {
                    each(Observed::Discontinuity { run: self.run, from: gap.from, to: gap.to });
                    prefix = self.invalidate(market, done.reread);
                    done.reread = true;
                }
            }
        }
        done.books = self.apply_changed(market, prefix, &mut done.reads);
        if !self.cells.current() {
            return Err(io::Error::new(io::ErrorKind::Interrupted, "capture restarted during overlay"));
        }
        Ok(done)
    }

    /// Books enter the market only after the batch. The first gap retires the
    /// prior image. Each later gap invalidates just the intervening changes.
    fn invalidate(&mut self, market: &mut view::Market, retired: bool) -> u32 {
        if !retired {
            let _ = market.retire_all();
        }
        self.changed.clear();
        self.revisions.clear();
        self.whole = true;
        self.cells.named()
    }

    /// One receipt's changes: a book's is kept to apply at its latest, every other is applied
    /// and handed to `each`.
    fn take(&mut self, market: &mut view::Market, each: &mut impl FnMut(Observed)) {
        let taken = std::mem::take(&mut self.taken);
        for change in &taken {
            match change.change {
                Change::Book { slot, top, .. } => {
                    self.changed.insert(slot);
                    if let Some((origin, listing)) = self.named(slot) {
                        each(Observed::Book { slot, origin, listing, top, made: change.made });
                    }
                }
                Change::Series { slot, cell_seq, .. } => {
                    if let Some(tick) = self.tick(change) {
                        self.revisions.insert(slot, (cell_seq, tick.made));
                        each(Observed::Series(tick));
                    } else {
                        self.revisions.remove(&slot);
                    }
                }
                Change::Print { slot, print } => {
                    market.print();
                    if let Some(name) = self.cells.book_name(slot) {
                        let listing = listing_of(&name);
                        each(Observed::Print { origin: name.origin, listing, print, made: change.made });
                    }
                }
                Change::Origin { slot, halted, .. } => {
                    if let Some(name) = self.cells.book_name(slot) {
                        if halted {
                            self.revisions.retain(|key, _| {
                                self.named.get(key).is_none_or(|(origin, _)| origin.as_ref() != name.origin)
                            });
                            market.retire_origin(&name.origin);
                        }
                        each(Observed::Origin { origin: name.origin, halted, made: change.made });
                    }
                }
                Change::Lifecycle { slot, kind } => {
                    // The tag of a kind this build's writer wrote; no other is written.
                    if let (Some(name), Ok(kind)) = (self.cells.book_name(slot), view::encoding::decode_all::<view::LifecycleKind>(&[kind])) {
                        let listing = listing_of(&name);
                        each(Observed::Lifecycle { origin: name.origin, listing, kind, made: change.made });
                    }
                }
                Change::Ended { slot } => {
                    self.changed.remove(&slot);
                    self.revisions.remove(&slot);
                    if let Some(name) = self.cells.book_name(slot) {
                        let listing = listing_of(&name);
                        market.retire_ended_listing(&listing);
                        each(Observed::Ended { origin: name.origin, listing, made: change.made });
                    }
                }
            }
        }
        self.taken = taken;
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
            reads.push(CellWitness {
                slot, stream_id: self.read.stream_id, epoch: Some(self.read.epoch), identity: descriptor(self.run,
                    &[b"book", origin.as_bytes(), listing.id().registry(), listing.id().code()]),
                sequence: self.read.seq, receipt: self.read.receipt, monotonic_ns: self.read.monotonic_ns,
                digest: book_digest(&self.read, &mut self.ladders),
            });
            if market.is_retired(&listing) {
                continue;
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

    /// The series value a change wrote, by its series' name, with its unit: `None` for a change of
    /// no series, for a value no 64-bit decimal holds, which the change flags ([`NOT_INTEGER`]) and
    /// whose exact figure is its socket's frame on the tape, and for a series whose writer stated
    /// no unit it can read.
    pub fn tick(&mut self, taken: &Taken) -> Option<SeriesTick> {
        let Change::Series { slot, value, .. } = taken.change else { return None };
        let quantity = crate::book_cells::series_quantity(value.units, value.scale, value.flags)?;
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
        // Force identical cache addresses and changed internal bytes.
        let middle = book.bids.len() - LEVELS / 2;
        book.bids[middle].1 += 1;
        let changed = book_digest(&book, &mut reader.ladders);
        assert_ne!(original, changed);
        assert_eq!(changed, book_digest(&book, &mut LadderHashes::default()));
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
        let top = Top { epoch: 0, held: true, bid: None, ask: None };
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
            let cell_seq = cells.write(sa, &book(receipt, bids, &[(51, 1)])).expect("write");
            cells.changes().publish(made(receipt), &[Change::Book { slot: sa, cell_seq, top }]).expect("publish");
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
        let cell_seq = cells.write(sc, &book(15, &[(60, 5)], &[(62, 5)])).expect("write");
        cells.changes().publish(made(15), &[Change::Book { slot: sc, cell_seq, top }]).expect("publish");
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
        let cell_seq = cells.write(sb, &book(18, &[(31, 1)], &[(36, 2)])).expect("write");
        cells.changes().publish(made(18), &[Change::Book { slot: sb, cell_seq, top }]).expect("publish");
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
        let mut markets = Markets::open(&ring).unwrap();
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
            cell_seq
        };
        publish(19);
        publish(20);
        let retained = publish(21);
        let mut gaps = Vec::new();
        let mut latest = 0;
        let done = markets.overlay(&mut market, |observed| {
            if let Observed::Discontinuity { from, to, .. } = observed {
                gaps.push((from, to));
                if to == 1 {
                    latest = publish(22);
                }
            }
        }).unwrap();
        assert_eq!(gaps, [(0, 0), (0, 1), (1, 2)]);
        assert_eq!(done.books, 1);
        assert_eq!(done.runs, [PublicationRun(21, 9, 1)]);
        assert_eq!(markets.revision(brti), Some((retained, made(21))));
        assert!(same_book(&market, &mut markets, "kalshi", &a));
        assert!(market.is_retired(&b) && market.book("kalshi", &b).is_none());
        markets.overlay(&mut market, |_| {}).unwrap();
        assert_eq!(markets.revision(brti), Some((latest, made(22))));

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

        // Capture begins a new run: the reader opens its files, says so, and reads them whole.
        drop(cells);
        let cells = Cells::create(&ring.with_extension("cells"), 6).expect("a new run's cells");
        let slot = cells.slot("kalshi", a.id().registry(), a.id().code()).expect("slot");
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
