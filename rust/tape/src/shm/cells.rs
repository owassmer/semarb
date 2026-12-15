//! Book cells in shared memory: the latest state of every book, one slot per book, for readers
//! in any process, with no bound of their own on how many books there are or how deep one is.
//! The files grow with the books.
//!
//! A slot is interned once per book by name (origin, registry, code) and keeps its number for the
//! life of the file set. Each slot has one writer at a time: the socket that holds the book
//! claims it ([`Cells::claim`]) and releases it when it no longer does. The writer publishes the
//! book's whole state under a seqlock: the slot's sequence is odd while the writer stores and
//! even once it has, so a reader copies the slot, checks the sequence did not move and was even,
//! and otherwise copies again. A reader never waits on the writer, and the writer never learns a
//! reader exists. The state is each side's levels, all of them, as whole numbers of the side's own
//! decimal units, the venue's sequence for the book, the receipt that last changed it, its epoch
//! and the receipt's stamp. So a reader that uses a cell cites (slot, receipt), and a replay of
//! the socket's frames from the tape gives the same cell.
//!
//! A book's levels live in a region of the level arena sized to the book. A book that outgrows
//! its region is written to one twice as deep, and the slot names the new region under the same
//! seqlock, so no level is ever cut.
//!
//! Two marks sit outside a slot's seqlock, each with a writer of its own: the book's end
//! ([`Cells::end`], once its listing has ended), and its origin's halt ([`Cells::origin`], while
//! the origin is in maintenance). A reader shows no book under either.
//!
//! The files, every word little-endian and 8-aligned: `<path>` holds the header, `<path>.d<k>`
//! the k-th segment of slots, and `<path>.n<k>` and `<path>.l<k>` the k-th segments of names and
//! of levels. A segment exists before any published word points into it.

use std::collections::{HashMap, HashSet};
use std::fs::{File, OpenOptions};
use std::io;
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{fence, Ordering};
use std::sync::{Mutex, MutexGuard, OnceLock};

use super::changes::ChangesWriter;
use super::{invalid, to_u64, Map};

// classified(wire_fact): the book cells' magic, "SMBCELL2" read as a little-endian word
const BOOKS_MAGIC: u64 = u64::from_le_bytes(*b"SMBCELL2");
// classified(wire_fact): header word offset of the writer's run, so a reader sees a replaced file
const B_RUN: usize = 8;
// classified(wire_fact): header word offset of the slots published so far
const B_SLOTS: usize = 16;
// classified(wire_fact): the book cells header's length in bytes
const B_HEADER: usize = 64;
// classified(wire_fact): slots a segment of slots holds; the k-th segment holds slots from k times this on
const SLOTS_PER_SEGMENT: usize = 65_536;
// classified(wire_fact): a slot's length in bytes
const DESC: usize = 128;
// Slot words, by byte offset within the slot.
// classified(wire_fact): slot word offset of the seqlock sequence
const D_SEQ: usize = 0;
// classified(wire_fact): slot word offset of the venue's own sequence for the book
const D_BOOK_SEQUENCE: usize = 8;
// classified(wire_fact): slot word offset of the receipt that last changed the book
const D_RECEIPT: usize = 16;
// classified(wire_fact): slot word offset of the book's epoch
const D_EPOCH: usize = 24;
// classified(wire_fact): slot word offset of the receipt's wall-clock stamp in nanoseconds
const D_WALL: usize = 32;
// classified(wire_fact): slot word offset of the scales and flags
const D_SCALES: usize = 40;
// classified(wire_fact): slot word offset of the two sides' level counts
const D_COUNTS: usize = 48;
// classified(wire_fact): slot word offset of the levels' region: its level segment plus one, shifted 32, and its depth a side
const D_REGION: usize = 56;
// classified(wire_fact): slot word offset of the region's byte offset in its segment
const D_OFFSET: usize = 64;
// classified(wire_fact): slot word offset of the book's end mark, written outside the seqlock
const D_ENDED: usize = 72;
// classified(wire_fact): slot word offset of the slot of the book's origin, plus one; zero for an origin's own slot
const D_ORIGIN: usize = 80;
// classified(wire_fact): slot word offset of the name: its name segment shifted 32, and its length
const D_NAME: usize = 88;
// classified(wire_fact): slot word offset of the name's byte offset in its segment
const D_NAME_OFFSET: usize = 96;
// classified(wire_fact): slot word offset of the receipt's monotonic stamp in nanoseconds
const D_MONOTONIC: usize = 104;
// classified(wire_fact): slot word offset of the tape's stream id of the socket that wrote the slot
const D_STREAM: usize = 112;
// A series slot keeps its value in the words a book slot keeps its sequence, epoch and scales in;
// its sequence, receipt, stamps, stream and name are the shared words.
// classified(wire_fact): series slot word offset of the series' value
const S_VALUE: usize = 8;
// classified(wire_fact): series slot word offset of the publisher's own time for the value
const S_VALID: usize = 24;
// classified(wire_fact): series slot word offset of the value's scale and flags
const S_SCALE: usize = 40;
// classified(wire_fact): the first byte of a series' name, which begins no origin's name, so a series and a book never share a name
const SERIES_NAME: u8 = 1;
// classified(wire_fact): bytes of one level, a price word and a quantity word
const LEVEL: usize = 16;
// classified(wire_fact): a name segment's length in bytes; a longer name has a segment of its own length
const NAME_SEGMENT: usize = 1 << 24;
// classified(wire_fact): a level segment's length in bytes; a larger region has a segment of its own length
const LEVEL_SEGMENT: usize = 1 << 28;
// classified(wire_fact): levels a side a book's first region holds; a deeper book moves to a region twice as deep
const FIRST_DEPTH: usize = 8;
// classified(measured_machine): segment files a kind may have: 16 TiB of levels and 2^32 slots (the slot number's width), past any machine's memory, so the machine is the bound
const SEGMENTS: usize = 1 << 16;
// classified(estimated_band): entries the change feed holds: about 20 s of the 50,000 changes a second a live tape's opening walk makes, 128 MiB of shared memory
const CHANGES: usize = 1 << 20;

// classified(wire_fact): flag bit, the book is retired, halted or ended
/// There is no book: the socket no longer holds it, its listing ended, or its venue halted it.
pub const NO_BOOK: u8 = 2;
// classified(wire_fact): flag bit, a figure of the book is no 64-bit decimal
/// A figure of the book is no decimal 64 bits hold, so the slot carries no levels; the book's
/// exact figures are the socket's frames on the tape.
pub const NOT_INTEGER: u8 = 4;
// classified(wire_fact): flag bit, the venue states no sequence for the book
/// The venue states no sequence for the book; the cell's sequence word is 0 and means nothing.
pub const NO_SEQUENCE: u8 = 8;
// classified(wire_fact): flag bit, the publisher states no time for the value
/// The publisher states no time for the value; the slot's valid time is 0 and means nothing.
pub const NO_VALID_TIME: u8 = 16;
// classified(wire_fact): flag bit, no socket's stream wrote the slot
/// No socket's stream wrote the slot (an origin's mark, a value a step stated): its stream word is
/// 0 and means nothing.
pub const NO_STREAM: u8 = 32;

/// One book's state as its writer publishes it.
pub struct CellBook<'a> {
    pub book_sequence: u64,
    pub receipt: u64,
    pub epoch: u64,
    /// The wall-clock and monotonic stamps of the receipt that changed the book: wall time to
    /// place it among the world's events, monotonic time for its age and any deadline.
    pub wall_ns: u64,
    pub monotonic_ns: u64,
    /// The tape's stream id of the socket whose frames the book was read from ([`NO_STREAM`]
    /// where none).
    pub stream_id: u64,
    /// Each side's decimal units: a price is a whole number of 10^-scale.
    pub bid_scales: (u8, u8),
    pub ask_scales: (u8, u8),
    pub flags: u8,
    /// Best first: bids by descending price, asks by ascending, as (price, quantity) units.
    pub bids: &'a [(i64, i64)],
    pub asks: &'a [(i64, i64)],
}

/// One book's state as a reader copied it, consistent as of `seq`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CellRead {
    /// The slot's sequence when it was copied: even, and it counts the writer's publications twice.
    pub seq: u64,
    pub book_sequence: u64,
    pub receipt: u64,
    pub epoch: u64,
    /// The wall-clock and monotonic stamps of the receipt that changed the book.
    pub wall_ns: u64,
    pub monotonic_ns: u64,
    /// The tape's stream id of the socket whose frames the book was read from.
    pub stream_id: u64,
    pub bid_scales: (u8, u8),
    pub ask_scales: (u8, u8),
    pub flags: u8,
    pub bids: Vec<(i64, i64)>,
    pub asks: Vec<(i64, i64)>,
}

fn name_of(origin: &str, registry: &[u8], code: &[u8]) -> Vec<u8> {
    let mut name = Vec::with_capacity(origin.len() + registry.len() + code.len() + 2);
    name.extend_from_slice(origin.as_bytes());
    name.push(0);
    name.extend_from_slice(registry);
    name.push(0);
    name.extend_from_slice(code);
    name
}

fn scales_word(bid: (u8, u8), ask: (u8, u8), flags: u8) -> u64 {
    u64::from_le_bytes([bid.0, bid.1, ask.0, ask.1, flags, 0, 0, 0])
}

fn counts_word(bids: usize, asks: usize) -> u64 {
    (to_u64(bids) << 32) | to_u64(asks)
}

fn pad8(len: usize) -> usize {
    (len + 7) & !7
}

fn segment_path(base: &Path, kind: char, index: usize) -> PathBuf {
    let mut name = base.as_os_str().to_owned();
    name.push(format!(".{kind}{index}"));
    PathBuf::from(name)
}

/// A mapping shared by the threads of one process. Every word is accessed atomically, and the
/// bytes a slot names are written by that slot's one writer alone; a reader validates what it
/// copied under the slot's sequence.
struct Shared(Map);

// SAFETY: as above; no reference into the mapping outlives a call.
unsafe impl Sync for Shared {}

/// The segment files of one kind, mapped as they are made, by index.
struct Segments {
    base: PathBuf,
    kind: char,
    files: Box<[OnceLock<(File, Shared)>]>,
}

impl Segments {
    fn new(base: &Path, kind: char) -> Self {
        Self { base: base.to_owned(), kind, files: (0..SEGMENTS).map(|_| OnceLock::new()).collect() }
    }

    /// Make segment `index`, `len` bytes and sparse. Called under the writer's lock, once per index.
    fn make(&self, index: usize, len: usize) -> io::Result<&Map> {
        let slot = self.files.get(index).ok_or_else(|| invalid("no segment past the last a kind may have"))?;
        if let Some((_, map)) = slot.get() {
            return Ok(&map.0);
        }
        let path = segment_path(&self.base, self.kind, index);
        let file = OpenOptions::new().read(true).write(true).create(true).truncate(true).mode(0o644).open(&path)?;
        file.set_len(to_u64(len))?;
        let map = Map::of(&file, len, true)?;
        let made = slot.get_or_init(|| (file, Shared(map)));
        Ok(&made.1 .0)
    }

    fn get(&self, index: usize) -> &Map {
        &self.files[index].get().expect("a segment is made before a word points into it").1 .0
    }

    fn len(&self, index: usize) -> usize {
        match self.files.get(index).and_then(OnceLock::get) {
            Some((_, map)) => map.0.len,
            None => 0,
        }
    }
}

/// Where the next name or level region goes: a segment and an offset in it.
#[derive(Default)]
struct Cursor {
    /// Segments of the kind made so far.
    made: usize,
    offset: usize,
}

/// What only one thread may change at a time: the names, the owners, and the arenas' cursors.
#[derive(Default)]
struct Alloc {
    by_name: HashMap<Vec<u8>, u32>,
    /// Every origin's slot of a listing, by its registry and code.
    by_listing: HashMap<(Vec<u8>, Vec<u8>), Vec<u32>>,
    /// Listings that have ended, so a slot named after the end starts ended.
    ended: HashSet<(Vec<u8>, Vec<u8>)>,
    owners: HashMap<u32, u64>,
    next: u64,
    names: Cursor,
    levels: Cursor,
}

/// Book cells, written by every socket that holds a book and by the lane's marks, with the change
/// feed beside them that every writer publishes its changes to ([`super::changes`]). Shared by
/// the threads of the process that writes them.
pub struct Cells {
    header: Shared,
    _file: File,
    slots: Segments,
    names: Segments,
    levels: Segments,
    alloc: Mutex<Alloc>,
    changes: ChangesWriter,
}

impl Cells {
    /// A new set of book cells at `path` for the writer's run `run`, and their change feed beside
    /// them (the same name with the extension `changes`). Every file is sparse: a slot, a name, a
    /// level or an entry takes memory once it is written.
    pub fn create(path: &Path, run: u64) -> io::Result<Self> {
        let changes = ChangesWriter::create(&path.with_extension("changes"), CHANGES, run)?;
        let file = OpenOptions::new().read(true).write(true).create(true).truncate(true).mode(0o644).open(path)?;
        file.set_len(to_u64(B_HEADER))?;
        let header = Map::of(&file, B_HEADER, true)?;
        header.atomic_u64(B_RUN).store(run, Ordering::Relaxed);
        header.atomic_u64(B_SLOTS).store(0, Ordering::Relaxed);
        header.atomic_u64(0).store(BOOKS_MAGIC, Ordering::Release);
        Ok(Self {
            header: Shared(header),
            _file: file,
            slots: Segments::new(path, 'd'),
            names: Segments::new(path, 'n'),
            levels: Segments::new(path, 'l'),
            alloc: Mutex::new(Alloc::default()),
            changes,
        })
    }

    /// The change feed every writer of these cells publishes its changes to, a receipt's together.
    pub fn changes(&self) -> &ChangesWriter {
        &self.changes
    }

    fn lock(&self) -> MutexGuard<'_, Alloc> {
        self.alloc.lock().expect("book cells poisoned")
    }

    fn desc(&self, slot: u32) -> (&Map, usize) {
        let slot = usize::try_from(slot).expect("u32 fits usize");
        (self.slots.get(slot / SLOTS_PER_SEGMENT), (slot % SLOTS_PER_SEGMENT) * DESC)
    }

    /// Room for `len` bytes in `segments`, at `cursor`: in the current segment, or in a new one
    /// of `granule` bytes, or of `len` where that is more.
    fn place(segments: &Segments, cursor: &mut Cursor, len: usize, granule: usize) -> io::Result<(usize, usize)> {
        let len = pad8(len);
        if cursor.made > 0 {
            let index = cursor.made - 1;
            if cursor.offset + len <= segments.len(index) {
                let at = cursor.offset;
                cursor.offset += len;
                return Ok((index, at));
            }
        }
        let index = cursor.made;
        segments.make(index, granule.max(len))?;
        cursor.made += 1;
        cursor.offset = len;
        Ok((index, 0))
    }

    fn intern(&self, alloc: &mut Alloc, name: Vec<u8>, book: Option<(u32, &[u8], &[u8])>) -> io::Result<u32> {
        if let Some(slot) = alloc.by_name.get(&name) {
            return Ok(*slot);
        }
        let slot = u32::try_from(alloc.next).map_err(|_| invalid("every slot number is taken"))?;
        let at = usize::try_from(slot).expect("u32 fits usize");
        if at % SLOTS_PER_SEGMENT == 0 {
            self.slots.make(at / SLOTS_PER_SEGMENT, SLOTS_PER_SEGMENT * DESC)?;
        }
        let (segment, offset) = Self::place(&self.names, &mut alloc.names, name.len(), NAME_SEGMENT)?;
        self.names.get(segment).copy_in(offset, &name);
        let (map, base) = self.desc(slot);
        map.atomic_u64(base + D_NAME).store((to_u64(segment) << 32) | to_u64(name.len()), Ordering::Relaxed);
        map.atomic_u64(base + D_NAME_OFFSET).store(to_u64(offset), Ordering::Relaxed);
        let origin = match book {
            Some((origin, registry, code)) => {
                let listing = (registry.to_vec(), code.to_vec());
                if alloc.ended.contains(&listing) {
                    map.atomic_u64(base + D_ENDED).store(1, Ordering::Relaxed);
                }
                alloc.by_listing.entry(listing).or_default().push(slot);
                u64::from(origin) + 1
            }
            None => 0,
        };
        map.atomic_u64(base + D_ORIGIN).store(origin, Ordering::Relaxed);
        alloc.next += 1;
        alloc.by_name.insert(name, slot);
        // The name and the slot's words are in place before the count that publishes them.
        self.header.0.atomic_u64(B_SLOTS).store(alloc.next, Ordering::Release);
        Ok(slot)
    }

    /// The slot of `origin`'s book of the listing `code` in `registry`: the same slot for the
    /// life of the files, interned and published to readers the first time the book is named.
    pub fn slot(&self, origin: &str, registry: &[u8], code: &[u8]) -> io::Result<u32> {
        let name = name_of(origin, registry, code);
        let mut alloc = self.lock();
        if let Some(slot) = alloc.by_name.get(&name) {
            return Ok(*slot);
        }
        // The origin's own slot first, so the book's slot names it.
        let origin_slot = self.intern(&mut alloc, name_of(origin, b"", b""), None)?;
        self.intern(&mut alloc, name, Some((origin_slot, registry, code)))
    }

    /// Make `owner` the one writer of `slot`, if no other holds it. Whether `owner` now does.
    pub fn claim(&self, slot: u32, owner: u64) -> bool {
        *self.lock().owners.entry(slot).or_insert(owner) == owner
    }

    /// `owner` no longer writes `slot`; another may claim it.
    pub fn release(&self, slot: u32, owner: u64) {
        let mut alloc = self.lock();
        if alloc.owners.get(&slot) == Some(&owner) {
            alloc.owners.remove(&slot);
        }
    }

    /// Publish `book` as the state of `slot`, every level of it, and say the slot's sequence after
    /// it. Only the slot's one writer calls this. A book deeper than its region moves to a new
    /// region twice as deep, in the same publication.
    pub fn write(&self, slot: u32, book: &CellBook<'_>) -> io::Result<u64> {
        let (map, base) = self.desc(slot);
        let word = |offset: usize| map.atomic_u64(base + offset);
        let need = book.bids.len().max(book.asks.len());
        let region = word(D_REGION).load(Ordering::Relaxed);
        let depth = usize::try_from(region & 0xffff_ffff).expect("u32 fits usize");
        let (region, offset) = if region != 0 && need <= depth {
            (region, word(D_OFFSET).load(Ordering::Relaxed))
        } else {
            let depth = need.max(FIRST_DEPTH).checked_next_power_of_two().ok_or_else(|| invalid("a book deeper than a word counts"))?;
            let depth_word = u32::try_from(depth).map_err(|_| invalid("a book deeper than a slot names"))?;
            let bytes = depth.checked_mul(2 * LEVEL).ok_or_else(|| invalid("a region larger than memory"))?;
            let (segment, offset) = Self::place(&self.levels, &mut self.lock().levels, bytes, LEVEL_SEGMENT)?;
            ((to_u64(segment + 1) << 32) | u64::from(depth_word), to_u64(offset))
        };
        let depth = usize::try_from(region & 0xffff_ffff).expect("u32 fits usize");
        let segment = usize::try_from((region >> 32) - 1).expect("u32 fits usize");
        let levels = self.levels.get(segment);
        let start = usize::try_from(offset).expect("offset fits usize");
        let seq = word(D_SEQ);
        let at = seq.load(Ordering::Relaxed);
        seq.store(at.wrapping_add(1), Ordering::Relaxed);
        // The odd sequence is visible before any word of the state changes.
        fence(Ordering::Release);
        word(D_BOOK_SEQUENCE).store(book.book_sequence, Ordering::Relaxed);
        word(D_RECEIPT).store(book.receipt, Ordering::Relaxed);
        word(D_EPOCH).store(book.epoch, Ordering::Relaxed);
        word(D_WALL).store(book.wall_ns, Ordering::Relaxed);
        word(D_MONOTONIC).store(book.monotonic_ns, Ordering::Relaxed);
        word(D_STREAM).store(book.stream_id, Ordering::Relaxed);
        word(D_SCALES).store(scales_word(book.bid_scales, book.ask_scales, book.flags), Ordering::Relaxed);
        word(D_COUNTS).store(counts_word(book.bids.len(), book.asks.len()), Ordering::Relaxed);
        word(D_REGION).store(region, Ordering::Relaxed);
        word(D_OFFSET).store(offset, Ordering::Relaxed);
        for (i, (price, qty)) in book.bids.iter().enumerate() {
            levels.atomic_u64(start + i * LEVEL).store(price.cast_unsigned(), Ordering::Relaxed);
            levels.atomic_u64(start + i * LEVEL + 8).store(qty.cast_unsigned(), Ordering::Relaxed);
        }
        for (i, (price, qty)) in book.asks.iter().enumerate() {
            let level = start + (depth + i) * LEVEL;
            levels.atomic_u64(level).store(price.cast_unsigned(), Ordering::Relaxed);
            levels.atomic_u64(level + 8).store(qty.cast_unsigned(), Ordering::Relaxed);
        }
        // Every word is in place before the even sequence that publishes them.
        seq.store(at.wrapping_add(2), Ordering::Release);
        Ok(at.wrapping_add(2))
    }

    /// The book of `slot` has ended: its listing will trade no more. A reader shows no book there
    /// from now on, whatever its writer publishes after.
    pub fn end(&self, slot: u32) {
        let (map, base) = self.desc(slot);
        map.atomic_u64(base + D_ENDED).store(1, Ordering::Release);
    }

    /// The listing `code` in `registry` has ended: every origin's book of it reads as no book
    /// from now on, a slot named for it later included. The slots it ended now.
    pub fn end_listing(&self, registry: &[u8], code: &[u8]) -> Vec<u32> {
        let mut alloc = self.lock();
        let listing = (registry.to_vec(), code.to_vec());
        let ended = match alloc.by_listing.get(&listing) {
            Some(slots) => slots.clone(),
            None => Vec::new(),
        };
        for slot in &ended {
            self.end(*slot);
        }
        alloc.ended.insert(listing);
        ended
    }

    /// Publish `origin`'s state: its epoch, and whether it is in maintenance, while which a
    /// reader shows no book of the origin. Only one thread publishes origins' states. The origin's
    /// slot, and its sequence after.
    pub fn origin(&self, origin: &str, epoch: u64, in_maintenance: bool) -> io::Result<(u32, u64)> {
        let slot = {
            let mut alloc = self.lock();
            self.intern(&mut alloc, name_of(origin, b"", b""), None)?
        };
        let flags = if in_maintenance { NO_BOOK | NO_STREAM } else { NO_STREAM };
        let seq = self.write(slot, &CellBook { book_sequence: 0, receipt: 0, epoch, wall_ns: 0, monotonic_ns: 0, stream_id: 0, bid_scales: (0, 0), ask_scales: (0, 0), flags, bids: &[], asks: &[] })?;
        Ok((slot, seq))
    }

    /// The slot of a series, by its party's and its quantity's registry and code and its label:
    /// the same slot for the life of the files, interned and published to readers the first time
    /// the series is named. The label tells apart the series one party publishes of one quantity
    /// (a volatility's bid, ask and mark; one statistic over two windows).
    pub fn series(&self, party: (&[u8], &[u8]), quantity: (&[u8], &[u8]), label: &[u8]) -> io::Result<u32> {
        let name = series_name(party, quantity, label);
        let mut alloc = self.lock();
        self.intern(&mut alloc, name, None)
    }

    /// Publish `value` as the latest of `slot`'s series, and say the slot's sequence after it.
    /// Only the slot's one writer calls this.
    pub fn write_series(&self, slot: u32, value: &SeriesValue) -> u64 {
        let (map, base) = self.desc(slot);
        let word = |offset: usize| map.atomic_u64(base + offset);
        let seq = word(D_SEQ);
        let at = seq.load(Ordering::Relaxed);
        seq.store(at.wrapping_add(1), Ordering::Relaxed);
        // The odd sequence is visible before any word of the value changes.
        fence(Ordering::Release);
        word(S_VALUE).store(value.value.cast_unsigned(), Ordering::Relaxed);
        word(S_SCALE).store(u64::from_le_bytes([value.scale, value.flags, 0, 0, 0, 0, 0, 0]), Ordering::Relaxed);
        word(S_VALID).store(value.valid_ns, Ordering::Relaxed);
        word(D_RECEIPT).store(value.receipt, Ordering::Relaxed);
        word(D_WALL).store(value.wall_ns, Ordering::Relaxed);
        word(D_MONOTONIC).store(value.monotonic_ns, Ordering::Relaxed);
        word(D_STREAM).store(value.stream_id, Ordering::Relaxed);
        // Every word is in place before the even sequence that publishes them.
        seq.store(at.wrapping_add(2), Ordering::Release);
        at.wrapping_add(2)
    }
}

/// A reader of a capture's book cells, in any process.
pub struct CellsReader {
    base: PathBuf,
    header: Map,
    _file: File,
    run: u64,
    slots: Vec<Option<(File, Map)>>,
    names: Vec<Option<(File, Map)>>,
    levels: Vec<Option<(File, Map)>>,
    known: u64,
    by_name: HashMap<Vec<u8>, u32>,
}

/// Map segment `index` of a kind for reading, once; `None` while its writer has not made it.
fn segment_of<'a>(maps: &'a mut Vec<Option<(File, Map)>>, base: &Path, kind: char, index: usize) -> Option<&'a Map> {
    if maps.len() <= index {
        maps.resize_with(index + 1, || None);
    }
    if maps[index].is_none() {
        let opened = File::open(segment_path(base, kind, index)).and_then(|file| {
            let len = usize::try_from(file.metadata()?.len()).map_err(|_| invalid("segment size"))?;
            let map = Map::of(&file, len, false)?;
            Ok((file, map))
        });
        match opened {
            Ok(opened) => maps[index] = Some(opened),
            Err(_) => return None,
        }
    }
    maps[index].as_ref().map(|(_, map)| map)
}

impl CellsReader {
    /// Map the book cells at `path` for reading.
    pub fn open(path: &Path) -> io::Result<Self> {
        let file = File::open(path)?;
        let len = usize::try_from(file.metadata()?.len()).map_err(|_| invalid("cells file size"))?;
        if len != B_HEADER {
            return Err(invalid("not a book cells file"));
        }
        let header = Map::of(&file, len, false)?;
        if header.atomic_u64(0).load(Ordering::Acquire) != BOOKS_MAGIC {
            return Err(invalid("not a book cells file"));
        }
        let run = header.atomic_u64(B_RUN).load(Ordering::Relaxed);
        Ok(Self {
            base: path.to_owned(),
            header,
            _file: file,
            run,
            slots: Vec::new(),
            names: Vec::new(),
            levels: Vec::new(),
            known: 0,
            by_name: HashMap::new(),
        })
    }

    /// The writer's run the files were created for.
    pub fn run(&self) -> u64 {
        self.run
    }

    /// Read the names of the slots published since the last call.
    fn refresh(&mut self) {
        let published = self.header.atomic_u64(B_SLOTS).load(Ordering::Acquire);
        while self.known < published {
            let slot = usize::try_from(self.known).expect("a published slot fits usize");
            let Some(desc) = segment_of(&mut self.slots, &self.base, 'd', slot / SLOTS_PER_SEGMENT) else { return };
            let at = (slot % SLOTS_PER_SEGMENT) * DESC;
            let name = desc.atomic_u64(at + D_NAME).load(Ordering::Relaxed);
            let offset = usize::try_from(desc.atomic_u64(at + D_NAME_OFFSET).load(Ordering::Relaxed)).expect("offset fits usize");
            let (segment, len) = (usize::try_from(name >> 32).expect("fits"), usize::try_from(name & 0xffff_ffff).expect("fits"));
            let Some(names) = segment_of(&mut self.names, &self.base, 'n', segment) else { return };
            let mut stated = vec![0; len];
            names.copy_out(offset, &mut stated);
            self.by_name.insert(stated, u32::try_from(self.known).expect("a slot number fits u32"));
            self.known += 1;
        }
    }

    /// The slot of a book, once a writer has named it.
    pub fn slot(&mut self, origin: &str, registry: &[u8], code: &[u8]) -> Option<u32> {
        let name = name_of(origin, registry, code);
        if let Some(slot) = self.by_name.get(&name) {
            return Some(*slot);
        }
        self.refresh();
        self.by_name.get(&name).copied()
    }

    /// The slot of a series, once a writer has named it.
    pub fn series(&mut self, party: (&[u8], &[u8]), quantity: (&[u8], &[u8]), label: &[u8]) -> Option<u32> {
        let name = series_name(party, quantity, label);
        if let Some(slot) = self.by_name.get(&name) {
            return Some(*slot);
        }
        self.refresh();
        self.by_name.get(&name).copied()
    }

    /// Copy the value of `slot`'s series into `out`, consistent as of one publication. `false`
    /// when no writer has published it yet.
    pub fn read_series(&mut self, slot: u32, out: &mut SeriesValue) -> bool {
        if u64::from(slot) >= self.known {
            self.refresh();
            if u64::from(slot) >= self.known {
                return false;
            }
        }
        let at_slot = usize::try_from(slot).expect("u32 fits usize");
        let at = (at_slot % SLOTS_PER_SEGMENT) * DESC;
        let Some(desc) = segment_of(&mut self.slots, &self.base, 'd', at_slot / SLOTS_PER_SEGMENT) else { return false };
        loop {
            let before = desc.atomic_u64(at + D_SEQ).load(Ordering::Acquire);
            if before == 0 {
                return false;
            }
            if before & 1 == 1 {
                std::hint::spin_loop();
                continue;
            }
            let word = |offset: usize| desc.atomic_u64(at + offset).load(Ordering::Relaxed);
            let scale = word(S_SCALE).to_le_bytes();
            out.value = word(S_VALUE).cast_signed();
            out.scale = scale[0];
            out.flags = scale[1];
            out.valid_ns = word(S_VALID);
            out.receipt = word(D_RECEIPT);
            out.wall_ns = word(D_WALL);
            out.monotonic_ns = word(D_MONOTONIC);
            out.stream_id = word(D_STREAM);
            // Every word above was read before the sequence is read again.
            fence(Ordering::Acquire);
            if desc.atomic_u64(at + D_SEQ).load(Ordering::Relaxed) == before {
                out.seq = before;
                return true;
            }
        }
    }

    /// The flags of an origin's slot as last published.
    fn origin_flags(&mut self, slot: usize) -> u8 {
        let Some(desc) = segment_of(&mut self.slots, &self.base, 'd', slot / SLOTS_PER_SEGMENT) else { return 0 };
        let at = (slot % SLOTS_PER_SEGMENT) * DESC;
        loop {
            let before = desc.atomic_u64(at + D_SEQ).load(Ordering::Acquire);
            if before & 1 == 1 {
                std::hint::spin_loop();
                continue;
            }
            let flags = desc.atomic_u64(at + D_SCALES).load(Ordering::Relaxed).to_le_bytes()[4];
            fence(Ordering::Acquire);
            if desc.atomic_u64(at + D_SEQ).load(Ordering::Relaxed) == before {
                return flags;
            }
        }
    }

    /// Copy `slot`'s state into `out`, consistent as of one publication, with every level of
    /// it. A book that has ended, or whose origin is halted, reads as no book. `false` when no
    /// writer has published the slot yet.
    pub fn read(&mut self, slot: u32, out: &mut CellRead) -> bool {
        if u64::from(slot) >= self.known {
            self.refresh();
            if u64::from(slot) >= self.known {
                return false;
            }
        }
        let at_slot = usize::try_from(slot).expect("u32 fits usize");
        let dseg = at_slot / SLOTS_PER_SEGMENT;
        let at = (at_slot % SLOTS_PER_SEGMENT) * DESC;
        if segment_of(&mut self.slots, &self.base, 'd', dseg).is_none() {
            return false;
        }
        let (ended, origin) = loop {
            let Some(Some((_, desc))) = self.slots.get(dseg) else { return false };
            let word = |offset: usize| desc.atomic_u64(at + offset).load(Ordering::Relaxed);
            let before = desc.atomic_u64(at + D_SEQ).load(Ordering::Acquire);
            if before == 0 {
                return false;
            }
            if before & 1 == 1 {
                std::hint::spin_loop();
                continue;
            }
            let scales = word(D_SCALES).to_le_bytes();
            let counts = word(D_COUNTS);
            let region = word(D_REGION);
            let offset = word(D_OFFSET);
            out.book_sequence = word(D_BOOK_SEQUENCE);
            out.receipt = word(D_RECEIPT);
            out.epoch = word(D_EPOCH);
            out.wall_ns = word(D_WALL);
            out.monotonic_ns = word(D_MONOTONIC);
            out.stream_id = word(D_STREAM);
            out.bid_scales = (scales[0], scales[1]);
            out.ask_scales = (scales[2], scales[3]);
            out.flags = scales[4];
            out.bids.clear();
            out.asks.clear();
            let whole = match (region >> 32).checked_sub(1) {
                None => true,
                Some(lseg) => {
                    let depth = usize::try_from(region & 0xffff_ffff).expect("u32 fits usize");
                    let bids = usize::try_from(counts >> 32).expect("u32 fits usize").min(depth);
                    let asks = usize::try_from(counts & 0xffff_ffff).expect("u32 fits usize").min(depth);
                    let lseg = usize::try_from(lseg).expect("u32 fits usize");
                    match (segment_of(&mut self.levels, &self.base, 'l', lseg), usize::try_from(offset)) {
                        (Some(levels), Ok(start)) if start.checked_add(2 * depth * LEVEL).is_some_and(|end| end <= levels.len) => {
                            for i in 0..bids {
                                let level = start + i * LEVEL;
                                out.bids.push((levels.atomic_u64(level).load(Ordering::Relaxed).cast_signed(), levels.atomic_u64(level + 8).load(Ordering::Relaxed).cast_signed()));
                            }
                            for i in 0..asks {
                                let level = start + (depth + i) * LEVEL;
                                out.asks.push((levels.atomic_u64(level).load(Ordering::Relaxed).cast_signed(), levels.atomic_u64(level + 8).load(Ordering::Relaxed).cast_signed()));
                            }
                            true
                        }
                        (Some(_), Ok(_)) | (Some(_), Err(_)) | (None, Ok(_)) | (None, Err(_)) => false,
                    }
                }
            };
            let Some(Some((_, desc))) = self.slots.get(dseg) else { return false };
            // Every word above was read before the sequence is read again.
            fence(Ordering::Acquire);
            let after = desc.atomic_u64(at + D_SEQ).load(Ordering::Relaxed);
            if !whole {
                // A region read while its slot moved to another, which the sequence shows; a
                // published region that is not there is no book a reader can read.
                if after == before {
                    return false;
                }
                continue;
            }
            if after != before {
                continue;
            }
            out.seq = before;
            break (
                desc.atomic_u64(at + D_ENDED).load(Ordering::Acquire) != 0,
                desc.atomic_u64(at + D_ORIGIN).load(Ordering::Relaxed),
            );
        };
        let halted = match origin.checked_sub(1) {
            Some(origin) => self.origin_flags(usize::try_from(origin).expect("u32 fits usize")) & NO_BOOK != 0,
            None => false,
        };
        if ended || halted {
            out.flags |= NO_BOOK;
            out.bids.clear();
            out.asks.clear();
        }
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;

    struct Files(PathBuf);
    impl Files {
        fn new(name: &str) -> Self {
            Self(std::env::temp_dir().join(format!("semarb-cells-test-{name}-{}", std::process::id())))
        }
    }
    impl Drop for Files {
        fn drop(&mut self) {
            let _ = std::fs::remove_file(&self.0);
            let _ = std::fs::remove_file(self.0.with_extension("changes"));
            for kind in ['d', 'n', 'l'] {
                let mut index = 0;
                while std::fs::remove_file(segment_path(&self.0, kind, index)).is_ok() {
                    index += 1;
                }
            }
        }
    }

    fn book<'a>(bids: &'a [(i64, i64)], asks: &'a [(i64, i64)], receipt: u64) -> CellBook<'a> {
        CellBook {
            book_sequence: receipt * 10,
            receipt,
            epoch: 3,
            wall_ns: receipt + 1_000,
            monotonic_ns: receipt + 2_000,
            stream_id: receipt + 3_000,
            bid_scales: (2, 0),
            ask_scales: (2, 0),
            flags: 0,
            bids,
            asks,
        }
    }

    #[test]
    fn a_reader_in_another_mapping_finds_a_book_by_name_and_reads_what_was_published() {
        let files = Files::new("roundtrip");
        let cells = Cells::create(&files.0, 77).expect("create");
        let a = cells.slot("kalshi", b"kalshi market", b"MRUB").expect("slot");
        let b = cells.slot("polymarket-us", b"polymarket-us market", b"slug").expect("slot");
        assert_ne!(a, b);
        assert_eq!(cells.slot("kalshi", b"kalshi market", b"MRUB").expect("slot"), a);
        let mut reader = CellsReader::open(&files.0).expect("open");
        assert_eq!(reader.run(), 77);
        let slot = reader.slot("kalshi", b"kalshi market", b"MRUB").expect("named");
        let mut out = CellRead::default();
        assert!(!reader.read(slot, &mut out), "an unpublished slot reads as nothing");
        cells.write(a, &book(&[(280, 142), (270, 10)], &[(300, 5)], 9)).expect("write");
        assert!(reader.read(slot, &mut out));
        assert_eq!(out.bids, vec![(280, 142), (270, 10)]);
        assert_eq!(out.asks, vec![(300, 5)]);
        assert_eq!((out.receipt, out.book_sequence, out.epoch, out.wall_ns, out.monotonic_ns, out.stream_id), (9, 90, 3, 1_009, 2_009, 3_009));
        assert_eq!((out.bid_scales, out.flags, out.seq), ((2, 0), 0, 2));
        assert!(reader.slot("kalshi", b"kalshi market", b"NONE").is_none());
    }

    #[test]
    fn a_book_of_any_depth_is_kept_whole_and_moves_to_a_deeper_region_as_it_grows() {
        let files = Files::new("deep");
        let cells = Cells::create(&files.0, 1).expect("create");
        let slot = cells.slot("coinbase", b"coinbase product", b"BTC-USD").expect("slot");
        let mut reader = CellsReader::open(&files.0).expect("open");
        let mut out = CellRead::default();
        for depth in [1_i64, 9, 300, 10_000, 3] {
            let bids: Vec<(i64, i64)> = (0..depth).map(|i| (1_000_000 - i, i + 1)).collect();
            let asks: Vec<(i64, i64)> = (0..depth).map(|i| (1_000_001 + i, 2 * i + 1)).collect();
            let receipt = u64::try_from(depth).expect("depth fits");
            cells.write(slot, &book(&bids, &asks, receipt)).expect("write");
            assert!(reader.read(slot, &mut out));
            assert_eq!((out.bids.as_slice(), out.asks.as_slice(), out.receipt), (bids.as_slice(), asks.as_slice(), receipt));
        }
    }

    #[test]
    fn books_past_a_segment_of_slots_are_named_and_read_from_the_next() {
        let files = Files::new("many");
        let cells = Cells::create(&files.0, 1).expect("create");
        let count = SLOTS_PER_SEGMENT + 10;
        let mut last = 0;
        for i in 0..count {
            last = cells.slot("kalshi", b"kalshi market", format!("M{i}").as_bytes()).expect("slot");
        }
        cells.write(last, &book(&[(5, 1)], &[(6, 2)], 42)).expect("write");
        let mut reader = CellsReader::open(&files.0).expect("open");
        let named = reader.slot("kalshi", b"kalshi market", format!("M{}", count - 1).as_bytes()).expect("named");
        assert_eq!(named, last);
        assert!(usize::try_from(named).expect("fits") >= SLOTS_PER_SEGMENT);
        let mut out = CellRead::default();
        assert!(reader.read(named, &mut out));
        assert_eq!((out.bids, out.asks, out.receipt), (vec![(5, 1)], vec![(6, 2)], 42));
    }

    #[test]
    fn a_book_has_one_writer_until_it_releases_it() {
        let files = Files::new("claim");
        let cells = Cells::create(&files.0, 1).expect("create");
        let slot = cells.slot("kalshi", b"kalshi market", b"MRUB").expect("slot");
        assert!(cells.claim(slot, 7));
        assert!(cells.claim(slot, 7), "the holder holds it still");
        assert!(!cells.claim(slot, 8), "another socket does not");
        cells.release(slot, 8);
        assert!(!cells.claim(slot, 8), "only the holder releases it");
        cells.release(slot, 7);
        assert!(cells.claim(slot, 8));
    }

    #[test]
    fn an_ended_book_and_a_halted_origin_read_as_no_book() {
        let files = Files::new("marks");
        let cells = Cells::create(&files.0, 1).expect("create");
        let a = cells.slot("kalshi", b"kalshi market", b"A").expect("slot");
        let b = cells.slot("kalshi", b"kalshi market", b"B").expect("slot");
        let other = cells.slot("okx", b"okx instrument", b"BTC-USDT").expect("slot");
        for slot in [a, b, other] {
            cells.write(slot, &book(&[(5, 1)], &[(6, 1)], 1)).expect("write");
        }
        let mut reader = CellsReader::open(&files.0).expect("open");
        let mut out = CellRead::default();
        cells.end(a);
        assert!(reader.read(a, &mut out));
        assert_eq!((out.flags & NO_BOOK, out.bids.len()), (NO_BOOK, 0));
        cells.write(a, &book(&[(5, 1)], &[(6, 1)], 2)).expect("write");
        assert!(reader.read(a, &mut out) && out.flags & NO_BOOK == NO_BOOK, "an end is for good");
        assert!(reader.read(b, &mut out) && out.flags & NO_BOOK == 0);
        cells.origin("kalshi", 4, true).expect("halt");
        assert!(reader.read(b, &mut out) && out.flags & NO_BOOK == NO_BOOK && out.asks.is_empty());
        assert!(reader.read(other, &mut out) && out.flags & NO_BOOK == 0, "a halt reaches its origin alone");
        cells.origin("kalshi", 4, false).expect("resume");
        assert!(reader.read(b, &mut out) && out.flags & NO_BOOK == 0 && out.bids == vec![(5, 1)]);
    }

    /// Every word of every publication is a function of one counter, so a reader that saw words
    /// of two publications would see them disagree. The book's depth grows past its region again
    /// and again, so readers also cross the moves. A fixed count of writes and reads, never a
    /// time, decides what is checked.
    #[test]
    fn no_reader_ever_sees_a_slot_halfway_through_a_publication_or_a_move() {
        let files = Files::new("torn");
        let cells = Cells::create(&files.0, 5).expect("create");
        let slot = cells.slot("o", b"r", b"c").expect("slot");
        let writes = 100_000_i64;
        let reads = 200_000_usize;
        let done = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let readers: Vec<_> = (0..3)
            .map(|_| {
                let path = files.0.clone();
                let done = Arc::clone(&done);
                std::thread::spawn(move || {
                    let mut reader = CellsReader::open(&path).expect("open");
                    let mut out = CellRead::default();
                    let mut checked = 0_usize;
                    while checked < reads && !(done.load(Ordering::Acquire) && checked > 0) {
                        if !reader.read(slot, &mut out) {
                            std::hint::spin_loop();
                            continue;
                        }
                        let n = i64::try_from(out.receipt).expect("receipt fits");
                        let width = usize::try_from(n % 97).expect("width");
                        assert_eq!(out.book_sequence, out.receipt * 10);
                        assert_eq!((out.wall_ns, out.monotonic_ns), (out.receipt + 1_000, out.receipt + 2_000));
                        assert_eq!((out.bids.len(), out.asks.len()), (width, width));
                        for (i, level) in out.bids.iter().chain(out.asks.iter()).enumerate() {
                            let i = i64::try_from(i).expect("index fits");
                            assert_eq!(*level, (n * 1_000 + i, n + i), "a torn read at {n}");
                        }
                        checked += 1;
                    }
                    checked
                })
            })
            .collect();
        let mut levels: Vec<(i64, i64)> = Vec::with_capacity(200);
        for n in 1..=writes {
            let width = usize::try_from(n % 97).expect("width");
            levels.clear();
            for i in 0..(2 * width) {
                let i = i64::try_from(i).expect("index fits");
                levels.push((n * 1_000 + i, n + i));
            }
            let (bids, asks) = levels.split_at(width);
            cells.write(slot, &book(bids, asks, u64::try_from(n).expect("n fits"))).expect("write");
        }
        done.store(true, Ordering::Release);
        for reader in readers {
            assert!(reader.join().expect("a reader saw no torn slot") > 0);
        }
    }
}

/// One series' latest value as its writer publishes it: `value` times 10^-`scale`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SeriesValue {
    pub value: i64,
    pub scale: u8,
    pub flags: u8,
    pub valid_ns: u64,
    pub receipt: u64,
    /// The wall-clock and monotonic stamps of the receipt that carried the value: wall time to
    /// place it among the world's events, monotonic time for its age and any deadline.
    pub wall_ns: u64,
    pub monotonic_ns: u64,
    /// The tape's stream id of the socket whose frame stated the value ([`NO_STREAM`] where none).
    pub stream_id: u64,
    /// The slot's sequence when a reader copied it.
    pub seq: u64,
}

/// A series' name among the cells: its party's and quantity's registry and code and its label,
/// after a first byte no book's name begins with.
fn series_name(party: (&[u8], &[u8]), quantity: (&[u8], &[u8]), label: &[u8]) -> Vec<u8> {
    let parts = [party.0, party.1, quantity.0, quantity.1, label];
    let mut name = Vec::with_capacity(parts.iter().map(|part| part.len() + 1).sum::<usize>() + 1);
    name.push(SERIES_NAME);
    for (i, part) in parts.into_iter().enumerate() {
        if i > 0 {
            name.push(0);
        }
        name.extend_from_slice(part);
    }
    name
}

#[cfg(test)]
mod series_tests {
    use super::*;

    /// A series is a cell like a book: named by party, quantity and label, read in another mapping,
    /// never confused with a book or with a series that differs by its label alone, and as many as
    /// its writer names.
    #[test]
    fn a_series_value_is_a_cell_named_by_party_quantity_and_label() {
        let file = std::env::temp_dir().join(format!("semarb-series-cells-test-{}", std::process::id()));
        let cells = Cells::create(&file, 9).expect("create");
        let brti = cells.series((b"party", b"cf benchmarks"), (b"quantity", b"BRTI"), b"BRTI").expect("slot");
        let bid = cells.series((b"party", b"deribit"), (b"quantity", b"implied volatility"), b"BTC-20DEC26-100000-C bid").expect("slot");
        let ask = cells.series((b"party", b"deribit"), (b"quantity", b"implied volatility"), b"BTC-20DEC26-100000-C ask").expect("slot");
        let book = cells.slot("kalshi", b"kalshi market", b"KXBTC").expect("slot");
        assert!(brti != bid && bid != ask && ask != book, "two names share a slot");
        let mut reader = CellsReader::open(&file).expect("open");
        assert_eq!(reader.run(), 9);
        let slot = reader.series((b"party", b"cf benchmarks"), (b"quantity", b"BRTI"), b"BRTI").expect("named");
        let mut out = SeriesValue::default();
        assert!(!reader.read_series(slot, &mut out), "an unpublished series reads as nothing");
        let value = SeriesValue { value: 10_123_456, scale: 2, flags: 0, valid_ns: 7, receipt: 42, wall_ns: 43, monotonic_ns: 44, stream_id: 45, seq: 0 };
        cells.write_series(brti, &value);
        assert!(reader.read_series(slot, &mut out));
        assert_eq!(out, SeriesValue { seq: 2, ..value });
        let (bid_read, ask_read) = (
            reader.series((b"party", b"deribit"), (b"quantity", b"implied volatility"), b"BTC-20DEC26-100000-C bid").expect("named"),
            reader.series((b"party", b"deribit"), (b"quantity", b"implied volatility"), b"BTC-20DEC26-100000-C ask").expect("named"),
        );
        cells.write_series(bid, &SeriesValue { value: 5_737, scale: 4, ..value.clone() });
        cells.write_series(ask, &SeriesValue { value: 5_912, scale: 4, ..value.clone() });
        let mut got = SeriesValue::default();
        assert!(reader.read_series(bid_read, &mut got) && got.value == 5_737, "the bid's value");
        assert!(reader.read_series(ask_read, &mut got) && got.value == 5_912, "the ask's value, not the bid's");
        assert!(reader.series((b"party", b"cf benchmarks"), (b"quantity", b"BRTI"), b"").is_none(), "a series with another label");
        assert!(reader.slot("kalshi", b"kalshi market", b"KXBTC").is_some_and(|found| found == book));
        // Far past the 65,536 series a fixed file once held.
        for n in 0..70_000u32 {
            let slot = cells.series((b"party", b"p"), (b"quantity", b"q"), n.to_string().as_bytes()).expect("a series past any fixed count");
            cells.write_series(slot, &SeriesValue { value: i64::from(n), ..value.clone() });
        }
        let last = reader.series((b"party", b"p"), (b"quantity", b"q"), b"69999").expect("the last series is named");
        assert!(reader.read_series(last, &mut got) && got.value == 69_999);
        drop(cells);
        let _ = std::fs::remove_file(&file);
        let _ = std::fs::remove_file(file.with_extension("changes"));
        for kind in ['d', 'n', 'l'] {
            let mut index = 0;
            while std::fs::remove_file(segment_path(&file, kind, index)).is_ok() {
                index += 1;
            }
        }
    }
}
