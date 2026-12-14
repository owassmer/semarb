//! Book cells in shared memory: the latest state of every book, one slot per book, for readers
//! in any process.
//!
//! A slot is interned once per book by name (origin, registry, code) and keeps its number for the
//! file's life. Each slot has one writer, which publishes a book's whole state under a seqlock:
//! the slot's sequence is odd while the writer stores and even once it has, so a reader copies the
//! slot, checks the sequence did not move and was even, and otherwise copies again. A reader never
//! waits on the writer and the writer never learns a reader exists. The state is the book's best
//! levels on each side as whole numbers of each side's own decimal units, the venue's sequence for
//! the book, the receipt that last changed it, its epoch and the receipt's stamp, so a reader that
//! uses a cell cites (slot, receipt) and replay from the tape gives the same cell.
//!
//! The file's layout, every word little-endian and 8-aligned: a header, the names of the slots
//! (each written once, before the slot count that publishes it), then the slots.

use std::collections::HashMap;
use std::fs::{File, OpenOptions};
use std::io;
use std::os::unix::fs::OpenOptionsExt;
use std::path::Path;
use std::sync::atomic::{fence, Ordering};

use super::{invalid, to_u64, Map};

// classified(wire_fact): the file's magic, "SMBCELL1" read as a little-endian word
const MAGIC: u64 = u64::from_le_bytes(*b"SMBCELL1");
// Header words, by byte offset.
// classified(wire_fact): header word offset of the magic
const H_MAGIC: usize = 0;
// classified(wire_fact): header word offset of the slot capacity
const H_CAPACITY: usize = 8;
// classified(wire_fact): header word offset of the levels a slot keeps per side
const H_DEPTH: usize = 16;
// classified(wire_fact): header word offset of the slots published so far
const H_SLOTS: usize = 24;
// classified(wire_fact): header word offset of the writer's run, so a reader sees a replaced file
const H_RUN: usize = 32;
// classified(wire_fact): the header's length in bytes
const HEADER: usize = 64;
// classified(wire_fact): bytes kept for a slot's name: its length word, then origin, registry and code joined by zero bytes
const NAME: usize = 256;
// Slot words, by byte offset within the slot.
// classified(wire_fact): slot word offset of the seqlock sequence
const S_SEQ: usize = 0;
// classified(wire_fact): slot word offset of the venue's own sequence for the book
const S_BOOK_SEQUENCE: usize = 8;
// classified(wire_fact): slot word offset of the receipt that last changed the book
const S_RECEIPT: usize = 16;
// classified(wire_fact): slot word offset of the book's epoch
const S_EPOCH: usize = 24;
// classified(wire_fact): slot word offset of the receipt's stamp in nanoseconds
const S_STAMP: usize = 32;
// classified(wire_fact): slot word offset of the scales and flags
const S_SCALES: usize = 40;
// classified(wire_fact): slot word offset of the two sides' level counts
const S_COUNTS: usize = 48;
// classified(wire_fact): the slot header's length in bytes; the levels follow it
const SLOT_HEADER: usize = 64;
// classified(wire_fact): bytes of one level, a price word and a quantity word
const LEVEL: usize = 16;

// classified(wire_fact): flag bit, the book has more levels on a side than the slot keeps
/// The book has more levels on a side than a slot keeps; the slot holds the best of them.
pub const OVERFLOW: u8 = 1;
// classified(wire_fact): flag bit, the book is retired or halted
/// There is no book: the subscription retired it, or the venue halted it.
pub const NO_BOOK: u8 = 2;
// classified(wire_fact): flag bit, the venue states no sequence for the book
/// The venue states no sequence for the book; the cell's sequence word is 0 and means nothing.
pub const NO_SEQUENCE: u8 = 8;
// classified(wire_fact): flag bit, a figure of the book is no 64-bit decimal
/// A figure of the book is no decimal 64 bits hold, so the slot carries no levels; the book is
/// read from the fold's exact ladder instead.
pub const NOT_INTEGER: u8 = 4;

/// One book's state as its writer publishes it.
pub struct CellBook<'a> {
    pub book_sequence: u64,
    pub receipt: u64,
    pub epoch: u64,
    pub stamp_ns: u64,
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
    pub stamp_ns: u64,
    pub bid_scales: (u8, u8),
    pub ask_scales: (u8, u8),
    pub flags: u8,
    pub bids: Vec<(i64, i64)>,
    pub asks: Vec<(i64, i64)>,
}

fn slot_bytes(depth: usize) -> Option<usize> {
    depth.checked_mul(2)?.checked_mul(LEVEL)?.checked_add(SLOT_HEADER)
}

fn region_bytes(capacity: usize, depth: usize) -> Option<usize> {
    HEADER
        .checked_add(capacity.checked_mul(NAME)?)?
        .checked_add(capacity.checked_mul(slot_bytes(depth)?)?)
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

struct Layout {
    capacity: usize,
    depth: usize,
}

impl Layout {
    fn name_at(&self, slot: usize) -> usize {
        HEADER + slot * NAME
    }

    fn slot_at(&self, slot: usize) -> usize {
        HEADER + self.capacity * NAME + slot * (SLOT_HEADER + 2 * self.depth * LEVEL)
    }
}

/// The one writer of a capture's book cells.
pub struct CellsWriter {
    map: Map,
    _file: File,
    layout: Layout,
    slots: HashMap<Vec<u8>, u32>,
}

impl CellsWriter {
    /// A new cells file at `path` with room for `capacity` books of `depth` levels a side, for
    /// the writer's run `run`. The file is sparse: a slot takes memory once it is written.
    pub fn create(path: &Path, capacity: u32, depth: u16, run: u64) -> io::Result<Self> {
        let capacity = usize::try_from(capacity).map_err(|_| invalid("capacity"))?;
        let depth = usize::from(depth);
        if capacity == 0 || depth == 0 {
            return Err(invalid("a cells file holds at least one book of one level"));
        }
        let len = region_bytes(capacity, depth).ok_or_else(|| invalid("cells region size overflows"))?;
        let file = OpenOptions::new().read(true).write(true).create(true).truncate(true).mode(0o644).open(path)?;
        file.set_len(to_u64(len))?;
        let map = Map::of(&file, len, true)?;
        map.atomic_u64(H_CAPACITY).store(to_u64(capacity), Ordering::Relaxed);
        map.atomic_u64(H_DEPTH).store(to_u64(depth), Ordering::Relaxed);
        map.atomic_u64(H_SLOTS).store(0, Ordering::Relaxed);
        map.atomic_u64(H_RUN).store(run, Ordering::Relaxed);
        map.atomic_u64(H_MAGIC).store(MAGIC, Ordering::Release);
        Ok(Self { map, _file: file, layout: Layout { capacity, depth }, slots: HashMap::new() })
    }

    /// The slot of a book, by its origin and its listing's registry and code: the same slot for
    /// the file's life, interned and published to readers the first time the book is named.
    pub fn slot(&mut self, origin: &str, registry: &[u8], code: &[u8]) -> io::Result<u32> {
        let name = name_of(origin, registry, code);
        if let Some(slot) = self.slots.get(&name) {
            return Ok(*slot);
        }
        if name.len() + 8 > NAME {
            return Err(invalid("a book's name is longer than a cell keeps"));
        }
        let next = self.slots.len();
        if next >= self.layout.capacity {
            return Err(invalid("the cells file holds no more books"));
        }
        let at = self.layout.name_at(next);
        self.map.copy_in(at + 8, &name);
        self.map.atomic_u64(at).store(to_u64(name.len()), Ordering::Relaxed);
        let slot = u32::try_from(next).map_err(|_| invalid("slot number"))?;
        self.slots.insert(name, slot);
        // The name is in place before the count that publishes it.
        self.map.atomic_u64(H_SLOTS).store(to_u64(next + 1), Ordering::Release);
        Ok(slot)
    }

    /// Publish `book` as the state of `slot`: the best `depth` levels a side, flagged
    /// [`OVERFLOW`] where a side has more.
    pub fn write(&self, slot: u32, book: &CellBook<'_>) {
        let slot = usize::try_from(slot).expect("u32 fits usize");
        assert!(slot < self.layout.capacity, "a slot this file has");
        let base = self.layout.slot_at(slot);
        let depth = self.layout.depth;
        let bids = &book.bids[..book.bids.len().min(depth)];
        let asks = &book.asks[..book.asks.len().min(depth)];
        let overflow = if book.bids.len() > depth || book.asks.len() > depth { OVERFLOW } else { 0 };
        let seq = self.map.atomic_u64(base + S_SEQ);
        let at = seq.load(Ordering::Relaxed);
        seq.store(at.wrapping_add(1), Ordering::Relaxed);
        // The odd sequence is visible before any word of the state changes.
        fence(Ordering::Release);
        let word = |offset: usize, value: u64| self.map.atomic_u64(base + offset).store(value, Ordering::Relaxed);
        word(S_BOOK_SEQUENCE, book.book_sequence);
        word(S_RECEIPT, book.receipt);
        word(S_EPOCH, book.epoch);
        word(S_STAMP, book.stamp_ns);
        word(S_SCALES, scales_word(book.bid_scales, book.ask_scales, book.flags | overflow));
        word(S_COUNTS, counts_word(bids.len(), asks.len()));
        for (i, (price, qty)) in bids.iter().chain(asks.iter()).enumerate() {
            let side = if i < bids.len() { 0 } else { depth };
            let index = if i < bids.len() { i } else { i - bids.len() };
            let level = base + SLOT_HEADER + (side + index) * LEVEL;
            word(level - base, price.cast_unsigned());
            word(level - base + 8, qty.cast_unsigned());
        }
        // Every word is in place before the even sequence that publishes them.
        seq.store(at.wrapping_add(2), Ordering::Release);
    }
}

/// A reader of a capture's book cells, in any process.
pub struct CellsReader {
    map: Map,
    _file: File,
    layout: Layout,
    run: u64,
    known: usize,
    slots: HashMap<Vec<u8>, u32>,
}

impl CellsReader {
    /// Map the cells file at `path` for reading.
    pub fn open(path: &Path) -> io::Result<Self> {
        let file = File::open(path)?;
        let len = usize::try_from(file.metadata()?.len()).map_err(|_| invalid("cells file size"))?;
        let map = Map::of(&file, len, false)?;
        if map.atomic_u64(H_MAGIC).load(Ordering::Acquire) != MAGIC {
            return Err(invalid("not a cells file"));
        }
        let capacity = usize::try_from(map.atomic_u64(H_CAPACITY).load(Ordering::Relaxed)).map_err(|_| invalid("capacity"))?;
        let depth = usize::try_from(map.atomic_u64(H_DEPTH).load(Ordering::Relaxed)).map_err(|_| invalid("depth"))?;
        if region_bytes(capacity, depth) != Some(len) {
            return Err(invalid("the cells file's size is not its header's"));
        }
        let run = map.atomic_u64(H_RUN).load(Ordering::Relaxed);
        Ok(Self { map, _file: file, layout: Layout { capacity, depth }, run, known: 0, slots: HashMap::new() })
    }

    /// The writer's run the file was created for.
    pub fn run(&self) -> u64 {
        self.run
    }

    /// Read the names of the slots published since the last call.
    fn refresh(&mut self) {
        let published = usize::try_from(self.map.atomic_u64(H_SLOTS).load(Ordering::Acquire)).expect("slot count fits usize");
        while self.known < published.min(self.layout.capacity) {
            let at = self.layout.name_at(self.known);
            let len = usize::try_from(self.map.atomic_u64(at).load(Ordering::Relaxed)).expect("name length fits usize");
            let mut name = vec![0; len.min(NAME - 8)];
            self.map.copy_out(at + 8, &mut name);
            let slot = u32::try_from(self.known).expect("slot number fits u32");
            self.slots.insert(name, slot);
            self.known += 1;
        }
    }

    /// The slot of a book, once its writer has named it.
    pub fn slot(&mut self, origin: &str, registry: &[u8], code: &[u8]) -> Option<u32> {
        let name = name_of(origin, registry, code);
        if let Some(slot) = self.slots.get(&name) {
            return Some(*slot);
        }
        self.refresh();
        self.slots.get(&name).copied()
    }

    /// Copy `slot`'s state into `out`, consistent as of one publication. `false` when the
    /// writer has not published the slot yet.
    pub fn read(&self, slot: u32, out: &mut CellRead) -> bool {
        let slot = usize::try_from(slot).expect("u32 fits usize");
        assert!(slot < self.layout.capacity, "a slot this file has");
        let base = self.layout.slot_at(slot);
        let depth = self.layout.depth;
        let seq = self.map.atomic_u64(base + S_SEQ);
        let word = |offset: usize| self.map.atomic_u64(base + offset).load(Ordering::Relaxed);
        loop {
            let before = seq.load(Ordering::Acquire);
            if before == 0 {
                return false;
            }
            if before & 1 == 1 {
                std::hint::spin_loop();
                continue;
            }
            let scales = word(S_SCALES).to_le_bytes();
            let counts = word(S_COUNTS);
            let bids = usize::try_from(counts >> 32).expect("count fits usize").min(depth);
            let asks = usize::try_from(counts & 0xffff_ffff).expect("count fits usize").min(depth);
            out.book_sequence = word(S_BOOK_SEQUENCE);
            out.receipt = word(S_RECEIPT);
            out.epoch = word(S_EPOCH);
            out.stamp_ns = word(S_STAMP);
            out.bid_scales = (scales[0], scales[1]);
            out.ask_scales = (scales[2], scales[3]);
            out.flags = scales[4];
            out.bids.clear();
            out.asks.clear();
            for i in 0..bids {
                let level = SLOT_HEADER + i * LEVEL;
                out.bids.push((word(level).cast_signed(), word(level + 8).cast_signed()));
            }
            for i in 0..asks {
                let level = SLOT_HEADER + (depth + i) * LEVEL;
                out.asks.push((word(level).cast_signed(), word(level + 8).cast_signed()));
            }
            // Every word above was read before the sequence is read again.
            fence(Ordering::Acquire);
            if seq.load(Ordering::Relaxed) == before {
                out.seq = before;
                return true;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;

    fn path(name: &str) -> std::path::PathBuf {
        std::env::temp_dir().join(format!("semarb-cells-test-{name}-{}", std::process::id()))
    }

    fn book<'a>(bids: &'a [(i64, i64)], asks: &'a [(i64, i64)], receipt: u64) -> CellBook<'a> {
        CellBook {
            book_sequence: receipt * 10,
            receipt,
            epoch: 3,
            stamp_ns: receipt + 1_000,
            bid_scales: (2, 0),
            ask_scales: (2, 0),
            flags: 0,
            bids,
            asks,
        }
    }

    #[test]
    fn a_reader_in_another_mapping_finds_a_book_by_name_and_reads_what_was_published() {
        let file = path("roundtrip");
        let mut writer = CellsWriter::create(&file, 4, 3, 77).expect("create");
        let a = writer.slot("kalshi", b"kalshi market", b"MRUB").expect("slot");
        let b = writer.slot("polymarket-us", b"polymarket-us market", b"slug").expect("slot");
        assert_eq!((a, b), (0, 1));
        assert_eq!(writer.slot("kalshi", b"kalshi market", b"MRUB").expect("slot"), a);
        let mut reader = CellsReader::open(&file).expect("open");
        assert_eq!(reader.run(), 77);
        let slot = reader.slot("kalshi", b"kalshi market", b"MRUB").expect("named");
        let mut out = CellRead::default();
        assert!(!reader.read(slot, &mut out), "an unpublished slot reads as nothing");
        writer.write(a, &book(&[(280, 142), (270, 10)], &[(300, 5)], 9));
        assert!(reader.read(slot, &mut out));
        assert_eq!(out.bids, vec![(280, 142), (270, 10)]);
        assert_eq!(out.asks, vec![(300, 5)]);
        assert_eq!((out.receipt, out.book_sequence, out.epoch, out.stamp_ns), (9, 90, 3, 1_009));
        assert_eq!((out.bid_scales, out.flags, out.seq), ((2, 0), 0, 2));
        assert!(reader.slot("kalshi", b"kalshi market", b"NONE").is_none());
        let _ = std::fs::remove_file(&file);
    }

    #[test]
    fn a_side_deeper_than_a_slot_keeps_its_best_levels_and_is_flagged() {
        let file = path("overflow");
        let mut writer = CellsWriter::create(&file, 1, 2, 1).expect("create");
        let slot = writer.slot("o", b"r", b"c").expect("slot");
        writer.write(slot, &book(&[(5, 1), (4, 1), (3, 1)], &[(6, 1)], 1));
        let reader = CellsReader::open(&file).expect("open");
        let mut out = CellRead::default();
        assert!(reader.read(slot, &mut out));
        assert_eq!(out.bids, vec![(5, 1), (4, 1)]);
        assert_eq!(out.flags & OVERFLOW, OVERFLOW);
        writer.write(slot, &CellBook { flags: NO_BOOK, ..book(&[], &[], 2) });
        assert!(reader.read(slot, &mut out));
        assert_eq!((out.flags, out.bids.len(), out.asks.len()), (NO_BOOK, 0, 0));
        assert_eq!(CellsWriter::create(&path("full"), 1, 1, 1).and_then(|mut w| {
            w.slot("o", b"r", b"a")?;
            w.slot("o", b"r", b"b")
        }).map_err(|e| e.kind()), Err(io::ErrorKind::InvalidData));
        let _ = std::fs::remove_file(&file);
        let _ = std::fs::remove_file(path("full"));
    }

    /// Every word of every publication is a function of one counter, so a reader that saw words
    /// of two publications would see them disagree. A fixed count of writes and reads, never a
    /// time, decides what is checked.
    #[test]
    fn no_reader_ever_sees_a_slot_halfway_through_a_publication() {
        let file = path("torn");
        let depth = 16;
        let mut writer = CellsWriter::create(&file, 1, depth, 5).expect("create");
        let slot = writer.slot("o", b"r", b"c").expect("slot");
        let writes = 200_000_i64;
        let reads = 400_000_usize;
        let done = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let readers: Vec<_> = (0..3)
            .map(|_| {
                let file = file.clone();
                let done = Arc::clone(&done);
                std::thread::spawn(move || {
                    let reader = CellsReader::open(&file).expect("open");
                    let mut out = CellRead::default();
                    let mut seen = 0_usize;
                    let mut checked = 0_usize;
                    while checked < reads && !(done.load(Ordering::Acquire) && checked > 0) {
                        if !reader.read(slot, &mut out) {
                            std::hint::spin_loop();
                            continue;
                        }
                        let n = i64::try_from(out.receipt).expect("receipt fits");
                        let width = usize::try_from(n % 16).expect("width");
                        assert_eq!(out.book_sequence, out.receipt * 10);
                        assert_eq!(out.stamp_ns, out.receipt + 1_000);
                        assert_eq!((out.bids.len(), out.asks.len()), (width, width));
                        for (i, level) in out.bids.iter().chain(out.asks.iter()).enumerate() {
                            let i = i64::try_from(i).expect("index fits");
                            assert_eq!(*level, (n * 100 + i, n + i), "a torn read at {n}");
                        }
                        seen = seen.max(usize::try_from(n).expect("n fits"));
                        checked += 1;
                    }
                    (checked, seen)
                })
            })
            .collect();
        let mut levels: Vec<(i64, i64)> = Vec::with_capacity(32);
        for n in 1..=writes {
            let width = usize::try_from(n % 16).expect("width");
            levels.clear();
            for i in 0..(2 * width) {
                let i = i64::try_from(i).expect("index fits");
                levels.push((n * 100 + i, n + i));
            }
            let (bids, asks) = levels.split_at(width);
            let receipt = u64::try_from(n).expect("n fits");
            writer.write(slot, &book(bids, asks, receipt));
        }
        done.store(true, Ordering::Release);
        for reader in readers {
            let (checked, _seen) = reader.join().expect("a reader saw no torn slot");
            assert!(checked > 0);
        }
        let _ = std::fs::remove_file(&file);
    }
}

// Series cells: the latest value of each published series (an index, a reference rate, a
// price a venue publishes as a series), one slot per series, under the same seqlock.
// classified(wire_fact): a series file's magic, "SMBSERI1" read as a little-endian word
const SERIES_MAGIC: u64 = u64::from_le_bytes(*b"SMBSERI1");
// classified(wire_fact): slot word offset of a series' value
const V_VALUE: usize = 8;
// classified(wire_fact): slot word offset of the value's scale and the slot's flags
const V_SCALE: usize = 16;
// classified(wire_fact): slot word offset of the publisher's own time for the value
const V_VALID: usize = 24;
// classified(wire_fact): slot word offset of the receipt that carried the value
const V_RECEIPT: usize = 32;
// classified(wire_fact): slot word offset of the receipt's stamp
const V_STAMP: usize = 40;
// classified(wire_fact): a series slot's length in bytes
const SERIES_SLOT: usize = 64;

// classified(wire_fact): flag bit, the publisher states no time for the value
/// The publisher states no time for the value; the slot's valid time is 0 and means nothing.
pub const NO_VALID_TIME: u8 = 16;

/// One series' latest value as its writer publishes it: `value` times 10^-`scale`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SeriesValue {
    pub value: i64,
    pub scale: u8,
    pub flags: u8,
    pub valid_ns: u64,
    pub receipt: u64,
    pub stamp_ns: u64,
    /// The slot's sequence when a reader copied it.
    pub seq: u64,
}

fn series_bytes(capacity: usize) -> Option<usize> {
    HEADER.checked_add(capacity.checked_mul(NAME)?)?.checked_add(capacity.checked_mul(SERIES_SLOT)?)
}

fn series_name(party: (&[u8], &[u8]), quantity: (&[u8], &[u8])) -> Vec<u8> {
    let mut name = Vec::with_capacity(party.0.len() + party.1.len() + quantity.0.len() + quantity.1.len() + 3);
    for (i, part) in [party.0, party.1, quantity.0, quantity.1].into_iter().enumerate() {
        if i > 0 {
            name.push(0);
        }
        name.extend_from_slice(part);
    }
    name
}

fn series_slot_at(capacity: usize, slot: usize) -> usize {
    HEADER + capacity * NAME + slot * SERIES_SLOT
}

/// The one writer of a capture's series cells.
pub struct SeriesWriter {
    map: Map,
    _file: File,
    capacity: usize,
    slots: HashMap<Vec<u8>, u32>,
}

impl SeriesWriter {
    /// A new series file at `path` with room for `capacity` series, for the writer's run `run`.
    pub fn create(path: &Path, capacity: u32, run: u64) -> io::Result<Self> {
        let capacity = usize::try_from(capacity).map_err(|_| invalid("capacity"))?;
        if capacity == 0 {
            return Err(invalid("a series file holds at least one series"));
        }
        let len = series_bytes(capacity).ok_or_else(|| invalid("series region size overflows"))?;
        let file = OpenOptions::new().read(true).write(true).create(true).truncate(true).mode(0o644).open(path)?;
        file.set_len(to_u64(len))?;
        let map = Map::of(&file, len, true)?;
        map.atomic_u64(H_CAPACITY).store(to_u64(capacity), Ordering::Relaxed);
        map.atomic_u64(H_SLOTS).store(0, Ordering::Relaxed);
        map.atomic_u64(H_RUN).store(run, Ordering::Relaxed);
        map.atomic_u64(H_MAGIC).store(SERIES_MAGIC, Ordering::Release);
        Ok(Self { map, _file: file, capacity, slots: HashMap::new() })
    }

    /// The slot of a series, by its party's and its quantity's registry and code: the same slot
    /// for the file's life, published to readers the first time the series is named.
    pub fn slot(&mut self, party: (&[u8], &[u8]), quantity: (&[u8], &[u8])) -> io::Result<u32> {
        let name = series_name(party, quantity);
        if let Some(slot) = self.slots.get(&name) {
            return Ok(*slot);
        }
        if name.len() + 8 > NAME {
            return Err(invalid("a series' name is longer than a cell keeps"));
        }
        let next = self.slots.len();
        if next >= self.capacity {
            return Err(invalid("the series file holds no more series"));
        }
        let at = HEADER + next * NAME;
        self.map.copy_in(at + 8, &name);
        self.map.atomic_u64(at).store(to_u64(name.len()), Ordering::Relaxed);
        let slot = u32::try_from(next).map_err(|_| invalid("slot number"))?;
        self.slots.insert(name, slot);
        self.map.atomic_u64(H_SLOTS).store(to_u64(next + 1), Ordering::Release);
        Ok(slot)
    }

    /// Publish `value` as the latest of `slot`'s series.
    pub fn write(&self, slot: u32, value: &SeriesValue) {
        let slot = usize::try_from(slot).expect("u32 fits usize");
        assert!(slot < self.capacity, "a slot this file has");
        let base = series_slot_at(self.capacity, slot);
        let seq = self.map.atomic_u64(base + S_SEQ);
        let at = seq.load(Ordering::Relaxed);
        seq.store(at.wrapping_add(1), Ordering::Relaxed);
        fence(Ordering::Release);
        let word = |offset: usize, word: u64| self.map.atomic_u64(base + offset).store(word, Ordering::Relaxed);
        word(V_VALUE, value.value.cast_unsigned());
        word(V_SCALE, u64::from_le_bytes([value.scale, value.flags, 0, 0, 0, 0, 0, 0]));
        word(V_VALID, value.valid_ns);
        word(V_RECEIPT, value.receipt);
        word(V_STAMP, value.stamp_ns);
        seq.store(at.wrapping_add(2), Ordering::Release);
    }
}

/// A reader of a capture's series cells, in any process.
pub struct SeriesReader {
    map: Map,
    _file: File,
    capacity: usize,
    run: u64,
    known: usize,
    slots: HashMap<Vec<u8>, u32>,
}

impl SeriesReader {
    /// Map the series file at `path` for reading.
    pub fn open(path: &Path) -> io::Result<Self> {
        let file = File::open(path)?;
        let len = usize::try_from(file.metadata()?.len()).map_err(|_| invalid("series file size"))?;
        let map = Map::of(&file, len, false)?;
        if map.atomic_u64(H_MAGIC).load(Ordering::Acquire) != SERIES_MAGIC {
            return Err(invalid("not a series file"));
        }
        let capacity = usize::try_from(map.atomic_u64(H_CAPACITY).load(Ordering::Relaxed)).map_err(|_| invalid("capacity"))?;
        if series_bytes(capacity) != Some(len) {
            return Err(invalid("the series file's size is not its header's"));
        }
        let run = map.atomic_u64(H_RUN).load(Ordering::Relaxed);
        Ok(Self { map, _file: file, capacity, run, known: 0, slots: HashMap::new() })
    }

    /// The writer's run the file was created for.
    pub fn run(&self) -> u64 {
        self.run
    }

    /// The slot of a series, once its writer has named it.
    pub fn slot(&mut self, party: (&[u8], &[u8]), quantity: (&[u8], &[u8])) -> Option<u32> {
        let name = series_name(party, quantity);
        if let Some(slot) = self.slots.get(&name) {
            return Some(*slot);
        }
        let published = usize::try_from(self.map.atomic_u64(H_SLOTS).load(Ordering::Acquire)).expect("slot count fits usize");
        while self.known < published.min(self.capacity) {
            let at = HEADER + self.known * NAME;
            let len = usize::try_from(self.map.atomic_u64(at).load(Ordering::Relaxed)).expect("name length fits usize");
            let mut stated = vec![0; len.min(NAME - 8)];
            self.map.copy_out(at + 8, &mut stated);
            self.slots.insert(stated, u32::try_from(self.known).expect("slot number fits u32"));
            self.known += 1;
        }
        self.slots.get(&name).copied()
    }

    /// Copy `slot`'s latest value into `out`, consistent as of one publication. `false` when the
    /// writer has not published the slot yet.
    pub fn read(&self, slot: u32, out: &mut SeriesValue) -> bool {
        let slot = usize::try_from(slot).expect("u32 fits usize");
        assert!(slot < self.capacity, "a slot this file has");
        let base = series_slot_at(self.capacity, slot);
        let seq = self.map.atomic_u64(base + S_SEQ);
        let word = |offset: usize| self.map.atomic_u64(base + offset).load(Ordering::Relaxed);
        loop {
            let before = seq.load(Ordering::Acquire);
            if before == 0 {
                return false;
            }
            if before & 1 == 1 {
                std::hint::spin_loop();
                continue;
            }
            let scale = word(V_SCALE).to_le_bytes();
            out.value = word(V_VALUE).cast_signed();
            out.scale = scale[0];
            out.flags = scale[1];
            out.valid_ns = word(V_VALID);
            out.receipt = word(V_RECEIPT);
            out.stamp_ns = word(V_STAMP);
            fence(Ordering::Acquire);
            if seq.load(Ordering::Relaxed) == before {
                out.seq = before;
                return true;
            }
        }
    }
}

#[cfg(test)]
mod series_tests {
    use super::*;

    #[test]
    fn a_series_value_is_read_in_another_mapping_by_its_party_and_quantity() {
        let file = std::env::temp_dir().join(format!("semarb-series-test-{}", std::process::id()));
        let mut writer = SeriesWriter::create(&file, 4, 9).expect("create");
        let brti = writer.slot((b"party", b"cf benchmarks"), (b"quantity", b"BRTI")).expect("slot");
        let eth = writer.slot((b"party", b"cf benchmarks"), (b"quantity", b"ETHUSD_RTI")).expect("slot");
        assert_eq!((brti, eth), (0, 1));
        let mut reader = SeriesReader::open(&file).expect("open");
        assert_eq!(reader.run(), 9);
        let slot = reader.slot((b"party", b"cf benchmarks"), (b"quantity", b"BRTI")).expect("named");
        let mut out = SeriesValue::default();
        assert!(!reader.read(slot, &mut out), "an unpublished series reads as nothing");
        let value = SeriesValue { value: 10_123_456, scale: 2, flags: 0, valid_ns: 7, receipt: 42, stamp_ns: 43, seq: 0 };
        writer.write(brti, &value);
        assert!(reader.read(slot, &mut out));
        assert_eq!(out, SeriesValue { seq: 2, ..value });
        assert!(reader.slot((b"party", b"cf benchmarks"), (b"quantity", b"NONE")).is_none());
        assert!(CellsReader::open(&file).is_err(), "a series file is no book cells file");
        let _ = std::fs::remove_file(&file);
    }
}
