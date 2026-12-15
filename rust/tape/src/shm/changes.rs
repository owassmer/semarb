//! The market plane's change feed: an entry for every change a writer makes to the cells (a
//! book, a series' value, an origin's halt, a listing's end) and for every print a socket reads,
//! in one ring that any process follows.
//!
//! A frame can change several books and carry several prints, so the changes one receipt makes
//! are published as one run: the writer reserves the run's entries in one step, writes them, and
//! publishes each by writing its position last. A reader hands over a run only once every entry
//! of it is published, so nothing a receipt changed is seen before the rest of what it changed.
//! Runs of different sockets come in the order their writers reserved them; one socket's runs
//! come in its receipt order, and each entry states its receipt.
//!
//! The ring holds the newest `capacity` entries. A reader that falls further behind finds the
//! entry it wants overwritten and is told so ([`Gap`]), with the positions it did not see; the
//! cells it reads hold the latest state of everything those entries named. Nothing is skipped
//! silently, and a writer never waits for a reader.

use std::fs::{File, OpenOptions};
use std::io;
use std::os::unix::fs::OpenOptionsExt;
use std::path::Path;
use std::sync::atomic::{fence, Ordering};

use super::{invalid, sleep_until_changed, to_u64, wake_all, Map};

// classified(wire_fact): the change feed's magic, "SMBCHNG1" read as a little-endian word
const MAGIC: u64 = u64::from_le_bytes(*b"SMBCHNG1");
// classified(wire_fact): header word offset of the magic
const H_MAGIC: usize = 0;
// classified(wire_fact): header word offset of the writer's run, so a reader sees a replaced file
const H_RUN: usize = 8;
// classified(wire_fact): header word offset of the entries the ring holds, a power of two
const H_CAPACITY: usize = 16;
// classified(wire_fact): header word offset of the next position a writer reserves
const H_RESERVED: usize = 24;
// classified(wire_fact): header word offset of the word readers sleep on, bumped at every run
const H_WAKE: usize = 32;
// classified(wire_fact): the header's length in bytes, one page
const HEADER: usize = 4096;
// classified(wire_fact): an entry's length in bytes, two cache lines
const ENTRY: usize = 128;
// classified(wire_fact): entry word offset of its position plus one, written last; 0 while it is written or never was
const E_PUBLISHED: usize = 0;
// classified(wire_fact): entry word offset of the receipt that made the change
const E_RECEIPT: usize = 8;
// classified(wire_fact): entry word offset of the tape's stream id of the socket that read it
const E_STREAM: usize = 16;
// classified(wire_fact): entry word offset of the position of its run's first entry
const E_FIRST: usize = 24;
// classified(wire_fact): entry word offset of its run's length, its kind, a print's side and scales
const E_SHAPE: usize = 32;
// classified(wire_fact): entry word offset of the slot it names
const E_SLOT: usize = 40;
// classified(wire_fact): entry word offset of the slot's sequence after the change
const E_CELL_SEQ: usize = 48;
// classified(wire_fact): entry word offset of the receipt's monotonic stamp
const E_MONOTONIC: usize = 56;
// classified(wire_fact): entry word offset of the receipt's wall-clock stamp
const E_WALL: usize = 64;
// classified(wire_fact): entry word offset of a print's price
const E_PRICE: usize = 72;
// classified(wire_fact): entry word offset of a print's quantity
const E_QUANTITY: usize = 80;

/// The side a print's taker took, as the venue states it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Side {
    /// The taker bought: the print lifted an ask.
    Buy,
    /// The taker sold: the print hit a bid.
    Sell,
    /// The venue states no taker's side.
    Unstated,
}

/// A trade the venue reported, in the decimal units its book's cell states figures in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Print {
    /// A whole number of 10^-`price_scale`.
    pub price: i64,
    /// A whole number of 10^-`quantity_scale`.
    pub quantity: i64,
    pub price_scale: u8,
    pub quantity_scale: u8,
    pub side: Side,
}

/// One change, as its writer states it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Change {
    /// A book's cell changed; its sequence after the change is `cell_seq`.
    Book { slot: u32, cell_seq: u64 },
    /// A series' cell changed.
    Series { slot: u32, cell_seq: u64 },
    /// A print of the book at `slot`, carried whole by the entry: a print has no cell.
    Print { slot: u32, print: Print },
    /// An origin's halt began or ended; `slot` is the origin's own.
    Origin { slot: u32, cell_seq: u64 },
    /// The listing of the book at `slot` ended: every origin's book of it reads as no book.
    Ended { slot: u32 },
}

/// The receipt that made a run of changes, as its writer states it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Made {
    pub receipt: u64,
    /// The tape's stream id of the socket that read the frame (0 where no socket did).
    pub stream_id: u64,
    pub wall_ns: u64,
    pub monotonic_ns: u64,
}

/// One entry as a reader took it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Taken {
    /// Its place in the feed, counted from the feed's first entry.
    pub position: u64,
    pub made: Made,
    pub change: Change,
}

/// Entries this reader had not taken were overwritten: the positions from `from` up to but not
/// including `to`. The reader goes on from `to`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Gap {
    pub from: u64,
    pub to: u64,
}

fn side_byte(side: Side) -> u8 {
    match side {
        Side::Buy => 1,
        Side::Sell => 2,
        Side::Unstated => 3,
    }
}

fn side_of(byte: u8) -> Option<Side> {
    match byte {
        1 => Some(Side::Buy),
        2 => Some(Side::Sell),
        3 => Some(Side::Unstated),
        _ => None,
    }
}

/// The kind byte, a print's side and scales, and the change's slot, cell sequence, price and
/// quantity words.
fn words_of(change: &Change) -> ([u8; 4], u32, u64, u64, u64) {
    match *change {
        Change::Book { slot, cell_seq } => ([1, 0, 0, 0], slot, cell_seq, 0, 0),
        Change::Series { slot, cell_seq } => ([2, 0, 0, 0], slot, cell_seq, 0, 0),
        Change::Print { slot, print } => (
            [3, side_byte(print.side), print.price_scale, print.quantity_scale],
            slot,
            0,
            print.price.cast_unsigned(),
            print.quantity.cast_unsigned(),
        ),
        Change::Origin { slot, cell_seq } => ([4, 0, 0, 0], slot, cell_seq, 0, 0),
        Change::Ended { slot } => ([5, 0, 0, 0], slot, 0, 0, 0),
    }
}

fn change_of(shape: [u8; 4], slot: u32, cell_seq: u64, price: u64, quantity: u64) -> Option<Change> {
    match shape[0] {
        1 => Some(Change::Book { slot, cell_seq }),
        2 => Some(Change::Series { slot, cell_seq }),
        3 => Some(Change::Print {
            slot,
            print: Print {
                price: price.cast_signed(),
                quantity: quantity.cast_signed(),
                price_scale: shape[2],
                quantity_scale: shape[3],
                side: side_of(shape[1])?,
            },
        }),
        4 => Some(Change::Origin { slot, cell_seq }),
        5 => Some(Change::Ended { slot }),
        _ => None,
    }
}

fn shape_word(count: u32, kind: [u8; 4]) -> u64 {
    u64::from(count) | (u64::from(u32::from_le_bytes(kind)) << 32)
}

/// A mapping shared by the threads of one process: every word of it is accessed atomically, and
/// an entry's words are written by the one writer that reserved its position.
struct Shared(Map);

// SAFETY: as above; no reference into the mapping outlives a call.
unsafe impl Sync for Shared {}

/// The writer of a capture's change feed, shared by every thread that changes the cells.
pub struct ChangesWriter {
    map: Shared,
    _file: File,
    mask: u64,
}

impl ChangesWriter {
    /// A new change feed at `path` holding the newest `capacity` entries (a power of two), for the
    /// writer's run `run`. The file is sparse: an entry takes memory once it is written.
    pub fn create(path: &Path, capacity: usize, run: u64) -> io::Result<Self> {
        if !capacity.is_power_of_two() {
            return Err(invalid("a change feed holds a power of two of entries"));
        }
        let len = capacity
            .checked_mul(ENTRY)
            .and_then(|entries| entries.checked_add(HEADER))
            .ok_or_else(|| invalid("a change feed larger than memory"))?;
        let file = OpenOptions::new().read(true).write(true).create(true).truncate(true).mode(0o644).open(path)?;
        file.set_len(to_u64(len))?;
        let map = Map::of(&file, len, true)?;
        map.atomic_u64(H_RUN).store(run, Ordering::Relaxed);
        map.atomic_u64(H_CAPACITY).store(to_u64(capacity), Ordering::Relaxed);
        map.atomic_u64(H_RESERVED).store(0, Ordering::Relaxed);
        map.atomic_u64(H_MAGIC).store(MAGIC, Ordering::Release);
        Ok(Self {
            map: Shared(map),
            _file: file,
            mask: to_u64(capacity) - 1,
        })
    }

    fn entry(&self, position: u64) -> usize {
        HEADER + usize::try_from(position & self.mask).expect("a masked position fits usize") * ENTRY
    }

    /// Publish what one receipt changed, as one run. Nothing for no change.
    pub fn publish(&self, made: Made, changes: &[Change]) -> io::Result<()> {
        if changes.is_empty() {
            return Ok(());
        }
        let count = u32::try_from(changes.len()).map_err(|_| invalid("a receipt's changes outnumber a run"))?;
        if u64::from(count) > self.mask + 1 {
            return Err(invalid("a receipt's changes outnumber the feed's entries"));
        }
        let map = &self.map.0;
        let first = map.atomic_u64(H_RESERVED).fetch_add(u64::from(count), Ordering::AcqRel);
        for (index, change) in changes.iter().enumerate() {
            let position = first + to_u64(index);
            let base = self.entry(position);
            let word = |offset: usize| map.atomic_u64(base + offset);
            // The entry reads as unpublished before any of its words changes, so a reader of the
            // position it held sees that position gone, never a mix of two entries.
            word(E_PUBLISHED).store(0, Ordering::Relaxed);
            fence(Ordering::Release);
            let (kind, slot, cell_seq, price, quantity) = words_of(change);
            word(E_RECEIPT).store(made.receipt, Ordering::Relaxed);
            word(E_STREAM).store(made.stream_id, Ordering::Relaxed);
            word(E_FIRST).store(first, Ordering::Relaxed);
            word(E_SHAPE).store(shape_word(count, kind), Ordering::Relaxed);
            word(E_SLOT).store(u64::from(slot), Ordering::Relaxed);
            word(E_CELL_SEQ).store(cell_seq, Ordering::Relaxed);
            word(E_MONOTONIC).store(made.monotonic_ns, Ordering::Relaxed);
            word(E_WALL).store(made.wall_ns, Ordering::Relaxed);
            word(E_PRICE).store(price, Ordering::Relaxed);
            word(E_QUANTITY).store(quantity, Ordering::Relaxed);
            // Every word is in place before the position that publishes them.
            word(E_PUBLISHED).store(position + 1, Ordering::Release);
        }
        let wake = map.atomic_u32(H_WAKE);
        wake.fetch_add(1, Ordering::Release);
        wake_all(wake);
        Ok(())
    }
}

/// A reader of a capture's change feed, in any process.
pub struct ChangesReader {
    map: Map,
    _file: File,
    mask: u64,
    run: u64,
    next: u64,
}

/// What a reader found at the position it reads next.
enum At {
    /// The entry is there, with its words.
    Whole(Taken, u64, u32),
    /// Not published yet.
    Waiting,
    /// Overwritten: the positions up to `to` are gone.
    Gone { to: u64 },
}

impl ChangesReader {
    fn map_file(path: &Path) -> io::Result<(Map, File, u64, u64, u64)> {
        let file = File::open(path)?;
        let len = usize::try_from(file.metadata()?.len()).map_err(|_| invalid("change feed size"))?;
        let map = Map::of(&file, len, false)?;
        if map.atomic_u64(H_MAGIC).load(Ordering::Acquire) != MAGIC {
            return Err(invalid("not a change feed"));
        }
        let capacity = map.atomic_u64(H_CAPACITY).load(Ordering::Relaxed);
        let expected = match usize::try_from(capacity) {
            Ok(entries) => entries.checked_mul(ENTRY).and_then(|bytes| bytes.checked_add(HEADER)),
            Err(_) => None,
        };
        if !capacity.is_power_of_two() || expected != Some(len) {
            return Err(invalid("the change feed's size is not its header's"));
        }
        let run = map.atomic_u64(H_RUN).load(Ordering::Relaxed);
        let reserved = map.atomic_u64(H_RESERVED).load(Ordering::Acquire);
        Ok((map, file, capacity - 1, run, reserved))
    }

    /// Map the change feed at `path`, to read the runs published from now on.
    pub fn open(path: &Path) -> io::Result<Self> {
        let (map, file, mask, run, reserved) = Self::map_file(path)?;
        Ok(Self { map, _file: file, mask, run, next: reserved })
    }

    /// Map the change feed at `path`, to read from the oldest whole run it still holds.
    pub fn open_oldest(path: &Path) -> io::Result<Self> {
        let (map, file, mask, run, reserved) = Self::map_file(path)?;
        // The oldest position the ring holds: the first, until the ring has wrapped.
        let next = reserved.max(mask + 1) - (mask + 1);
        let mut reader = Self { map, _file: file, mask, run, next };
        reader.skip_to_run_start();
        Ok(reader)
    }

    /// The writer's run the feed was created for.
    pub fn run(&self) -> u64 {
        self.run
    }

    /// The position this reader takes next.
    pub fn position(&self) -> u64 {
        self.next
    }

    /// From a position inside a run, the start of the run after it.
    fn skip_to_run_start(&mut self) {
        loop {
            match self.at(self.next) {
                At::Whole(taken, first, count) if first != taken.position => {
                    self.next = first + u64::from(count);
                }
                At::Gone { to } => self.next = to,
                At::Whole(..) | At::Waiting => return,
            }
        }
    }

    fn at(&self, position: u64) -> At {
        let base = HEADER + usize::try_from(position & self.mask).expect("a masked position fits usize") * ENTRY;
        let word = |offset: usize| self.map.atomic_u64(base + offset).load(Ordering::Relaxed);
        let published = self.map.atomic_u64(base + E_PUBLISHED).load(Ordering::Acquire);
        if published != position + 1 {
            // Overwritten once a writer has reserved past this position by the ring's length;
            // until then it is still to come.
            let reserved = self.map.atomic_u64(H_RESERVED).load(Ordering::Acquire);
            let oldest = reserved.checked_sub(self.mask + 1);
            return match oldest {
                Some(oldest) if oldest > position => At::Gone { to: oldest },
                Some(_) | None if published > position + 1 => At::Gone { to: published - 1 - self.mask },
                Some(_) | None => At::Waiting,
            };
        }
        let made = Made {
            receipt: word(E_RECEIPT),
            stream_id: word(E_STREAM),
            wall_ns: word(E_WALL),
            monotonic_ns: word(E_MONOTONIC),
        };
        let first = word(E_FIRST);
        let shape = word(E_SHAPE);
        let count = u32::try_from(shape & 0xffff_ffff).expect("a 32-bit field");
        let kind = u32::try_from(shape >> 32).expect("a 32-bit field").to_le_bytes();
        let slot = u32::try_from(word(E_SLOT) & 0xffff_ffff).expect("a 32-bit field");
        let change = change_of(kind, slot, word(E_CELL_SEQ), word(E_PRICE), word(E_QUANTITY));
        // Every word above was read before the position is read again.
        fence(Ordering::Acquire);
        if self.map.atomic_u64(base + E_PUBLISHED).load(Ordering::Relaxed) != position + 1 {
            let reserved = self.map.atomic_u64(H_RESERVED).load(Ordering::Acquire);
            let to = match reserved.checked_sub(self.mask + 1) {
                Some(oldest) => oldest.max(position + 1),
                None => position + 1,
            };
            return At::Gone { to };
        }
        match change {
            Some(change) => At::Whole(Taken { position, made, change }, first, count),
            // A published entry whose words name no change was overwritten while read.
            None => At::Gone { to: position + 1 },
        }
    }

    /// The next receipt's run of changes, into `out` (cleared first): `Ok(true)` when a whole run
    /// was taken, `Ok(false)` when none is whole yet. `Err` when entries this reader had not taken
    /// were overwritten; the reader then goes on from the gap's end, at the next whole run.
    pub fn next(&mut self, out: &mut Vec<Taken>) -> Result<bool, Gap> {
        out.clear();
        let start = self.next;
        let (first, count) = match self.at(start) {
            At::Whole(taken, first, count) => {
                out.push(taken);
                (first, count)
            }
            At::Waiting => return Ok(false),
            At::Gone { to } => return Err(self.gap(start, to)),
        };
        if first != start {
            // Not a run's start: only a reader that came in mid-run is here, and it skips on.
            out.clear();
            self.next = first + u64::from(count);
            return Ok(false);
        }
        for index in 1..u64::from(count) {
            match self.at(start + index) {
                At::Whole(taken, _, _) => out.push(taken),
                At::Waiting => {
                    out.clear();
                    return Ok(false);
                }
                At::Gone { to } => {
                    out.clear();
                    return Err(self.gap(start, to));
                }
            }
        }
        self.next = start + u64::from(count);
        Ok(true)
    }

    fn gap(&mut self, from: u64, to: u64) -> Gap {
        self.next = to.max(from + 1);
        self.skip_to_run_start();
        Gap { from, to: self.next }
    }

    /// The next receipt's run of changes, sleeping until one is whole.
    pub fn wait(&mut self, out: &mut Vec<Taken>) -> Result<(), Gap> {
        loop {
            let seen = self.map.atomic_u32(H_WAKE).load(Ordering::Acquire);
            if self.next(out)? {
                return Ok(());
            }
            sleep_until_changed(self.map.atomic_u32(H_WAKE), seen);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;

    struct Feed(std::path::PathBuf);
    impl Drop for Feed {
        fn drop(&mut self) {
            let _ = std::fs::remove_file(&self.0);
        }
    }
    fn file(name: &str) -> Feed {
        Feed(std::env::temp_dir().join(format!("semarb-changes-test-{name}-{}", std::process::id())))
    }
    fn made(receipt: u64, stream_id: u64) -> Made {
        Made { receipt, stream_id, wall_ns: receipt * 1_000, monotonic_ns: receipt * 10 }
    }

    /// A receipt's changes come to a reader in another mapping as one run, whole and in order,
    /// with every word the writer stated, and a reader opened later sees only later runs.
    #[test]
    fn a_receipts_changes_are_read_as_one_whole_run() {
        let at = file("run");
        let writer = ChangesWriter::create(&at.0, 64, 7).expect("create");
        let mut reader = ChangesReader::open(&at.0).expect("open");
        assert_eq!(reader.run(), 7);
        let mut out = Vec::new();
        assert_eq!(reader.next(&mut out), Ok(false), "nothing published yet");
        let print = Print { price: 4_850, quantity: 120, price_scale: 4, quantity_scale: 0, side: Side::Sell };
        let changes = [
            Change::Book { slot: 3, cell_seq: 8 },
            Change::Print { slot: 3, print },
            Change::Book { slot: 9, cell_seq: 2 },
        ];
        writer.publish(made(41, 5), &changes).expect("publish");
        writer.publish(made(42, 6), &[Change::Series { slot: 11, cell_seq: 4 }]).expect("publish");
        assert_eq!(reader.next(&mut out), Ok(true));
        assert_eq!(out.iter().map(|taken| taken.change).collect::<Vec<_>>(), changes.to_vec());
        assert!(out.iter().all(|taken| taken.made == made(41, 5)), "every entry states its receipt");
        assert_eq!(out.iter().map(|taken| taken.position).collect::<Vec<_>>(), vec![0, 1, 2]);
        assert_eq!(reader.next(&mut out), Ok(true));
        assert_eq!(out, vec![Taken { position: 3, made: made(42, 6), change: Change::Series { slot: 11, cell_seq: 4 } }]);
        assert_eq!(reader.next(&mut out), Ok(false));
        let mut later = ChangesReader::open(&at.0).expect("open");
        writer.publish(made(43, 5), &[Change::Ended { slot: 3 }, Change::Origin { slot: 1, cell_seq: 6 }]).expect("publish");
        assert_eq!(later.next(&mut out), Ok(true));
        assert_eq!(out.len(), 2, "a reader opened now reads what comes after");
        let mut oldest = ChangesReader::open_oldest(&at.0).expect("open");
        assert_eq!(oldest.next(&mut out), Ok(true));
        assert_eq!(out.len(), 3, "a reader of the oldest reads from the first run the feed holds");
    }

    /// A reader that falls behind by more than the ring holds is told the positions it missed,
    /// and goes on at the next whole run.
    #[test]
    fn a_lapped_reader_is_told_what_it_missed_and_goes_on_from_a_whole_run() {
        let at = file("lap");
        let writer = ChangesWriter::create(&at.0, 8, 1).expect("create");
        let mut reader = ChangesReader::open(&at.0).expect("open");
        for receipt in 0..10u64 {
            let changes = [Change::Book { slot: 1, cell_seq: receipt * 2 + 2 }, Change::Book { slot: 2, cell_seq: receipt * 2 + 2 }];
            writer.publish(made(receipt, 3), &changes).expect("publish");
        }
        let mut out = Vec::new();
        let gap = reader.next(&mut out).expect_err("lapped");
        assert_eq!(gap.from, 0);
        assert!(gap.to >= 12 && gap.to % 2 == 0, "the reader goes on at a run's start past what was overwritten: {gap:?}");
        let mut receipts = Vec::new();
        while reader.next(&mut out) == Ok(true) {
            assert_eq!(out.len(), 2, "a whole run");
            assert!(out[0].made == out[1].made);
            receipts.push(out[0].made.receipt);
        }
        assert_eq!(receipts.last(), Some(&9), "the newest run is read");
        assert!(receipts.windows(2).all(|pair| pair[1] == pair[0] + 1));
    }

    /// Writers on several threads publish runs at once: a reader sees every run whole, never a
    /// mix, each thread's runs in its own order, and is told when it falls behind.
    #[test]
    fn concurrent_writers_never_show_a_reader_a_torn_or_mixed_run() {
        let at = file("concurrent");
        let writer = Arc::new(ChangesWriter::create(&at.0, 256, 1).expect("create"));
        let mut reader = ChangesReader::open(&at.0).expect("open");
        let writers: Vec<_> = (1..=4u64)
            .map(|stream| {
                let writer = Arc::clone(&writer);
                std::thread::spawn(move || {
                    for receipt in 0..20_000u64 {
                        let len = usize::try_from(receipt % 5 + 1).expect("small");
                        let changes: Vec<Change> = (0..len)
                            .map(|index| Change::Book { slot: u32::try_from(index).expect("small"), cell_seq: receipt })
                            .collect();
                        writer.publish(made(receipt, stream), &changes).expect("publish");
                    }
                })
            })
            .collect();
        let mut last = [None::<u64>; 5];
        let (mut runs, mut gaps) = (0u64, 0u64);
        let mut out = Vec::new();
        let mut done = false;
        while !done {
            done = writers.iter().all(std::thread::JoinHandle::is_finished);
            loop {
                match reader.next(&mut out) {
                    Ok(true) => {
                        runs += 1;
                        let first = out[0].made;
                        let len = usize::try_from(first.receipt % 5 + 1).expect("small");
                        assert_eq!(out.len(), len, "a run of its receipt's length");
                        for (index, taken) in out.iter().enumerate() {
                            assert_eq!(taken.made, first, "one receipt's run");
                            assert_eq!(taken.change, Change::Book { slot: u32::try_from(index).expect("small"), cell_seq: first.receipt });
                        }
                        let stream = usize::try_from(first.stream_id).expect("small");
                        if let Some(before) = last[stream] {
                            assert!(first.receipt > before, "a stream's runs in its own order");
                        }
                        last[stream] = Some(first.receipt);
                    }
                    Ok(false) => break,
                    Err(_) => gaps += 1,
                }
            }
        }
        for handle in writers {
            handle.join().expect("a writer");
        }
        assert!(runs > 0, "runs were read");
        assert!(runs + gaps > 0);
    }
}
