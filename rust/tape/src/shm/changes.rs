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
//!
//! Several threads write, and an entry's published position guards a reader against one of them.
//! So an entry has one writer at a time: the header states how far the runs are whole (every
//! position below it is of a run whose writer has finished), and a writer about to reuse an entry
//! waits until that has passed the position the entry last held. It waits only for a writer that
//! is inside a run a whole ring behind it, which is a thread the machine has stopped running;
//! without the wait the two write the same entry at once, and the entry the newer one publishes
//! holds words of both.

mod images;
mod history;
pub use history::{hold, Journal, Ordered};
pub use images::{Image, Images};

use std::fs::{File, OpenOptions};
use std::io;
use std::os::unix::fs::OpenOptionsExt;
use std::path::Path;
use std::sync::atomic::{fence, Ordering};

use super::{invalid, sleep_until_changed, to_u64, wake_all, Map};

// classified(wire_fact): the change feed's magic, "SMBCHNG3" read as a little-endian word
const MAGIC: u64 = u64::from_le_bytes(*b"SMBCHNG3");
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
// classified(wire_fact): header word offset of the position every run below which is whole
const H_COMMITTED: usize = 40;
// classified(wire_fact): header word offset of the power-of-two depth-image page capacity (0 = legacy default_pages(capacity))
const H_IMAGE_PAGES: usize = 48;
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
// classified(wire_fact): entry word offset of the first of its four value words
const E_VALUES: usize = 72;
// classified(wire_fact): entry word offset of the book epoch at publication
const E_EPOCH: usize = 104;
// classified(wire_fact): absolute page and exact length of the selected depth.
const E_IMAGE: usize = 112;
// classified(wire_fact): a zero count means the entry has no attached ladder.
const E_WORDS: usize = 120;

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

/// Trade price and size in their own decimal units, or a reference to
/// the full rational pair in the immutable value area of this receipt.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Print {
    Decimal { price: i64, quantity: i64, price_scale: u8, quantity_scale: u8, side: Side },
    Exact { side: Side },
}

/// One side's best level, in that side's decimal units.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Level {
    pub price: i64,
    pub quantity: i64,
    pub price_scale: u8,
    pub quantity_scale: u8,
}

/// A book's top as one change left it: whether there is a book at all, and its best bid and ask
/// where it has them. The whole book at that change is its socket's frames replayed through the
/// socket's reader, which the entry's stream and receipt address.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Top {
    /// The exact descriptor epoch at this change, independent of later book writes.
    pub epoch: u64,
    pub held: bool,
    pub bid: Option<Level>,
    pub ask: Option<Level>,
}

/// A series' value as one change wrote it, as its cell states values.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Value {
    pub units: i64,
    pub scale: u8,
    pub flags: u8,
    pub valid_ns: u64,
}

/// One change, as its writer states it: what changed, and what it changed to, so a reader that
/// comes to the cell later still sees each change that was made.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Change {
    /// A book's cell changed; its sequence after the change is `cell_seq`.
    Book { slot: u32, cell_seq: u64, top: Top },
    /// A series' cell changed to `value`.
    Series { slot: u32, cell_seq: u64, value: Value },
    /// A print of the book at `slot`, carried by the publication. A print has no cell.
    Print { slot: u32, print: Print },
    /// An origin's halt began (`halted`) or ended; `slot` is the origin's own.
    Origin { slot: u32, cell_seq: u64, halted: bool },
    /// The listing of the book at `slot` ended: every origin's book of it reads as no book.
    Ended { slot: u32 },
    /// The socket stating the book at `slot` stated its listing's lifecycle state, of the venue's
    /// kind `kind` (`view::LifecycleKind`'s tag), where it differs from the last that socket
    /// stated. The venue's whole event is the capture record (`capture:catalog/restatement`) the
    /// writer appends beside it.
    Lifecycle { slot: u32, kind: u8 },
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
    pub image: Option<Image>,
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

/// An entry's words beside its receipt: its kind and three bytes, its slot and four more bytes,
/// its cell's sequence, and four values.
#[derive(Clone, Copy)]
struct Words {
    head: [u8; 4],
    slot: u32,
    extra: [u8; 4],
    cell_seq: u64,
    values: [u64; 4],
}

// classified(wire_fact): book entry flag bits: there is a book, it has a bid, it has an ask
const HELD: u8 = 1;
// classified(wire_fact): book entry flag bit, the book has a best bid
const HAS_BID: u8 = 2;
// classified(wire_fact): book entry flag bit, the book has a best ask
const HAS_ASK: u8 = 4;

fn words_of(change: &Change) -> Words {
    let level = |level: Option<Level>| match level {
        Some(level) => (level.price.cast_unsigned(), level.quantity.cast_unsigned(), level.price_scale, level.quantity_scale),
        None => (0, 0, 0, 0),
    };
    match *change {
        Change::Book { slot, cell_seq, top } => {
            let flags = (u8::from(top.held) * HELD) | (u8::from(top.bid.is_some()) * HAS_BID) | (u8::from(top.ask.is_some()) * HAS_ASK);
            let (bp, bq, bps, bqs) = level(top.bid);
            let (ap, aq, aps, aqs) = level(top.ask);
            Words { head: [1, flags, 0, 0], slot, extra: [bps, bqs, aps, aqs], cell_seq, values: [bp, bq, ap, aq] }
        }
        Change::Series { slot, cell_seq, value } => Words {
            head: [2, value.scale, value.flags, 0],
            slot,
            extra: [0; 4],
            cell_seq,
            values: [value.units.cast_unsigned(), value.valid_ns, 0, 0],
        },
        Change::Print { slot, print: Print::Decimal { price, quantity, price_scale, quantity_scale, side } } => Words {
            head: [3, side_byte(side), price_scale, quantity_scale],
            slot,
            extra: [0; 4],
            cell_seq: 0,
            values: [price.cast_unsigned(), quantity.cast_unsigned(), 0, 0],
        },
        Change::Print { slot, print: Print::Exact { side } } => Words {
            head: [7, side_byte(side), 0, 0], slot, extra: [0; 4], cell_seq: 0, values: [0; 4],
        },
        Change::Origin { slot, cell_seq, halted } => Words { head: [4, u8::from(halted), 0, 0], slot, extra: [0; 4], cell_seq, values: [0; 4] },
        Change::Ended { slot } => Words { head: [5, 0, 0, 0], slot, extra: [0; 4], cell_seq: 0, values: [0; 4] },
        Change::Lifecycle { slot, kind } => Words { head: [6, kind, 0, 0], slot, extra: [0; 4], cell_seq: 0, values: [0; 4] },
    }
}

impl Change {
    /// A value whose exact representation is carried with the entry.
    pub fn has_value(&self) -> bool {
        matches!(self, Self::Print { print: Print::Exact { .. }, .. })
            || matches!(self, Self::Series { value, .. } if value.flags & super::cells::NOT_INTEGER != 0)
    }

    /// Commit the logical event data. A replay interns its own slot
    /// numbers, so the caller commits the run and named descriptor.
    pub fn commit_payload(&self, digest: &mut crate::sha256::Sha256) {
        let words = words_of(self);
        digest.update(&words.head);
        digest.update(&words.extra);
        digest.update(&words.cell_seq.to_le_bytes());
        for word in words.values {
            digest.update(&word.to_le_bytes());
        }
        if let Self::Book { top, .. } = self {
            digest.update(&top.epoch.to_le_bytes());
        }
    }
}

fn change_of(words: &Words, epoch: u64) -> Option<Change> {
    let Words { head, slot, extra, cell_seq, values } = *words;
    match head[0] {
        1 => {
            let level = |present: bool, price: u64, quantity: u64, price_scale: u8, quantity_scale: u8| {
                present.then_some(Level { price: price.cast_signed(), quantity: quantity.cast_signed(), price_scale, quantity_scale })
            };
            Some(Change::Book {
                slot,
                cell_seq,
                top: Top {
                    epoch,
                    held: head[1] & HELD != 0,
                    bid: level(head[1] & HAS_BID != 0, values[0], values[1], extra[0], extra[1]),
                    ask: level(head[1] & HAS_ASK != 0, values[2], values[3], extra[2], extra[3]),
                },
            })
        }
        2 => Some(Change::Series {
            slot,
            cell_seq,
            value: Value { units: values[0].cast_signed(), scale: head[1], flags: head[2], valid_ns: values[1] },
        }),
        3 => Some(Change::Print {
            slot,
            print: Print::Decimal {
                price: values[0].cast_signed(),
                quantity: values[1].cast_signed(),
                price_scale: head[2],
                quantity_scale: head[3],
                side: side_of(head[1])?,
            },
        }),
        4 => Some(Change::Origin { slot, cell_seq, halted: head[1] != 0 }),
        5 => Some(Change::Ended { slot }),
        6 => Some(Change::Lifecycle { slot, kind: words.head[1] }),
        7 => Some(Change::Print { slot, print: Print::Exact { side: side_of(head[1])? } }),
        _ => None,
    }
}

fn shape_word(count: u32, head: [u8; 4]) -> u64 {
    u64::from(count) | (u64::from(u32::from_le_bytes(head)) << 32)
}

fn slot_word(slot: u32, extra: [u8; 4]) -> u64 {
    u64::from(slot) | (u64::from(u32::from_le_bytes(extra)) << 32)
}

/// A mapping shared by the threads of one process: every word of it is accessed atomically, and
/// an entry's words are written by the one writer that reserved its position.
struct Shared(Map);

// SAFETY: as above; no reference into the mapping outlives a call.
unsafe impl Sync for Shared {}

/// The writer of a capture's change feed, shared by every thread that changes the cells.
pub struct ChangesWriter {
    recorder: std::sync::OnceLock<history::Recorder>,
    map: Shared,
    _file: File,
    mask: u64,
    image_mask: u64,
}

impl ChangesWriter {
    /// A new change feed at `path` holding the newest `capacity` entries (a power of two), for the
    /// writer's run `run`. The file is sparse: an entry takes memory once it is written.
    pub fn create(path: &Path, capacity: usize, run: u64) -> io::Result<Self> {
        Self::create_with_image_pages(path, capacity, images::default_pages(capacity), run)
    }

    /// A new change feed at `path` with explicit power-of-two `capacity` entries and
    /// `image_pages` 256-byte depth-image pages (`image_pages >= default_pages(capacity)`).
    /// Full L2 ladders average ~15 pages/entry on live feeds, so production deployments size
    /// `image_pages` proportionally above `capacity` to prevent multi-second image-arena wraps.
    pub fn create_with_image_pages(
        path: &Path,
        capacity: usize,
        image_pages: usize,
        run: u64,
    ) -> io::Result<Self> {
        if !capacity.is_power_of_two() {
            return Err(invalid("a change feed holds a power of two of entries"));
        }
        if !image_pages.is_power_of_two() || image_pages < images::default_pages(capacity) {
            return Err(invalid(
                "a change feed holds a power of two of depth-image pages at least its default",
            ));
        }
        let len = images::length(capacity, image_pages)
            .ok_or_else(|| invalid("a change feed larger than memory"))?;
        // Never truncate a mapping under a running reader. Prepare the fresh
        // ring on its own inode and retire the old run through its header.
        let staging = path.with_added_extension(format!("new-{}", std::process::id()));
        let file = OpenOptions::new().read(true).write(true).create(true).truncate(true).mode(0o644).open(&staging)?;
        file.set_len(to_u64(len))?;
        let map = Map::of(&file, len, true)?;
        map.atomic_u64(H_RUN).store(run, Ordering::Relaxed);
        map.atomic_u64(H_CAPACITY).store(to_u64(capacity), Ordering::Relaxed);
        map.atomic_u64(H_IMAGE_PAGES).store(to_u64(image_pages), Ordering::Relaxed);
        map.atomic_u64(H_RESERVED).store(0, Ordering::Relaxed);
        map.atomic_u64(H_COMMITTED).store(0, Ordering::Relaxed);
        map.atomic_u64(H_MAGIC).store(MAGIC, Ordering::Release);
        match OpenOptions::new().read(true).write(true).open(path) {
            Ok(prior) if prior.metadata()?.len() >= to_u64(HEADER) => {
                let old = Map::of(&prior, HEADER, true)?;
                old.atomic_u64(H_MAGIC).store(0, Ordering::Release);
                old.atomic_u64(H_RUN).store(run, Ordering::Release);
                let wake = old.atomic_u32(H_WAKE);
                wake.fetch_add(1, Ordering::Release);
                wake_all(wake);
                history::retired(&old);
            }
            Ok(_) => {}
            Err(e) if e.kind() == io::ErrorKind::NotFound => {}
            Err(e) => return Err(e),
        }
        std::fs::rename(staging, path)?;
        Ok(Self {
            recorder: std::sync::OnceLock::new(),
            map: Shared(map),
            _file: file,
            mask: to_u64(capacity) - 1,
            image_mask: to_u64(image_pages) - 1,
        })
    }

    fn entry(&self, position: u64) -> usize {
        HEADER + usize::try_from(position & self.mask).expect("a masked position fits usize") * ENTRY
    }

    /// Move the header's whole-runs position past every finished run that starts at it, and say
    /// where it stands. A run is finished once its first entry is published, which its writer
    /// does last; whichever writer finds it finished moves the position, so a run that finished
    /// before the one ahead of it is passed by that one's writer.
    fn commit(&self) -> u64 {
        let map = &self.map.0;
        let committed = map.atomic_u64(H_COMMITTED);
        loop {
            let at = committed.load(Ordering::Acquire);
            let base = self.entry(at);
            if map.atomic_u64(base + E_PUBLISHED).load(Ordering::Acquire) != at + 1 {
                return at;
            }
            // No writer reuses the entry at the whole-runs position before the position has
            // moved, so this count is the run's own whenever the exchange finds it unmoved.
            let count = map.atomic_u64(base + E_SHAPE).load(Ordering::Relaxed) & 0xffff_ffff;
            let _ = committed.compare_exchange(at, at + count, Ordering::AcqRel, Ordering::Acquire);
        }
    }

    /// Publish what one receipt changed, as one run. Nothing for no change.
    pub fn publish(&self, made: Made, changes: &[Change]) -> io::Result<()> {
        self.publish_stepped(made, changes, None, |_| {})
    }

    /// Publish a receipt with the depth versions used by path statistics.
    /// The fast reader still consumes one fixed-size entry per change.
    pub fn publish_images(&self, made: Made, changes: &[Change], images: &mut Images) -> io::Result<()> {
        images.check(changes)?;
        // Depth cannot be reused before its fixed entry is visible.
        let pages = images.stage(self)?;
        let result = self.publish_stepped(made, changes, Some(images), |_| {});
        drop(pages);
        result
    }

    /// [`ChangesWriter::publish`], telling `stored` each position whose words are in place and
    /// which is not yet published.
    fn publish_stepped(&self, made: Made, changes: &[Change], depth: Option<&Images>, mut stored: impl FnMut(u64)) -> io::Result<()> {
        if changes.is_empty() {
            return Ok(());
        }
        let count = u32::try_from(changes.len()).map_err(|_| invalid("a receipt's changes outnumber a run"))?;
        if u64::from(count) > self.mask + 1 {
            return Err(invalid("a receipt's changes outnumber the feed's entries"));
        }
        let map = &self.map.0;
        if map.atomic_u64(H_MAGIC).load(Ordering::Acquire) != MAGIC {
            return Err(invalid("market publication on a retired feed"));
        }
        let first = match self.recorder.get() {
            Some(recorder) => recorder.reserve(map, made, changes, depth)?,
            None => map.atomic_u64(H_RESERVED).fetch_add(u64::from(count), Ordering::AcqRel),
        };
        let mut images = match depth { Some(batch) => batch.locations.as_slice(), None => &[] };
        // The run's entries last held the positions a ring before its own. Their writers have
        // finished once the runs are whole past the last of those.
        if let Some(held) = (first + u64::from(count) - 1).checked_sub(self.mask + 1) {
            while self.commit() <= held {
                std::thread::yield_now();
            }
        }
        // Publish the first entry last. Seeing its release also acquires every
        // sibling. A consumer can stage the receipt in one pass without a
        // growable scratch vector, even when a frame changes thousands of slots.
        for (index, change) in changes.iter().enumerate().rev() {
            let position = first + to_u64(index);
            let base = self.entry(position);
            let word = |offset: usize| map.atomic_u64(base + offset);
            // The entry reads as unpublished before any of its words changes, so a reader of the
            // position it held sees that position gone, never a mix of two entries.
            word(E_PUBLISHED).store(0, Ordering::Relaxed);
            fence(Ordering::Release);
            let words = words_of(change);
            word(E_RECEIPT).store(made.receipt, Ordering::Relaxed);
            word(E_STREAM).store(made.stream_id, Ordering::Relaxed);
            word(E_FIRST).store(first, Ordering::Relaxed);
            word(E_SHAPE).store(shape_word(count, words.head), Ordering::Relaxed);
            word(E_SLOT).store(slot_word(words.slot, words.extra), Ordering::Relaxed);
            word(E_CELL_SEQ).store(words.cell_seq, Ordering::Relaxed);
            word(E_MONOTONIC).store(made.monotonic_ns, Ordering::Relaxed);
            word(E_WALL).store(made.wall_ns, Ordering::Relaxed);
            for (index, value) in words.values.iter().enumerate() {
                word(E_VALUES + index * 8).store(*value, Ordering::Relaxed);
            }
            if let Change::Book { top, .. } = change {
                word(E_EPOCH).store(top.epoch, Ordering::Relaxed);
            }
            if let Some((_, image)) = images.last().filter(|(at, _)| *at == index) {
                word(E_IMAGE).store(image.page, Ordering::Relaxed);
                word(E_WORDS).store(image.words, Ordering::Relaxed);
                images = &images[..images.len()-1];
            } else {
                word(E_WORDS).store(0, Ordering::Relaxed);
            }
            stored(position);
            // Every word is in place before the position that publishes them.
            word(E_PUBLISHED).store(position + 1, Ordering::Release);
        }
        self.commit();
        let wake = map.atomic_u32(H_WAKE);
        wake.fetch_add(1, Ordering::Release);
        wake_all(wake);
        Ok(())
    }
}

/// A rejected receipt never advances the transactional reader. A discontinuity
/// makes every staged input invalid; the caller must abandon that publication.
#[derive(Debug, PartialEq, Eq)]
pub enum VisitError<E> {
    Gap(Gap),
    WriterChanged { expected: u64, actual: u64 },
    Rejected(E),
}

/// A reader of a capture's change feed, in any process.
pub struct ChangesReader {
    map: Map,
    _file: File,
    mask: u64,
    image_mask: u64,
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
    fn map_file(path: &Path) -> io::Result<(Map, File, u64, u64, u64, u64)> {
        let file = File::open(path)?;
        let len = usize::try_from(file.metadata()?.len()).map_err(|_| invalid("change feed size"))?;
        let map = Map::of(&file, len, false)?;
        if map.atomic_u64(H_MAGIC).load(Ordering::Acquire) != MAGIC {
            return Err(invalid("not a change feed"));
        }
        let capacity = map.atomic_u64(H_CAPACITY).load(Ordering::Relaxed);
        let raw_pages = map.atomic_u64(H_IMAGE_PAGES).load(Ordering::Relaxed);
        let entries = usize::try_from(capacity)
            .map_err(|_| invalid("the change feed's size is not its header's"))?;
        if !entries.is_power_of_two() {
            return Err(invalid("the change feed's size is not its header's"));
        }
        let default_pages = images::default_pages(entries);
        let image_pages = if raw_pages == 0 {
            default_pages
        } else {
            let pages = usize::try_from(raw_pages)
                .map_err(|_| invalid("the change feed's image arena size is invalid"))?;
            if !pages.is_power_of_two() || pages < default_pages {
                return Err(invalid("the change feed's image arena size is invalid"));
            }
            pages
        };
        if images::length(entries, image_pages) != Some(len) {
            return Err(invalid("the change feed's size is not its header's"));
        }
        let run = map.atomic_u64(H_RUN).load(Ordering::Relaxed);
        let reserved = map.atomic_u64(H_RESERVED).load(Ordering::Acquire);
        Ok((map, file, capacity - 1, to_u64(image_pages) - 1, run, reserved))
    }

    /// Map the change feed at `path`, to read the runs published from now on.
    pub fn open(path: &Path) -> io::Result<Self> {
        let (map, file, mask, image_mask, run, reserved) = Self::map_file(path)?;
        Ok(Self { map, _file: file, mask, image_mask, run, next: reserved })
    }

    /// Map the change feed at `path`, to read from the oldest whole run it still holds.
    pub fn open_oldest(path: &Path) -> io::Result<Self> {
        let (map, file, mask, image_mask, run, reserved) = Self::map_file(path)?;
        let mut reader = Self { map, _file: file, mask, image_mask, run, next: 0 };
        reader.next = reader.oldest(reserved);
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

    /// Resume a verified consumer at the first unseen run, never at a
    /// rounded position. The reservation cursor advances by whole runs.
    /// Concurrent writers may reserve ahead of the first visible entry.
    pub fn seek(&mut self, run: u64, next: u64) -> Result<(), VisitError<String>> {
        self.check_writer()?;
        if self.run != run {
            return Err(VisitError::WriterChanged { expected: run, actual: self.run });
        }
        let reserved = self.reserved();
        let oldest = self.oldest(reserved);
        if next < oldest {
            return Err(VisitError::Gap(Gap { from: next, to: oldest }));
        }
        if next > reserved {
            return Err(VisitError::Rejected(format!("future market position {next} past {reserved}")));
        }
        if next < reserved {
            match self.at(next) {
                At::Whole(_, first, count) => {
                    if first != next || count == 0 || u64::from(count) > self.mask + 1 {
                        return Err(VisitError::Rejected(format!("not a run boundary at {next}")));
                    }
                }
                At::Gone { to } => return Err(VisitError::Gap(Gap { from: next, to })),
                At::Waiting => {
                    // The committed prefix ends on a whole run even if
                    // its final entry has already been reused. Ahead of
                    // it, the previous complete run can prove a boundary.
                    if next > 0 && next != self.committed() && !matches!(
                        self.at(next - 1),
                        At::Whole(_, first, count) if first.checked_add(u64::from(count)) == Some(next)
                    ) {
                        return Err(VisitError::Rejected(format!("unproved market boundary at {next}")));
                    }
                }
            }
        }
        self.check_writer()?;
        self.next = next;
        Ok(())
    }

    /// One past the last position a writer has reserved. A reader that takes changes up to here
    /// takes what was published before it asked, and no writer that keeps publishing holds it.
    pub fn reserved(&self) -> u64 {
        self.map.atomic_u64(H_RESERVED).load(Ordering::Acquire)
    }

    fn committed(&self) -> u64 {
        self.map.atomic_u64(H_COMMITTED).load(Ordering::Acquire)
    }

    // Reserving another lap does not by itself overwrite an entry.
    // Each writer waits for the previous occupant's whole run to commit
    // before touching the slot. Nothing at or beyond that prefix can
    // have been displaced, even if many later writers have reserved.
    fn oldest(&self, reserved: u64) -> u64 {
        let capacity = self.mask + 1;
        (reserved.max(capacity) - capacity).min(self.committed())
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
            let reserved = self.reserved();
            if reserved > position && reserved - position > self.mask + 1 {
                let oldest = self.oldest(reserved);
                if oldest > position {
                    return At::Gone { to: oldest };
                }
            }
            if published > position + 1 {
                return At::Gone { to: published - 1 - self.mask };
            }
            return At::Waiting;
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
        let slot_and_extra = word(E_SLOT);
        let words = Words {
            head: u32::try_from(shape >> 32).expect("a 32-bit field").to_le_bytes(),
            slot: u32::try_from(slot_and_extra & 0xffff_ffff).expect("a 32-bit field"),
            extra: u32::try_from(slot_and_extra >> 32).expect("a 32-bit field").to_le_bytes(),
            cell_seq: word(E_CELL_SEQ),
            values: [word(E_VALUES), word(E_VALUES + 8), word(E_VALUES + 16), word(E_VALUES + 24)],
        };
        let change = change_of(&words, word(E_EPOCH));
        let count_words = word(E_WORDS);
        let image = (count_words != 0).then(|| Image { page: word(E_IMAGE), words: count_words });
        // Every word above was read before the position is read again.
        fence(Ordering::Acquire);
        if self.map.atomic_u64(base + E_PUBLISHED).load(Ordering::Relaxed) != position + 1 {
            let to = self.oldest(self.reserved()).max(position + 1);
            return At::Gone { to };
        }
        match change {
            Some(change) => At::Whole(Taken { position, made, change, image }, first, count),
            // A published entry whose words name no change was overwritten while read.
            None => At::Gone { to: position + 1 },
        }
    }

    fn check_writer<E>(&self) -> Result<(), VisitError<E>> {
        let actual = self.map.atomic_u64(H_RUN).load(Ordering::Acquire);
        if actual != self.run || self.map.atomic_u64(H_MAGIC).load(Ordering::Acquire) != MAGIC {
            return Err(VisitError::WriterChanged { expected: self.run, actual });
        }
        Ok(())
    }

    /// Offer one whole receipt without allocating. Stage only until `last` is
    /// true. Only that call can publish a result. On any error discard staged
    /// state. A rejected consumer can retry from exactly the same cursor.
    pub fn visit<E>(&mut self, mut stage: impl FnMut(Taken, bool) -> Result<(), E>) -> Result<bool, VisitError<E>> {
        self.check_writer()?;
        let start = self.next;
        let (mut entry, count) = match self.at(start) {
            At::Waiting => return Ok(false),
            At::Gone { to } => return Err(VisitError::Gap(Gap { from: start, to })),
            At::Whole(taken, first, count) if first == start && count > 0 && u64::from(count) <= self.mask + 1 => (taken, count),
            At::Whole(_, first, count) => {
                return Err(VisitError::Gap(Gap { from: start, to: (first + u64::from(count)).max(start + 1) }));
            }
        };
        let end = start + u64::from(count);
        let made = entry.made;
        loop {
            let position = entry.position + 1;
            let last = position == end;
            if last {
                self.check_writer()?;
            }
            stage(entry, last).map_err(VisitError::Rejected)?;
            if last {
                self.next = end;
                return Ok(true);
            }
            entry = match self.at(position) {
                At::Whole(taken, first, length) if first == start && length == count && taken.made == made => taken,
                At::Gone { to } => return Err(VisitError::Gap(Gap { from: start, to: to.max(end) })),
                // The first entry's release covers all its siblings. An absent
                // or different sibling here means that the run was overwritten.
                At::Waiting | At::Whole(..) => return Err(VisitError::Gap(Gap { from: start, to: end })),
            };
        }
    }

    /// Materialize a whole run for consumers that retain the entries. Resume
    /// after an overwrite at the next whole run. A new writer needs a new mapping.
    pub fn next(&mut self, out: &mut Vec<Taken>) -> Result<bool, Gap> {
        out.clear();
        match self.visit(|entry, _| {
            out.push(entry);
            Ok::<_, std::convert::Infallible>(())
        }) {
            Ok(found) => Ok(found),
            Err(VisitError::Rejected(never)) => match never {},
            Err(VisitError::Gap(gap)) => {
                out.clear();
                Err(self.gap(gap.from, gap.to))
            }
            Err(VisitError::WriterChanged { .. }) => {
                out.clear();
                let from = self.next;
                self.next = self.reserved();
                Err(Gap { from, to: self.next })
            }
        }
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
    /// A book's top that states its receipt in every word, so a torn entry would show.
    fn top_of(receipt: u64) -> Top {
        let figure = i64::try_from(receipt).expect("small");
        let level = Level { price: figure, quantity: -figure, price_scale: 2, quantity_scale: 3 };
        Top { epoch: receipt, held: true, bid: Some(level), ask: Some(Level { price: figure + 1, ..level }) }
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
        let print = Print::Decimal { price: 4_850, quantity: 120, price_scale: 4, quantity_scale: 0, side: Side::Sell };
        let bid = Level { price: 4_840, quantity: 300, price_scale: 4, quantity_scale: 0 };
        let ask = Level { price: 4_860, quantity: -1, price_scale: 4, quantity_scale: 2 };
        let changes = [
            Change::Book { slot: 3, cell_seq: 8, top: Top { epoch: 7, held: true, bid: Some(bid), ask: Some(ask) } },
            Change::Print { slot: 3, print },
            Change::Book { slot: 9, cell_seq: 2, top: Top { epoch: 7, held: false, bid: None, ask: None } },
        ];
        let value = Value { units: -10_123_456, scale: 2, flags: 16, valid_ns: 1_734_000_000_000_000_000 };
        writer.publish(made(41, 5), &changes).expect("publish");
        writer.publish(made(42, 6), &[Change::Series { slot: 11, cell_seq: 4, value }]).expect("publish");
        let mut resumed = ChangesReader::open(&at.0).expect("independent reader");
        assert!(matches!(resumed.seek(7, 1), Err(VisitError::Rejected(_))));
        assert!(matches!(resumed.seek(7, 5), Err(VisitError::Rejected(_))));
        assert_eq!(resumed.seek(6, 3), Err(VisitError::WriterChanged { expected: 6, actual: 7 }));
        assert_eq!(resumed.position(), 4);
        resumed.seek(7, 3).expect("start of the second run");
        let mut suffix = Vec::new();
        assert_eq!(resumed.next(&mut suffix), Ok(true));
        assert_eq!(reader.next(&mut out), Ok(true));
        assert_eq!(out.iter().map(|taken| taken.change).collect::<Vec<_>>(), changes.to_vec());
        assert!(out.iter().all(|taken| taken.made == made(41, 5)), "every entry states its receipt");
        assert_eq!(out.iter().map(|taken| taken.position).collect::<Vec<_>>(), vec![0, 1, 2]);
        assert_eq!(reader.next(&mut out), Ok(true));
        assert_eq!(out, vec![Taken { position: 3, image: None, made: made(42, 6), change: Change::Series { slot: 11, cell_seq: 4, value } }]);
        assert_eq!(suffix, out);
        resumed.seek(7, 4).expect("caught up to the writer");
        assert_eq!(resumed.next(&mut suffix), Ok(false));
        assert_eq!(reader.next(&mut out), Ok(false));
        let mut later = ChangesReader::open(&at.0).expect("open");
        writer.publish(made(43, 5), &[Change::Ended { slot: 3 }, Change::Origin { slot: 1, cell_seq: 6, halted: true }, Change::Lifecycle { slot: 3, kind: 3 }]).expect("publish");
        assert_eq!(later.next(&mut out), Ok(true));
        assert_eq!(out.len(), 3, "a reader opened now reads what comes after");
        assert_eq!(out[2].change, Change::Lifecycle { slot: 3, kind: 3 }, "a lifecycle change reads back as written");
        let mut oldest = ChangesReader::open_oldest(&at.0).expect("open");
        assert_eq!(oldest.next(&mut out), Ok(true));
        assert_eq!(out.len(), 3, "a reader of the oldest reads from the first run the feed holds");
    }

    #[test]
    fn publication_is_committed_only_by_the_final_successful_visit() {
        let path = file("commit");
        let writer = ChangesWriter::create(&path.0, 8, 71).unwrap();
        let mut reader = ChangesReader::open(&path.0).unwrap();
        let changes = [
            Change::Book { slot: 2, cell_seq: 4, top: top_of(88) },
            Change::Book { slot: 3, cell_seq: 6, top: top_of(89) },
        ];
        writer.publish(made(88, 3), &changes).unwrap();
        let attempt = reader.visit(|_, last| if last { Err("refused") } else { Ok(()) });
        assert_eq!(attempt, Err(VisitError::Rejected("refused")));
        assert_eq!(reader.position(), 0);
        let mut n = 0;
        assert_eq!(reader.visit(|entry, last| {
            assert_eq!(entry.change, changes[n]);
            assert_eq!(entry.made, made(88, 3));
            n += 1;
            assert_eq!(last, n == changes.len());
            Ok::<_, ()>(())
        }), Ok(true));
        assert_eq!(n, changes.len());
        assert_eq!(reader.position(), 2);
        let _next = ChangesWriter::create(&path.0, 8, 72).unwrap();
        assert_eq!(reader.seek(71, 0), Err(VisitError::WriterChanged { expected: 71, actual: 72 }));
        assert_eq!(reader.visit(|_, _| Ok::<_, ()>(())), Err(VisitError::WriterChanged { expected: 71, actual: 72 }));
        assert_eq!(reader.position(), 2);
    }

    /// A reader that falls behind by more than the ring holds is told the positions it missed,
    /// and goes on at the next whole run.
    #[test]
    fn a_lapped_reader_is_told_what_it_missed_and_goes_on_from_a_whole_run() {
        let at = file("lap");
        let writer = ChangesWriter::create(&at.0, 8, 1).expect("create");
        let mut reader = ChangesReader::open(&at.0).expect("open");
        for receipt in 0..10u64 {
            let top = Top { epoch: 7, held: true, bid: None, ask: None };
            let changes = [Change::Book { slot: 1, cell_seq: receipt * 2 + 2, top }, Change::Book { slot: 2, cell_seq: receipt * 2 + 2, top }];
            writer.publish(made(receipt, 3), &changes).expect("publish");
        }
        let mut out = Vec::new();
        assert_eq!(reader.seek(1, 4), Err(VisitError::Gap(Gap { from: 4, to: 12 })));
        assert_eq!(reader.position(), 0, "a failed seek never skips a change");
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

    /// A writer the machine stops inside an entry still holds that entry when the others have
    /// reserved a whole ring past it. The writer that would reuse the entry waits for it. One
    /// that did not wait wrote the entry at the same time: the stopped writer's remaining words
    /// landed among the newer one's, under the newer one's published position or under the older
    /// one's, and a reader took a run mixed of two receipts or stood waiting at a position that
    /// had gone back.
    #[test]
    fn a_writer_stopped_inside_an_entry_is_waited_for_by_the_writer_a_ring_ahead() {
        let at = file("stopped");
        let writer = Arc::new(ChangesWriter::create(&at.0, 8, 1).expect("create"));
        let mut reader = ChangesReader::open(&at.0).expect("open");
        let run = |receipt: u64| -> Vec<Change> {
            (0..2u32).map(|slot| Change::Book { slot, cell_seq: receipt, top: top_of(receipt) }).collect()
        };
        let (inside, entered) = std::sync::mpsc::channel();
        let (release, held) = std::sync::mpsc::channel::<()>();
        let stopped = {
            let writer = Arc::clone(&writer);
            let changes = run(100);
            std::thread::spawn(move || {
                let mut held = Some(held);
                writer
                    .publish_stepped(made(100, 1), &changes, None, |_| {
                        if let Some(held) = held.take() {
                            inside.send(()).expect("say the writer is inside an entry");
                            held.recv().expect("the writer's release");
                        }
                    })
                    .expect("publish");
            })
        };
        entered.recv().expect("the writer is inside an entry");
        // Another stream's runs: the fourth is the first to reuse the stopped writer's entries.
        let ahead = {
            let writer = Arc::clone(&writer);
            std::thread::spawn(move || {
                for receipt in 0..8u64 {
                    writer.publish(made(receipt, 2), &run(receipt)).expect("publish");
                }
            })
        };
        let began = std::time::Instant::now();
        while !ahead.is_finished() && began.elapsed() < std::time::Duration::from_millis(200) {
            std::thread::yield_now();
        }
        assert!(!ahead.is_finished(), "the writer a ring ahead wrote the entry its holder was inside");
        release.send(()).expect("release the writer");
        stopped.join().expect("the stopped writer");
        ahead.join().expect("the writer ahead");
        let mut out = Vec::new();
        let mut last = None;
        loop {
            match reader.next(&mut out) {
                Ok(true) => {
                    let first = out[0].made;
                    assert_eq!(out.len(), 2, "a whole run");
                    for (taken, change) in out.iter().zip(run(first.receipt)) {
                        assert_eq!(taken.made, first, "one receipt's run");
                        assert_eq!(taken.change, change);
                    }
                    last = Some(first);
                }
                Ok(false) => break,
                Err(_) => {}
            }
        }
        assert_eq!(last, Some(made(7, 2)), "the newest run is read");
        assert_eq!(reader.position(), reader.reserved(), "the reader stands at the feed's end");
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
                            .map(|index| Change::Book { slot: u32::try_from(index).expect("small"), cell_seq: receipt, top: top_of(receipt) })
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
                            assert_eq!(taken.change, Change::Book { slot: u32::try_from(index).expect("small"), cell_seq: first.receipt, top: top_of(first.receipt) });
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
