//! Shared memory between the one process that writes the world and the processes that read it.
//!
//! [`RingWriter`] publishes each sequenced record once, in order, into a file-backed circular
//! region. Sequence numbers increase from record to record and may skip: the exact fold's steps
//! carry their receipts' numbers, and a receipt the fold never reads has no step. Any number of [`RingReader`]s in other processes map the same file read-only and
//! follow it at their own pace. The writer never waits for a reader and never learns that one
//! exists. A reader that falls further behind than the region holds is told exactly which
//! sequence numbers it did not see ([`Next::Overrun`]) and continues from the present; nothing is
//! skipped silently and nothing blocks.
//!
//! The writer states a preamble once, when it creates the ring, and every reader reads it back
//! before any record: what a reader must know before it reads the records' bytes.
//!
//! The bytes of a record and of the preamble are opaque here: this crate carries them and cannot
//! read their meaning.
#![allow(unsafe_code)]

pub mod cells;
pub mod changes;
pub mod semgen;

use std::fs::{File, OpenOptions};
use std::io;
use std::os::unix::fs::OpenOptionsExt;
use std::path::Path;
use std::ptr::NonNull;
use std::sync::atomic::{fence, AtomicU32, AtomicU64, Ordering};

use rustix::mm::{mmap, munmap, MapFlags, ProtFlags};

const MAGIC: u64 = u64::from_le_bytes(*b"SEMRING2");
/// The header's words occupy the first page. The preamble follows it, and the records' region
/// starts at the first page boundary after the preamble.
const HEADER: usize = 4096;
/// Record prefix: payload length (`u32`), zero (`u32`), sequence number (`u64`).
const PREFIX: u64 = 16;

fn invalid(reason: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, reason.to_owned())
}

fn to_usize(value: u64) -> io::Result<usize> {
    usize::try_from(value).map_err(|_| invalid("offset exceeds the address space"))
}

fn to_u64(value: usize) -> u64 {
    u64::try_from(value).expect("usize fits u64")
}

fn pad8(len: u64) -> Option<u64> {
    len.checked_add(7).map(|n| n & !7)
}

/// A shared mapping of a whole file, unmapped on drop.
struct Map {
    base: NonNull<u8>,
    len: usize,
}

// The mapping is plain shared bytes. Every access goes through atomics or through copies that
// the ring's validation makes safe to discard; no reference into it outlives a call.
unsafe impl Send for Map {}

impl Map {
    fn of(file: &File, len: usize, writable: bool) -> io::Result<Self> {
        if len == 0 {
            return Err(invalid("empty shared region"));
        }
        let prot = if writable {
            ProtFlags::READ | ProtFlags::WRITE
        } else {
            ProtFlags::READ
        };
        // SAFETY: a fresh shared mapping of `len` bytes of an open file at an address the kernel
        // chooses; it aliases no Rust object.
        let ptr = unsafe { mmap(std::ptr::null_mut(), len, prot, MapFlags::SHARED, file, 0) }
            .map_err(io::Error::from)?;
        let base = NonNull::new(ptr.cast::<u8>()).ok_or_else(|| invalid("null mapping"))?;
        Ok(Self { base, len })
    }

    fn atomic_u64(&self, offset: usize) -> &AtomicU64 {
        assert!(offset % 8 == 0 && offset + 8 <= self.len);
        // SAFETY: in bounds and 8-aligned (the mapping is page-aligned). The word is only ever
        // accessed atomically, by this process and by the others that map the file.
        unsafe { &*self.base.as_ptr().add(offset).cast::<AtomicU64>() }
    }

    fn atomic_u32(&self, offset: usize) -> &AtomicU32 {
        assert!(offset % 4 == 0 && offset + 4 <= self.len);
        // SAFETY: as `atomic_u64`, for a 4-aligned word.
        unsafe { &*self.base.as_ptr().add(offset).cast::<AtomicU32>() }
    }

    /// Copy `out.len()` bytes starting at `offset` in the region. The bytes may be changing
    /// under a concurrent writer; the caller validates what it copied before it uses it.
    fn copy_out(&self, offset: usize, out: &mut [u8]) {
        assert!(offset <= self.len && out.len() <= self.len - offset);
        // SAFETY: in bounds; `out` is a distinct local buffer. A racing write can only make the
        // copied bytes meaningless, which the ring's head check detects.
        unsafe {
            std::ptr::copy_nonoverlapping(self.base.as_ptr().add(offset), out.as_mut_ptr(), out.len());
        }
    }

    fn copy_in(&self, offset: usize, bytes: &[u8]) {
        assert!(offset <= self.len && bytes.len() <= self.len - offset);
        // SAFETY: in bounds of a writable mapping this process created; the single writer is
        // the only one that stores here.
        unsafe {
            std::ptr::copy_nonoverlapping(bytes.as_ptr(), self.base.as_ptr().add(offset), bytes.len());
        }
    }
}

impl Drop for Map {
    fn drop(&mut self) {
        // SAFETY: the mapping this value created, unmapped exactly once.
        let _ = unsafe { munmap(self.base.as_ptr().cast(), self.len) };
    }
}

// Header words, by byte offset.
const H_MAGIC: usize = 0;
const H_CAPACITY: usize = 8;
const H_WRITER: usize = 16;
/// Even while (`H_HEAD`, `H_NEXT`) are a consistent pair, odd while the writer changes them.
const H_LOCK: usize = 24;
const H_HEAD: usize = 32;
const H_NEXT: usize = 40;
/// Bumped on every publication; readers sleep on it.
const H_WAKE: usize = 48;
/// The oldest record still whole in the region: its offset and its sequence number, a
/// consistent pair under the same lock word as (`H_HEAD`, `H_NEXT`).
const H_TAIL: usize = 56;
const H_TAIL_SEQ: usize = 64;
/// How far the writer has written or is about to write. It is stored before the first byte of
/// a record is written, so the bytes at an offset are a record's own exactly while this is no
/// more than one region past that offset. A reader checks it after copying, and that check is
/// what makes a copied record whole: no assumption about how fast either side runs.
const H_FRONT: usize = 72;
/// The preamble's length in bytes. It starts at `HEADER`.
const H_PREAMBLE: usize = H_FRONT + std::mem::size_of::<u64>();
/// Exclusive receipt bound of the last run the writer passed without a record.
/// Published after all earlier records, independently of the material cursor.
const H_PASSED: usize = H_PREAMBLE + std::mem::size_of::<u64>();
/// Even while the seek table below is consistent, odd while the writer updates one anchor.
const H_INDEX_LOCK: usize = H_PASSED + std::mem::size_of::<u64>();
// classified(measured_machine): cache-line-aligned start of the seek table inside HEADER
const H_INDEX: usize = 128;
// classified(measured_machine): 128 (pos, seq) anchors (2 KiB inside HEADER) bound open_at scan to <= 1/128 of capacity
const INDEX_SLOTS: usize = 128;
const INDEX_ENTRY: usize = std::mem::size_of::<u64>() + std::mem::size_of::<u64>();

const _: () = assert!(H_INDEX + INDEX_SLOTS * INDEX_ENTRY <= HEADER);

fn index_pos(slot: usize) -> usize {
    H_INDEX + slot * INDEX_ENTRY
}

fn index_seq(slot: usize) -> usize {
    H_INDEX + slot * INDEX_ENTRY + std::mem::size_of::<u64>()
}

/// Where the records' region starts behind a preamble of `len` bytes: the first page boundary at
/// or after its end.
fn region_start(len: u64) -> io::Result<usize> {
    let page = to_u64(HEADER);
    let end = page.checked_add(len).ok_or_else(|| invalid("preamble size overflow"))?;
    to_usize(end.div_ceil(page).checked_mul(page).ok_or_else(|| invalid("preamble size overflow"))?)
}

#[cfg(target_os = "linux")]
fn wake_all(word: &AtomicU32) {
    use rustix::thread::futex;
    let _ = futex::wake(word, futex::Flags::empty(), u32::MAX);
}
#[cfg(not(target_os = "linux"))]
fn wake_all(_word: &AtomicU32) {}

#[cfg(target_os = "linux")]
fn sleep_until_changed(word: &AtomicU32, seen: u32) {
    use rustix::thread::futex;
    // Returns at once if the word already differs, and on any wake or signal.
    let _ = futex::wait(word, futex::Flags::empty(), seen, None);
}
#[cfg(not(target_os = "linux"))]
fn sleep_until_changed(word: &AtomicU32, seen: u32) {
    while word.load(Ordering::Acquire) == seen {
        std::thread::yield_now();
    }
}

/// The one writer of a ring.
pub struct RingWriter {
    map: Map,
    /// Held exclusively from before publication until this writer exits. Readers
    /// of a completed run may still inspect its recorded steps after that.
    _lifetime: File,
    /// Where the records' region starts in the file.
    start: usize,
    capacity: u64,
    head: u64,
    first: u64,
    next: u64,
    tail: u64,
    index_stride: u64,
    last_index_bucket: Option<u64>,
}

impl RingWriter {
    /// Create (or replace) the ring at `path` holding `capacity` bytes of records, whose first
    /// record will carry sequence number `first`. `writer` identifies this writer's run, so a
    /// reader attached to an earlier writer's ring can tell that it was replaced. Every reader
    /// reads `preamble` back ([`RingReader::preamble`]).
    pub fn create(
        path: &Path,
        capacity: u64,
        writer: u64,
        first: u64,
        preamble: &[u8],
    ) -> io::Result<Self> {
        if capacity < 4096 || capacity % 8 != 0 {
            return Err(invalid("ring capacity must be a multiple of 8, at least one page"));
        }
        let staging = path.with_extension("ring.new");
        let file = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .mode(0o600)
            .open(&staging)?;
        rustix::fs::flock(&file, rustix::fs::FlockOperation::NonBlockingLockExclusive)?;
        file.set_len(0)?;
        let start = region_start(to_u64(preamble.len()))?;
        let len = to_u64(start)
            .checked_add(capacity)
            .ok_or_else(|| invalid("ring size overflow"))?;
        file.set_len(len)?;
        let map = Map::of(&file, to_usize(len)?, true)?;
        map.copy_in(HEADER, preamble);
        map.atomic_u64(H_PREAMBLE).store(to_u64(preamble.len()), Ordering::Release);
        map.atomic_u64(H_CAPACITY).store(capacity, Ordering::Release);
        map.atomic_u64(H_WRITER).store(writer, Ordering::Release);
        map.atomic_u64(H_LOCK).store(0, Ordering::Release);
        map.atomic_u64(H_HEAD).store(0, Ordering::Release);
        map.atomic_u64(H_NEXT).store(first, Ordering::Release);
        map.atomic_u64(H_TAIL).store(0, Ordering::Release);
        map.atomic_u64(H_TAIL_SEQ).store(first, Ordering::Release);
        map.atomic_u64(H_FRONT).store(0, Ordering::Release);
        map.atomic_u64(H_PASSED).store(first, Ordering::Release);
        map.atomic_u64(H_INDEX_LOCK).store(0, Ordering::Release);
        map.atomic_u64(H_MAGIC).store(MAGIC, Ordering::Release);
        // Readers open by name: the complete header is in place before the name exists.
        std::fs::rename(&staging, path)?;
        let index_stride = (capacity / to_u64(INDEX_SLOTS)).max(1);
        Ok(Self {
            map,
            _lifetime: file,
            start,
            capacity,
            head: 0,
            first,
            next: first,
            tail: 0,
            index_stride,
            last_index_bucket: None,
        })
    }

    /// Records before the start of this run belong to the publisher's replay.
    pub fn first_seq(&self) -> u64 {
        self.first
    }

    /// All receipts below this bound have been published or passed.
    pub fn pass(&mut self, through: u64) {
        if through > self.next {
            self.next = through;
            self.map.atomic_u64(H_PASSED).store(through, Ordering::Release);
        }
    }

    /// The least sequence number the next published record may carry.
    pub fn next_seq(&self) -> u64 {
        self.next
    }

    /// The largest payload one record can carry: the region, less the record's prefix.
    pub fn max_payload(&self) -> u64 {
        self.capacity - PREFIX
    }

    fn write_wrapped(&self, at: u64, bytes: &[u8]) -> io::Result<()> {
        let start = to_usize(at % self.capacity)?;
        let room = to_usize(self.capacity)? - start;
        let first = bytes.len().min(room);
        self.map.copy_in(self.start + start, &bytes[..first]);
        self.map.copy_in(self.start, &bytes[first..]);
        Ok(())
    }

    /// The 16-byte prefix of the record at `at`: its length and its sequence number.
    fn prefix_at(&self, at: u64) -> io::Result<(u64, u64)> {
        let mut prefix = [0u8; 16];
        let start = to_usize(at % self.capacity)?;
        let room = to_usize(self.capacity)? - start;
        let first = prefix.len().min(room);
        let (a, b) = prefix.split_at_mut(first);
        self.map.copy_out(self.start + start, a);
        self.map.copy_out(self.start, b);
        let len = u64::from(u32::from_le_bytes(prefix[..4].try_into().expect("four bytes")));
        let seq = u64::from_le_bytes(prefix[8..].try_into().expect("eight bytes"));
        Ok((len, seq))
    }

    /// Where the oldest whole record starts once the region has been written up to `head` by a
    /// record numbered `seq`, and that record's number: read from its own prefix, since numbers
    /// may skip.
    fn tail_after(&self, head: u64, seq: u64) -> io::Result<(u64, u64)> {
        let mut tail = self.tail;
        while head - tail > self.capacity {
            let (len, _) = self.prefix_at(tail)?;
            tail += PREFIX + pad8(len).ok_or_else(|| invalid("record size overflow"))?;
        }
        // The oldest whole record is one already written, or else the one being published.
        if tail < self.head {
            Ok((tail, self.prefix_at(tail)?.1))
        } else {
            Ok((tail, seq))
        }
    }

    /// Publish one record. `seq` must be at least [`Self::next_seq`]: numbers increase, and may
    /// skip.
    pub fn publish(&mut self, seq: u64, payload: &[u8]) -> io::Result<()> {
        if seq < self.next_seq() {
            return Err(invalid("ring records are published in increasing sequence"));
        }
        let len = to_u64(payload.len());
        if len > self.max_payload() {
            return Err(invalid("record exceeds the ring"));
        }
        let size = PREFIX + pad8(len).ok_or_else(|| invalid("record size overflow"))?;
        let mut prefix = [0u8; 16];
        prefix[..4].copy_from_slice(
            &u32::try_from(len)
                .map_err(|_| invalid("record length exceeds u32"))?
                .to_le_bytes(),
        );
        prefix[8..].copy_from_slice(&seq.to_le_bytes());
        let head = self
            .head
            .checked_add(size)
            .ok_or_else(|| invalid("ring offset overflow"))?;
        let next = seq
            .checked_add(1)
            .ok_or_else(|| invalid("sequence overflow"))?;
        // First say what is about to stop being a record: the front moves to where this record
        // will end, and the oldest whole record becomes the first one its bytes do not reach.
        // (Their lengths are read from the region before anything is written over them.)
        let (tail, tail_seq) = self.tail_after(head, seq)?;
        let lock = self.map.atomic_u64(H_LOCK);
        let version = lock.load(Ordering::Relaxed);
        lock.store(version.wrapping_add(1), Ordering::Release);
        self.map.atomic_u64(H_TAIL).store(tail, Ordering::Release);
        self.map.atomic_u64(H_TAIL_SEQ).store(tail_seq, Ordering::Release);
        lock.store(version.wrapping_add(2), Ordering::Release);
        self.map.atomic_u64(H_FRONT).store(head, Ordering::SeqCst);
        // Every byte written below is written after the front is visible to every reader.
        fence(Ordering::SeqCst);
        self.write_wrapped(self.head, &prefix)?;
        self.write_wrapped(self.head + PREFIX, payload)?;
        // Then say the record exists.
        let record_pos = self.head;
        lock.store(version.wrapping_add(3), Ordering::Release);
        self.map.atomic_u64(H_HEAD).store(head, Ordering::Release);
        self.map.atomic_u64(H_NEXT).store(next, Ordering::Release);
        lock.store(version.wrapping_add(4), Ordering::Release);
        let bucket = record_pos / self.index_stride;
        if self.last_index_bucket != Some(bucket) {
            let slot = usize::try_from(bucket % to_u64(INDEX_SLOTS)).expect("slot fits usize");
            let index_lock = self.map.atomic_u64(H_INDEX_LOCK);
            let index_ver = index_lock.load(Ordering::Relaxed);
            index_lock.store(index_ver.wrapping_add(1), Ordering::Release);
            self.map
                .atomic_u64(index_pos(slot))
                .store(record_pos + 1, Ordering::Release);
            self.map.atomic_u64(index_seq(slot)).store(seq, Ordering::Release);
            // classified(measured_machine): seqlock even release version after one anchor write
            index_lock.store(index_ver.wrapping_add(2), Ordering::Release);
            self.last_index_bucket = Some(bucket);
        }
        self.head = head;
        self.next = next;
        self.tail = tail;
        let wake = self.map.atomic_u32(H_WAKE);
        wake.fetch_add(1, Ordering::Release);
        wake_all(wake);
        Ok(())
    }
}

/// What a reader found at its cursor.
#[derive(Debug, PartialEq, Eq)]
pub enum Next {
    /// One record, with this sequence number, now in the caller's buffer.
    Record { seq: u64 },
    /// The reader has everything published so far.
    Idle,
    /// The writer overwrote records before this reader took them: sequence numbers `from` up to
    /// but not including `to` were not delivered. The cursor is at `to`.
    Overrun { from: u64, to: u64 },
}

/// One reader of a ring, in any process.
pub struct RingReader {
    map: Map,
    /// Where the records' region starts in the file.
    start: usize,
    /// The preamble's length; it starts at `HEADER`.
    preamble: usize,
    capacity: u64,
    writer: u64,
    pos: u64,
    expect: u64,
    passed: u64,
}

impl RingReader {
    /// Attach at the oldest record the ring still holds: the first record delivered is that
    /// one, and [`Self::cut`] says which it is.
    pub fn open_retained(path: &Path) -> io::Result<Self> {
        let mut reader = Self::open(path)?;
        let (tail, tail_seq) = reader.retained();
        reader.pos = tail;
        reader.expect = tail_seq;
        Ok(reader)
    }

    /// Attach at the last retained record strictly before `target_seq` (or at the oldest retained
    /// record when none precedes `target_seq`). Starting one record before `target_seq` keeps the
    /// exact predecessor chain link visible to followers while skipping past arbitrarily many
    /// gigabytes of older records via the header's seek anchors and 16-byte prefix scans.
    pub fn open_at(path: &Path, target_seq: u64) -> io::Result<Self> {
        let mut reader = Self::header(&File::open(path)?)?;
        let index = reader.read_index();
        let (tail, tail_seq, head, _next) = reader.bounds();
        if head == tail || target_seq <= tail_seq {
            reader.pos = tail;
            reader.expect = tail_seq;
            return Ok(reader);
        }
        let mut best_pos = tail;
        let mut best_seq = tail_seq;
        for (raw_pos, seq) in index {
            if let Some(pos) = raw_pos.checked_sub(1) {
                if pos >= tail && pos < head && seq < target_seq && pos > best_pos {
                    best_pos = pos;
                    best_seq = seq;
                }
            }
        }
        reader.pos = best_pos;
        reader.expect = best_seq;
        reader.skip_before_last_below(target_seq)?;
        Ok(reader)
    }

    /// A consistent (`tail`, `tail_seq`, `head`, `next`) snapshot.
    fn bounds(&self) -> (u64, u64, u64, u64) {
        let lock = self.map.atomic_u64(H_LOCK);
        loop {
            let before = lock.load(Ordering::Acquire);
            // classified(measured_machine): seqlock parity check
            if before % 2 == 1 {
                std::hint::spin_loop();
                continue;
            }
            let tail = self.map.atomic_u64(H_TAIL).load(Ordering::Acquire);
            let tail_seq = self.map.atomic_u64(H_TAIL_SEQ).load(Ordering::Acquire);
            let head = self.map.atomic_u64(H_HEAD).load(Ordering::Acquire);
            let next = self.map.atomic_u64(H_NEXT).load(Ordering::Acquire);
            if lock.load(Ordering::Acquire) == before {
                return (tail, tail_seq, head, next);
            }
        }
    }

    /// Snapshot the header's seek anchors under their seqlock.
    fn read_index(&self) -> [(u64, u64); INDEX_SLOTS] {
        let lock = self.map.atomic_u64(H_INDEX_LOCK);
        let mut entries = [(0u64, 0u64); INDEX_SLOTS];
        loop {
            let before = lock.load(Ordering::Acquire);
            // classified(measured_machine): seqlock parity check
            if before % 2 == 1 {
                std::hint::spin_loop();
                continue;
            }
            for (slot, entry) in entries.iter_mut().enumerate() {
                let pos = self.map.atomic_u64(index_pos(slot)).load(Ordering::Acquire);
                let seq = self.map.atomic_u64(index_seq(slot)).load(Ordering::Acquire);
                *entry = (pos, seq);
            }
            if lock.load(Ordering::Acquire) == before {
                return entries;
            }
        }
    }

    /// Advance through records with `seq < target_seq` by reading only their 16-byte prefixes,
    /// stopping on the last such record so the caller still observes its predecessor link. If the
    /// writer laps this cursor mid-scan, stop and let the next `read_next` report [`Next::Overrun`].
    fn skip_before_last_below(&mut self, target_seq: u64) -> io::Result<()> {
        let mut last_pos = self.pos;
        let mut last_expect = self.expect;
        let mut cursor = self.pos;
        let mut expect = self.expect;
        loop {
            let (head, _) = self.published();
            let behind = head
                .checked_sub(cursor)
                .ok_or_else(|| invalid("ring head moved backwards"))?;
            if behind == 0 || !self.intact_at(cursor) {
                break;
            }
            // classified(measured_machine): 16-byte record header (u32 len, u32 pad, u64 seq)
            let mut prefix = [0u8; 16];
            self.read_wrapped(cursor, &mut prefix)?;
            // classified(measured_machine): 4-byte length field in record header
            let len = u64::from(u32::from_le_bytes(prefix[..4].try_into().expect("four bytes")));
            // classified(measured_machine): 8-byte sequence field in record header
            let seq = u64::from_le_bytes(prefix[8..].try_into().expect("eight bytes"));
            let size = match pad8(len) {
                Some(padded) if len <= self.capacity - PREFIX => PREFIX + padded,
                Some(_) | None => 0,
            };
            fence(Ordering::SeqCst);
            if !self.intact_at(cursor) {
                break;
            }
            if size == 0 || size > behind {
                return Err(invalid("malformed ring record"));
            }
            if seq >= target_seq {
                break;
            }
            last_pos = cursor;
            last_expect = expect;
            cursor += size;
            expect = seq
                .checked_add(1)
                .ok_or_else(|| invalid("sequence overflow"))?;
        }
        self.pos = last_pos;
        self.expect = last_expect;
        Ok(())
    }

    /// A consistent (`tail`, `tail_seq`) pair.
    fn retained(&self) -> (u64, u64) {
        let lock = self.map.atomic_u64(H_LOCK);
        loop {
            let before = lock.load(Ordering::Acquire);
            if before % 2 == 1 {
                std::hint::spin_loop();
                continue;
            }
            let tail = self.map.atomic_u64(H_TAIL).load(Ordering::Acquire);
            let tail_seq = self.map.atomic_u64(H_TAIL_SEQ).load(Ordering::Acquire);
            if lock.load(Ordering::Acquire) == before {
                return (tail, tail_seq);
            }
        }
    }

    /// Inspect the immutable header while starting a live service. A writer
    /// killed halfway through publishing can leave an odd sequence word on
    /// disk forever. Do not read the mutable cursors to identify its run.
    pub fn live_preamble(path: &Path) -> io::Result<Option<(u64, Vec<u8>)>> {
        let file = File::open(path)?;
        match rustix::fs::flock(&file, rustix::fs::FlockOperation::NonBlockingLockShared) {
            Ok(()) => Ok(None),
            Err(rustix::io::Errno::AGAIN) => {
                let header = Self::header(&file)?;
                Ok(Some((header.writer(), header.preamble())))
            }
            Err(error) => Err(error.into()),
        }
    }

    /// Attach at the present: the first record delivered is the next one published.
    pub fn open(path: &Path) -> io::Result<Self> {
        let mut reader = Self::header(&File::open(path)?)?;
        let (head, next) = reader.published();
        reader.pos = head;
        reader.expect = next;
        Ok(reader)
    }

    fn header(file: &File) -> io::Result<Self> {
        let len = to_usize(file.metadata()?.len())?;
        if len <= HEADER {
            return Err(invalid("not a ring"));
        }
        let map = Map::of(file, len, false)?;
        if map.atomic_u64(H_MAGIC).load(Ordering::Acquire) != MAGIC {
            return Err(invalid("not a ring"));
        }
        let capacity = map.atomic_u64(H_CAPACITY).load(Ordering::Acquire);
        let preamble = map.atomic_u64(H_PREAMBLE).load(Ordering::Acquire);
        let start = region_start(preamble)?;
        if len < start || to_u64(len - start) != capacity {
            return Err(invalid("ring size differs from its header"));
        }
        let writer = map.atomic_u64(H_WRITER).load(Ordering::Acquire);
        Ok(Self {
            map,
            start,
            preamble: to_usize(preamble)?,
            capacity,
            writer,
            pos: 0,
            expect: 0,
            passed: 0,
        })
    }

    /// The writer's run identity, as given to [`RingWriter::create`].
    pub fn writer(&self) -> u64 {
        self.writer
    }

    /// The preamble the writer stated when it created the ring.
    pub fn preamble(&self) -> Vec<u8> {
        let mut preamble = vec![0; self.preamble];
        self.map.copy_out(HEADER, &mut preamble);
        preamble
    }

    /// One past the sequence number of the last record this reader delivered (or of where it
    /// attached): the next record it delivers carries this number or a later one.
    pub fn cut(&self) -> u64 {
        self.expect
    }

    /// This reader's cut including a record-free suffix witnessed at an
    /// idle poll. A pass never changes the cursor used to join a step chain.
    pub fn covered(&self) -> u64 {
        self.expect.max(self.passed)
    }

    /// The writer's exclusive cut: one past the last sequence number published.
    pub fn publisher_cut(&self) -> u64 {
        self.published().1
    }

    /// A consistent (`head`, `next`) pair.
    fn published(&self) -> (u64, u64) {
        let lock = self.map.atomic_u64(H_LOCK);
        loop {
            let before = lock.load(Ordering::Acquire);
            if before % 2 == 1 {
                std::hint::spin_loop();
                continue;
            }
            let head = self.map.atomic_u64(H_HEAD).load(Ordering::Acquire);
            let next = self.map.atomic_u64(H_NEXT).load(Ordering::Acquire);
            if lock.load(Ordering::Acquire) == before {
                return (head, next);
            }
        }
    }

    fn read_wrapped(&self, at: u64, out: &mut [u8]) -> io::Result<()> {
        let start = to_usize(at % self.capacity)?;
        let room = to_usize(self.capacity)? - start;
        let first = out.len().min(room);
        let (a, b) = out.split_at_mut(first);
        self.map.copy_out(self.start + start, a);
        self.map.copy_out(self.start, b);
        Ok(())
    }

    fn overrun(&mut self) -> Next {
        let (head, next) = self.published();
        let from = self.expect;
        self.pos = head;
        self.expect = next;
        Next::Overrun { from, to: next }
    }

    /// Whether the bytes from `pos` on are still the records that were there:
    /// the writer has not written, and is not about to write, more than one region past it.
    fn intact_at(&self, pos: u64) -> bool {
        self.map.atomic_u64(H_FRONT).load(Ordering::SeqCst) - pos <= self.capacity
    }

    fn intact(&self) -> bool {
        self.intact_at(self.pos)
    }

    /// Take the next record into `buf`, without waiting.
    pub fn next(&mut self, buf: &mut Vec<u8>) -> io::Result<Next> {
        self.read_next(|ring, start, len| {
            buf.clear();
            buf.resize(to_usize(len)?, 0);
            ring.read_wrapped(start, buf)
        })
    }

    /// Take only the final bytes of the payload, excluding alignment padding.
    /// As with `next`, the output is valid only for a returned `Record`.
    pub fn next_tail(&mut self, out: &mut [u8]) -> io::Result<Next> {
        self.read_next(|ring, start, len| {
            let skip = len.checked_sub(to_u64(out.len()))
                .ok_or_else(|| invalid("short ring record"))?;
            ring.read_wrapped(start + skip, out)
        })
    }

    fn read_next(
        &mut self,
        copy: impl FnOnce(&Self, u64, u64) -> io::Result<()>,
    ) -> io::Result<Next> {
        // Acquire the pass first. Every record before it is then visible
        // to the head check. Sampling in reverse order could let a new
        // record and a pass race between the two loads and hide the record.
        let passed = self.map.atomic_u64(H_PASSED).load(Ordering::Acquire);
        let (head, _) = self.published();
        let behind = head
            .checked_sub(self.pos)
            .ok_or_else(|| invalid("ring head moved backwards"))?;
        if behind == 0 {
            self.passed = passed;
            return Ok(Next::Idle);
        }
        if !self.intact() {
            return Ok(self.overrun());
        }
        let mut prefix = [0u8; 16];
        self.read_wrapped(self.pos, &mut prefix)?;
        let len = u64::from(u32::from_le_bytes(prefix[..4].try_into().expect("four bytes")));
        let seq = u64::from_le_bytes(prefix[8..].try_into().expect("eight bytes"));
        let size = match pad8(len) {
            Some(padded) if len <= self.capacity - PREFIX => PREFIX + padded,
            Some(_) | None => 0,
        };
        let copied = if size != 0 && size <= behind {
            copy(self, self.pos + PREFIX, len)
        } else {
            Err(invalid("malformed ring record"))
        };
        // Only now is it known whether those bytes were the record. The writer moves the front
        // before it writes a byte, so if the front is still within one region of the cursor
        // after the copy, nothing copied was written over.
        fence(Ordering::SeqCst);
        if !self.intact() {
            return Ok(self.overrun());
        }
        copied?;
        if seq < self.covered() {
            return Err(invalid("ring record out of sequence"));
        }
        self.pos += size;
        self.expect = seq
            .checked_add(1)
            .ok_or_else(|| invalid("sequence overflow"))?;
        Ok(Next::Record { seq })
    }

    /// Take the next record into `buf`, sleeping until one is published.
    pub fn wait(&mut self, buf: &mut Vec<u8>) -> io::Result<Next> {
        loop {
            let seen = self.map.atomic_u32(H_WAKE).load(Ordering::Acquire);
            match self.next(buf)? {
                Next::Idle => sleep_until_changed(self.map.atomic_u32(H_WAKE), seen),
                found @ (Next::Record { .. } | Next::Overrun { .. }) => return Ok(found),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scratch(name: &str) -> std::path::PathBuf {
        let dir = std::env::temp_dir().join(format!("semarb-shm-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("scratch");
        dir.join("bus.ring")
    }

    #[test]
    fn startup_ignores_an_abandoned_writer_even_mid_publication() -> io::Result<()> {
        let path = scratch("lifetime");
        let publisher = RingWriter::create(&path, 4096, 7, 100, b"first")?;
        let reader = RingReader::open(&path)?;
        assert_eq!(RingReader::live_preamble(&path)?, Some((7, b"first".to_vec())));
        publisher.map.atomic_u64(H_LOCK).store(1, Ordering::Release);
        drop(publisher);
        assert_eq!(RingReader::live_preamble(&path)?, None);
        let replacement = RingWriter::create(&path, 4096, 8, 100, b"second")?;
        assert_eq!(reader.writer(), 7);
        assert_eq!(RingReader::live_preamble(&path)?, Some((8, b"second".to_vec())));
        drop(replacement);
        assert_eq!(RingReader::live_preamble(&path)?, None);
        assert_eq!(RingReader::open(&path)?.writer(), 8);
        std::fs::remove_dir_all(path.parent().expect("scratch directory"))
    }

    #[test]
    fn a_reader_takes_every_record_in_order_across_the_wrap() {
        let path = scratch("order");
        let mut writer = RingWriter::create(&path, 4096, 7, 100, &[]).expect("create");
        let mut reader = RingReader::open(&path).expect("open");
        assert_eq!((reader.writer(), reader.cut()), (7, 100));
        let mut buf = Vec::new();
        assert_eq!(reader.next(&mut buf).expect("idle"), Next::Idle);
        // 600 records of 1..=40 bytes through a 4096-byte region wrap it many times; the reader
        // stays within one region of the writer by reading as it goes.
        for i in 0..600u64 {
            let seq = 100 + i;
            let payload: Vec<u8> = (0..=(i % 40)).map(|b| u8::try_from((seq + b) % 251).expect("byte")).collect();
            writer.publish(seq, &payload).expect("publish");
            assert_eq!(reader.next(&mut buf).expect("record"), Next::Record { seq });
            assert_eq!(buf, payload);
        }
        assert_eq!(reader.next(&mut buf).expect("idle"), Next::Idle);
        assert_eq!(reader.cut(), 700);
        assert_eq!(reader.publisher_cut(), 700);
        assert!(writer.publish(699, b"back").is_err(), "a number below the next is refused");
        writer.publish(702, b"skips").expect("a number may skip");
        assert_eq!(reader.next(&mut buf).expect("record"), Next::Record { seq: 702 });
        assert_eq!((reader.cut(), reader.publisher_cut()), (703, 703));
    }

    #[test]
    fn suffix_is_the_end_of_the_payload_even_across_wraps_gaps_and_overruns() {
        let path = scratch("tail");
        let mut writer = RingWriter::create(&path, 4096, 7, 0, &[]).expect("create");
        let mut reader = RingReader::open(&path).expect("open");
        let mut slow = RingReader::open(&path).expect("second reader");
        let mut tail = [0u8; 32];
        for i in 0..600u64 {
            let seq = 2 * i;
            let data: Vec<_> = (0..32 + i % 89)
                .map(|x| u8::try_from((seq + x) % 251).expect("byte"))
                .collect();
            writer.publish(seq, &data).expect("publish");
            assert_eq!(reader.next_tail(&mut tail).expect("record"), Next::Record { seq });
            assert_eq!(tail.as_slice(), &data[data.len() - tail.len()..]);
        }
        assert_eq!(reader.next_tail(&mut tail).expect("idle"), Next::Idle);
        assert_eq!(slow.next_tail(&mut tail).expect("lapped"), Next::Overrun { from: 0, to: 1199 });
        writer.publish(1200, b"short").expect("short");
        assert!(reader.next_tail(&mut tail).is_err());
        let mut short = [0; 5];
        assert_eq!(reader.next_tail(&mut short).expect("retry"), Next::Record { seq: 1200 });
        assert_eq!(&short, b"short");
        assert_eq!(slow.next_tail(&mut short).expect("after gap"), Next::Record { seq: 1200 });
    }

    /// Numbers that skip, as the exact fold's steps carry their receipts': a reader takes each
    /// record with its own number, across the wrap, and a reader attached at the oldest record
    /// the ring holds is told that record's own number, not one counted from the first.
    #[test]
    fn records_whose_numbers_skip_are_read_with_their_own_numbers_and_the_oldest_is_stated() {
        let path = scratch("sparse");
        let mut writer = RingWriter::create(&path, 4096, 7, 3, &[]).expect("create");
        let mut reader = RingReader::open(&path).expect("open");
        let mut buf = Vec::new();
        let mut seq = 3u64;
        let mut published = Vec::new();
        for i in 0..400u64 {
            let payload = vec![u8::try_from(i % 251).expect("byte"); usize::try_from(i % 37 + 1).expect("small")];
            writer.publish(seq, &payload).expect("publish");
            published.push(seq);
            assert_eq!(reader.next(&mut buf).expect("record"), Next::Record { seq });
            assert_eq!(buf, payload);
            seq += i % 5 + 1;
        }
        let last = *published.last().expect("published");
        assert_eq!(reader.cut(), last + 1);
        let mut oldest = RingReader::open_retained(&path).expect("open at the oldest");
        let first = oldest.cut();
        assert!(published.contains(&first), "the oldest record's number {first} is one a record carries");
        assert!(first > 3, "the ring wrapped past its first record");
        let mut seen = Vec::new();
        while let Next::Record { seq } = oldest.next(&mut buf).expect("a record") {
            seen.push(seq);
        }
        let from = published.iter().position(|seq| *seq == first).expect("published");
        assert_eq!(seen, published[from..].to_vec(), "every record the ring holds, with its own number");
    }

    #[test]
    fn a_pass_extends_only_a_reader_that_has_taken_the_preceding_records() {
        let path = scratch("pass");
        let mut writer = RingWriter::create(&path, 4096, 7, 10, &[]).unwrap();
        let mut reader = RingReader::open_retained(&path).unwrap();
        let mut buf = Vec::new();
        writer.pass(13);
        assert_eq!(reader.next(&mut buf).unwrap(), Next::Idle);
        assert_eq!((reader.cut(), reader.covered(), reader.publisher_cut()), (10, 13, 10));
        assert!(writer.publish(12, b"already passed").is_err());
        writer.publish(13, b"retained").unwrap();
        writer.pass(17);
        writer.pass(15);
        assert_eq!(reader.covered(), 13);
        assert_eq!(reader.next_tail(&mut [0; 2]).unwrap(), Next::Record { seq: 13 });
        assert_eq!(reader.covered(), 14);
        assert_eq!(reader.next(&mut buf).unwrap(), Next::Idle);
        assert_eq!((reader.cut(), reader.covered(), reader.publisher_cut()), (14, 17, 14));

        for i in 17..22 {
            writer.publish(i, &[0; 2048]).unwrap();
        }
        writer.pass(25);
        assert_eq!(reader.next(&mut buf).unwrap(), Next::Overrun { from: 14, to: 22 });
        assert_eq!(reader.covered(), 22);
        assert_eq!(reader.next(&mut buf).unwrap(), Next::Idle);
        assert_eq!((reader.cut(), reader.covered()), (22, 25));
    }

    #[test]
    fn a_reader_reads_the_preamble_back_and_the_records_behind_it() {
        // 5,000 bytes take the preamble past the header's page, so the region starts two pages
        // later; records that wrap the region must not touch it.
        let path = scratch("preamble");
        let preamble: Vec<u8> = (0..5_000u32).map(|i| u8::try_from(i % 253).expect("byte")).collect();
        let mut writer = RingWriter::create(&path, 4096, 3, 0, &preamble).expect("create");
        assert_eq!(std::fs::metadata(&path).expect("ring").len(), 3 * 4096 + 4096);
        let mut reader = RingReader::open(&path).expect("open");
        assert_eq!(reader.preamble(), preamble);
        let mut buf = Vec::new();
        for seq in 0..300u64 {
            let payload = [u8::try_from(seq % 251).expect("byte"); 100];
            writer.publish(seq, &payload).expect("publish");
            assert_eq!(reader.next(&mut buf).expect("record"), Next::Record { seq });
            assert_eq!(buf, payload);
        }
        assert_eq!(RingReader::open(&path).expect("reopen").preamble(), preamble, "the records left the preamble as written");
        // A ring with no preamble reads back an empty one.
        let bare = scratch("bare");
        RingWriter::create(&bare, 4096, 3, 0, &[]).expect("create");
        assert_eq!(std::fs::metadata(&bare).expect("ring").len(), 2 * 4096);
        assert!(RingReader::open(&bare).expect("open").preamble().is_empty());
        // A file cut short of its region is not read as one.
        std::fs::OpenOptions::new().write(true).open(&path).expect("open").set_len(3 * 4096).expect("cut");
        assert!(RingReader::open(&path).is_err(), "a ring shorter than its header says is refused");
    }

    #[test]
    fn a_lapped_reader_is_told_exactly_what_it_missed_and_resumes_at_the_present() {
        let path = scratch("overrun");
        let mut writer = RingWriter::create(&path, 4096, 1, 0, &[]).expect("create");
        let mut reader = RingReader::open(&path).expect("open");
        let mut buf = Vec::new();
        writer.publish(0, &[1; 100]).expect("publish");
        assert_eq!(reader.next(&mut buf).expect("first"), Next::Record { seq: 0 });
        // 200 records of 120 bytes each are 24,000 bytes: more than five regions.
        for seq in 1..=200u64 {
            writer.publish(seq, &[2; 100]).expect("publish");
        }
        assert_eq!(
            reader.next(&mut buf).expect("overrun"),
            Next::Overrun { from: 1, to: 201 }
        );
        assert_eq!(reader.next(&mut buf).expect("idle"), Next::Idle);
        writer.publish(201, b"present").expect("publish");
        assert_eq!(reader.next(&mut buf).expect("present"), Next::Record { seq: 201 });
        assert_eq!(buf, b"present");
    }

    #[test]
    fn a_reader_attached_at_the_oldest_retained_record_takes_everything_the_ring_still_holds() {
        let path = scratch("retained");
        let mut writer = RingWriter::create(&path, 4096, 1, 50, &[]).expect("create");
        let mut buf = Vec::new();
        // Before anything wrapped, the oldest retained record is the ring's first.
        for seq in 50..53u64 {
            writer.publish(seq, &seq.to_le_bytes()).expect("publish");
        }
        let mut early = RingReader::open_retained(&path).expect("open");
        assert_eq!(early.cut(), 50);
        for seq in 50..53u64 {
            assert_eq!(early.next(&mut buf).expect("record"), Next::Record { seq });
            assert_eq!(buf, seq.to_le_bytes());
        }
        assert_eq!(early.next(&mut buf).expect("idle"), Next::Idle);
        // 300 more records of 120 bytes (a 16-byte prefix, and 100 bytes padded to 104) wrap
        // the 4096-byte region many times. Three records of 24 bytes and 300 of 120 end at
        // byte 36,072; the oldest record still whole starts at the first record boundary at or
        // after 36,072 - 4,096 = 31,976.
        for seq in 53..353u64 {
            writer.publish(seq, &[u8::try_from(seq % 251).expect("byte"); 100]).expect("publish");
        }
        let oldest = (31_976u64 - 72).div_ceil(120) + 53;
        let mut late = RingReader::open_retained(&path).expect("open");
        assert_eq!(late.cut(), oldest);
        for seq in oldest..353 {
            assert_eq!(late.next(&mut buf).expect("record"), Next::Record { seq });
            assert_eq!(buf, [u8::try_from(seq % 251).expect("byte"); 100]);
        }
        assert_eq!(late.next(&mut buf).expect("idle"), Next::Idle);
        assert_eq!(353 - oldest, 34, "a 4096-byte region holds 34 whole records of 120 bytes");
    }

    /// The bytes record `seq` carries: a length and a content that both follow from `seq`, so a
    /// record delivered with any byte of another record in it is seen to be wrong.
    fn body(seq: u64) -> Vec<u8> {
        let len = 1 + (seq * 7919) % 3000;
        (0..len).map(|i| u8::try_from((seq * 31 + i) % 251).expect("byte")).collect()
    }

    #[test]
    fn a_reader_the_writer_keeps_lapping_is_never_handed_a_record_that_was_written_over() {
        // A region that holds one to a few records, a writer that never pauses, and a reader
        // that is lapped over and over while it is in the middle of copying. Every record it is
        // handed must be whole, and every record it is not handed must be counted as missed.
        let path = scratch("torn");
        let total = 200_000u64;
        let mut writer = RingWriter::create(&path, 4096, 1, 0, &[]).expect("create");
        let mut reader = RingReader::open(&path).expect("open");
        let (taken, missed) = std::thread::scope(|scope| {
            let reading = scope.spawn(move || {
                let mut buf = Vec::new();
                let (mut taken, mut missed) = (0u64, 0u64);
                while reader.cut() < total {
                    match reader.next(&mut buf).expect("a ring read") {
                        Next::Record { seq } => {
                            assert!(buf == body(seq), "record {seq} was handed over torn");
                            taken += 1;
                        }
                        Next::Overrun { from, to } => missed += to - from,
                        Next::Idle => std::thread::yield_now(),
                    }
                }
                (taken, missed)
            });
            for seq in 0..total {
                writer.publish(seq, &body(seq)).expect("publish");
            }
            reading.join().expect("reader thread")
        });
        assert_eq!(taken + missed, total);
        assert!(taken > 0, "the reader took nothing: the control did not exercise a read");
    }

    #[test]
    fn a_reader_in_another_thread_sleeps_until_published_and_sees_the_same_bytes() {
        let path = scratch("wait");
        let mut writer = RingWriter::create(&path, 1 << 16, 1, 0, &[]).expect("create");
        let mut reader = RingReader::open(&path).expect("open");
        // The writer here keeps within the ring of the reader by looking at how far the reader
        // has got, not by guessing how long the reader takes: the property under test is that a
        // sleeping reader is woken and sees the bytes, and a lapped reader is another test.
        let taken = std::sync::Arc::new(AtomicU64::new(0));
        let progress = std::sync::Arc::clone(&taken);
        let consumer = std::thread::spawn(move || {
            let mut buf = Vec::new();
            let mut sum = 0u64;
            let mut seen = 0u64;
            while seen < 5_000 {
                match reader.wait(&mut buf).expect("wait") {
                    Next::Record { seq } => {
                        assert_eq!(seq, seen);
                        assert_eq!(buf.len(), usize::try_from(seq % 97).expect("len"));
                        sum += buf.iter().map(|b| u64::from(*b)).sum::<u64>();
                        seen += 1;
                        progress.store(seen, Ordering::Release);
                    }
                    Next::Overrun { from, to } => panic!("unexpected overrun {from}..{to}"),
                    Next::Idle => unreachable!("wait returns a record or an overrun"),
                }
            }
            sum
        });
        let mut expected = 0u64;
        for seq in 0..5_000u64 {
            let payload = vec![u8::try_from(seq % 200).expect("byte"); usize::try_from(seq % 97).expect("len")];
            expected += payload.iter().map(|b| u64::from(*b)).sum::<u64>();
            // A record here is at most 112 bytes, so 256 of them are under half the region.
            while seq - taken.load(Ordering::Acquire) >= 256 {
                std::thread::yield_now();
            }
            writer.publish(seq, &payload).expect("publish");
        }
        assert_eq!(consumer.join().expect("consumer"), expected);
    }

    #[test]
    fn open_at_seeks_directly_across_wrapped_sparse_ring_and_survives_tail_overwrite() {
        let path = scratch("open-at");
        let mut writer = RingWriter::create(&path, 8192, 9, 10, &[]).expect("create");
        let mut seq = 10u64;
        let mut published = Vec::new();
        // Publish 600 sparse records (~72 KiB, >8 wraps of the 8 KiB ring).
        for i in 0..600u64 {
            let payload = vec![u8::try_from(i % 251).expect("byte"); 96];
            writer.publish(seq, &payload).expect("publish");
            published.push((seq, payload));
            seq += (i % 7) + 1;
        }
        let retained_from = RingReader::open_retained(&path).expect("retained").cut();
        let retained_start = published
            .iter()
            .position(|(s, _)| *s == retained_from)
            .expect("retained start in published");
        let retained = &published[retained_start..];
        assert!(retained.len() >= 40, "expected >= 40 retained records, got {}", retained.len());

        // 1. Seek to an exact retained sequence near the head (lands on its immediate predecessor
        // so chain-verifying followers still see the predecessor link).
        let target_idx = retained.len() - 5;
        let target_seq = retained[target_idx].0;
        let mut exact = RingReader::open_at(&path, target_seq).expect("open_at exact");
        // Verify tail-overwrite resilience: write 10 more records that overwrite the old tail
        // (which would overrun an `open_retained` reader), while `exact` near the head stays intact!
        let mut at_tail = RingReader::open_retained(&path).expect("open_retained");
        let mut extra = Vec::new();
        for i in 0..10u64 {
            let payload = vec![u8::try_from((i + 17) % 251).expect("byte"); 96];
            writer.publish(seq, &payload).expect("publish extra");
            extra.push((seq, payload));
            seq += 3;
        }
        let mut buf = Vec::new();
        assert!(
            matches!(at_tail.next(&mut buf).expect("tail overrun"), Next::Overrun { .. }),
            "open_retained starts at the overwrite cliff and must overrun"
        );
        let expected: Vec<(u64, Vec<u8>)> = retained[target_idx - 1..]
            .iter()
            .chain(extra.iter())
            .cloned()
            .collect();
        let mut seen = Vec::new();
        while let Next::Record { seq: got } = exact.next(&mut buf).expect("open_at read") {
            seen.push((got, buf.clone()));
        }
        assert_eq!(
            seen, expected,
            "open_at near head survived tail overwrite and delivered predecessor + exact suffix"
        );

        // 2. Seek to a sparse gap sequence between two retained records (target_seq - 1).
        let mid_idx = retained.len() - 2;
        let (prev_seq, _) = retained[mid_idx - 1];
        let (next_seq, _) = retained[mid_idx];
        if next_seq > prev_seq + 1 {
            let mut between = RingReader::open_at(&path, prev_seq + 1).expect("open_at gap");
            assert_eq!(between.next(&mut buf).expect("predecessor before gap"), Next::Record { seq: prev_seq });
            assert_eq!(between.next(&mut buf).expect("first after gap"), Next::Record { seq: next_seq });
        }

        // 3. Seek at or past publisher head lands on the last published record, then idle, then delivers new records.
        let last_published = extra.last().expect("extra").0;
        let mut at_head = RingReader::open_at(&path, seq + 50).expect("open_at head");
        assert_eq!(at_head.next(&mut buf).expect("last published"), Next::Record { seq: last_published });
        assert_eq!(at_head.next(&mut buf).expect("idle at head"), Next::Idle);
        writer.publish(seq + 50, b"after-head").expect("publish after head");
        assert_eq!(at_head.next(&mut buf).expect("after head"), Next::Record { seq: seq + 50 });
        assert_eq!(buf, b"after-head");

        // 4. Seek before oldest retained record starts at the oldest retained record.
        let current_tail = RingReader::open_retained(&path).expect("current tail").cut();
        assert!(current_tail > 10);
        let mut before_tail = RingReader::open_at(&path, 10).expect("open_at before tail");
        assert_eq!(before_tail.cut(), current_tail);
        assert_eq!(before_tail.next(&mut buf).expect("first retained"), Next::Record { seq: current_tail });

        std::fs::remove_dir_all(path.parent().expect("scratch dir")).expect("cleanup");
    }
}
