//! Ordered observations beside the raw tape. Each reserved run hands the recorder
//! its immutable words before becoming visible. It retains complete publications, with
//! the selected ladder, in individually compressed and verified blocks.
//! A late statistical reader starts at its exact next position. The execution
//! reader uses the fixed feed directly and never reads or waits on a file.
//!
//! History is retained for a window behind the head and from every position a
//! holder still names, and released below both by punching out whole blocks.
//! The index keeps every row, so a read below the released position is refused
//! as overwritten, never answered from the zeros a punched block reads as.
use super::{
    change_of, invalid, shape_word, slot_word, to_u64, words_of, Change, ChangesReader,
    ChangesWriter, Images, Made, Map, Taken, VisitError, Words, H_COMMITTED, H_MAGIC, H_RUN,
    H_WAKE, MAGIC,
};
use crate::{
    sha256::Sha256,
    shm::{cells::CellRead, sleep_until_changed, wake_all},
};
use std::{
    collections::VecDeque,
    fs::{self, File, OpenOptions},
    io::{self, Write},
    mem::size_of_val,
    os::unix::fs::FileExt,
    path::{Path, PathBuf},
    sync::{atomic::Ordering, Arc, Mutex, OnceLock},
    thread::{self, JoinHandle},
};

// classified(wire_fact): separate cache line for the asynchronous history frontier.
const H_RECORDED: usize = 192;
// classified(wire_fact): event word for readers requiring an earlier page.
const H_EVENT: usize = 200;
// classified(wire_fact): recorder lifecycle, distinct from the feed writer.
const H_STATE: usize = 204;
// classified(wire_fact): an explicit flush request from the publisher.
const H_FLUSH: usize = 208;
// classified(wire_fact): shared mapping states. A new mapping starts at zero.
const RUNNING: u32 = 1;
// classified(wire_fact): producer has finished all writes.
const FINISHING: u32 = 2;
// classified(wire_fact): recorder published its final block.
const FINISHED: u32 = 3;
// classified(wire_fact): persistent history failed.
const FAILED: u32 = 4;
// classified(wire_fact): first, end, file offset, compressed size, raw size and SHA-256.
const INDEX: usize = 5 * size_of::<u64>() + 32;
// Oversized indivisible receipts form a block of their own.
// classified(wire_fact): the compression page target in uncompressed bytes.
const BLOCK_BYTES: usize = 1 << 20;
// classified(measured_machine): about an hour of the 65 GB/h recorded on 2026-12-16, on a 1 TB volume.
const RETAIN_BYTES: u64 = 64 << 30;
// classified(measured_machine): one release per GiB, about a minute apart at that rate, not one per block.
const RELEASE_STEP: u64 = 1 << 30;
// A holder that stops advancing must never take the volume from capture.
// classified(measured_machine): two hours of the 65 GB/h recorded on 2026-12-16, an eighth of the volume.
const MAX_HELD_BYTES: u64 = 128 << 30;
// classified(wire_fact): punched ranges start and end on the filesystem's 4 KiB pages.
const PAGE_BYTES: u64 = 4096;

/// Keep `run`'s history from `position` on for `holder`, replacing what it
/// held before. A restart that resumes there finds every block it reads.
pub fn hold(tape: &Path, run: u64, holder: &str, position: u64) -> io::Result<()> {
    if holder.is_empty() || !holder.bytes().all(|b| b.is_ascii_lowercase() || b == b'-') {
        return Err(invalid("a holder is named in lowercase letters and hyphens"));
    }
    let dir = directory(tape, run).join("holds");
    fs::create_dir_all(&dir)?;
    let next = dir.join(format!("{holder}.next"));
    let mut file = OpenOptions::new().write(true).create(true).truncate(true).open(&next)?;
    file.write_all(&position.to_le_bytes())?;
    file.sync_all()?;
    fs::rename(&next, dir.join(holder))?;
    File::open(&dir)?.sync_all()
}

fn position_file(path: &Path) -> io::Result<Option<u64>> {
    match fs::read(path) {
        Ok(bytes) => Ok(Some(u64::from_le_bytes(
            bytes.try_into().map_err(|_| invalid("a history position is one word"))?,
        ))),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e),
    }
}

/// The earliest position any holder still names, if one holds any.
fn held(dir: &Path) -> io::Result<Option<u64>> {
    let entries = match fs::read_dir(dir.join("holds")) {
        Ok(entries) => entries,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(e),
    };
    let mut earliest: Option<u64> = None;
    for entry in entries {
        let path = entry?.path();
        if path.extension().is_some_and(|ext| ext == "next") {
            continue;
        }
        let position = position_file(&path)?.ok_or_else(|| invalid("a hold vanished while read"))?;
        earliest = Some(match earliest {
            Some(e) => e.min(position),
            None => position,
        });
    }
    Ok(earliest)
}

/// Return a block range's space to the volume, keeping the file's length and
/// every offset the index names. Only whole pages inside the range go.
fn punch(file: &File, from: u64, to: u64) -> io::Result<()> {
    let (from, to) = (from.next_multiple_of(PAGE_BYTES), to - to % PAGE_BYTES);
    if to <= from {
        return Ok(());
    }
    #[cfg(target_os = "linux")]
    {
        use rustix::fs::{fallocate, FallocateFlags};
        fallocate(file, FallocateFlags::PUNCH_HOLE | FallocateFlags::KEEP_SIZE, from, to - from)?;
    }
    #[cfg(target_os = "macos")]
    {
        use std::os::fd::AsRawFd;
        let range = libc::fpunchhole_t {
            fp_flags: 0,
            reserved: 0,
            fp_offset: libc::off_t::try_from(from).map_err(|_| invalid("punch offset"))?,
            fp_length: libc::off_t::try_from(to - from).map_err(|_| invalid("punch length"))?,
        };
        // SAFETY: the descriptor is open for writing and `range` outlives the call.
        if unsafe { libc::fcntl(file.as_raw_fd(), libc::F_PUNCHHOLE, &range) } != 0 {
            return Err(io::Error::last_os_error());
        }
    }
    Ok(())
}

fn directory(tape: &Path, run: u64) -> PathBuf {
    tape.join("market-publications").join(format!("{run:016x}"))
}

fn notify(map: &Map, offset: usize) {
    let event = map.atomic_u32(offset);
    event.fetch_add(1, Ordering::Release);
    wake_all(event);
}

pub(super) fn retired(map: &Map) {
    notify(map, H_EVENT);
}

// Only a lapped statistical reader or an explicit checkpoint waits here.
// No reader takes the publisher's lock or imposes a retention floor on it.
fn wait_recorded(map: &Map, run: u64, needed: u64) -> io::Result<u64> {
    loop {
        let event = map.atomic_u32(H_EVENT);
        let before = event.load(Ordering::Acquire);
        if map.atomic_u64(H_MAGIC).load(Ordering::Acquire) != MAGIC
            || map.atomic_u64(H_RUN).load(Ordering::Acquire) != run
        {
            return Err(invalid("market writer changed during history repair"));
        }
        let state = map.atomic_u32(H_STATE).load(Ordering::Acquire);
        let logged = map.atomic_u64(H_RECORDED).load(Ordering::Acquire);
        if logged >= needed {
            return Ok(logged);
        }
        if !matches!(state, RUNNING | FINISHING)
            || map.atomic_u64(H_COMMITTED).load(Ordering::Acquire) < needed
        {
            return Err(invalid("market interval absent from the recorded history"));
        }
        sleep_until_changed(event, before);
    }
}

pub(super) fn overwritten(why: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::NotFound, why)
}

/// Reusable scratch for one indivisible publication. Depth belongs to the
/// corresponding Book, regardless of what a newer cell would return now.
#[derive(Default)]
pub struct Ordered {
    pub entries: Vec<Taken>,
    books: Vec<CellRead>,
    used: usize,
    values: Vec<Vec<u8>>,
    exact: usize,
    pub repaired: bool,
}

impl Ordered {
    fn begin(&mut self) {
        self.entries.clear();
        self.used = 0;
        self.exact = 0;
        self.repaired = false;
    }

    fn book(&mut self) -> &mut CellRead {
        if self.books.len() == self.used {
            self.books.push(CellRead::default());
        }
        self.used += 1;
        &mut self.books[self.used - 1]
    }

    fn value(&mut self) -> &mut Vec<u8> {
        if self.values.len() == self.exact {
            self.values.push(Vec::new());
        }
        self.exact += 1;
        &mut self.values[self.exact - 1]
    }

    pub fn values(&self) -> &[Vec<u8>] {
        &self.values[..self.exact]
    }

    pub fn books(&self) -> &[CellRead] {
        &self.books[..self.used]
    }

    fn take(&mut self, reader: &mut ChangesReader, journal: Option<&Journal>) -> io::Result<bool> {
        self.begin();
        let start = reader.next;
        let result = reader.visit(|entry, _| {
            self.entries.push(entry);
            Ok::<_, std::convert::Infallible>(())
        });
        match result {
            Ok(false) => return Ok(false),
            Ok(true) => {}
            Err(VisitError::WriterChanged { .. }) => return Err(invalid("market writer changed")),
            Err(VisitError::Rejected(never)) => match never {},
            Err(VisitError::Gap(_)) => {
                return Err(overwritten("market publication was overwritten"))
            }
        }
        for index in 0..self.entries.len() {
            let entry = self.entries[index];
            let result = if matches!(entry.change, Change::Book { .. }) {
                reader.book_image(&entry, self.book())
            } else if entry.change.has_value() {
                reader.value_image(&entry, self.value())
            } else {
                Ok(())
            };
            if let Err(error) = result {
                reader.next = start;
                // A whole run can be visible before commit catches up. If
                // its image has already wrapped, the running recorder owns
                // the words but cannot log them until the prefix advances.
                if error.kind() == io::ErrorKind::NotFound
                    && journal.is_some_and(|log| log.run == reader.run)
                    && reader.committed() <= start
                    && reader.map.atomic_u32(H_STATE).load(Ordering::Acquire) == RUNNING
                {
                    reader.check_writer::<()>().map_err(|_| invalid("market writer changed"))?;
                    self.begin();
                    return Ok(false);
                }
                return Err(error);
            }
        }
        Ok(true)
    }

    /// Copy every image before handing any change to a consumer. A wrap
    /// while reading the last ladder cannot double-apply an earlier print.
    pub fn next(
        &mut self,
        reader: &mut ChangesReader,
        journal: Option<&mut Journal>,
    ) -> io::Result<bool> {
        match self.take(reader, journal.as_deref()) {
            Ok(found) => Ok(found),
            Err(error) if error.kind() != io::ErrorKind::NotFound => Err(error),
            Err(error) => {
                let Some(journal) = journal else {
                    return Err(error);
                };
                let from = reader.next;
                journal.recover(reader, from, self)?;
                reader.next = from
                    .checked_add(to_u64(self.entries.len()))
                    .ok_or_else(|| invalid("market cursor overflow"))?;
                self.repaired = true;
                Ok(true)
            }
        }
    }
}

// The live entry ring and the depth arena wrap independently. Neither
// retains a page for a filesystem writer. Keep the canonical words from
// the publication itself until they have entered an archival block.
struct Run {
    first: u64,
    made: Made,
    changes: Box<[Change]>,
    lengths: Box<[u64]>,
    words: Box<[u64]>,
}

impl Run {
    fn bytes(&self) -> usize {
        size_of::<Self>() + size_of_val(&*self.changes)
            + size_of_val(&*self.lengths) + size_of_val(&*self.words)
    }
}

#[derive(Default)]
struct Backlog {
    runs: VecDeque<Run>,
    bytes: usize,
    waiting: bool,
}

pub(super) struct Recorder {
    backlog: Arc<Mutex<Backlog>>,
    thread: JoinHandle<()>,
    failure: Arc<OnceLock<String>>,
}

impl Recorder {
    // Allocate and copy outside the sequencing lock. Reservation and
    // ownership transfer have a single order, even for concurrent sockets.
    // Backpressure precedes reservation: a parked writer can never own a
    // missing position that a later queued run needs in order to drain.
    pub(super) fn reserve(
        &self, map: &Map, made: Made, changes: &[Change], depth: Option<&Images>,
    ) -> io::Result<u64> {
        let (lengths, words) = match depth {
            Some(images) => (
                images.locations.iter().map(|(_, image)| image.words).collect(),
                images.words.as_slice().into(),
            ),
            None => (Box::<[u64]>::default(), Box::<[u64]>::default()),
        };
        let mut run = Run { first: 0, made, changes: changes.into(), lengths, words };
        let bytes = run.bytes();
        let event = map.atomic_u32(H_EVENT);
        loop {
            let seen = event.load(Ordering::Acquire);
            let mut queue = self.backlog.lock().map_err(|_| invalid("lost market recorder"))?;
            if map.atomic_u64(H_MAGIC).load(Ordering::Acquire) != MAGIC
                || map.atomic_u32(H_STATE).load(Ordering::Acquire) != RUNNING
            {
                return Err(invalid("retired market recorder"));
            }
            // At most one mapped feed of pending payloads, or a single
            // indivisible run whose in-memory metadata needs more room.
            if queue.runs.is_empty() || queue.bytes.checked_add(bytes).is_some_and(|total| total <= map.len) {
                let first = map.atomic_u64(super::H_RESERVED)
                    .fetch_add(to_u64(changes.len()), Ordering::AcqRel);
                run.first = first;
                queue.bytes += bytes;
                queue.runs.push_back(run);
                return Ok(first);
            }
            queue.waiting = true;
            drop(queue);
            sleep_until_changed(event, seen);
        }
    }
}

impl ChangesWriter {
    /// A failed publication breaks continuity. Revoke the mapping before a
    /// reader can mistake a subsequent change for the missing successor.
    /// Only a rejected source frame can instead retire just its own books.
    pub fn discontinue(&self, why: String) {
        let map = &self.map.0;
        if let Some(recorder) = self.recorder.get() {
            let _ = recorder.failure.set(why);
        } else if map.atomic_u64(H_MAGIC).load(Ordering::Acquire) == MAGIC {
            eprintln!("market feed: {why}");
        }
        map.atomic_u64(H_MAGIC).store(0, Ordering::Release);
        notify(map, H_WAKE);
        notify(map, H_EVENT);
    }

    /// Make the committed prefix readable in the journal. This explicit
    /// checkpoint is for continuity controls, never called on a feed lane.
    pub fn checkpoint_history(&self) -> io::Result<u64> {
        let map = &self.map.0;
        let through = map.atomic_u64(H_COMMITTED).load(Ordering::Acquire);
        let run = map.atomic_u64(H_RUN).load(Ordering::Acquire);
        map.atomic_u64(H_FLUSH)
            .fetch_max(through, Ordering::Release);
        notify(map, H_WAKE);
        wait_recorded(map, run, through)
    }

    /// Install once, before the first publication. The recorder's only
    /// input is the reserved run, independent of every market reader.
    pub fn record(
        &self,
        tape: &Path,
        fail: impl FnOnce(String) + Send + 'static,
    ) -> io::Result<()> {
        let map = &self.map.0;
        if map.atomic_u64(super::H_RESERVED).load(Ordering::Acquire) != 0
            || self.recorder.get().is_some()
        {
            return Err(invalid(
                "recording must start once at the first publication",
            ));
        }
        let run = map.atomic_u64(H_RUN).load(Ordering::Acquire);
        let mut blocks = Blocks::new(tape, run)?;
        let file = self._file.try_clone()?;
        let mut input = ChangesReader {
            map: Map::of(&file, map.len, true)?,
            _file: file,
            mask: self.mask,
            image_mask: self.image_mask,
            run,
            next: 0,
        };
        map.atomic_u32(H_STATE).store(RUNNING, Ordering::Release);
        let failure = Arc::new(OnceLock::<String>::new());
        let reason = Arc::clone(&failure);
        let backlog = Arc::new(Mutex::new(Backlog::default()));
        let pending = Arc::clone(&backlog);
        let thread = thread::Builder::new()
            .name("market-record".into())
            .spawn(move || {
                let result = blocks.run(&mut input, &pending);
                if result.is_err() {
                    input.map.atomic_u64(H_MAGIC).store(0, Ordering::Release);
                    notify(&input.map, H_WAKE);
                }
                input.map.atomic_u32(H_STATE).store(
                    if result.is_ok() { FINISHED } else { FAILED },
                    Ordering::Release,
                );
                notify(&input.map, H_EVENT);
                if let Err(error) = result {
                    let detail = reason.get_or_init(|| error.to_string());
                    fail(format!(
                        "market history through {}: {detail}",
                        input.position()
                    ));
                }
            })?;
        self.recorder
            .set(Recorder { thread, failure, backlog })
            .map_err(|_| invalid("second market recorder"))
    }
}

impl Drop for ChangesWriter {
    fn drop(&mut self) {
        if let Some(Recorder { thread, .. }) = self.recorder.take() {
            let map = &self.map.0;
            let _ = map.atomic_u32(H_STATE).compare_exchange(
                RUNNING,
                FINISHING,
                Ordering::AcqRel,
                Ordering::Acquire,
            );
            notify(map, H_WAKE);
            if thread.join().is_err() {
                map.atomic_u32(H_STATE).store(FAILED, Ordering::Release);
                notify(map, H_EVENT);
                eprintln!("market recorder panicked");
            }
        }
    }
}

fn block_digest(run: u64, header: &[u8], data: &[u8]) -> [u8; 32] {
    let mut hash = Sha256::new();
    hash.update(b"semarb/market-publications/1");
    hash.update(&run.to_le_bytes());
    hash.update(header);
    hash.update(data);
    hash.finalize()
}

struct Blocks {
    index: File,
    data: File,
    start: u64,
    offset: u64,
    bytes: Vec<u8>,
    compressor: zstd::bulk::Compressor<'static>,
    depth: CellRead,
    value: Vec<u8>,
    dir: PathBuf,
    // Unreleased blocks, oldest first: first position and data offset.
    kept: VecDeque<(u64, u64)>,
    // Data below this offset has been returned to the volume.
    released: u64,
    retain: u64,
    step: u64,
    max_held: u64,
}

impl Blocks {
    fn new(tape: &Path, run: u64) -> io::Result<Self> {
        let dir = directory(tape, run);
        fs::create_dir_all(&dir)?;
        // Prune dead superseded run directories under `market-publications/` once a new capture
        // writer takes over the ring, preventing multi-restart 50+ GB dead directories from
        // filling the operating disk while leaving any directory with active `holds` untouched.
        let current_name = format!("{run:016x}");
        let root = tape.join("market-publications");
        if let Ok(entries) = fs::read_dir(&root) {
            for entry in entries.flatten() {
                let path = entry.path();
                if !path.is_dir() {
                    continue;
                }
                if path.file_name().and_then(|n| n.to_str()) == Some(current_name.as_str()) {
                    continue;
                }
                let has_holds = match held(&path) {
                    Ok(Some(_)) | Err(_) => true,
                    Ok(None) => false,
                };
                if !has_holds {
                    let _ = fs::remove_dir_all(&path);
                }
            }
        }
        let create = |name: &str| {
            OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(dir.join(name))
        };
        Ok(Self {
            index: create("index")?,
            data: create("data")?,
            start: 0,
            offset: 0,
            bytes: Vec::new(),
            compressor: zstd::bulk::Compressor::new(1)?,
            depth: CellRead::default(),
            value: Vec::new(),
            dir,
            kept: VecDeque::new(),
            released: 0,
            retain: RETAIN_BYTES,
            step: RELEASE_STEP,
            max_held: MAX_HELD_BYTES,
        })
    }

    /// Release whole blocks older than the window that no holder names.
    /// Reading the holds fails safe: on any error nothing is released.
    fn release(&mut self) -> io::Result<()> {
        let Some(&(_, oldest)) = self.kept.front() else {
            return Ok(());
        };
        if self.offset - oldest <= self.retain + self.step {
            return Ok(());
        }
        let held = match held(&self.dir) {
            Ok(held) => held,
            Err(e) => {
                eprintln!("market history: holds unreadable, nothing released: {e}");
                return Ok(());
            }
        };
        // A block covers [its start, the next block's start). Keep the one
        // a holder's position falls in and everything after it, unless the
        // hold would keep more than max_held bytes: then capture's volume wins
        // and a restart from that hold is refused as overwritten.
        let ends = self.kept.iter().skip(1).map(|&(start, _)| start).chain([self.start]);
        let mut overridden = false;
        let free = self
            .kept
            .iter()
            .zip(ends)
            .take_while(|&(&(_, offset), end)| {
                let behind = self.offset - offset;
                let free = behind > self.retain
                    && (held.is_none_or(|h| end <= h) || behind > self.max_held);
                overridden |= free && held.is_some_and(|h| end > h);
                free
            })
            .count();
        if free == 0 {
            return Ok(());
        }
        if overridden {
            eprintln!(
                "market history: releasing held blocks more than {} bytes behind the head; a restart from that hold is refused",
                self.max_held
            );
        }
        let (floor, until) = match self.kept.get(free) {
            Some(&next) => next,
            None => (self.start, self.offset),
        };
        // Readers learn the new floor before any block reads as zeros.
        let next = self.dir.join("released.next");
        let mut file = OpenOptions::new().write(true).create(true).truncate(true).open(&next)?;
        file.write_all(&floor.to_le_bytes())?;
        file.sync_all()?;
        fs::rename(&next, self.dir.join("released"))?;
        File::open(&self.dir)?.sync_all()?;
        punch(&self.data, self.released, until)?;
        self.released = until;
        self.kept.drain(..free);
        Ok(())
    }

    fn append(&mut self, run: &Run) -> io::Result<()> {
        let made = run.made;
        let mut lengths = run.lengths.iter();
        let mut images = &run.words[..];
        let mut word = |value: u64| self.bytes.extend_from_slice(&value.to_le_bytes());
        for value in [
            to_u64(run.changes.len()), made.receipt, made.stream_id, made.wall_ns, made.monotonic_ns,
        ] {
            word(value);
        }
        for (i, change) in run.changes.iter().enumerate() {
            let words = words_of(change);
            word(shape_word(0, words.head));
            word(slot_word(words.slot, words.extra));
            word(words.cell_seq);
            for value in words.values {
                word(value);
            }
            let epoch = if let Change::Book { top, .. } = change {
                top.epoch
            } else if change.has_value() {
                0
            } else {
                word(0);
                word(0);
                continue;
            };
            let length = *lengths.next().ok_or_else(|| invalid("missing historical image"))?;
            let n = usize::try_from(length).map_err(|_| invalid("bad image size"))?;
            let (data, rest) = images.split_at_checked(n).ok_or_else(|| invalid("short historical image"))?;
            images = rest;
            let taken = Taken { position: run.first + to_u64(i), made, change: *change, image: None };
            if change.has_value() {
                ChangesReader::unpack_value(&taken, n, |j| data[j], &mut self.value)?;
            } else {
                ChangesReader::unpack_depth(&taken, n, |j| data[j], &mut self.depth)?;
            }
            word(epoch);
            word(length);
            for &value in data {
                word(value);
            }
        }
        if !images.is_empty() || lengths.next().is_some() {
            return Err(invalid("excess historical images"));
        }
        Ok(())
    }

    fn flush(&mut self, reader: &ChangesReader) -> io::Result<()> {
        if self.bytes.is_empty() {
            return Ok(());
        }
        let compressed = self.compressor.compress(&self.bytes)?;
        let end = reader.next;
        let mut header = Vec::with_capacity(INDEX);
        for value in [
            self.start,
            end,
            self.offset,
            to_u64(compressed.len()),
            to_u64(self.bytes.len()),
        ] {
            header.extend_from_slice(&value.to_le_bytes());
        }
        header.extend_from_slice(&block_digest(reader.run, &header, &compressed));
        self.data.write_all(&compressed)?;
        self.index.write_all(&header)?;
        self.kept.push_back((self.start, self.offset));
        self.offset += to_u64(compressed.len());
        self.start = end;
        self.bytes.clear();
        self.release()?;
        reader
            .map
            .atomic_u64(H_RECORDED)
            .store(end, Ordering::Release);
        notify(&reader.map, H_EVENT);
        Ok(())
    }

    fn run(&mut self, reader: &mut ChangesReader, pending: &Mutex<Backlog>) -> io::Result<()> {
        loop {
            let seen = reader.map.atomic_u32(H_WAKE).load(Ordering::Acquire);
            let closing = reader.map.atomic_u32(H_STATE).load(Ordering::Acquire) == FINISHING;
            if reader.map.atomic_u64(H_MAGIC).load(Ordering::Acquire) != MAGIC {
                return Err(invalid("market writer changed"));
            }
            // Keep the repair frontier current for both full and sparse feeds.
            let requested = reader.map.atomic_u64(H_FLUSH).load(Ordering::Acquire);
            if self.bytes.len() >= BLOCK_BYTES
                || reader.next - self.start > reader.mask / 2
                || (requested > self.start && reader.next >= requested)
            {
                self.flush(reader)?;
            }
            let through = reader.map.atomic_u64(H_COMMITTED).load(Ordering::Acquire);
            if reader.next < through {
                let mut queue = pending.lock().map_err(|_| invalid("lost market recorder"))?;
                let run = queue.runs.pop_front().ok_or_else(|| invalid("missing reserved publication"))?;
                queue.bytes -= run.bytes();
                let waiting = std::mem::take(&mut queue.waiting);
                drop(queue);
                if waiting {
                    notify(&reader.map, H_EVENT);
                }
                let end = run.first + to_u64(run.changes.len());
                if reader.next != run.first || end > through {
                    return Err(invalid("out of order market publication"));
                }
                self.append(&run)?;
                reader.next = end;
                continue;
            }
            if closing {
                if reader.next != reader.reserved() {
                    return Err(invalid("unpublished tail at market close"));
                }
                self.flush(reader)?;
                self.data.sync_data()?;
                return self.index.sync_data();
            }
            sleep_until_changed(reader.map.atomic_u32(H_WAKE), seen);
        }
    }
}

/// A block is read at most once during a sequential repair. Both the
/// writer identity and the absolute entry interval are part of its digest.
pub struct Journal {
    offline: bool,
    path: PathBuf,
    run: u64,
    page: Vec<u8>,
    first: u64,
    end: u64,
    cursor: u64,
    offset: usize,
}

fn word(bytes: &[u8], at: usize) -> io::Result<u64> {
    let value = bytes
        .get(at..at + size_of::<u64>())
        .ok_or_else(|| invalid("short publication word"))?;
    Ok(u64::from_le_bytes(value.try_into().expect("one word")))
}

fn take(bytes: &mut &[u8]) -> io::Result<u64> {
    let result = word(bytes, 0)?;
    *bytes = &bytes[size_of::<u64>()..];
    Ok(result)
}

impl Journal {
    /// No archive access on a retained read.
    pub fn at(tape: &Path, run: u64) -> Self {
        Self {
            path: directory(tape, run),
            offline: false,
            run,
            page: Vec::new(),
            first: 0,
            end: 0,
            cursor: 0,
            offset: 0,
        }
    }

    fn load(&mut self, reader: &ChangesReader, at: u64) -> io::Result<()> {
        if self.run != reader.run
            || reader.map.atomic_u64(H_RUN).load(Ordering::Acquire) != self.run
            || reader.map.atomic_u64(H_MAGIC).load(Ordering::Acquire) != MAGIC
        {
            return Err(invalid("market history belongs to another writer"));
        }
        let needed = at
            .checked_add(1)
            .ok_or_else(|| invalid("market position overflow"))?;
        let logged = wait_recorded(&reader.map, self.run, needed)?;
        self.block(at, Some(logged), reader.map.len)
    }

    fn block(&mut self, at: u64, frontier: Option<u64>, bytes: usize) -> io::Result<()> {
        let offline = frontier.is_none();
        if self.offline == offline && self.first <= at && at < self.end && self.cursor <= at
            && frontier.is_none_or(|logged| self.end <= logged)
        {
            return Ok(());
        }
        let index = File::open(self.path.join("index"))?;
        let mut low = 0;
        let mut high = index.metadata()?.len() / to_u64(INDEX);
        while low < high {
            let mid = low + (high - low) / 2;
            let mut row = [0u8; INDEX];
            index.read_exact_at(&mut row, mid * to_u64(INDEX))?;
            let (start, end) = (word(&row, 0)?, word(&row, 8)?);
            if at < start {
                high = mid;
                continue;
            }
            if at >= end {
                low = mid + 1;
                continue;
            }
            let base = word(&row, 16)?;
            let packed = word(&row, 24)?;
            let raw = word(&row, 32)?;
            // One block can exceed its target by one complete receipt.
            let limit = to_u64(bytes)
                .checked_add(to_u64(BLOCK_BYTES))
                .ok_or_else(|| invalid("history size"))?;
            if start >= end
                || frontier.is_some_and(|logged| end > logged)
                || raw > limit
                || packed > limit.checked_mul(2).ok_or_else(|| invalid("packed size"))?
            {
                return Err(invalid("invalid market block bounds"));
            }
            let released = || -> io::Result<bool> {
                Ok(position_file(&self.path.join("released"))?.is_some_and(|floor| start < floor))
            };
            if released()? {
                return Err(overwritten("market history released below its retained window"));
            }
            let data = File::open(self.path.join("data"))?;
            let length = data.metadata()?.len();
            if base.checked_add(packed).is_none_or(|last| last > length) {
                return Err(invalid("missing market block data"));
            }
            let mut compressed =
                vec![0u8; usize::try_from(packed).map_err(|_| invalid("history block size"))?];
            data.read_exact_at(&mut compressed, base)?;
            if block_digest(self.run, &row[..40], &compressed) != row[40..] {
                // A release between the check and the read leaves zeros.
                if released()? {
                    return Err(overwritten("market history released below its retained window"));
                }
                return Err(invalid("market publication digest mismatch"));
            }
            let bytes = zstd::bulk::decompress(
                &compressed,
                usize::try_from(raw).map_err(|_| invalid("history block length"))?,
            )?;
            if to_u64(bytes.len()) != raw {
                return Err(invalid("short market block"));
            }
            self.offline = offline;
            self.page = bytes;
            self.first = start;
            self.end = end;
            self.cursor = start;
            self.offset = 0;
            return Ok(());
        }
        Err(invalid("unindexed market publication"))
    }

    fn read(&mut self, batch: &mut Ordered) -> io::Result<()> {
        let mut bytes = &self.page[self.offset..];
        let count = take(&mut bytes)?;
        let made = Made {
            receipt: take(&mut bytes)?,
            stream_id: take(&mut bytes)?,
            wall_ns: take(&mut bytes)?,
            monotonic_ns: take(&mut bytes)?,
        };
        if count == 0 || count > self.end - self.cursor {
            return Err(invalid("market publication exceeds its block"));
        }
        batch.begin();
        for position in self.cursor..self.cursor + count {
            let shape = take(&mut bytes)?;
            let slot = take(&mut bytes)?;
            let words = Words {
                head: u32::try_from(shape >> 32)
                    .expect("upper word")
                    .to_le_bytes(),
                slot: u32::try_from(slot & u64::from(u32::MAX)).expect("lower word"),
                extra: u32::try_from(slot >> 32).expect("upper word").to_le_bytes(),
                cell_seq: take(&mut bytes)?,
                values: [
                    take(&mut bytes)?,
                    take(&mut bytes)?,
                    take(&mut bytes)?,
                    take(&mut bytes)?,
                ],
            };
            let change = change_of(&words, take(&mut bytes)?)
                .ok_or_else(|| invalid("unknown archived change"))?;
            let taken = Taken {
                position,
                made,
                change,
                image: None,
            };
            let n = usize::try_from(take(&mut bytes)?).map_err(|_| invalid("depth length"))?;
            if matches!(change, Change::Book { .. }) || change.has_value() {
                let length = n
                    .checked_mul(size_of::<u64>())
                    .ok_or_else(|| invalid("depth length"))?;
                let data = bytes
                    .get(..length)
                    .ok_or_else(|| invalid("short historical depth"))?;
                let read_word = |i| word(data, i * size_of::<u64>()).expect("checked image");
                if change.has_value() {
                    ChangesReader::unpack_value(&taken, n, read_word, batch.value())?;
                } else {
                    ChangesReader::unpack_depth(&taken, n, read_word, batch.book())?;
                }
                bytes = &bytes[length..];
            } else if n != 0 {
                return Err(invalid("unexpected archived depth"));
            }
            batch.entries.push(taken);
        }
        if (self.cursor + count == self.end) != bytes.is_empty() {
            return Err(invalid("archive boundary differs from recorded count"));
        }
        self.offset = self.page.len() - bytes.len();
        self.cursor += count;
        Ok(())
    }

    fn recover(&mut self, reader: &ChangesReader, at: u64, batch: &mut Ordered) -> io::Result<()> {
        self.load(reader, at)?;
        self.publication(at, batch)?;
        if reader.map.atomic_u64(H_MAGIC).load(Ordering::Acquire) != MAGIC
            || reader.map.atomic_u64(H_RUN).load(Ordering::Acquire) != self.run
        {
            return Err(invalid("market run changed during archive repair"));
        }
        Ok(())
    }

    /// Read the exact run starting at a cited change position. This is
    /// archival evidence only, never authority for a live reader cursor.
    pub fn recorded(&mut self, at: u64, batch: &mut Ordered) -> io::Result<()> {
        let bytes = super::images::length(
            crate::shm::cells::LIVE_CHANGES,
            crate::shm::cells::LIVE_IMAGE_PAGES,
        )
        .ok_or_else(|| invalid("market history capacity"))?;
        self.block(at, None, bytes)?;
        self.publication(at, batch)
    }

    fn publication(&mut self, at: u64, batch: &mut Ordered) -> io::Result<()> {
        while self.cursor < at {
            self.read(batch)?;
        }
        if self.cursor != at {
            return Err(invalid("retained market position divides a receipt"));
        }
        self.read(batch)
    }

    /// Authenticate the actual successor of a saved consumer. A point in
    /// the middle of one publication is invalid even when that page lapped.
    pub fn seek(
        &mut self,
        reader: &mut ChangesReader,
        next: u64,
    ) -> Result<(), VisitError<String>> {
        match reader.seek(self.run, next) {
            Err(VisitError::Gap(_)) => {
                self.recover(reader, next, &mut Ordered::default())
                    .map_err(|e| VisitError::Rejected(e.to_string()))?;
                reader.next = next;
                Ok(())
            }
            result => result,
        }
    }
}

#[cfg(test)]
mod tests;
