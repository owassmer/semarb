//! Multi-segment tape directory writer (with rotation, bounded retention, `F_FULLFSYNC` WAL, and
//! live in-memory fan-out) and sequential/tailing reader.

use std::fs::{self, File, OpenOptions};
use std::io;
use std::path::{Path, PathBuf};
use std::sync::{mpsc, Arc, Mutex};
use std::time::Duration;

use crate::clock::now;
use crate::record::{Envelope, Record, Seq};
use crate::segment::{SegmentReader, SegmentWriter};

/// Default rotation threshold per segment (64 MiB uncompressed ≈ 6–10 MiB compressed).
pub const DEFAULT_SEGMENT_BYTES: u64 = 64 * 1024 * 1024;

/// Configuration for opening a [`TapeWriter`].
#[derive(Debug, Clone, Copy)]
pub struct TapeConfig {
    pub max_segment_bytes: u64,
    /// When `Some(n)`, retain at most the latest `n` closed segments (bounded disk usage for
    /// long-running read-only capture). `None` retains every segment (mandatory for `--word`
    /// trading tapes so cumulative worst-case exposure is never forgotten).
    pub retain_closed_segments: Option<usize>,
}

impl TapeConfig {
    pub fn unbounded() -> Self {
        Self {
            max_segment_bytes: DEFAULT_SEGMENT_BYTES,
            retain_closed_segments: None,
        }
    }

    pub fn bounded(retain_closed_segments: usize) -> Self {
        Self {
            max_segment_bytes: DEFAULT_SEGMENT_BYTES,
            retain_closed_segments: Some(retain_closed_segments),
        }
    }
}

fn segment_name(index: u64) -> String {
    format!("seg_{index:08}.zst")
}

fn parse_segment_index(name: &str) -> Option<u64> {
    let bytes = name.as_bytes();
    if bytes.len() != 16 {
        return None;
    }
    if &bytes[0..4] != b"seg_" || &bytes[12..16] != b".zst" {
        return None;
    }
    let mut idx: u64 = 0;
    for &b in &bytes[4..12] {
        if !b.is_ascii_digit() {
            return None;
        }
        idx = idx * 10 + u64::from(b - b'0');
    }
    Some(idx)
}

/// Sorted list of `(segment_index, path)` currently present in a tape directory.
pub fn list_segments(dir: &Path) -> io::Result<Vec<(u64, PathBuf)>> {
    let mut found = Vec::new();
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        if let Some(name) = entry.file_name().to_str() {
            if let Some(idx) = parse_segment_index(name) {
                found.push((idx, entry.path()));
            }
        }
    }
    found.sort_by_key(|(idx, _)| *idx);
    Ok(found)
}

/// Exclusive advisory flock guard preventing two writers on the same tape directory.
struct DirLock {
    _file: File,
}

impl DirLock {
    fn acquire(dir: &Path) -> io::Result<Self> {
        let lock_path = dir.join("LOCK");
        let file = OpenOptions::new()
            .create(true)
            .read(true)
            .write(true)
            .truncate(false)
            .open(&lock_path)?;
        rustix::fs::flock(&file, rustix::fs::FlockOperation::NonBlockingLockExclusive)
            .map_err(|err| io::Error::new(io::ErrorKind::WouldBlock, format!("tape LOCK: {err}")))?;
        Ok(Self { _file: file })
    }
}

struct Inner {
    dir: PathBuf,
    config: TapeConfig,
    next_seq: Seq,
    segment_index: u64,
    writer: Option<SegmentWriter>,
    subscribers: Vec<mpsc::SyncSender<Envelope>>,
    needs_recovery: bool,
    closed: bool,
    lock: Option<DirLock>,
}

fn scan_dir_prefix(dir: &Path) -> io::Result<(Seq, u64)> {
    let existing = list_segments(dir)?;
    let mut next_seq = Seq(0);
    let mut next_index: u64 = 0;
    let last_pos = existing.len().checked_sub(1);
    for (pos, (idx, path)) in existing.iter().enumerate() {
        next_index = idx
            .checked_add(1)
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "segment index overflow"))?;
        let is_last = Some(pos) == last_pos;
        let mut reader = SegmentReader::open(path)?;
        loop {
            match reader.next_envelope() {
                Ok(Some(env)) => {
                    next_seq = env.seq.next();
                }
                Ok(None) => break,
                Err(_) if is_last => {
                    // Tolerate a crash-torn or failed-sync final segment tail; caller rotates to
                    // a fresh segment with `next_seq` strictly past the last durable readable seq.
                    break;
                }
                Err(err) => return Err(err),
            }
        }
    }
    Ok((next_seq, next_index))
}

/// Thread-safe append-only writer for a tape directory.
#[derive(Clone)]
pub struct TapeWriter {
    inner: Arc<Mutex<Inner>>,
}

impl TapeWriter {
    /// Open or create a tape directory, recovering the next sequence number from existing
    /// segments (strictly validating closed segments and cleanly recovering the valid prefix of a
    /// crash-torn final segment) and opening a fresh segment for this run.
    pub fn open(dir: &Path, config: TapeConfig) -> io::Result<Self> {
        fs::create_dir_all(dir)?;
        let lock = DirLock::acquire(dir)?;
        let (next_seq, next_index) = scan_dir_prefix(dir)?;
        let seg_path = dir.join(segment_name(next_index));
        let writer = SegmentWriter::create(&seg_path)?;
        Ok(Self {
            inner: Arc::new(Mutex::new(Inner {
                dir: dir.to_path_buf(),
                config,
                next_seq,
                segment_index: next_index,
                writer: Some(writer),
                subscribers: Vec::new(),
                needs_recovery: false,
                closed: false,
                lock: Some(lock),
            })),
        })
    }

    /// Explicitly recover after an uncertain write/flush/sync error by closing the damaged segment,
    /// scanning the durable readable prefix on disk, and rotating to a clean fresh segment so a
    /// sequence number can never be duplicated on disk.
    pub fn recover(&self) -> io::Result<Seq> {
        let mut guard = self.inner.lock().expect("tape mutex poisoned");
        Self::recover_locked(&mut guard)
    }

    fn recover_locked(guard: &mut Inner) -> io::Result<Seq> {
        if guard.closed {
            return Err(io::Error::new(
                io::ErrorKind::BrokenPipe,
                "tape writer is closed",
            ));
        }
        // Drop the uncertain segment handle without attempting further writes to it.
        let _ = guard.writer.take();
        let (next_seq, next_index) = scan_dir_prefix(&guard.dir)?;
        let seg_path = guard.dir.join(segment_name(next_index));
        let writer = SegmentWriter::create(&seg_path)?;
        guard.next_seq = next_seq;
        guard.segment_index = next_index;
        guard.writer = Some(writer);
        guard.needs_recovery = false;
        Ok(next_seq)
    }

    /// Whether the writer hit an uncertain write/sync failure and requires [`recover`] before any
    /// further append is accepted.
    pub fn needs_recovery(&self) -> bool {
        let guard = self.inner.lock().expect("tape mutex poisoned");
        guard.needs_recovery
    }

    /// Directory path of this tape.
    pub fn dir(&self) -> PathBuf {
        let guard = self.inner.lock().expect("tape mutex poisoned");
        guard.dir.clone()
    }

    /// Subscribe to a live stream of newly appended envelopes.
    pub fn subscribe(&self, capacity: usize) -> mpsc::Receiver<Envelope> {
        let (tx, rx) = mpsc::sync_channel(capacity);
        let mut guard = self.inner.lock().expect("tape mutex poisoned");
        guard.subscribers.push(tx);
        rx
    }

    /// Append a record to the tape, rotating segments when the size threshold is reached.
    pub fn append(&self, record: Record) -> io::Result<Envelope> {
        self.append_inner(record, false)
    }

    /// Append a record inside its own `xxHash64`-checksummed zstd frame and force it to
    /// non-volatile storage (`F_FULLFSYNC`) before returning. Used for money-moving `OrderIntent`,
    /// `OrderOutcome`, `Word`, and `Forecast` records.
    pub fn append_durable(&self, record: Record) -> io::Result<Envelope> {
        self.append_inner(record, true)
    }

    fn append_inner(&self, record: Record, durable: bool) -> io::Result<Envelope> {
        let mut guard = self.inner.lock().expect("tape mutex poisoned");
        if guard.closed {
            return Err(io::Error::new(
                io::ErrorKind::BrokenPipe,
                "tape writer is closed",
            ));
        }
        if guard.needs_recovery {
            return Err(io::Error::other(
                "tape writer requires explicit recover() after uncertain write/sync",
            ));
        }
        let env = Envelope {
            seq: guard.next_seq,
            stamp: now(),
            record,
        };

        let max_segment_bytes = guard.config.max_segment_bytes;
        let write_res = {
            let writer = guard
                .writer
                .as_mut()
                .ok_or_else(|| io::Error::new(io::ErrorKind::BrokenPipe, "no open segment"))?;
            let res: io::Result<()> = if durable {
                writer.append_durable_frame(&env).map(|_| ())
            } else {
                writer.append(&env).and_then(|_| writer.flush())
            };
            res.map(|()| writer.uncompressed_bytes() >= max_segment_bytes)
        };

        let should_rotate = match write_res {
            Ok(rot) => rot,
            Err(err) => {
                // Bytes may have reached disk before the error; block further appends until
                // explicit prefix recovery rotates onto a clean segment with verified `next_seq`.
                guard.needs_recovery = true;
                let _ = guard.writer.take();
                return Err(err);
            }
        };

        // Advance sequence number strictly AFTER durable write succeeds.
        guard.next_seq = env.seq.next();

        if should_rotate {
            if let Err(err) = Self::rotate_locked(&mut guard) {
                guard.needs_recovery = true;
                let _ = guard.writer.take();
                return Err(err);
            }
        }

        guard.subscribers.retain(|sub| match sub.try_send(env.clone()) {
            Ok(()) => true,
            Err(mpsc::TrySendError::Full(_)) => true,
            Err(mpsc::TrySendError::Disconnected(_)) => false,
        });

        Ok(env)
    }

    /// Flush buffered zstd blocks to disk so external readers can read up to the latest append.
    pub fn flush(&self) -> io::Result<()> {
        let mut guard = self.inner.lock().expect("tape mutex poisoned");
        if let Some(writer) = guard.writer.as_mut() {
            writer.flush()?;
        }
        Ok(())
    }

    /// Next sequence number to be assigned.
    pub fn next_seq(&self) -> Seq {
        let guard = self.inner.lock().expect("tape mutex poisoned");
        guard.next_seq
    }

    /// Index of the segment the next append is written to.
    pub fn segment_index(&self) -> u64 {
        let guard = self.inner.lock().expect("tape mutex poisoned");
        guard.segment_index
    }

    /// How many closed segments this tape keeps beside the open one: `Some(n)` on a bounded tape,
    /// `None` on a tape that keeps every segment.
    pub fn retained_closed_segments(&self) -> Option<usize> {
        let guard = self.inner.lock().expect("tape mutex poisoned");
        guard.config.retain_closed_segments
    }

    /// Append a `Stopped` record, finish the active zstd segment cleanly, and close the tape.
    pub fn close(&self, reason: impl Into<String>) -> io::Result<Seq> {
        let mut guard = self.inner.lock().expect("tape mutex poisoned");
        if guard.closed {
            return Ok(guard.next_seq);
        }
        if guard.needs_recovery {
            Self::recover_locked(&mut guard)?;
        }
        let env = Envelope {
            seq: guard.next_seq,
            stamp: now(),
            record: Record::Stopped {
                reason: reason.into(),
            },
        };
        if let Some(mut writer) = guard.writer.take() {
            writer.append(&env)?;
            writer.finish()?;
            guard.next_seq = env.seq.next();
            for sub in &guard.subscribers {
                let _ = sub.try_send(env.clone());
            }
        }
        guard.closed = true;
        guard.subscribers.clear();
        guard.lock = None;
        Ok(env.seq)
    }

    fn rotate_locked(guard: &mut Inner) -> io::Result<()> {
        if let Some(writer) = guard.writer.take() {
            if let Err(err) = writer.finish() {
                guard.closed = true;
                return Err(err);
            }
        }
        let next_idx = guard
            .segment_index
            .checked_add(1)
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "segment index overflow"))?;
        let next_path = guard.dir.join(segment_name(next_idx));
        match SegmentWriter::create(&next_path) {
            Ok(w) => {
                guard.writer = Some(w);
                guard.segment_index = next_idx;
            }
            Err(err) => {
                guard.closed = true;
                return Err(err);
            }
        }

        if let Some(keep) = guard.config.retain_closed_segments {
            let segments = list_segments(&guard.dir)?;
            let closed_count = segments.len().checked_sub(1);
            if let Some(closed) = closed_count {
                if closed > keep {
                    let drop_count = closed - keep;
                    for (_, old_path) in segments.iter().take(drop_count) {
                        let _ = fs::remove_file(old_path);
                    }
                }
            }
        }
        Ok(())
    }
}

/// Sequential and live-tailing reader over a tape directory.
///
/// Guarantees lossless live tailing across segment rotation (re-draining `seg_N` after observing
/// `seg_{N+1}` before advancing) and strict sequence continuity (`seq == expected`).
pub struct TapeReader {
    dir: PathBuf,
    current_index: Option<u64>,
    current_reader: Option<SegmentReader>,
    started: bool,
    next_expected: Seq,
}

impl TapeReader {
    pub fn open(dir: &Path) -> io::Result<Self> {
        Ok(Self {
            dir: dir.to_path_buf(),
            current_index: None,
            current_reader: None,
            started: false,
            next_expected: Seq(0),
        })
    }

    fn validate_seq(&mut self, env: Envelope) -> io::Result<Envelope> {
        if self.started {
            if env.seq != self.next_expected {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!(
                        "tape sequence gap: expected {}, got {}",
                        self.next_expected.0, env.seq.0
                    ),
                ));
            }
        } else {
            if self.current_index == Some(0) && env.seq != Seq(0) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("segment 0 started at seq {} instead of 0", env.seq.0),
                ));
            }
            self.started = true;
        }
        self.next_expected = env.seq.next();
        Ok(env)
    }

    /// Read the next available envelope across all segments, returning `Ok(None)` when caught up
    /// to the latest flushed record.
    pub fn read_next(&mut self) -> io::Result<Option<Envelope>> {
        loop {
            if let Some(reader) = self.current_reader.as_mut() {
                if let Some(env) = reader.next_envelope()? {
                    return Ok(Some(self.validate_seq(env)?));
                }
            }
            let segments = list_segments(&self.dir)?;
            let next_seg = match self.current_index {
                None => segments.first().cloned(),
                Some(cur) => segments.iter().find(|(idx, _)| *idx > cur).cloned(),
            };
            match next_seg {
                Some((idx, path)) => {
                    // TapeWriter always finishes `seg_cur` before creating `seg_next`. Re-drain
                    // `current_reader` after observing `seg_next` on disk so records flushed right
                    // before rotation are never skipped.
                    if let Some(reader) = self.current_reader.as_mut() {
                        if let Some(env) = reader.next_envelope()? {
                            return Ok(Some(self.validate_seq(env)?));
                        }
                    }
                    if let Some(cur) = self.current_index {
                        if idx != cur + 1 {
                            return Err(io::Error::new(
                                io::ErrorKind::InvalidData,
                                format!(
                                    "tape segment gap: expected seg_{:08}.zst, found seg_{idx:08}.zst (rotated before reader caught up)",
                                    cur + 1
                                ),
                            ));
                        }
                    }
                    let reader = SegmentReader::open(&path).map_err(|err| {
                        if err.kind() == io::ErrorKind::NotFound {
                            io::Error::new(
                                io::ErrorKind::NotFound,
                                format!(
                                    "segment {} rotated before reader opened it",
                                    path.display()
                                ),
                            )
                        } else {
                            err
                        }
                    })?;
                    self.current_index = Some(idx);
                    self.current_reader = Some(reader);
                }
                None => return Ok(None),
            }
        }
    }

    /// Wait up to `poll_interval` when caught up, returning the next envelope when available.
    pub fn read_wait(&mut self, poll_interval: Duration) -> io::Result<Option<Envelope>> {
        if let Some(env) = self.read_next()? {
            return Ok(Some(env));
        }
        std::thread::sleep(poll_interval);
        self.read_next()
    }

    pub fn next_seq(&self) -> Seq {
        self.next_expected
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::record::{Direction, DispatchStatus};

    #[test]
    fn write_rotate_recover_and_read_roundtrip_including_large_unclosed_blocks() {
        let dir = std::env::temp_dir().join(format!(
            "semarb-tape-test-{}-{}",
            std::process::id(),
            now().monotonic_ns
        ));
        let config = TapeConfig {
            max_segment_bytes: 512 * 1024,
            retain_closed_segments: None,
        };
        let writer = TapeWriter::open(&dir, config).expect("open tape");
        let mut reader = TapeReader::open(&dir).expect("live reader");
        let sub = writer.subscribe(32);

        writer
            .append(Record::Began {
                run_id: 1,
                monotonic_clock: crate::clock::MONOTONIC_CLOCK.to_owned(),
                binary_sha256: [7u8; 32],
            })
            .expect("began");
        // Live-tail a 256 KiB payload (>64 KiB zstd flush buffer) on an UNCLOSED segment!
        let large_payload: Vec<u8> = (0..262_144usize)
            .map(|i| u8::try_from((i * 31 + 7) % 251).expect("fits"))
            .collect();
        writer
            .append(Record::Frame {
                stream_id: 1,
                origin: "kalshi".to_owned(),
                channel: "rest/events".to_owned(),
                account: String::new(),
                direction: Direction::In,
                kind: 1,
                payload: large_payload.clone(),
            })
            .expect("large frame");
        let e0 = reader.read_next().expect("read0").expect("began");
        assert_eq!(e0.seq, Seq(0));
        let e1 = reader.read_next().expect("read1").expect("large live frame");
        assert_eq!(e1.seq, Seq(1));
        assert!(matches!(e1.record, Record::Frame { payload, .. } if payload == large_payload));

        // Durable WAL frame (concatenated checksummed zstd frame) + outcome + forecast.
        writer
            .append_durable(Record::OrderIntent {
                client_order_id: "1-2".to_owned(),
                origin: "kalshi".to_owned(),
                account: "acct".to_owned(),
                asset: "USD".to_owned(),
                worst_debit: "5.25".to_owned(),
                worst_loss: "5.25".to_owned(),
                deadline_monotonic_ns: 99,
                payload: b"{}".to_vec(),
            })
            .expect("durable intent");
        writer
            .append_durable(Record::OrderOutcome {
                client_order_id: "1-2".to_owned(),
                origin: "kalshi".to_owned(),
                account: "acct".to_owned(),
                status: DispatchStatus::WireUncertain,
                detail: "timeout".to_owned(),
            })
            .expect("durable outcome");
        writer
            .append_durable(Record::Forecast {
                cut: Seq(3),
                model_training_cut: Seq(2),
                listing_registry: "kalshi".to_owned(),
                listing_code: "MKT".to_owned(),
                probabilities: vec!["0.4".to_owned(), "0.6".to_owned()],
                weights_sha256: [9u8; 32],
            })
            .expect("durable forecast");
        // Trigger rotation with another large frame.
        writer
            .append(Record::Frame {
                stream_id: 1,
                origin: "kalshi".to_owned(),
                channel: "rest/events".to_owned(),
                account: String::new(),
                direction: Direction::In,
                kind: 1,
                payload: vec![b'x'; 300_000],
            })
            .expect("rotate frame");
        writer.close("clean test stop").expect("close");

        assert!(list_segments(&dir).expect("list").len() >= 2);
        assert!(sub.try_recv().is_ok());

        let mut remaining = 0usize;
        while let Some(env) = reader.read_next().expect("tail read") {
            assert_eq!(env.seq.0, u64::try_from(2 + remaining).expect("fits"));
            remaining += 1;
        }
        assert_eq!(remaining, 5); // intent, outcome, forecast, rotate frame, stopped

        // Reopen recovers next_seq = 7 cleanly.
        let writer2 = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("reopen");
        assert_eq!(writer2.next_seq(), Seq(7));
        writer2.close("second run").expect("close2");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn uncertain_write_blocks_append_until_explicit_recovery_rotates_cleanly() {
        let dir = std::env::temp_dir().join(format!(
            "semarb-tape-recover-{}-{}",
            std::process::id(),
            now().monotonic_ns
        ));
        let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open");
        let e0 = writer
            .append_durable(Record::Began {
                run_id: 1,
                monotonic_clock: crate::clock::MONOTONIC_CLOCK.to_owned(),
                binary_sha256: [1u8; 32],
            })
            .expect("began");
        assert_eq!(e0.seq, Seq(0));

        // Simulate an uncertain write/fsync failure where seq 1 may already be on disk.
        {
            let mut guard = writer.inner.lock().expect("lock");
            guard.needs_recovery = true;
            let _ = guard.writer.take();
        }
        assert!(writer.needs_recovery());
        // Blind retry must be refused so no duplicate seq can ever hit disk.
        assert!(writer
            .append_durable(Record::Stopped {
                reason: "blocked".to_owned()
            })
            .is_err());

        let recovered_next = writer.recover().expect("explicit recover");
        assert_eq!(recovered_next, Seq(1));
        assert!(!writer.needs_recovery());
        let e1 = writer
            .append_durable(Record::Began {
                run_id: 2,
                monotonic_clock: crate::clock::MONOTONIC_CLOCK.to_owned(),
                binary_sha256: [2u8; 32],
            })
            .expect("append after recover");
        assert_eq!(e1.seq, Seq(1));
        writer.close("clean").expect("close");

        let mut reader = TapeReader::open(&dir).expect("read");
        let mut seqs = Vec::new();
        while let Some(env) = reader.read_next().expect("next") {
            seqs.push(env.seq.0);
        }
        assert_eq!(seqs, vec![0, 1, 2]);
        let _ = fs::remove_dir_all(&dir);
    }
}
