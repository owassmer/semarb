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
    /// long-running capture). `None` retains every segment (used for `--word` trading tapes so
    /// cumulative worst-case exposure is never forgotten).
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
    closed: bool,
    lock: Option<DirLock>,
}

/// Thread-safe append-only writer for a tape directory.
#[derive(Clone)]
pub struct TapeWriter {
    inner: Arc<Mutex<Inner>>,
}

impl TapeWriter {
    /// Open or create a tape directory, recovering the next sequence number from existing
    /// segments and opening a fresh segment for this run.
    pub fn open(dir: &Path, config: TapeConfig) -> io::Result<Self> {
        fs::create_dir_all(dir)?;
        let lock = DirLock::acquire(dir)?;
        let existing = list_segments(dir)?;
        let mut next_seq = Seq(0);
        let mut next_index: u64 = 0;
        for (idx, path) in &existing {
            next_index = idx.checked_add(1).ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "segment index overflow")
            })?;
            let mut reader = SegmentReader::open(path)?;
            while let Some(env) = reader.next_envelope()? {
                next_seq = env.seq.next();
            }
        }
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
                closed: false,
                lock: Some(lock),
            })),
        })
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

    /// Append a record and force it to non-volatile storage (`F_FULLFSYNC`) before returning.
    /// Used for money-moving `OrderIntent` and operator `Word` records.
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
        let env = Envelope {
            seq: guard.next_seq,
            stamp: now(),
            record,
        };
        guard.next_seq = env.seq.next();

        let should_rotate = {
            let writer = guard
                .writer
                .as_mut()
                .ok_or_else(|| io::Error::new(io::ErrorKind::BrokenPipe, "no open segment"))?;
            writer.append(&env)?;
            if durable {
                writer.flush_drive()?;
            } else {
                writer.flush()?;
            }
            writer.uncompressed_bytes() >= guard.config.max_segment_bytes
        };

        if should_rotate {
            Self::rotate_locked(&mut guard)?;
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

    /// Append a `Stopped` record, finish the active zstd segment cleanly, and close the tape.
    pub fn close(&self, reason: impl Into<String>) -> io::Result<Seq> {
        let mut guard = self.inner.lock().expect("tape mutex poisoned");
        if guard.closed {
            return Ok(guard.next_seq);
        }
        let env = Envelope {
            seq: guard.next_seq,
            stamp: now(),
            record: Record::Stopped {
                reason: reason.into(),
            },
        };
        guard.next_seq = env.seq.next();
        if let Some(mut writer) = guard.writer.take() {
            writer.append(&env)?;
            writer.finish()?;
        }
        guard.closed = true;
        guard.subscribers.clear();
        guard.lock = None;
        Ok(env.seq)
    }

    fn rotate_locked(guard: &mut Inner) -> io::Result<()> {
        if let Some(writer) = guard.writer.take() {
            writer.finish()?;
        }
        let next_idx = guard
            .segment_index
            .checked_add(1)
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "segment index overflow"))?;
        let next_path = guard.dir.join(segment_name(next_idx));
        guard.writer = Some(SegmentWriter::create(&next_path)?);
        guard.segment_index = next_idx;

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
pub struct TapeReader {
    dir: PathBuf,
    current_index: Option<u64>,
    current_reader: Option<SegmentReader>,
    next_expected: Seq,
}

impl TapeReader {
    pub fn open(dir: &Path) -> io::Result<Self> {
        Ok(Self {
            dir: dir.to_path_buf(),
            current_index: None,
            current_reader: None,
            next_expected: Seq(0),
        })
    }

    /// Read the next available envelope across all segments, returning `Ok(None)` when caught up
    /// to the latest flushed record.
    pub fn read_next(&mut self) -> io::Result<Option<Envelope>> {
        loop {
            if let Some(reader) = self.current_reader.as_mut() {
                if let Some(env) = reader.next_envelope()? {
                    self.next_expected = env.seq.next();
                    return Ok(Some(env));
                }
            }
            let segments = list_segments(&self.dir)?;
            let next_seg = match self.current_index {
                None => segments.first().cloned(),
                Some(cur) => segments.iter().find(|(idx, _)| *idx > cur).cloned(),
            };
            match next_seg {
                Some((idx, path)) => {
                    self.current_index = Some(idx);
                    self.current_reader = Some(SegmentReader::open(&path)?);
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
    use crate::record::Direction;

    #[test]
    fn write_rotate_recover_and_read_roundtrip() {
        let dir = std::env::temp_dir().join(format!(
            "semarb-tape-test-{}-{}",
            std::process::id(),
            now().monotonic_ns
        ));
        let config = TapeConfig {
            max_segment_bytes: 256,
            retain_closed_segments: None,
        };
        let writer = TapeWriter::open(&dir, config).expect("open tape");
        let sub = writer.subscribe(16);
        writer
            .append(Record::Began {
                run_id: 1,
                monotonic_clock: crate::clock::MONOTONIC_CLOCK.to_owned(),
                binary_sha256: [7u8; 32],
            })
            .expect("began");
        for i in 0u64..8 {
            writer
                .append(Record::Frame {
                    stream_id: 1,
                    origin: "kalshi".to_owned(),
                    channel: "ws/v2".to_owned(),
                    account: String::new(),
                    direction: Direction::In,
                    kind: 1,
                    payload: vec![u8::try_from(i).expect("small"); 64],
                })
                .expect("frame");
        }
        writer
            .append_durable(Record::OrderIntent {
                client_order_id: "1-9".to_owned(),
                origin: "kalshi".to_owned(),
                account: "acct".to_owned(),
                deadline_monotonic_ns: 99,
                payload: b"{}".to_vec(),
            })
            .expect("durable intent");
        writer.close("clean test stop").expect("close");

        assert!(list_segments(&dir).expect("list").len() >= 2);
        assert!(sub.try_recv().is_ok());

        let mut reader = TapeReader::open(&dir).expect("reader");
        let mut count = 0usize;
        while let Some(env) = reader.read_next().expect("read") {
            assert_eq!(env.seq.0, u64::try_from(count).expect("fits"));
            count += 1;
        }
        assert_eq!(count, 11);

        // Reopen recovers next_seq = 11 cleanly.
        let writer2 = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("reopen");
        assert_eq!(writer2.next_seq(), Seq(11));
        writer2.close("second run").expect("close2");
        let _ = fs::remove_dir_all(&dir);
    }
}
