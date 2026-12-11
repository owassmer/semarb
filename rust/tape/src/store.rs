//! Unified dual-store tape writer (permanent unpruned `ledger_XXXXXXXX.zst` + bounded rolling
//! `seg_XXXXXXXX.zst` + durable `retention.zst` dependency/archival manifest) and strict
//! ascending-`Seq` streaming reader.
//!
//! Invariants enforced on every write, prune, recovery, and read:
//! 1. **Single identity & order:** Every occurrence gets one monotonic `Seq` and `Stamp`. Live
//!    `subscribe()` fan-out and cold `TapeReader` 3-way merge yield the exact same sequence order.
//! 2. **Fail-closed permanence:** Non-`Frame` records (`Began`, `Stopped`, `Word`, `OrderIntent`,
//!    `OrderOutcome`, `Forecast`) and default `append()` calls go strictly to permanent `ledger_*`
//!    segments that are never pruned. Only explicitly classified transient `StorageClass::Rolling`
//!    frames enter `seg_*`.
//! 3. **Dependency-based retention & archival:** Before any closed `seg_m` is pruned, every pinned
//!    `Seq` inside `seg_m` is copied verbatim (original `Seq`, `Stamp`, raw bytes) into
//!    `retention.zst`, `seg_m` is optionally archived with verified SHA-256, and an exact
//!    `SegmentPruned` receipt (with exact unpinned `SeqRuns` + `file_sha256`) is `F_FULLFSYNC`ed
//!    before `seg_m` is unlinked.
//! 4. **Zero blind gap skipping:** `TapeReader` rejects any missing segment or sequence number not
//!    100% covered by a committed `SegmentPruned` (or verified crash-torn transient tail) receipt.
//! 5. **Atomic torn-tail crash recovery:** `TapeWriter::open` and `TapeWriter::recover` strictly
//!    verify all non-final closed segments, atomically rewrite any crash-torn/unclosed final tail
//!    into a sealed `xxHash64`-checksummed zstd segment (`.repaired.tmp` -> `fsync` -> `rename`),
//!    reconcile interrupted prunes, verify `[0..next_seq)` coverage, and never reuse a `Seq`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File, OpenOptions};
use std::io;
use std::path::{Path, PathBuf};
use std::sync::{mpsc, Arc, Mutex};
use std::time::Duration;

use crate::blob::BlobStore;
use crate::clock::now;
use crate::record::{decode_body, Envelope, Record, Seq};
use crate::retention::{
    decode_retention_body, encode_retention_body, RetentionRecord, RetentionState, SeqRun, SeqRuns,
    StorageClass, StoreKind,
};
use crate::segment::{
    flush_process, recover_raw_segment_tail, sync_parent_dir, verify_closed_raw_segment,
    SegmentReader, SegmentWriter, ZSTD_LEVEL_ROLLING,
};
use crate::sha256::hash_file;

/// Default rotation threshold per segment (64 MiB uncompressed ≈ 6–10 MiB compressed).
pub const DEFAULT_SEGMENT_BYTES: u64 = 64 * 1024 * 1024;

const RETENTION_FILE: &str = "retention.zst";

/// Configuration for opening a [`TapeWriter`].
#[derive(Debug, Clone)]
pub struct TapeConfig {
    pub max_segment_bytes: u64,
    /// When `Some(n)`, retain at most the latest `n` closed rolling market-data segments (`seg_*`)
    /// locally. Permanent `ledger_*` segments and `retention.zst` are NEVER pruned.
    pub retain_closed_segments: Option<usize>,
    /// Optional durable archive directory where closed rolling segments are atomically copied and
    /// SHA-256 verified before local pruning.
    pub archive_dir: Option<PathBuf>,
    /// Optional content-addressed blob directory for immutable governing documents (defaults to
    /// `<tape_dir>/blobs` when `None`).
    pub blob_dir: Option<PathBuf>,
}

impl TapeConfig {
    pub fn unbounded() -> Self {
        Self {
            max_segment_bytes: DEFAULT_SEGMENT_BYTES,
            retain_closed_segments: None,
            archive_dir: None,
            blob_dir: None,
        }
    }

    pub fn bounded(retain_closed_segments: usize) -> Self {
        Self {
            max_segment_bytes: DEFAULT_SEGMENT_BYTES,
            retain_closed_segments: Some(retain_closed_segments),
            archive_dir: None,
            blob_dir: None,
        }
    }

    pub fn with_archive_dir(mut self, archive_dir: PathBuf) -> Self {
        self.archive_dir = Some(archive_dir);
        self
    }

    pub fn with_blob_dir(mut self, blob_dir: PathBuf) -> Self {
        self.blob_dir = Some(blob_dir);
        self
    }
}

fn market_segment_name(index: u64) -> String {
    format!("seg_{index:08}.zst")
}

fn ledger_segment_name(index: u64) -> String {
    format!("ledger_{index:08}.zst")
}

fn parse_prefixed_segment_index(name: &str, prefix: &[u8]) -> Option<u64> {
    let bytes = name.as_bytes();
    let expected_len = prefix.len() + 8 + 4;
    if bytes.len() != expected_len {
        return None;
    }
    if &bytes[..prefix.len()] != prefix || &bytes[prefix.len() + 8..] != b".zst" {
        return None;
    }
    let mut idx: u64 = 0;
    for &b in &bytes[prefix.len()..prefix.len() + 8] {
        if !b.is_ascii_digit() {
            return None;
        }
        idx = idx * 10 + u64::from(b - b'0');
    }
    Some(idx)
}

fn list_prefixed_segments(dir: &Path, prefix: &[u8]) -> io::Result<Vec<(u64, PathBuf)>> {
    let mut found = Vec::new();
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        if let Some(name) = entry.file_name().to_str() {
            if let Some(idx) = parse_prefixed_segment_index(name, prefix) {
                found.push((idx, entry.path()));
            }
        }
    }
    found.sort_by_key(|(idx, _)| *idx);
    Ok(found)
}

/// Sorted list of `(segment_index, path)` for rolling market segments (`seg_XXXXXXXX.zst`).
pub fn list_segments(dir: &Path) -> io::Result<Vec<(u64, PathBuf)>> {
    list_prefixed_segments(dir, b"seg_")
}

/// Sorted list of `(segment_index, path)` for permanent ledger segments (`ledger_XXXXXXXX.zst`).
pub fn list_ledger_segments(dir: &Path) -> io::Result<Vec<(u64, PathBuf)>> {
    list_prefixed_segments(dir, b"ledger_")
}

fn has_byte_suffix(haystack: &[u8], suffix: &[u8]) -> bool {
    haystack.len() >= suffix.len() && &haystack[haystack.len() - suffix.len()..] == suffix
}

fn cleanup_stale_temp_files(dir: &Path) -> io::Result<()> {
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        if let Some(name) = entry.file_name().to_str() {
            let nb = name.as_bytes();
            if has_byte_suffix(nb, b".repaired.tmp") || has_byte_suffix(nb, b".archive.tmp") {
                let _ = fs::remove_file(entry.path());
            }
        }
    }
    Ok(())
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
        rustix::fs::flock(&file, rustix::fs::FlockOperation::NonBlockingLockExclusive).map_err(
            |err| io::Error::new(io::ErrorKind::WouldBlock, format!("tape LOCK: {err}")),
        )?;
        Ok(Self { _file: file })
    }
}

struct RecoveredDir {
    next_seq: Seq,
    next_ledger_index: u64,
    next_market_index: u64,
    retention: RetentionState,
    closed_market_runs: BTreeMap<u64, SeqRuns>,
}

fn append_retention_durable(
    dir: &Path,
    writer_slot: &mut Option<SegmentWriter>,
    rec: &RetentionRecord,
) -> io::Result<()> {
    let body = encode_retention_body(rec)?;
    if writer_slot.is_none() {
        let path = dir.join(RETENTION_FILE);
        *writer_slot = Some(SegmentWriter::open_append(&path)?);
    }
    let w = writer_slot
        .as_mut()
        .ok_or_else(|| io::Error::new(io::ErrorKind::BrokenPipe, "retention writer missing"))?;
    w.append_raw_durable_frame(&body)?;
    Ok(())
}

/// Scan, strictly verify closed non-final segments, atomically repair any torn/unclosed final
/// segments, reconcile any crash-interrupted prune, and verify `[0..next_seq)` sequence coverage
/// across `ledger_*`, `seg_*`, and `retention.zst`.
fn scan_and_recover_dir(dir: &Path) -> io::Result<RecoveredDir> {
    cleanup_stale_temp_files(dir)?;

    // 1. Recover retention.zst if present.
    let retention_path = dir.join(RETENTION_FILE);
    let mut retention = RetentionState::default();
    if retention_path.exists() {
        let recov = recover_raw_segment_tail(&retention_path, decode_retention_body)?;
        for rec in recov.items {
            retention.apply(rec)?;
        }
    }

    // 2. Finish any crash-interrupted prune where SegmentPruned committed before unlink.
    let raw_market = list_segments(dir)?;
    for (idx, path) in &raw_market {
        if retention.pruned_segments.contains(idx) {
            fs::remove_file(path)?;
            sync_parent_dir(path)?;
        }
    }

    // 3. Verify/recover permanent ledger_* segments (strict consecutive indices from 0).
    let ledger_segs = list_ledger_segments(dir)?;
    let mut ledger_runs = SeqRuns::new();
    let mut max_ledger_idx: Option<u64> = None;
    let ledger_last_pos = ledger_segs.len().checked_sub(1);
    for (pos, (idx, path)) in ledger_segs.iter().enumerate() {
        if let Some(prev) = max_ledger_idx {
            if *idx != prev + 1 {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!(
                        "missing permanent ledger segment: expected ledger_{:08}.zst, found ledger_{idx:08}.zst",
                        prev + 1
                    ),
                ));
            }
        } else if *idx != 0 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!(
                    "permanent ledger segments must begin at ledger_00000000.zst, found ledger_{idx:08}.zst"
                ),
            ));
        }
        let is_last = Some(pos) == ledger_last_pos;
        if !is_last {
            if let Some((_sha256, expected_bytes, sealed_runs)) =
                retention.sealed_ledgers.get(idx)
            {
                let meta = fs::metadata(path)?;
                if !meta.is_file() || meta.len() != *expected_bytes {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!(
                            "sealed permanent ledger_{idx:08}.zst size mismatch: expected {} bytes, found {}",
                            expected_bytes,
                            meta.len()
                        ),
                    ));
                }
                let mut seg_runs = SeqRuns::new();
                for &run in sealed_runs {
                    seg_runs.insert_run(run);
                }
                if ledger_runs.intersects(&seg_runs) {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!("duplicate ledger seq in sealed receipt for ledger_{idx:08}.zst"),
                    ));
                }
                for &run in sealed_runs {
                    ledger_runs.insert_run(run);
                }
                max_ledger_idx = Some(*idx);
                continue;
            }
        }
        let envs = if is_last {
            let recov = recover_raw_segment_tail(path, decode_body)?;
            if !recov.removed_empty {
                max_ledger_idx = Some(*idx);
            }
            recov.items
        } else {
            max_ledger_idx = Some(*idx);
            verify_closed_raw_segment(path, decode_body)?
        };
        let mut prev_in_seg: Option<Seq> = None;
        for env in envs {
            if let Some(p) = prev_in_seg {
                if env.seq <= p {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!(
                            "non-monotonic ledger seq {} after {} in {}",
                            env.seq.0,
                            p.0,
                            path.display()
                        ),
                    ));
                }
            }
            if ledger_runs.contains(env.seq) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("duplicate ledger seq {}", env.seq.0),
                ));
            }
            ledger_runs.insert_seq(env.seq);
            prev_in_seg = Some(env.seq);
        }
    }

    // 4. Verify/recover surviving rolling seg_* segments.
    let market_segs = list_segments(dir)?;
    let mut market_runs = SeqRuns::new();
    let mut closed_market_runs: BTreeMap<u64, SeqRuns> = BTreeMap::new();
    let mut max_market_idx: Option<u64> = retention.pruned_segments.iter().next_back().copied();
    let mut last_surviving_market_idx: Option<u64> = None;
    let mut market_tail_repaired: Option<(u64, Option<Seq>)> = None;
    let market_last_pos = market_segs.len().checked_sub(1);
    let has_dual_store = !ledger_segs.is_empty() || retention_path.exists();

    for (pos, (idx, path)) in market_segs.iter().enumerate() {
        if let Some(prev) = last_surviving_market_idx {
            for missing in (prev + 1)..*idx {
                if !retention.pruned_segments.contains(&missing) {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!(
                            "unreceipted missing rolling segment seg_{missing:08}.zst before seg_{idx:08}.zst"
                        ),
                    ));
                }
            }
        } else if has_dual_store {
            for missing in 0..*idx {
                if !retention.pruned_segments.contains(&missing) {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!("unreceipted missing initial rolling segment seg_{missing:08}.zst"),
                    ));
                }
            }
        }
        let is_last = Some(pos) == market_last_pos;
        let envs = if is_last {
            let recov = recover_raw_segment_tail(path, decode_body)?;
            let last_surviving_seq = recov.items.last().map(|e| e.seq);
            if recov.had_torn_tail {
                market_tail_repaired = Some((*idx, last_surviving_seq));
            }
            if !recov.removed_empty {
                last_surviving_market_idx = Some(*idx);
                max_market_idx = Some(match max_market_idx {
                    Some(m) => m.max(*idx),
                    None => *idx,
                });
            }
            recov.items
        } else {
            last_surviving_market_idx = Some(*idx);
            max_market_idx = Some(match max_market_idx {
                Some(m) => m.max(*idx),
                None => *idx,
            });
            verify_closed_raw_segment(path, decode_body)?
        };
        let mut seg_runs = SeqRuns::new();
        let mut prev_in_seg: Option<Seq> = None;
        for env in envs {
            if let Some(p) = prev_in_seg {
                if env.seq <= p {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!(
                            "non-monotonic market seq {} after {} in {}",
                            env.seq.0,
                            p.0,
                            path.display()
                        ),
                    ));
                }
            }
            if market_runs.contains(env.seq) || ledger_runs.contains(env.seq) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("duplicate seq {} across tape stores", env.seq.0),
                ));
            }
            if let Some(promoted_env) = retention.promoted.get(&env.seq) {
                if promoted_env != &env {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!(
                            "promoted envelope for seq {} disagrees with surviving segment",
                            env.seq.0
                        ),
                    ));
                }
            }
            seg_runs.insert_seq(env.seq);
            market_runs.insert_seq(env.seq);
            prev_in_seg = Some(env.seq);
        }
        if !seg_runs.is_empty() {
            closed_market_runs.insert(*idx, seg_runs);
        }
    }

    // 5. Verify disjointness between surviving stores and pruned/torn runs.
    if ledger_runs.intersects(&retention.pruned_runs)
        || ledger_runs.intersects(&retention.torn_runs)
        || market_runs.intersects(&retention.pruned_runs)
        || market_runs.intersects(&retention.torn_runs)
    {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "surviving tape records overlap committed pruned/torn sequence runs",
        ));
    }

    // 6. Compute combined sequence coverage and verify zero unaccounted gaps.
    let mut all_covered = ledger_runs.clone();
    for run in market_runs.to_vec() {
        all_covered.insert_run(run);
    }
    for &seq in retention.promoted.keys() {
        all_covered.insert_seq(seq);
    }
    for run in retention.pruned_runs.to_vec() {
        all_covered.insert_run(run);
    }
    for run in retention.torn_runs.to_vec() {
        all_covered.insert_run(run);
    }

    let next_seq = match all_covered.max_seq() {
        Some(m) => m.next(),
        None => Seq(0),
    };

    // Legacy single-store bounded rolling tapes without `ledger_*` or `retention.zst` start at
    // their oldest retained segment's first sequence number. Dual-store tapes enforce strict
    // `[0..next_seq)` coverage from Seq(0).
    let expected_start = if has_dual_store || market_segs.first().map(|(i, _)| *i) == Some(0) {
        0u64
    } else {
        match all_covered.to_vec().first() {
            Some(r) => r.start,
            None => 0,
        }
    };

    if next_seq.0 > expected_start && !all_covered.covers_range(expected_start, next_seq.0 - 1) {
        // Compute exact missing runs in `[expected_start .. next_seq.0 - 1]`.
        let mut missing_runs = SeqRuns::new();
        let mut cursor = expected_start;
        for run in all_covered.to_vec() {
            if run.end_inclusive < expected_start {
                continue;
            }
            if run.start > cursor {
                missing_runs.insert_run(SeqRun {
                    start: cursor,
                    end_inclusive: run.start - 1,
                });
            }
            cursor = run.end_inclusive.checked_add(1).ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "tape sequence overflow")
            })?;
        }
        if cursor < next_seq.0 {
            missing_runs.insert_run(SeqRun {
                start: cursor,
                end_inclusive: next_seq.0 - 1,
            });
        }

        // Only tolerate missing seqs if the final market segment had a torn tail, every missing
        // seq lies strictly past the last intact market record, and ZERO missing seqs are pinned.
        let can_account_torn_tail = match market_tail_repaired {
            Some((torn_seg_idx, last_ok_market_seq)) => {
                let min_missing = match missing_runs.to_vec().first() {
                    Some(r) => r.start,
                    None => u64::MAX,
                };
                let after_last_market = match last_ok_market_seq {
                    Some(s) => min_missing > s.0,
                    None => true,
                };
                let any_pinned = retention
                    .pinned_seqs
                    .iter()
                    .any(|&ps| missing_runs.contains(ps));
                if after_last_market && !any_pinned {
                    Some(torn_seg_idx)
                } else {
                    None
                }
            }
            None => None,
        };

        if let Some(torn_seg_idx) = can_account_torn_tail {
            let rec = RetentionRecord::TornTailDropped {
                store: StoreKind::Market,
                segment_index: torn_seg_idx,
                seq_runs: missing_runs.to_vec(),
            };
            let mut rw: Option<SegmentWriter> = None;
            append_retention_durable(dir, &mut rw, &rec)?;
            if let Some(w) = rw {
                w.finish()?;
            }
            retention.apply(rec)?;
        } else {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!(
                    "unaccounted sequence gap during tape recovery: missing {:?}",
                    missing_runs.to_vec()
                ),
            ));
        }
    }

    let next_ledger_index = match max_ledger_idx {
        Some(m) => m
            .checked_add(1)
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "ledger index overflow"))?,
        None => 0,
    };
    let next_market_index = match max_market_idx {
        Some(m) => m
            .checked_add(1)
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "market index overflow"))?,
        None => 0,
    };

    Ok(RecoveredDir {
        next_seq,
        next_ledger_index,
        next_market_index,
        retention,
        closed_market_runs,
    })
}

struct Inner {
    dir: PathBuf,
    config: TapeConfig,
    next_seq: Seq,
    ledger_segment_index: u64,
    market_segment_index: u64,
    ledger_writer: Option<SegmentWriter>,
    market_writer: Option<SegmentWriter>,
    retention_writer: Option<SegmentWriter>,
    open_ledger_runs: SeqRuns,
    open_market_runs: SeqRuns,
    closed_market_runs: BTreeMap<u64, SeqRuns>,
    retention: RetentionState,
    subscribers: Vec<mpsc::SyncSender<Envelope>>,
    needs_recovery: bool,
    closed: bool,
    lock: Option<DirLock>,
}

/// Thread-safe append-only dual-store writer for a tape directory.
#[derive(Clone)]
pub struct TapeWriter {
    inner: Arc<Mutex<Inner>>,
}

impl TapeWriter {
    /// Open or create a tape directory, verifying all closed segments, atomically repairing any
    /// crash-torn final tails, reconciling interrupted prunes, and preserving strict sequence
    /// continuity across permanent `ledger_*` and rolling `seg_*` stores.
    pub fn open(dir: &Path, config: TapeConfig) -> io::Result<Self> {
        fs::create_dir_all(dir)?;
        let lock = DirLock::acquire(dir)?;
        let recov = scan_and_recover_dir(dir)?;
        Ok(Self {
            inner: Arc::new(Mutex::new(Inner {
                dir: dir.to_path_buf(),
                config,
                next_seq: recov.next_seq,
                ledger_segment_index: recov.next_ledger_index,
                market_segment_index: recov.next_market_index,
                ledger_writer: None,
                market_writer: None,
                retention_writer: None,
                open_ledger_runs: SeqRuns::new(),
                open_market_runs: SeqRuns::new(),
                closed_market_runs: recov.closed_market_runs,
                retention: recov.retention,
                subscribers: Vec::new(),
                needs_recovery: false,
                closed: false,
                lock: Some(lock),
            })),
        })
    }

    /// Content-addressed blob store for immutable governing documents attached to this writer.
    pub fn blob_store(&self) -> BlobStore {
        let guard = self.inner.lock().expect("tape mutex poisoned");
        match &guard.config.blob_dir {
            Some(dir) => BlobStore::new(dir.clone()),
            None => BlobStore::for_tape_dir(&guard.dir),
        }
    }

    /// The original permanent tape, for cold reconstruction of durable custody indexes.
    pub fn directory(&self) -> PathBuf {
        self.inner.lock().expect("tape mutex poisoned").dir.clone()
    }

    /// Explicitly recover after an uncertain write/flush/sync error by closing damaged handles,
    /// atomically repairing any torn tail on disk, and rotating to clean fresh segments so a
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
        let _ = guard.ledger_writer.take();
        let _ = guard.market_writer.take();
        let _ = guard.retention_writer.take();
        let recov = scan_and_recover_dir(&guard.dir)?;
        guard.next_seq = recov.next_seq;
        guard.ledger_segment_index = recov.next_ledger_index;
        guard.market_segment_index = recov.next_market_index;
        guard.open_ledger_runs = SeqRuns::new();
        guard.open_market_runs = SeqRuns::new();
        guard.closed_market_runs = recov.closed_market_runs;
        guard.retention = recov.retention;
        guard.needs_recovery = false;
        Ok(guard.next_seq)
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

    /// Subscribe to a live stream of newly appended envelopes in exact ascending `Seq` order.
    pub fn subscribe(&self, capacity: usize) -> mpsc::Receiver<Envelope> {
        let (tx, rx) = mpsc::sync_channel(capacity);
        let mut guard = self.inner.lock().expect("tape mutex poisoned");
        guard.subscribers.push(tx);
        rx
    }

    /// Append a record to the permanent unpruned ledger store (fail-closed default).
    pub fn append(&self, record: Record) -> io::Result<Envelope> {
        self.append_with_class(record, StorageClass::Permanent)
    }

    /// Append a record with an explicit [`StorageClass`].
    ///
    /// Non-`Frame` records (`Began`, `Stopped`, `Word`, `OrderIntent`, `OrderOutcome`, `Forecast`)
    /// are strictly forbidden from `StorageClass::Rolling` and return `InvalidInput`.
    pub fn append_with_class(&self, record: Record, class: StorageClass) -> io::Result<Envelope> {
        if class == StorageClass::Rolling && !matches!(record, Record::Frame { .. }) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "only transient Record::Frame records may use StorageClass::Rolling",
            ));
        }
        self.append_inner(record, class, false, &[])
    }

    /// Append a batch of pre-stamped non-durable records under a single mutex acquisition,
    /// compressing the entire batch into one zstd block per touched store before flushing once.
    ///
    /// Preserves exact wire-receipt timestamps (`Stamp`), strict monotonic `Seq` ordering,
    /// permanent vs rolling storage routing, automatic segment rotation/archival/pruning, and
    /// live subscriber delivery while eliminating per-frame mutex and `flush()` syscall overhead.
    pub fn append_batch_stamped(
        &self,
        batch: Vec<(crate::clock::Stamp, Record, StorageClass)>,
    ) -> io::Result<usize> {
        if batch.is_empty() {
            return Ok(0);
        }
        for (_, record, class) in &batch {
            if *class == StorageClass::Rolling && !matches!(record, Record::Frame { .. }) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "only transient Record::Frame records may use StorageClass::Rolling",
                ));
            }
        }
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

        let max_segment_bytes = guard.config.max_segment_bytes;
        let mut ledger_dirty = false;
        let mut market_dirty = false;
        let mut written_count: usize = 0;

        for (stamp, record, class) in batch {
            let env = Envelope {
                seq: guard.next_seq,
                stamp,
                record,
            };
            let write_res: io::Result<bool> = match class {
                StorageClass::Permanent => {
                    if guard.ledger_writer.is_none() {
                        let path = guard
                            .dir
                            .join(ledger_segment_name(guard.ledger_segment_index));
                        guard.ledger_writer = Some(SegmentWriter::create(&path)?);
                    }
                    let writer = guard.ledger_writer.as_mut().ok_or_else(|| {
                        io::Error::new(io::ErrorKind::BrokenPipe, "no open ledger segment")
                    })?;
                    ledger_dirty = true;
                    writer
                        .append(&env)
                        .map(|_| writer.uncompressed_bytes() >= max_segment_bytes)
                }
                StorageClass::Rolling => {
                    if guard.market_writer.is_none() {
                        let path = guard
                            .dir
                            .join(market_segment_name(guard.market_segment_index));
                        guard.market_writer =
                            Some(SegmentWriter::create_with_level(&path, ZSTD_LEVEL_ROLLING)?);
                    }
                    let writer = guard.market_writer.as_mut().ok_or_else(|| {
                        io::Error::new(io::ErrorKind::BrokenPipe, "no open market segment")
                    })?;
                    market_dirty = true;
                    writer
                        .append(&env)
                        .map(|_| writer.uncompressed_bytes() >= max_segment_bytes)
                }
            };
            let should_rotate = match write_res {
                Ok(rot) => rot,
                Err(err) => {
                    guard.needs_recovery = true;
                    match class {
                        StorageClass::Permanent => {
                            let _ = guard.ledger_writer.take();
                        }
                        StorageClass::Rolling => {
                            let _ = guard.market_writer.take();
                        }
                    }
                    return Err(err);
                }
            };
            guard.next_seq = env.seq.next();
            match class {
                StorageClass::Permanent => guard.open_ledger_runs.insert_seq(env.seq),
                StorageClass::Rolling => guard.open_market_runs.insert_seq(env.seq),
            }
            written_count += 1;

            if should_rotate {
                let rot_res = match class {
                    StorageClass::Permanent => {
                        ledger_dirty = false;
                        Self::rotate_ledger_locked(&mut guard)
                    }
                    StorageClass::Rolling => {
                        market_dirty = false;
                        Self::rotate_market_locked(&mut guard)
                    }
                };
                if let Err(err) = rot_res {
                    guard.needs_recovery = true;
                    let _ = guard.ledger_writer.take();
                    let _ = guard.market_writer.take();
                    return Err(err);
                }
            }

            if !guard.subscribers.is_empty() {
                guard
                    .subscribers
                    .retain(|sub| match sub.try_send(env.clone()) {
                        Ok(()) => true,
                        Err(mpsc::TrySendError::Full(_)) => true,
                        Err(mpsc::TrySendError::Disconnected(_)) => false,
                    });
            }
        }

        if ledger_dirty {
            if let Some(lw) = guard.ledger_writer.as_mut() {
                if let Err(err) = lw.flush() {
                    guard.needs_recovery = true;
                    let _ = guard.ledger_writer.take();
                    return Err(err);
                }
            }
        }
        if market_dirty {
            if let Some(mw) = guard.market_writer.as_mut() {
                if let Err(err) = mw.flush() {
                    guard.needs_recovery = true;
                    let _ = guard.market_writer.take();
                    return Err(err);
                }
            }
        }
        Ok(written_count)
    }

    /// Append a permanent record inside its own `xxHash64`-checksummed zstd frame with causal
    /// market-store barrier and `F_FULLFSYNC` before returning.
    pub fn append_durable(&self, record: Record) -> io::Result<Envelope> {
        self.append_inner(record, StorageClass::Permanent, true, &[])
    }

    /// Append a durable permanent record while atomically pinning `evidence_seqs` so those
    /// evidence records can never be dropped by rolling retention without verbatim promotion.
    pub fn append_durable_with_deps(
        &self,
        record: Record,
        evidence_seqs: &[Seq],
    ) -> io::Result<Envelope> {
        self.append_inner(record, StorageClass::Permanent, true, evidence_seqs)
    }

    /// Durably pin `evidence_seqs` on behalf of `dependent_seq` so rolling retention promotes
    /// their exact original envelopes into `retention.zst` before any segment containing them
    /// can be unlinked.
    pub fn pin_evidence(&self, dependent_seq: Seq, evidence_seqs: &[Seq]) -> io::Result<()> {
        if evidence_seqs.is_empty() {
            return Ok(());
        }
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
        Self::validate_evidence_seqs(&guard, evidence_seqs)?;
        let rec = RetentionRecord::EvidencePin {
            dependent_seq,
            evidence_seqs: evidence_seqs.to_vec(),
        };
        let dir = guard.dir.clone();
        if let Err(err) = append_retention_durable(&dir, &mut guard.retention_writer, &rec) {
            guard.needs_recovery = true;
            let _ = guard.retention_writer.take();
            return Err(err);
        }
        guard.retention.apply(rec)?;
        Ok(())
    }

    fn validate_evidence_seqs(guard: &Inner, evidence_seqs: &[Seq]) -> io::Result<()> {
        for &s in evidence_seqs {
            if s >= guard.next_seq {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    format!(
                        "cannot pin future evidence seq {} (next_seq={})",
                        s.0, guard.next_seq.0
                    ),
                ));
            }
            if guard.retention.pruned_runs.contains(s) || guard.retention.torn_runs.contains(s) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    format!("cannot pin evidence seq {} that is already omitted", s.0),
                ));
            }
        }
        Ok(())
    }

    fn append_inner(
        &self,
        record: Record,
        class: StorageClass,
        durable: bool,
        evidence_seqs: &[Seq],
    ) -> io::Result<Envelope> {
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
        if !evidence_seqs.is_empty() {
            Self::validate_evidence_seqs(&guard, evidence_seqs)?;
        }

        let env = Envelope {
            seq: guard.next_seq,
            stamp: now(),
            record,
        };

        // Causal durability barrier: before committing a durable permanent record (custody WAL,
        // Word, Forecast, Began, Stopped), seal & fsync any open rolling market segment so no
        // committed custody/forecast record can ever outrun prior market evidence on power loss.
        if durable {
            if let Some(mw) = guard.market_writer.as_mut() {
                if let Err(err) = mw.seal_frame_sync() {
                    guard.needs_recovery = true;
                    let _ = guard.market_writer.take();
                    return Err(err);
                }
            }
            if !evidence_seqs.is_empty() {
                let pin_rec = RetentionRecord::EvidencePin {
                    dependent_seq: env.seq,
                    evidence_seqs: evidence_seqs.to_vec(),
                };
                let dir = guard.dir.clone();
                if let Err(err) =
                    append_retention_durable(&dir, &mut guard.retention_writer, &pin_rec)
                {
                    guard.needs_recovery = true;
                    let _ = guard.retention_writer.take();
                    return Err(err);
                }
                guard.retention.apply(pin_rec)?;
            }
        }

        let max_segment_bytes = guard.config.max_segment_bytes;
        let write_res: io::Result<bool> = match class {
            StorageClass::Permanent => {
                if guard.ledger_writer.is_none() {
                    let path = guard
                        .dir
                        .join(ledger_segment_name(guard.ledger_segment_index));
                    guard.ledger_writer = Some(SegmentWriter::create(&path)?);
                }
                let writer = guard.ledger_writer.as_mut().ok_or_else(|| {
                    io::Error::new(io::ErrorKind::BrokenPipe, "no open ledger segment")
                })?;
                let res: io::Result<()> = if durable {
                    writer.append_durable_frame(&env).map(|_| ())
                } else {
                    writer.append(&env).and_then(|_| writer.flush())
                };
                res.map(|()| writer.uncompressed_bytes() >= max_segment_bytes)
            }
            StorageClass::Rolling => {
                if guard.market_writer.is_none() {
                    let path = guard
                        .dir
                        .join(market_segment_name(guard.market_segment_index));
                    guard.market_writer =
                        Some(SegmentWriter::create_with_level(&path, ZSTD_LEVEL_ROLLING)?);
                }
                let writer = guard.market_writer.as_mut().ok_or_else(|| {
                    io::Error::new(io::ErrorKind::BrokenPipe, "no open market segment")
                })?;
                let res = writer.append(&env).and_then(|_| writer.flush());
                res.map(|()| writer.uncompressed_bytes() >= max_segment_bytes)
            }
        };

        let should_rotate = match write_res {
            Ok(rot) => rot,
            Err(err) => {
                guard.needs_recovery = true;
                match class {
                    StorageClass::Permanent => {
                        let _ = guard.ledger_writer.take();
                    }
                    StorageClass::Rolling => {
                        let _ = guard.market_writer.take();
                    }
                }
                return Err(err);
            }
        };

        // Advance sequence strictly AFTER write/flush/fsync succeeds.
        guard.next_seq = env.seq.next();
        match class {
            StorageClass::Permanent => guard.open_ledger_runs.insert_seq(env.seq),
            StorageClass::Rolling => guard.open_market_runs.insert_seq(env.seq),
        }

        if should_rotate {
            let rot_res = match class {
                StorageClass::Permanent => Self::rotate_ledger_locked(&mut guard),
                StorageClass::Rolling => Self::rotate_market_locked(&mut guard),
            };
            if let Err(err) = rot_res {
                guard.needs_recovery = true;
                let _ = guard.ledger_writer.take();
                let _ = guard.market_writer.take();
                return Err(err);
            }
        }

        guard
            .subscribers
            .retain(|sub| match sub.try_send(env.clone()) {
                Ok(()) => true,
                Err(mpsc::TrySendError::Full(_)) => true,
                Err(mpsc::TrySendError::Disconnected(_)) => false,
            });

        Ok(env)
    }

    fn seal_ledger_receipt_locked(guard: &mut Inner, closed_idx: u64) -> io::Result<()> {
        let finished_runs = std::mem::take(&mut guard.open_ledger_runs);
        if finished_runs.is_empty() {
            return Ok(());
        }
        let path = guard.dir.join(ledger_segment_name(closed_idx));
        let (file_sha256, file_bytes) = hash_file(&path)?;
        let rec = RetentionRecord::LedgerSegmentSealed {
            segment_index: closed_idx,
            file_sha256,
            file_bytes,
            seq_runs: finished_runs.to_vec(),
        };
        let dir = guard.dir.clone();
        append_retention_durable(&dir, &mut guard.retention_writer, &rec)?;
        guard.retention.apply(rec)?;
        Ok(())
    }

    fn rotate_ledger_locked(guard: &mut Inner) -> io::Result<()> {
        let closed_idx = guard.ledger_segment_index;
        if let Some(writer) = guard.ledger_writer.take() {
            writer.finish()?;
            Self::seal_ledger_receipt_locked(guard, closed_idx)?;
        }
        guard.ledger_segment_index = guard
            .ledger_segment_index
            .checked_add(1)
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "ledger index overflow"))?;
        Ok(())
    }

    fn rotate_market_locked(guard: &mut Inner) -> io::Result<()> {
        let closed_idx = guard.market_segment_index;
        if let Some(writer) = guard.market_writer.take() {
            writer.finish()?;
        }
        let finished_runs = std::mem::take(&mut guard.open_market_runs);
        if !finished_runs.is_empty() {
            guard.closed_market_runs.insert(closed_idx, finished_runs);
        }
        guard.market_segment_index = guard
            .market_segment_index
            .checked_add(1)
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "market index overflow"))?;

        if let Some(keep) = guard.config.retain_closed_segments {
            let segments = list_segments(&guard.dir)?;
            let closed: Vec<(u64, PathBuf)> = segments
                .into_iter()
                .filter(|(idx, _)| !guard.retention.pruned_segments.contains(idx))
                .collect();
            if closed.len() > keep {
                let drop_count = closed.len() - keep;
                for (old_idx, old_path) in closed.into_iter().take(drop_count) {
                    Self::archive_promote_and_prune_locked(guard, old_idx, &old_path)?;
                }
            }
        }
        Ok(())
    }

    fn archive_promote_and_prune_locked(
        guard: &mut Inner,
        seg_idx: u64,
        seg_path: &Path,
    ) -> io::Result<()> {
        let (file_sha256, file_bytes) = hash_file(seg_path)?;

        // 1. Optional durable archival with SHA-256 verification before local pruning.
        let archived_uri = if let Some(ref archive_dir) = guard.config.archive_dir {
            fs::create_dir_all(archive_dir)?;
            let file_name = market_segment_name(seg_idx);
            let tmp_dest = archive_dir.join(format!("{file_name}.archive.tmp"));
            let final_dest = archive_dir.join(&file_name);
            if tmp_dest.exists() {
                let _ = fs::remove_file(&tmp_dest);
            }
            fs::copy(seg_path, &tmp_dest)?;
            {
                let f = File::open(&tmp_dest)?;
                flush_process(&f)?;
            }
            let (copied_sha, copied_bytes) = hash_file(&tmp_dest)?;
            if copied_sha != file_sha256 || copied_bytes != file_bytes {
                let _ = fs::remove_file(&tmp_dest);
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("archival SHA-256 verification mismatch for {file_name}"),
                ));
            }
            fs::rename(&tmp_dest, &final_dest)?;
            sync_parent_dir(&final_dest)?;
            Some(final_dest.to_string_lossy().into_owned())
        } else {
            None
        };

        // 2. Promote any dependency-pinned envelopes verbatim into retention.zst before unlinking.
        let cached_runs = guard.closed_market_runs.get(&seg_idx);
        let needs_scan_for_pins = match cached_runs {
            Some(runs) => guard
                .retention
                .pinned_seqs
                .iter()
                .any(|&s| runs.contains(s)),
            None => true,
        };

        let dir = guard.dir.clone();
        let unpinned_runs = if needs_scan_for_pins {
            let envs = verify_closed_raw_segment(seg_path, decode_body)?;
            let mut unpinned = SeqRuns::new();
            for env in envs {
                if guard.retention.pinned_seqs.contains(&env.seq) {
                    if !guard.retention.promoted.contains_key(&env.seq) {
                        let prom = RetentionRecord::PromotedEnvelope(Box::new(env));
                        append_retention_durable(&dir, &mut guard.retention_writer, &prom)?;
                        guard.retention.apply(prom)?;
                    }
                } else {
                    unpinned.insert_seq(env.seq);
                }
            }
            unpinned
        } else {
            match cached_runs {
                Some(runs) => runs.clone(),
                None => SeqRuns::new(),
            }
        };

        // 3. Commit durable SegmentPruned receipt BEFORE unlinking local segment.
        let pruned_rec = RetentionRecord::SegmentPruned {
            segment_index: seg_idx,
            file_sha256,
            file_bytes,
            archived_uri,
            seq_runs: unpinned_runs.to_vec(),
        };
        append_retention_durable(&dir, &mut guard.retention_writer, &pruned_rec)?;
        guard.retention.apply(pruned_rec)?;
        guard.closed_market_runs.remove(&seg_idx);

        // 4. Unlink local rolling segment and sync parent directory.
        fs::remove_file(seg_path)?;
        sync_parent_dir(seg_path)?;
        Ok(())
    }

    /// Flush buffered zstd blocks on both open stores so external readers see the latest append.
    pub fn flush(&self) -> io::Result<()> {
        let mut guard = self.inner.lock().expect("tape mutex poisoned");
        if let Some(writer) = guard.ledger_writer.as_mut() {
            writer.flush()?;
        }
        if let Some(writer) = guard.market_writer.as_mut() {
            writer.flush()?;
        }
        Ok(())
    }

    /// Next sequence number to be assigned.
    pub fn next_seq(&self) -> Seq {
        let guard = self.inner.lock().expect("tape mutex poisoned");
        guard.next_seq
    }

    /// Highest active segment index across both stores.
    pub fn segment_index(&self) -> u64 {
        let guard = self.inner.lock().expect("tape mutex poisoned");
        guard.market_segment_index.max(guard.ledger_segment_index)
    }

    /// Active permanent ledger segment index.
    pub fn ledger_segment_index(&self) -> u64 {
        let guard = self.inner.lock().expect("tape mutex poisoned");
        guard.ledger_segment_index
    }

    /// Active rolling market segment index.
    pub fn market_segment_index(&self) -> u64 {
        let guard = self.inner.lock().expect("tape mutex poisoned");
        guard.market_segment_index
    }

    /// How many closed rolling market segments this tape keeps locally (`None` = keep all).
    pub fn retained_closed_segments(&self) -> Option<usize> {
        let guard = self.inner.lock().expect("tape mutex poisoned");
        guard.config.retain_closed_segments
    }

    /// Append a permanent durable `Stopped` record, seal both active zstd segments cleanly, and
    /// release the tape lock.
    pub fn close(&self, reason: impl Into<String>) -> io::Result<Seq> {
        let mut guard = self.inner.lock().expect("tape mutex poisoned");
        if guard.closed {
            return Ok(guard.next_seq);
        }
        if guard.needs_recovery {
            Self::recover_locked(&mut guard)?;
        }
        if let Some(mw) = guard.market_writer.take() {
            mw.finish()?;
        }
        let env = Envelope {
            seq: guard.next_seq,
            stamp: now(),
            record: Record::Stopped {
                reason: reason.into(),
            },
        };
        if guard.ledger_writer.is_none() {
            let path = guard
                .dir
                .join(ledger_segment_name(guard.ledger_segment_index));
            guard.ledger_writer = Some(SegmentWriter::create(&path)?);
        }
        if let Some(mut lw) = guard.ledger_writer.take() {
            let closed_idx = guard.ledger_segment_index;
            lw.append(&env)?;
            lw.finish()?;
            guard.next_seq = env.seq.next();
            guard.open_ledger_runs.insert_seq(env.seq);
            Self::seal_ledger_receipt_locked(&mut guard, closed_idx)?;
            for sub in &guard.subscribers {
                let _ = sub.try_send(env.clone());
            }
        }
        if let Some(rw) = guard.retention_writer.take() {
            rw.finish()?;
        }
        guard.closed = true;
        guard.subscribers.clear();
        guard.lock = None;
        Ok(env.seq)
    }
}

struct StoreCursor {
    dir: PathBuf,
    prefix: &'static [u8],
    archive_dir: Option<PathBuf>,
    current_index: Option<u64>,
    current_reader: Option<SegmentReader>,
}

impl StoreCursor {
    fn new(dir: PathBuf, prefix: &'static [u8], archive_dir: Option<PathBuf>) -> Self {
        Self {
            dir,
            prefix,
            archive_dir,
            current_index: None,
            current_reader: None,
        }
    }

    fn next_envelope(
        &mut self,
        pruned_segments: &BTreeSet<u64>,
        pruned_info: &BTreeMap<u64, ([u8; 32], u64, Option<String>)>,
        enforce_initial_zero: bool,
    ) -> io::Result<Option<Envelope>> {
        loop {
            if let Some(reader) = self.current_reader.as_mut() {
                if let Some(env) = reader.next_envelope()? {
                    return Ok(Some(env));
                }
            }

            let is_market = self.prefix == b"seg_";
            let mut candidates: BTreeMap<u64, (PathBuf, Option<[u8; 32]>)> = BTreeMap::new();
            for (idx, path) in list_prefixed_segments(&self.dir, self.prefix)? {
                if is_market && pruned_segments.contains(&idx) && self.archive_dir.is_none() {
                    continue;
                }
                candidates.insert(idx, (path, None));
            }
            if is_market {
                if let Some(ref arch_dir) = self.archive_dir {
                    for (&idx, (expected_sha, _, uri_opt)) in pruned_info {
                        if let std::collections::btree_map::Entry::Vacant(slot) =
                            candidates.entry(idx)
                        {
                            let path = match uri_opt {
                                Some(u) if Path::new(u).exists() => PathBuf::from(u),
                                _ => arch_dir.join(market_segment_name(idx)),
                            };
                            if path.exists() {
                                slot.insert((path, Some(*expected_sha)));
                            }
                        }
                    }
                }
            }

            let next_seg = match self.current_index {
                None => candidates.iter().next().map(|(&i, v)| (i, v.clone())),
                Some(cur) => candidates
                    .range((cur + 1)..)
                    .next()
                    .map(|(&i, v)| (i, v.clone())),
            };

            match next_seg {
                Some((idx, (path, expected_sha))) => {
                    // Re-drain current reader after observing next segment on disk so records
                    // flushed right before rotation are never skipped.
                    if let Some(reader) = self.current_reader.as_mut() {
                        if let Some(env) = reader.next_envelope()? {
                            return Ok(Some(env));
                        }
                    }

                    // Strict segment-index continuity: missing indices are permitted ONLY when
                    // reading rolling segments without archive AND every skipped index has a
                    // committed `SegmentPruned` receipt.
                    let check_range = match self.current_index {
                        Some(cur) => Some((cur + 1)..idx),
                        None if enforce_initial_zero => Some(0..idx),
                        None => None,
                    };
                    if let Some(range) = check_range {
                        for missing in range {
                            let accounted = is_market
                                && self.archive_dir.is_none()
                                && pruned_segments.contains(&missing);
                            if !accounted {
                                let label = String::from_utf8_lossy(self.prefix);
                                return Err(io::Error::new(
                                    io::ErrorKind::InvalidData,
                                    format!(
                                        "tape segment gap: expected {label}{missing:08}.zst before {label}{idx:08}.zst"
                                    ),
                                ));
                            }
                        }
                    }

                    if let Some(sha) = expected_sha {
                        let (actual_sha, _) = hash_file(&path)?;
                        if actual_sha != sha {
                            return Err(io::Error::new(
                                io::ErrorKind::InvalidData,
                                format!(
                                    "archived segment {} SHA-256 verification failed",
                                    path.display()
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
}

/// Summary of committed retention/archival state observed by [`TapeReader`].
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RetentionSummary {
    pub pruned_segments: usize,
    pub pruned_seq_count: u64,
    pub torn_seq_count: u64,
    pub promoted_envelopes: usize,
    pub pinned_seqs: usize,
}

/// Sequential and live-tailing unified reader over a tape directory.
///
/// Performs a true ascending-`Seq` 3-way merge across permanent `ledger_*`, rolling `seg_*`
/// (or SHA-256-verified archived segments when opened with `open_with_archive`), and promoted
/// pinned envelopes in `retention.zst`, rejecting any unaccounted sequence gap or mismatch.
pub struct TapeReader {
    dir: PathBuf,
    archive_dir: Option<PathBuf>,
    blob_dir: Option<PathBuf>,
    ledger: StoreCursor,
    market: StoreCursor,
    retention_reader: Option<SegmentReader>,
    retention: RetentionState,
    peek_ledger: Option<Envelope>,
    peek_market: Option<Envelope>,
    started: bool,
    next_expected: Seq,
    has_dual_store: bool,
    rolling_limit: Option<u64>,
    rolling_read: u64,
}

impl TapeReader {
    /// Open a tape directory for unified local replay/tailing.
    pub fn open(dir: &Path) -> io::Result<Self> {
        Self::open_inner(dir, None, None)
    }

    /// Open a tape directory reading 100% of permanent `ledger_*` records to live EOF while
    /// capping rolling `seg_*` market-data records at `max_rolling` (enforcing zero-gap continuity
    /// across the checked rolling prefix and strict monotonicity across the full ledger).
    pub fn open_with_rolling_limit(dir: &Path, max_rolling: u64) -> io::Result<Self> {
        Self::open_inner(dir, None, Some(max_rolling))
    }

    /// Open a tape directory with an archival directory so pruned rolling segments are
    /// transparently verified by SHA-256 and rehydrated into the unpruned timeline.
    pub fn open_with_archive(dir: &Path, archive_dir: &Path) -> io::Result<Self> {
        Self::open_inner(dir, Some(archive_dir.to_path_buf()), None)
    }

    /// Override the content-addressed blob directory used when reading governing bodies.
    pub fn with_blob_dir(mut self, blob_dir: PathBuf) -> Self {
        self.blob_dir = Some(blob_dir);
        self
    }

    /// Update the content-addressed blob directory in place.
    pub fn set_blob_dir(&mut self, blob_dir: PathBuf) {
        self.blob_dir = Some(blob_dir);
    }

    /// Content-addressed blob store associated with this tape directory (or explicit `--blob-dir`).
    pub fn blob_store(&self) -> BlobStore {
        match &self.blob_dir {
            Some(dir) => BlobStore::new(dir.clone()),
            None => BlobStore::for_tape_dir(&self.dir),
        }
    }

    fn open_inner(
        dir: &Path,
        archive_dir: Option<PathBuf>,
        rolling_limit: Option<u64>,
    ) -> io::Result<Self> {
        let mut reader = Self {
            dir: dir.to_path_buf(),
            archive_dir: archive_dir.clone(),
            blob_dir: None,
            ledger: StoreCursor::new(dir.to_path_buf(), b"ledger_", None),
            market: StoreCursor::new(dir.to_path_buf(), b"seg_", archive_dir),
            retention_reader: None,
            retention: RetentionState::default(),
            peek_ledger: None,
            peek_market: None,
            started: false,
            next_expected: Seq(0),
            has_dual_store: false,
            rolling_limit,
            rolling_read: 0,
        };
        reader.refresh_retention()?;
        Ok(reader)
    }

    fn rolling_capped(&self) -> bool {
        self.rolling_limit
            .is_some_and(|lim| self.rolling_read >= lim)
    }

    fn refresh_retention(&mut self) -> io::Result<()> {
        let path = self.dir.join(RETENTION_FILE);
        if self.retention_reader.is_none() && path.exists() {
            self.retention_reader = Some(SegmentReader::open(&path)?);
            self.has_dual_store = true;
        }
        if let Some(r) = self.retention_reader.as_mut() {
            while let Some(body) = r.next_raw_body()? {
                let rec = decode_retention_body(&body)?;
                self.retention.apply(rec)?;
            }
        }
        if !self.has_dual_store && !list_ledger_segments(&self.dir)?.is_empty() {
            self.has_dual_store = true;
        }
        Ok(())
    }

    fn fill_peeks(&mut self) -> io::Result<()> {
        let enforce_zero = self.has_dual_store;
        if self.peek_ledger.is_none() {
            self.peek_ledger = self.ledger.next_envelope(
                &self.retention.pruned_segments,
                &self.retention.pruned_segment_info,
                true,
            )?;
        }
        if self.peek_market.is_none() && !self.rolling_capped() {
            self.peek_market = self.market.next_envelope(
                &self.retention.pruned_segments,
                &self.retention.pruned_segment_info,
                enforce_zero,
            )?;
        }
        Ok(())
    }

    fn check_and_advance_expected(&mut self, env_seq: Seq) -> io::Result<()> {
        if !self.started {
            let must_start_at_zero = !self.rolling_capped()
                && (self.has_dual_store
                    || self.market.current_index == Some(0)
                    || self.ledger.current_index == Some(0));
            if must_start_at_zero && env_seq != Seq(0) {
                let omitted_ok = self.archive_dir.is_none()
                    && self.retention.covers_omitted_range(0, env_seq.0 - 1);
                if !omitted_ok {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!(
                            "tape started at seq {} instead of 0 with unaccounted gap 0..={}",
                            env_seq.0,
                            env_seq.0 - 1
                        ),
                    ));
                }
            }
            self.started = true;
            self.next_expected = env_seq.next();
            return Ok(());
        }

        if env_seq < self.next_expected {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!(
                    "tape out-of-order or duplicate seq: expected {}, got {}",
                    self.next_expected.0, env_seq.0
                ),
            ));
        }
        if env_seq > self.next_expected {
            let omitted_ok = self.rolling_capped()
                || (self.archive_dir.is_none()
                    && self
                        .retention
                        .covers_omitted_range(self.next_expected.0, env_seq.0 - 1));
            if !omitted_ok {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!(
                        "tape sequence gap: expected {}, got {}",
                        self.next_expected.0, env_seq.0
                    ),
                ));
            }
        }
        self.next_expected = env_seq.next();
        Ok(())
    }

    fn min_candidate_seq(&self) -> Option<Seq> {
        let l = self.peek_ledger.as_ref().map(|e| e.seq);
        let m = self.peek_market.as_ref().map(|e| e.seq);
        let p = self.retention.promoted.keys().next().copied();
        [l, m, p].into_iter().flatten().min()
    }

    /// Read the next available envelope in strict ascending `Seq` order across all stores,
    /// returning `Ok(None)` when caught up to the latest flushed record.
    pub fn read_next(&mut self) -> io::Result<Option<Envelope>> {
        self.refresh_retention()?;
        self.fill_peeks()?;

        // Discard any promoted envelopes we already emitted live before their rolling segment
        // was pruned, while verifying byte equality if overlap occurs at `next_expected`.
        while let Some((&prom_seq, _)) = self.retention.promoted.first_key_value() {
            if self.started && prom_seq < self.next_expected {
                self.retention.promoted.pop_first();
            } else {
                break;
            }
        }

        let Some(mut min_seq) = self.min_candidate_seq() else {
            return Ok(None);
        };

        // If `min_seq > next_expected`, refresh once more in case a concurrent flush or prune
        // landed between the two store reads (skipped once rolling cap is reached).
        if !self.rolling_capped()
            && ((self.started && min_seq > self.next_expected)
                || (!self.started && self.has_dual_store && min_seq > Seq(0)))
        {
            self.refresh_retention()?;
            self.fill_peeks()?;
            if let Some(m2) = self.min_candidate_seq() {
                min_seq = m2;
            }
        }

        // Verify strict uniqueness across stores (with exact byte-equality deduplication ONLY for
        // a promoted envelope overlapping its not-yet-unlinked rolling segment).
        let from_ledger = self.peek_ledger.as_ref().is_some_and(|e| e.seq == min_seq);
        let from_market = self.peek_market.as_ref().is_some_and(|e| e.seq == min_seq);
        let from_promoted = self.retention.promoted.contains_key(&min_seq);

        if from_ledger && from_market {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!(
                    "duplicate seq {} in both ledger and market stores",
                    min_seq.0
                ),
            ));
        }
        if from_ledger && from_promoted {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!(
                    "duplicate seq {} in both ledger and promoted retention store",
                    min_seq.0
                ),
            ));
        }

        let env = if from_ledger {
            self.peek_ledger.take().expect("checked")
        } else if from_market && from_promoted {
            let m_env = self.peek_market.take().expect("checked");
            self.rolling_read += 1;
            let (_, p_env) = self.retention.promoted.pop_first().expect("checked");
            if m_env != p_env {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!(
                        "promoted envelope for seq {} disagrees with rolling segment bytes",
                        min_seq.0
                    ),
                ));
            }
            m_env
        } else if from_market {
            self.rolling_read += 1;
            self.peek_market.take().expect("checked")
        } else {
            self.retention.promoted.pop_first().expect("checked").1
        };

        self.check_and_advance_expected(env.seq)?;
        Ok(Some(env))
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

    /// Current retention/archival summary observed from `retention.zst`.
    pub fn retention_summary(&self) -> RetentionSummary {
        RetentionSummary {
            pruned_segments: self.retention.pruned_segments.len(),
            pruned_seq_count: self.retention.pruned_runs.len_seqs(),
            torn_seq_count: self.retention.torn_runs.len_seqs(),
            promoted_envelopes: self.retention.promoted.len(),
            pinned_seqs: self.retention.pinned_seqs.len(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::record::{Direction, DispatchStatus};
    use std::io::Write;

    fn fresh_dir(tag: &str) -> PathBuf {
        std::env::temp_dir().join(format!(
            "semarb-tape-{tag}-{}-{}",
            std::process::id(),
            now().monotonic_ns
        ))
    }

    fn rolling_frame(tag: &str, bytes: usize) -> Record {
        Record::Frame {
            stream_id: 7,
            origin: "kalshi".to_owned(),
            channel: "ws/v2".to_owned(),
            account: String::new(),
            direction: Direction::In,
            kind: 1,
            payload: format!("{{\"tag\":\"{tag}\",\"pad\":\"{}\"}}", "x".repeat(bytes))
                .into_bytes(),
        }
    }

    #[test]
    fn write_rotate_recover_and_read_roundtrip_including_large_unclosed_blocks() {
        let dir = fresh_dir("roundtrip");
        let config = TapeConfig {
            max_segment_bytes: 512 * 1024,
            retain_closed_segments: None,
            archive_dir: None,
            blob_dir: None,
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
        let large_payload: Vec<u8> = (0..262_144usize)
            .map(|i| u8::try_from((i * 31 + 7) % 251).expect("fits"))
            .collect();
        writer
            .append_with_class(
                Record::Frame {
                    stream_id: 1,
                    origin: "kalshi".to_owned(),
                    channel: "ws/v2".to_owned(),
                    account: String::new(),
                    direction: Direction::In,
                    kind: 1,
                    payload: large_payload.clone(),
                },
                StorageClass::Rolling,
            )
            .expect("large frame");
        let e0 = reader.read_next().expect("read0").expect("began");
        assert_eq!(e0.seq, Seq(0));
        let e1 = reader
            .read_next()
            .expect("read1")
            .expect("large live frame");
        assert_eq!(e1.seq, Seq(1));
        assert!(matches!(e1.record, Record::Frame { payload, .. } if payload == large_payload));

        writer
            .append_durable_with_deps(
                Record::OrderIntent {
                    client_order_id: "1-2".to_owned(),
                    origin: "kalshi".to_owned(),
                    account: "acct".to_owned(),
                    asset: "USD".to_owned(),
                    worst_debit: "5.25".to_owned(),
                    worst_loss: "5.25".to_owned(),
                    deadline_monotonic_ns: 99,
                    payload: b"{}".to_vec(),
                },
                &[Seq(1)],
            )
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
            .append_durable_with_deps(
                Record::Forecast {
                    cut: Seq(3),
                    model_training_cut: Seq(2),
                    listing_registry: "kalshi".to_owned(),
                    listing_code: "MKT".to_owned(),
                    probabilities: vec!["0.4".to_owned(), "0.6".to_owned()],
                    weights_sha256: [9u8; 32],
                },
                &[Seq(1)],
            )
            .expect("durable forecast");
        writer
            .append_with_class(
                Record::Frame {
                    stream_id: 1,
                    origin: "kalshi".to_owned(),
                    channel: "ws/v2".to_owned(),
                    account: String::new(),
                    direction: Direction::In,
                    kind: 1,
                    payload: vec![b'x'; 300_000],
                },
                StorageClass::Rolling,
            )
            .expect("rotate frame");
        writer.close("clean test stop").expect("close");

        assert!(!list_ledger_segments(&dir).expect("ledger").is_empty());
        assert!(!list_segments(&dir).expect("market").is_empty());
        assert!(sub.try_recv().is_ok());

        let mut remaining = 0usize;
        while let Some(env) = reader.read_next().expect("tail read") {
            assert_eq!(env.seq.0, u64::try_from(2 + remaining).expect("fits"));
            remaining += 1;
        }
        assert_eq!(remaining, 5);

        let writer2 = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("reopen");
        assert_eq!(writer2.next_seq(), Seq(7));
        writer2.close("second run").expect("close2");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn uncertain_write_blocks_append_until_explicit_recovery_rotates_cleanly() {
        let dir = fresh_dir("recover");
        let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open");
        let e0 = writer
            .append_durable(Record::Began {
                run_id: 1,
                monotonic_clock: crate::clock::MONOTONIC_CLOCK.to_owned(),
                binary_sha256: [1u8; 32],
            })
            .expect("began");
        assert_eq!(e0.seq, Seq(0));

        {
            let mut guard = writer.inner.lock().expect("lock");
            guard.needs_recovery = true;
            let _ = guard.ledger_writer.take();
        }
        assert!(writer.needs_recovery());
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

    #[test]
    fn pruning_preserves_permanent_ledger_promotes_pinned_evidence_and_archives_with_sha256() {
        let dir = fresh_dir("dual-prune");
        let arch = fresh_dir("dual-arch");
        let config = TapeConfig {
            max_segment_bytes: 16 * 1024,
            retain_closed_segments: Some(1),
            archive_dir: Some(arch.clone()),
            blob_dir: None,
        };
        let writer = TapeWriter::open(&dir, config.clone()).expect("open");
        let live_rx = writer.subscribe(64);

        // Seq 0: permanent Began.
        let e0 = writer
            .append_durable(Record::Began {
                run_id: 10,
                monotonic_clock: crate::clock::MONOTONIC_CLOCK.to_owned(),
                binary_sha256: [3u8; 32],
            })
            .expect("began");
        // Seq 1: rolling market frame (will be pinned by Seq 3 OrderIntent!).
        let e1_pinned = writer
            .append_with_class(rolling_frame("pinned-quote", 4096), StorageClass::Rolling)
            .expect("rolling pinned");
        // Seq 2: rolling unpinned market frame (will rotate seg_00000000 and later be pruned).
        let e2_unpinned = writer
            .append_with_class(rolling_frame("ephemeral-0", 14_000), StorageClass::Rolling)
            .expect("rolling ephemeral 0");
        // Seq 3: permanent OrderIntent pinning Seq 1.
        let e3_intent = writer
            .append_durable_with_deps(
                Record::OrderIntent {
                    client_order_id: "ord-1".to_owned(),
                    origin: "kalshi".to_owned(),
                    account: "acct".to_owned(),
                    asset: "USD".to_owned(),
                    worst_debit: "10.00".to_owned(),
                    worst_loss: "10.00".to_owned(),
                    deadline_monotonic_ns: 999,
                    payload: b"{\"order\":1}".to_vec(),
                },
                &[e1_pinned.seq],
            )
            .expect("intent");
        // Seq 4 & 5: two more rolling segments forcing seg_00000000 to be archived & pruned!
        let _e4 = writer
            .append_with_class(rolling_frame("seg1-a", 18_000), StorageClass::Rolling)
            .expect("seg1");
        let _e5 = writer
            .append_with_class(rolling_frame("seg2-a", 18_000), StorageClass::Rolling)
            .expect("seg2");
        writer.close("done").expect("close");

        let mut live_envs = Vec::new();
        while let Ok(env) = live_rx.try_recv() {
            live_envs.push(env);
        }
        assert_eq!(live_envs.len(), 7); // 0..=6 (Stopped at 6)

        // seg_00000000 and seg_00000001 must have been pruned locally and archived cleanly.
        assert!(!dir.join("seg_00000000.zst").exists());
        assert!(arch.join("seg_00000000.zst").exists());

        // Local replay sees exact Seq order: 0 (ledger), 1 (promoted from pruned seg_0!),
        // skips 2 (receipted pruned), 3 (ledger), skips 4 (pruned seg_1), 5 (surviving seg_2),
        // 6 (Stopped on ledger).
        let mut local_reader = TapeReader::open(&dir).expect("local reader");
        let mut local_envs = Vec::new();
        while let Some(env) = local_reader.read_next().expect("local read") {
            local_envs.push(env);
        }
        let local_seqs: Vec<u64> = local_envs.iter().map(|e| e.seq.0).collect();
        assert_eq!(local_seqs, vec![0, 1, 3, 5, 6]);
        assert_eq!(local_envs[0], e0);
        assert_eq!(local_envs[1], e1_pinned);
        assert_eq!(local_envs[2], e3_intent);
        assert!(local_reader.retention_summary().pruned_segments >= 2);
        assert_eq!(local_reader.retention_summary().pruned_seq_count, 2); // seq 2 and seq 4

        // Archival replay rehydrates ALL 7 envelopes byte-identically to live_envs!
        let mut arch_reader = TapeReader::open_with_archive(&dir, &arch).expect("arch reader");
        let mut arch_envs = Vec::new();
        while let Some(env) = arch_reader.read_next().expect("arch read") {
            arch_envs.push(env);
        }
        assert_eq!(arch_envs, live_envs);
        assert_eq!(arch_envs[2], e2_unpinned);

        // Negative control 1: unreceipted deletion of surviving rolling segment MUST fail closed!
        let surviving = list_segments(&dir).expect("surviving");
        let (_, surviving_path) = surviving.last().expect("has surviving");
        fs::remove_file(surviving_path).expect("tamper delete");
        let mut tamper_reader = TapeReader::open(&dir).expect("tamper open");
        let mut hit_err = false;
        loop {
            match tamper_reader.read_next() {
                Ok(Some(_)) => {}
                Ok(None) => break,
                Err(_) => {
                    hit_err = true;
                    break;
                }
            }
        }
        assert!(
            hit_err,
            "unreceipted deletion of surviving rolling segment MUST fail closed"
        );

        let _ = fs::remove_dir_all(&dir);
        let _ = fs::remove_dir_all(&arch);
    }

    #[test]
    fn torn_tail_crash_recovery_repairs_both_stores_without_bricking_reader_or_reusing_seq() {
        let dir = fresh_dir("torn-tail");
        let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open");
        let e0 = writer
            .append_durable(Record::Began {
                run_id: 1,
                monotonic_clock: crate::clock::MONOTONIC_CLOCK.to_owned(),
                binary_sha256: [5u8; 32],
            })
            .expect("began");
        let e1 = writer
            .append_with_class(rolling_frame("tick-1", 128), StorageClass::Rolling)
            .expect("tick 1");
        let e2 = writer
            .append_durable(Record::Word {
                said: "go".to_owned(),
                at: "2026-12-10T00:00:00Z".to_owned(),
                given_in: "test".to_owned(),
                bound_asset: "USD".to_owned(),
                bound_loss: "25".to_owned(),
                acting: vec!["kalshi".to_owned()],
            })
            .expect("word");
        // Drop writer handles abruptly without close() (simulating SIGKILL / power loss), then
        // append garbage torn bytes to BOTH final ledger and final market segments!
        drop(writer);
        {
            let mut lf = OpenOptions::new()
                .append(true)
                .open(dir.join("ledger_00000000.zst"))
                .expect("open ledger");
            lf.write_all(&[0x28, 0xb5, 0x2f, 0xfd, 0xff, 0xde, 0xad, 0xbe])
                .expect("corrupt ledger tail");
        }
        {
            let mut mf = OpenOptions::new()
                .append(true)
                .open(dir.join("seg_00000000.zst"))
                .expect("open market");
            mf.write_all(&[0x28, 0xb5, 0x2f, 0xfd, 0x00, 0xaa, 0xbb])
                .expect("corrupt market tail");
        }

        // Reopen MUST atomically repair both torn tails and recover next_seq = 3 cleanly.
        let writer2 = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("reopen after crash");
        assert_eq!(writer2.next_seq(), Seq(3));
        let e3 = writer2
            .append_with_class(rolling_frame("tick-post-crash", 128), StorageClass::Rolling)
            .expect("post-crash tick");
        assert_eq!(e3.seq, Seq(3));
        writer2.close("clean after crash").expect("close2");

        // Fresh TapeReader MUST read all 5 records (0,1,2,3,4) cleanly with ZERO errors!
        let mut reader = TapeReader::open(&dir).expect("cold reader");
        let mut got = Vec::new();
        while let Some(env) = reader.read_next().expect("clean read after recovery") {
            got.push(env);
        }
        assert_eq!(got.len(), 5);
        assert_eq!(got[0], e0);
        assert_eq!(got[1], e1);
        assert_eq!(got[2], e2);
        assert_eq!(got[3], e3);
        assert_eq!(got[4].seq, Seq(4));

        // Every closed segment on disk must pass strict verify_closed_raw_segment!
        for (_, p) in list_ledger_segments(&dir).expect("list ledger") {
            let _ = verify_closed_raw_segment(&p, decode_body).expect("ledger clean-room valid");
        }
        for (_, p) in list_segments(&dir).expect("list market") {
            let _ = verify_closed_raw_segment(&p, decode_body).expect("market clean-room valid");
        }

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn append_batch_stamped_round_trips_mixed_classes_in_exact_order() {
        let dir = fresh_dir("batch-stamped");
        let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open");
        let t0 = crate::clock::now();
        let r0 = rolling_frame("perm-0", 1);
        let r1 = rolling_frame("roll-1", 2);
        let r2 = rolling_frame("roll-2", 3);
        let r3 = rolling_frame("perm-3", 4);
        let r4 = rolling_frame("roll-4", 5);
        let expected = [r0.clone(), r1.clone(), r2.clone(), r3.clone(), r4.clone()];
        let batch = vec![
            (t0, r0, StorageClass::Permanent),
            (t0, r1, StorageClass::Rolling),
            (t0, r2, StorageClass::Rolling),
            (t0, r3, StorageClass::Permanent),
            (t0, r4, StorageClass::Rolling),
        ];
        let written = writer.append_batch_stamped(batch).expect("batch write");
        assert_eq!(written, 5);
        assert_eq!(writer.next_seq(), Seq(5));
        writer.close("clean batch").expect("close");

        let mut reader = TapeReader::open(&dir).expect("reader");
        let mut got = Vec::new();
        while let Some(env) = reader.read_next().expect("read") {
            got.push(env);
        }
        assert_eq!(got.len(), 6); // 5 batch records + Ended
        for (idx, exp) in expected.iter().enumerate() {
            assert_eq!(got[idx].seq, Seq(u64::try_from(idx).expect("idx")));
            assert_eq!(got[idx].stamp, t0);
            assert_eq!(&got[idx].record, exp);
        }
        for (_, p) in list_ledger_segments(&dir).expect("list ledger") {
            let _ = verify_closed_raw_segment(&p, decode_body).expect("ledger clean-room valid");
        }
        for (_, p) in list_segments(&dir).expect("list market") {
            let _ = verify_closed_raw_segment(&p, decode_body).expect("market clean-room valid");
        }

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn open_with_rolling_limit_reads_entire_ledger_past_rolling_cap() {
        let dir = fresh_dir("rolling-limit");
        let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open");
        let t0 = crate::clock::now();
        let batch = vec![
            (t0, rolling_frame("perm-0", 1), StorageClass::Permanent),
            (t0, rolling_frame("roll-1", 1), StorageClass::Rolling),
            (t0, rolling_frame("roll-2", 1), StorageClass::Rolling),
            (t0, rolling_frame("roll-3", 1), StorageClass::Rolling),
            (t0, rolling_frame("roll-4", 1), StorageClass::Rolling),
            (
                t0,
                rolling_frame("perm-5-late-error", 1),
                StorageClass::Permanent,
            ),
        ];
        writer.append_batch_stamped(batch).expect("batch");
        writer.close("clean").expect("close");

        // Cap rolling frames at 2: MUST read seq 0 (perm), seq 1 & 2 (rolling), skip seq 3 & 4,
        // and STILL read seq 5 (late perm!) and seq 6 (Stopped).
        let mut reader = TapeReader::open_with_rolling_limit(&dir, 2).expect("open limit");
        let mut seqs = Vec::new();
        while let Some(env) = reader.read_next().expect("read") {
            seqs.push(env.seq.0);
        }
        assert_eq!(seqs, vec![0, 1, 2, 5, 6]);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn ledger_segment_sealed_receipts_enable_o1_reopen_and_reject_size_tampering() {
        let dir = fresh_dir("sealed-ledger-o1");
        let cfg = TapeConfig {
            max_segment_bytes: 256,
            retain_closed_segments: None,
            archive_dir: None,
            blob_dir: None,
        };
        let writer = TapeWriter::open(&dir, cfg.clone()).expect("open");
        for i in 0..8u64 {
            let payload = vec![b'A' + u8::try_from(i).expect("small"); 200];
            let _ = writer
                .append_with_class(
                    Record::Frame {
                        stream_id: 1,
                        origin: "kalshi".to_owned(),
                        channel: "rest/events_open".to_owned(),
                        account: String::new(),
                        direction: Direction::In,
                        kind: 200,
                        payload,
                    },
                    StorageClass::Permanent,
                )
                .expect("append ledger");
        }
        writer.close("sealed").expect("close");

        let ledgers = list_ledger_segments(&dir).expect("list ledgers");
        assert!(ledgers.len() >= 4, "expected multiple rotated ledger segments");

        // Reopen uses O(1) LedgerSegmentSealed receipts for all non-final sealed segments and
        // preserves exact next_seq = 9 (8 frames + 1 Stopped).
        let writer2 = TapeWriter::open(&dir, cfg.clone()).expect("o1 reopen");
        assert_eq!(writer2.next_seq(), Seq(9));
        writer2.close("sealed2").expect("close2");

        // Verify full TapeReader reads all 10 records cleanly.
        let mut reader = TapeReader::open(&dir).expect("reader");
        let mut count = 0u64;
        while let Some(env) = reader.read_next().expect("read") {
            assert_eq!(env.seq, Seq(count));
            count += 1;
        }
        assert_eq!(count, 10);

        // Adversarial control: mutating byte length of sealed non-final ledger_00000000.zst MUST
        // be rejected immediately by TapeWriter::open!
        {
            let mut f = OpenOptions::new()
                .append(true)
                .open(dir.join("ledger_00000000.zst"))
                .expect("open ledger 0");
            f.write_all(b"tamper").expect("append tamper");
        }
        let err = match TapeWriter::open(&dir, cfg) {
            Ok(_) => panic!("tampered sealed ledger must fail TapeWriter::open"),
            Err(e) => e,
        };
        assert_eq!(err.kind(), io::ErrorKind::InvalidData);

        let _ = fs::remove_dir_all(&dir);
    }
}
