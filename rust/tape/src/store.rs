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
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{mpsc, Arc, Mutex};
use std::thread;

use crate::blob::BlobStore;
use crate::clock::now;
use crate::record::{Envelope, Record, Seq};
use crate::retention::{
    decode_retention_body, encode_retention_body, RetentionRecord, RetentionState,
    SealedSegmentSummary, SeqRun, SeqRuns, StorageClass, StoreKind,
};
use crate::segment::{
    compact_segment_file, compact_segment_to_tmp, flush_process, is_segment_columnar,
    recover_envelopes_tail,
    recover_raw_segment_tail, sync_parent_dir, verify_closed_envelopes, SegmentReader,
    SegmentWriter, ZSTD_LEVEL_COMPACT, ZSTD_LEVEL_ROLLING,
};
use crate::sha256::hash_file;

// classified(measured_machine): measured segment rotation size balancing zstd compression and fsync latency
/// Default rotation threshold for permanent ledger segments (`64 MiB` uncompressed).
pub const DEFAULT_SEGMENT_BYTES: u64 = 64 * 1024 * 1024;
// classified(measured_machine): measured rolling segment cap keeping peak columnar compaction RSS under 1.5 GiB
/// Default rotation threshold for compacted rolling market-data segments (`512 MiB` uncompressed
/// ≈ 45s of live multi-venue traffic → ~19–22 MiB after `SACOL001` columnar compaction, keeping
/// background compaction peak RSS under ~1.5 GiB while preserving ~70% RFQ create→delete matching).
pub const DEFAULT_ROLLING_SEGMENT_BYTES: u64 = 512 * 1024 * 1024;

const RETENTION_FILE: &str = "retention.zst";
const STREAM_EPOCH_FILE: &str = ".stream_epoch";

/// Configuration for opening a [`TapeWriter`].
#[derive(Debug, Clone)]
pub struct TapeConfig {
    pub max_segment_bytes: u64,
    /// Optional separate rotation threshold for rolling `seg_*` segments (defaults to
    /// `max_segment_bytes` when `None`).
    pub rolling_segment_bytes: Option<u64>,
    /// When `true`, closed rolling `seg_*` segments are compacted asynchronously in the background
    /// into verified 100% bit-exact `SACOL001` columnar segments without blocking the hot path.
    pub compact_rolling: bool,
    /// Optional content-addressed blob directory for immutable governing documents (defaults to
    /// `<tape_dir>/blobs` when `None`).
    pub blob_dir: Option<PathBuf>,
}

impl TapeConfig {
    pub fn unbounded() -> Self {
        Self {
            max_segment_bytes: DEFAULT_SEGMENT_BYTES,
            rolling_segment_bytes: None,
            compact_rolling: false,
            blob_dir: None,
        }
    }

    pub fn with_blob_dir(mut self, blob_dir: PathBuf) -> Self {
        self.blob_dir = Some(blob_dir);
        self
    }

    pub fn with_rolling_compaction(mut self, rolling_segment_bytes: u64) -> Self {
        self.rolling_segment_bytes = Some(rolling_segment_bytes);
        self.compact_rolling = true;
        self
    }

    fn rolling_max_bytes(&self) -> u64 {
        match self.rolling_segment_bytes {
            Some(v) => v,
            None => self.max_segment_bytes,
        }
    }
}

fn market_segment_name(index: u64) -> String {
    format!("seg_{index:08}.zst")
}

fn ledger_segment_name(index: u64) -> String {
    format!("ledger_{index:08}.zst")
}

fn custody_segment_name(index: u64) -> String {
    format!("custody_{index:08}.zst")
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

/// Sorted list of `(segment_index, path)` for permanent custody segments (`custody_XXXXXXXX.zst`).
pub fn list_custody_segments(dir: &Path) -> io::Result<Vec<(u64, PathBuf)>> {
    list_prefixed_segments(dir, b"custody_")
}

/// Directory, inside the tape directory, where the recorder leaves one receipt per archived file.
pub const ARCHIVE_RECEIPTS: &str = "archive";

/// What the recorder states about one archived tape file: where the object is, and the exact
/// bytes it holds. The writer compares these with its own sealed receipt before it prunes.
struct ArchiveReceipt {
    uri: String,
    bytes: u64,
    sha256: [u8; 32],
}

fn malformed_receipt(file_name: &str) -> io::Error {
    io::Error::new(
        io::ErrorKind::InvalidData,
        format!("malformed archive receipt for {file_name}"),
    )
}

/// Read `archive/<file name>.receipt`: exactly the lines `uri=`, `bytes=`, `sha256=`, `md5=` and
/// `generation=`, in that order. No receipt is `None`; a receipt that is not this is an error.
fn read_archive_receipt(dir: &Path, file_name: &str) -> io::Result<Option<ArchiveReceipt>> {
    let path = dir.join(ARCHIVE_RECEIPTS).join(format!("{file_name}.receipt"));
    let text = match fs::read_to_string(&path) {
        Ok(text) => text,
        Err(err) if err.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(err) => return Err(err),
    };
    let mut lines = text.lines();
    let mut field = |name: &str| -> io::Result<String> {
        let line = lines.next().ok_or_else(|| malformed_receipt(file_name))?;
        match line.split_once('=') {
            Some((key, value)) if key == name && !value.is_empty() => Ok(value.to_owned()),
            Some(_) | None => Err(malformed_receipt(file_name)),
        }
    };
    let uri = field("uri")?;
    let bytes = field("bytes")?
        .parse::<u64>()
        .map_err(|_| malformed_receipt(file_name))?;
    let hex = field("sha256")?;
    field("md5")?;
    field("generation")?;
    if lines.next().is_some() || hex.len() != 64 || !hex.is_ascii() {
        return Err(malformed_receipt(file_name));
    }
    let digit = |b: u8| match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        _ => None,
    };
    let mut sha256 = [0u8; 32];
    let mut digits = hex.bytes().map(digit);
    for slot in &mut sha256 {
        match (digits.next().flatten(), digits.next().flatten()) {
            (Some(hi), Some(lo)) => *slot = hi * 16 + lo,
            (None, _) | (_, None) => return Err(malformed_receipt(file_name)),
        }
    }
    Ok(Some(ArchiveReceipt { uri, bytes, sha256 }))
}

/// Write `archive/<file name>.receipt` in the form [`read_archive_receipt`] reads, durably.
fn write_archive_receipt(
    dir: &Path,
    file_name: &str,
    uri: &str,
    bytes: u64,
    sha256: &[u8; 32],
) -> io::Result<()> {
    use std::io::Write as _;
    let receipts = dir.join(ARCHIVE_RECEIPTS);
    fs::create_dir_all(&receipts)?;
    let hex: String = sha256.iter().map(|b| format!("{b:02x}")).collect();
    let staged = receipts.join(format!("{file_name}.tmp"));
    let target = receipts.join(format!("{file_name}.receipt"));
    {
        let mut out = File::create(&staged)?;
        write!(
            out,
            "uri={uri}\nbytes={bytes}\nsha256={hex}\nmd5=local\ngeneration=local\n"
        )?;
        flush_process(&out)?;
    }
    fs::rename(&staged, &target)?;
    sync_parent_dir(&target)
}

fn has_byte_suffix(haystack: &[u8], suffix: &[u8]) -> bool {
    haystack.len() >= suffix.len() && &haystack[haystack.len() - suffix.len()..] == suffix
}

fn cleanup_stale_temp_files(dir: &Path) -> io::Result<()> {
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        if let Some(name) = entry.file_name().to_str() {
            let nb = name.as_bytes();
            if has_byte_suffix(nb, b".repaired.tmp")
                || has_byte_suffix(nb, b".archive.tmp")
                || has_byte_suffix(nb, b".compact.tmp")
            {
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
    next_custody_index: u64,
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
    let mut seen_prefix_ledgers: BTreeSet<u64> = BTreeSet::new();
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
        if let Some(sum) = retention.prefix_ledgers.get(idx) {
            let meta = fs::metadata(path)?;
            if !meta.is_file() || meta.len() != sum.file_bytes {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!(
                        "checkpointed permanent ledger_{idx:08}.zst size mismatch: expected {} bytes, found {}",
                        sum.file_bytes,
                        meta.len()
                    ),
                ));
            }
            seen_prefix_ledgers.insert(*idx);
            max_ledger_idx = Some(*idx);
            continue;
        }
        if let Some((_sha256, expected_bytes, sealed_runs)) = retention.sealed_ledgers.get(idx) {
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
            let mut prev_end: Option<u64> = None;
            for &run in sealed_runs {
                if let Some(pe) = prev_end {
                    if run.start <= pe {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            format!(
                                "overlapping seq_runs in sealed receipt for ledger_{idx:08}.zst"
                            ),
                        ));
                    }
                }
                if ledger_runs.intersects_run(run) {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!("duplicate ledger seq in sealed receipt for ledger_{idx:08}.zst"),
                    ));
                }
                ledger_runs.insert_run(run);
                prev_end = Some(run.end_inclusive);
            }
            max_ledger_idx = Some(*idx);
            continue;
        }
        let envs = if is_last {
            let recov = recover_envelopes_tail(path)?;
            if !recov.removed_empty {
                let f = File::open(path)?;
                flush_process(&f)?;
                max_ledger_idx = Some(*idx);
            }
            recov.items
        } else {
            max_ledger_idx = Some(*idx);
            verify_closed_envelopes(path)?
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

    if seen_prefix_ledgers.len() != retention.prefix_ledgers.len() {
        for &idx in retention.prefix_ledgers.keys() {
            if !seen_prefix_ledgers.contains(&idx) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("missing checkpointed permanent ledger_{idx:08}.zst on disk"),
                ));
            }
        }
    }

    // 3b. Verify/recover permanent custody_* segments (strict consecutive indices from 0).
    let custody_segs = list_custody_segments(dir)?;
    let mut custody_runs = SeqRuns::new();
    let mut max_custody_idx: Option<u64> = None;
    let custody_last_pos = custody_segs.len().checked_sub(1);
    for (pos, (idx, path)) in custody_segs.iter().enumerate() {
        if let Some(prev) = max_custody_idx {
            if *idx != prev + 1 {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!(
                        "missing permanent custody segment: expected custody_{:08}.zst, found custody_{idx:08}.zst",
                        prev + 1
                    ),
                ));
            }
        } else if *idx != 0 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!(
                    "permanent custody segments must begin at custody_00000000.zst, found custody_{idx:08}.zst"
                ),
            ));
        }
        let is_last = Some(pos) == custody_last_pos;
        if let Some((_sha256, expected_bytes, sealed_runs)) = retention.sealed_custodies.get(idx) {
            let meta = fs::metadata(path)?;
            if !meta.is_file() || meta.len() != *expected_bytes {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!(
                        "sealed permanent custody_{idx:08}.zst size mismatch: expected {} bytes, found {}",
                        expected_bytes,
                        meta.len()
                    ),
                ));
            }
            let mut prev_end: Option<u64> = None;
            for &run in sealed_runs {
                if let Some(pe) = prev_end {
                    if run.start <= pe {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            format!(
                                "overlapping seq_runs in sealed receipt for custody_{idx:08}.zst"
                            ),
                        ));
                    }
                }
                if custody_runs.intersects_run(run) {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!("duplicate custody seq in sealed receipt for custody_{idx:08}.zst"),
                    ));
                }
                custody_runs.insert_run(run);
                prev_end = Some(run.end_inclusive);
            }
            max_custody_idx = Some(*idx);
            continue;
        }
        let envs = if is_last {
            let recov = recover_envelopes_tail(path)?;
            if !recov.removed_empty {
                let f = File::open(path)?;
                flush_process(&f)?;
                max_custody_idx = Some(*idx);
            }
            recov.items
        } else {
            max_custody_idx = Some(*idx);
            verify_closed_envelopes(path)?
        };
        let mut prev_in_seg: Option<Seq> = None;
        for env in envs {
            if let Some(p) = prev_in_seg {
                if env.seq <= p {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!(
                            "non-monotonic custody seq {} after {} in {}",
                            env.seq.0,
                            p.0,
                            path.display()
                        ),
                    ));
                }
            }
            if custody_runs.contains(env.seq) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("duplicate custody seq {}", env.seq.0),
                ));
            }
            custody_runs.insert_seq(env.seq);
            prev_in_seg = Some(env.seq);
        }
    }

    // 4. Verify/recover surviving rolling seg_* segments.
    let market_segs = list_segments(dir)?;
    let mut market_runs = SeqRuns::new();
    let mut closed_market_runs: BTreeMap<u64, SeqRuns> = BTreeMap::new();
    let mut seen_prefix_markets: BTreeSet<u64> = BTreeSet::new();
    let mut max_market_idx: Option<u64> = retention.pruned_segments.iter().next_back().copied();
    let mut last_surviving_market_idx: Option<u64> = None;
    let mut market_tail_repaired: Option<(u64, Option<Seq>)> = None;
    let market_last_pos = market_segs.len().checked_sub(1);
    let has_dual_store = !ledger_segs.is_empty() || !custody_segs.is_empty() || retention_path.exists();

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
        if let Some(sum) = retention.prefix_markets.get(idx) {
            let meta = fs::metadata(path)?;
            if !meta.is_file() || meta.len() != sum.file_bytes {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!(
                        "checkpointed rolling seg_{idx:08}.zst size mismatch: expected {} bytes, found {}",
                        sum.file_bytes,
                        meta.len()
                    ),
                ));
            }
            seen_prefix_markets.insert(*idx);
            last_surviving_market_idx = Some(*idx);
            max_market_idx = Some(match max_market_idx {
                Some(m) => m.max(*idx),
                None => *idx,
            });
            continue;
        }
        if let Some((_sha256, expected_bytes, sealed_runs)) = retention.sealed_markets.get(idx) {
            let meta = fs::metadata(path)?;
            if !meta.is_file() || meta.len() != *expected_bytes {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!(
                        "sealed rolling seg_{idx:08}.zst size mismatch: expected {} bytes, found {}",
                        expected_bytes,
                        meta.len()
                    ),
                ));
            }
            let mut prev_end: Option<u64> = None;
            for &run in sealed_runs {
                if let Some(pe) = prev_end {
                    if run.start <= pe {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            format!("overlapping seq_runs in sealed receipt for seg_{idx:08}.zst"),
                        ));
                    }
                }
                if market_runs.intersects_run(run) {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!("duplicate market seq in sealed receipt for seg_{idx:08}.zst"),
                    ));
                }
                market_runs.insert_run(run);
                prev_end = Some(run.end_inclusive);
            }
            last_surviving_market_idx = Some(*idx);
            max_market_idx = Some(match max_market_idx {
                Some(m) => m.max(*idx),
                None => *idx,
            });
            continue;
        }
        let envs = if is_last {
            let recov = recover_envelopes_tail(path)?;
            let last_surviving_seq = recov.items.last().map(|e| e.seq);
            if recov.had_torn_tail {
                market_tail_repaired = Some((*idx, last_surviving_seq));
            }
            if !recov.removed_empty {
                let f = File::open(path)?;
                flush_process(&f)?;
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
            verify_closed_envelopes(path)?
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
            if market_runs.contains(env.seq) || ledger_runs.contains(env.seq) || custody_runs.contains(env.seq) {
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

    for &idx in retention.prefix_markets.keys() {
        if !retention.pruned_segments.contains(&idx) && !seen_prefix_markets.contains(&idx) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("missing checkpointed rolling seg_{idx:08}.zst on disk"),
            ));
        }
    }

    // 5. Verify disjointness between surviving post-prefix stores and pruned/torn/prefix runs.
    if let Some(prefix_end) = retention.verified_prefix_through {
        let prefix_run = SeqRun {
            start: 0,
            end_inclusive: prefix_end,
        };
        if ledger_runs.intersects_run(prefix_run)
            || custody_runs.intersects_run(prefix_run)
            || market_runs.intersects_run(prefix_run)
        {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "post-checkpoint tape segment overlaps verified prefix sequence range",
            ));
        }
    }
    if ledger_runs.intersects(&retention.pruned_runs)
        || ledger_runs.intersects(&retention.torn_runs)
        || custody_runs.intersects(&retention.pruned_runs)
        || custody_runs.intersects(&retention.torn_runs)
        || market_runs.intersects(&retention.pruned_runs)
        || market_runs.intersects(&retention.torn_runs)
    {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "surviving tape records overlap committed pruned/torn sequence runs",
        ));
    }

    // 6. Linear two-pointer disjoint merge across post-prefix custody, ledger, and market stores
    //    (plus the single `0..=prefix_end` checkpoint run), detecting ANY cross-store duplicate seq in O(n).
    let perm_covered = ledger_runs.merge_disjoint(&custody_runs).map_err(|dup| {
        io::Error::new(
            io::ErrorKind::InvalidData,
            format!("duplicate seq {} across ledger and custody stores", dup.0),
        )
    })?;
    let mut all_covered = perm_covered.merge_disjoint(&market_runs).map_err(|dup| {
        io::Error::new(
            io::ErrorKind::InvalidData,
            format!("duplicate seq {} across permanent and market stores", dup.0),
        )
    })?;
    if let Some(prefix_end) = retention.verified_prefix_through {
        all_covered.insert_run(SeqRun {
            start: 0,
            end_inclusive: prefix_end,
        });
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
                let any_pinned = retention.any_pinned_in_runs(&missing_runs);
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

    let next_custody_index = match max_custody_idx {
        Some(m) => m
            .checked_add(1)
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "custody index overflow"))?,
        None => 0,
    };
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
        next_custody_index,
        next_ledger_index,
        next_market_index,
        retention,
        closed_market_runs,
    })
}

struct CompactJob {
    segment_index: u64,
    path: PathBuf,
}

struct Inner {
    dir: PathBuf,
    config: TapeConfig,
    next_seq: Seq,
    /// Highest `Seq` for which EVERY sequence number `<= durable_watermark` across both rolling
    /// and permanent stores has been durably synced to disk (`None` if no durable record yet).
    durable_watermark: Option<Seq>,
    stream_id_base: u64,
    custody_segment_index: u64,
    ledger_segment_index: u64,
    market_segment_index: u64,
    custody_writer: Option<SegmentWriter>,
    ledger_writer: Option<SegmentWriter>,
    market_writer: Option<SegmentWriter>,
    retention_writer: Option<SegmentWriter>,
    open_custody_runs: SeqRuns,
    open_ledger_runs: SeqRuns,
    open_market_runs: SeqRuns,
    closed_market_runs: BTreeMap<u64, SeqRuns>,
    retention: RetentionState,
    compactor_tx: Option<mpsc::Sender<CompactJob>>,
    compactor_handle: Option<thread::JoinHandle<()>>,
    compactor_stop: Arc<AtomicBool>,
    needs_recovery: bool,
    closed: bool,
    lock: Option<DirLock>,
}

impl Inner {
    fn ensure_writable(&self) -> io::Result<()> {
        if self.closed {
            return Err(io::Error::new(
                io::ErrorKind::BrokenPipe,
                "tape writer is closed",
            ));
        }
        if self.needs_recovery {
            return Err(io::Error::other(
                "tape writer requires explicit recover() after uncertain write/sync",
            ));
        }
        Ok(())
    }
}

impl Drop for Inner {
    fn drop(&mut self) {
        self.compactor_stop.store(true, Ordering::Release);
        let _ = self.compactor_tx.take();
    }
}

/// Thread-safe append-only dual-store writer for a tape directory.
#[derive(Clone)]
pub struct TapeWriter {
    live: Option<Arc<crate::live::Hub>>,
    /// What makes this process's own durable records durable without the disk's thread
    /// ([`crate::custody`]); held by the writer that sequences live.
    custody: Option<Arc<Mutex<crate::custody::Custody>>>,
    custody_lane_active: Arc<AtomicBool>,
    inner: Arc<Mutex<Inner>>,
}

/// Atomically persist and advance the per-tape monotonic stream epoch so restarted capture
/// sessions over an existing tape directory NEVER reuse numerical `stream_id`s from prior runs.
///
/// - Fresh empty tape (`next_seq == Seq(0)` and no `.stream_epoch`): writes `0` → `stream_id` starts at `1`.
/// - Reopened tape (`next_seq > Seq(0)` or existing `.stream_epoch`): increments `prev + 1` (at least `1`
///   even if reopening a legacy tape that predates `.stream_epoch`) → `stream_id` starts at `(epoch << 32) | 1`.
fn advance_stream_epoch(dir: &Path, next_seq: Seq) -> io::Result<u32> {
    let path = dir.join(STREAM_EPOCH_FILE);
    let next_epoch: u32 = match fs::read_to_string(&path) {
        Ok(raw) => {
            let prev = raw.trim().parse::<u32>().map_err(|err| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("corrupt {STREAM_EPOCH_FILE}: {err}"),
                )
            })?;
            prev.checked_add(1).ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "stream epoch overflow")
            })?
        }
        Err(err) if err.kind() == io::ErrorKind::NotFound => {
            if next_seq.0 == 0 {
                0
            } else {
                1
            }
        }
        Err(err) => return Err(err),
    };
    let tmp = dir.join(format!("{STREAM_EPOCH_FILE}.tmp"));
    {
        use std::io::Write as _;
        let mut f = OpenOptions::new()
            .create(true)
            .write(true)
            .truncate(true)
            .open(&tmp)?;
        f.write_all(format!("{next_epoch}\n").as_bytes())?;
        flush_process(&f)?;
    }
    fs::rename(&tmp, &path)?;
    sync_parent_dir(&path)?;
    Ok(next_epoch)
}

impl TapeWriter {
    /// Open or create a tape directory, verifying all closed segments, atomically repairing any
    /// crash-torn final tails, reconciling interrupted prunes, and preserving strict sequence
    /// continuity across permanent `ledger_*` and rolling `seg_*` stores.
    pub fn open(dir: &Path, config: TapeConfig) -> io::Result<Self> {
        fs::create_dir_all(dir)?;
        let lock = DirLock::acquire(dir)?;
        let recov = scan_and_recover_dir(dir)?;
        let stream_epoch = advance_stream_epoch(dir, recov.next_seq)?;
        let stream_id_base = (u64::from(stream_epoch) << 32) | 1;
        let enable_compactor = config.compact_rolling;
        let compactor_stop = Arc::new(AtomicBool::new(false));
        let durable_watermark = if recov.next_seq.0 > 0 {
            Some(Seq(recov.next_seq.0 - 1))
        } else {
            None
        };
        let custody_lane_active = Arc::new(AtomicBool::new(recov.retention.custody_lane_since.is_some()));
        let inner = Arc::new(Mutex::new(Inner {
            dir: dir.to_path_buf(),
            config,
            next_seq: recov.next_seq,
            durable_watermark,
            stream_id_base,
            custody_segment_index: recov.next_custody_index,
            ledger_segment_index: recov.next_ledger_index,
            market_segment_index: recov.next_market_index,
            custody_writer: None,
            ledger_writer: None,
            market_writer: None,
            retention_writer: None,
            open_custody_runs: SeqRuns::new(),
            open_ledger_runs: SeqRuns::new(),
            open_market_runs: SeqRuns::new(),
            closed_market_runs: recov.closed_market_runs,
            retention: recov.retention,
            compactor_tx: None,
            compactor_handle: None,
            compactor_stop: Arc::clone(&compactor_stop),
            needs_recovery: false,
            closed: false,
            lock: Some(lock),
        }));
        if enable_compactor {
            // Every closed segment is compacted, in order. The queue holds only an index and a
            // path per segment, so nothing is ever dropped from it.
            let (tx, rx) = mpsc::channel::<CompactJob>();
            let weak_inner = Arc::downgrade(&inner);
            let stop_flag = Arc::clone(&compactor_stop);
            let jh = thread::Builder::new()
                .name("tape-compactor".to_owned())
                .spawn(move || {
                    while let Ok(job) = rx.recv() {
                        if stop_flag.load(Ordering::Acquire) {
                            break;
                        }
                        let (tmp_opt, outcome) =
                            match compact_segment_to_tmp(&job.path, ZSTD_LEVEL_COMPACT) {
                                Ok(res) => res,
                                Err(err) => {
                                    eprintln!(
                                        "tape-compactor: failed compacting {}: {err}",
                                        job.path.display()
                                    );
                                    continue;
                                }
                            };
                        let Some(tmp_path) = tmp_opt else {
                            continue;
                        };
                        let Some(arc) = weak_inner.upgrade() else {
                            let _ = fs::remove_file(&tmp_path);
                            break;
                        };
                        let mut guard = arc.lock().expect("tape mutex poisoned");
                        if guard.closed
                            || guard.retention.pruned_segments.contains(&job.segment_index)
                            || !job.path.exists()
                        {
                            let _ = fs::remove_file(&tmp_path);
                            continue;
                        }
                        if let Err(err) = fs::rename(&tmp_path, &job.path)
                            .and_then(|()| sync_parent_dir(&job.path))
                        {
                            eprintln!(
                                "tape-compactor: atomic swap failed for {}: {err}",
                                job.path.display()
                            );
                            let _ = fs::remove_file(&tmp_path);
                            continue;
                        }
                        let rec = RetentionRecord::MarketSegmentSealed {
                            segment_index: job.segment_index,
                            file_sha256: outcome.file_sha256,
                            file_bytes: outcome.compact_bytes,
                            seq_runs: outcome.seq_runs,
                        };
                        let dir = guard.dir.clone();
                        if let Err(err) =
                            append_retention_durable(&dir, &mut guard.retention_writer, &rec)
                                .and_then(|()| guard.retention.apply(rec))
                        {
                            eprintln!(
                                "tape-compactor: receipt commit failed for seg_{:08}.zst: {err}",
                                job.segment_index
                            );
                        }
                    }
                })?;
            // Segments a previous run closed and did not finish compacting are still row-form
            // on disk. They are this run's first compaction work.
            for (segment_index, path) in list_segments(dir)? {
                if !is_segment_columnar(&path)? {
                    let _ = tx.send(CompactJob {
                        segment_index,
                        path,
                    });
                }
            }
            let mut guard = inner.lock().expect("tape mutex poisoned");
            guard.compactor_tx = Some(tx);
            guard.compactor_handle = Some(jh);
        }
        let writer=Self { inner,live:None,custody:None,custody_lane_active };
        writer.take_custody(dir)?;
        Ok(writer)
    }

    /// Durably activate the dedicated `custody_XXXXXXXX.zst` lane from the current `next_seq`
    /// onward (idempotent across restarts: preserves the earliest activation cut). Once active,
    /// durable custody/control records (`Began`, `Stopped`, `Word`, `OrderIntent`, `OrderOutcome`,
    /// `EconomicDecision`, `Forecast`) and explicit `StorageClass::Custody` frames write into
    /// `custody_*.zst` so `TapeReader::open_at_custody` skips `ledger_*.zst` at and past that cut.
    pub fn activate_custody_lane(&self) -> io::Result<Seq> {
        let _front = self.ordered()?;
        let mut guard = self.inner.lock().expect("tape mutex poisoned");
        guard.ensure_writable()?;
        if let Some(since) = guard.retention.custody_lane_since {
            self.custody_lane_active.store(true, Ordering::Release);
            return Ok(since);
        }
        let since = guard.next_seq;
        let rec = RetentionRecord::CustodyLaneActivated { since_seq: since };
        let dir = guard.dir.clone();
        if let Err(err) = append_retention_durable(&dir, &mut guard.retention_writer, &rec) {
            guard.needs_recovery = true;
            let _ = guard.retention_writer.take();
            return Err(err);
        }
        guard.retention.apply(rec)?;
        self.custody_lane_active.store(true, Ordering::Release);
        Ok(since)
    }

    /// Default durable storage class: `StorageClass::Custody` once the custody lane is active,
    /// otherwise `StorageClass::Permanent`.
    pub fn default_durable_class(&self) -> StorageClass {
        if self.custody_lane_active.load(Ordering::Acquire) {
            StorageClass::Custody
        } else {
            StorageClass::Permanent
        }
    }

    /// Whoever opens a tape to write takes what its custody file holds first: a durable record
    /// whose caller was answered and which the disk's thread never reached is appended before
    /// anything else, and the file is emptied. The tape then holds every record that was ever
    /// reported durable, whichever way it is opened.
    fn take_custody(&self,dir:&Path)->io::Result<()>{
        let Some((mut custody,held))=crate::custody::Custody::held(dir)? else {return Ok(());};
        let next=self.next_seq();
        let class = self.default_durable_class();
        let mut taken=0u64;
        for env in held {
            if env.seq>=next {
                let actual=self.append_inner(env.record,class,true,&[],None)?;
                if env.seq>actual.seq {
                    let rec=RetentionRecord::CustodyRecovered {
                        tape_seq: actual.seq,
                        original_seq: env.seq,
                    };
                    let mut guard=self.inner.lock().expect("tape mutex poisoned");
                    append_retention_durable(dir,&mut guard.retention_writer,&rec)?;
                    guard.retention.apply(rec)?;
                }
                taken+=1;
            }
        }
        custody.clear()?;
        if taken>0 {
            eprintln!("tape: {taken} durable record(s) the tape had not received were taken from its custody file");
        }
        Ok(())
    }

    /// A single sequencer owns both the asynchronous archive and the live IPC stream.
    pub fn open_live(dir:&Path,config:TapeConfig)->io::Result<Self>{
        // `open` has taken whatever the custody file held, so it is empty here.
        let mut writer=Self::open(dir,config)?;
        let (custody,_)=crate::custody::Custody::open(dir)?;
        let hub=crate::live::Hub::start(dir,writer.clone())?;
        writer.live=Some(Arc::new(hub));
        writer.custody=Some(Arc::new(Mutex::new(custody)));
        Ok(writer)
    }
    /// Sequence one received record, and hand back its receipt as the tape holds it.
    pub fn ingest(&self,stamp:crate::clock::Stamp,record:Record,class:StorageClass)->io::Result<std::sync::Arc<Envelope>>{
        self.live.as_ref().ok_or_else(||io::Error::other("no live sequencer"))?.ingest(stamp,record,class)
    }
    /// Wake a recording client once if this live archive fails. A failure before
    /// registration is signalled synchronously. The caller only signals its
    /// consumers here. Reentering the sequencer from a failure would deadlock.
    pub fn on_live_failure(&self, wake: impl FnOnce() + Send + 'static) -> io::Result<()> {
        let live = self.live.as_ref().ok_or_else(|| io::Error::other("no live sequencer"))?;
        live.on_failure(wake);
        Ok(())
    }

    pub fn live_failed(&self)->bool{self.live.as_ref().is_some_and(|live|live.failed())}
    /// How far the disk is behind this writer's sequencer; `None` where no sequencer runs.
    pub fn archive_lag(&self)->Option<crate::live::ArchiveLag>{
        self.live.as_ref().map(|live|live.archive_lag())
    }
    /// One past the last record this process appended durably through this writer's sequencer
    /// (an intent, an outcome, the word, a recorded decision, a run's first and last record):
    /// `Seq(0)` before any. Read without a lock, so a caller on an order's path never waits on
    /// the disk's thread to learn it.
    pub fn committed_next(&self)->Seq{
        match &self.live{Some(live)=>live.committed_next(),None=>Seq(0)}
    }
    /// Every receipt this writer sequences from now on, in order, for a holder in this process,
    /// holding at most `window` of receipt weight the holder has not taken: past it the holder
    /// reads the tape instead ([`crate::live::Taken::Spilled`]).
    pub fn tap(&self, window: usize)->io::Result<crate::live::Tap>{
        self.live.as_ref().ok_or_else(||io::Error::other("no live sequencer"))?.tap(window)
    }
    fn ordered(&self)->io::Result<Option<std::sync::MutexGuard<'_,crate::live::Front>>>{
        let front=self.live.as_ref().map(|live|live.lock());
        if let Some(f)=&front {f.drain()?;}
        Ok(front)
    }

    /// Content-addressed blob store for immutable governing documents attached to this writer.
    pub fn blob_store(&self) -> BlobStore {
        let guard = self.inner.lock().expect("tape mutex poisoned");
        match &guard.config.blob_dir {
            Some(dir) => BlobStore::new(dir.clone()),
            None => BlobStore::for_tape_dir(&guard.dir),
        }
    }

    /// Explicitly recover after an uncertain write/flush/sync error by closing damaged handles,
    /// atomically repairing any torn tail on disk, and rotating to clean fresh segments so a
    /// sequence number can never be duplicated on disk.
    pub fn recover(&self) -> io::Result<Seq> {
        if self.live.is_some(){return Err(io::Error::other("live recovery requires a new sequencer epoch"));}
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
        let _ = guard.custody_writer.take();
        let _ = guard.ledger_writer.take();
        let _ = guard.market_writer.take();
        let _ = guard.retention_writer.take();
        let recov = scan_and_recover_dir(&guard.dir)?;
        guard.next_seq = recov.next_seq;
        guard.custody_segment_index = recov.next_custody_index;
        guard.ledger_segment_index = recov.next_ledger_index;
        guard.market_segment_index = recov.next_market_index;
        guard.open_custody_runs = SeqRuns::new();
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
    /// Monotonically unique initial `stream_id` seed for this writer session: `1` on a brand-new
    /// tape (`epoch == 0`), and `(epoch << 32) | 1` on every subsequent process restart over the
    /// same tape directory so `stream_id`s NEVER collide across restarts.
    pub fn stream_id_base(&self) -> u64 {
        self.inner.lock().expect("tape mutex poisoned").stream_id_base
    }

    pub fn dir(&self) -> PathBuf {
        let guard = self.inner.lock().expect("tape mutex poisoned");
        guard.dir.clone()
    }

    /// Append a durable record (routes to `StorageClass::Custody` once the custody lane is active,
    /// otherwise `StorageClass::Permanent`).
    pub fn append(&self, record: Record) -> io::Result<Envelope> {
        self.append_with_class(record, self.default_durable_class())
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
        if let Some(live)=&self.live {
            if matches!(record,Record::Frame{..}) {
                // Publish non-durable origin and governing frames through the
                // same ingress, not through a barrier under the sequencer lock.
                let env=live.ingest(now(),record,class)?;
                live.visible()?;
                return Ok(Arc::unwrap_or_clone(env));
            }
        }
        self.append_inner(record, class, false, &[], None)
    }

    /// Append in receipt sequence with one lock. Publish each contiguous run before
    /// touching the opposite store: even an ordinary zstd write may emit a full
    /// block, and rotation publishes the whole segment. A successful return makes
    /// the entire batch visible; durability still requires a separate WAL barrier.
    pub fn append_batch_stamped(
        &self,
        batch: Vec<(crate::clock::Stamp, Record, StorageClass)>,
    ) -> io::Result<usize> {
        if batch.is_empty() {
            return Ok(0);
        }
        if let Some(live)=&self.live {
            if batch.iter().any(|(_,r,_)|!matches!(r,Record::Frame{..})){return Err(io::Error::other("live control must use ordered append"));}
            let n=batch.len();
            for (stamp,row,class) in batch { live.ingest(stamp,row,class)?; }
            live.visible()?;
            return Ok(n);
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
        guard.ensure_writable()?;

        let max_segment_bytes = guard.config.max_segment_bytes;
        let rolling_max_bytes = guard.config.rolling_max_bytes();
        let count = batch.len();
        let mut rows = batch.into_iter().peekable();
        while let Some((stamp, record, class)) = rows.next() {
            let env = Envelope {
                seq: guard.next_seq,
                stamp,
                record,
            };
            let end_run = rows.peek().is_none_or(|next| next.2 != class);
            let (writer, limit) = match class {
                StorageClass::Custody => {
                    if guard.custody_writer.is_none() {
                        let path = guard
                            .dir
                            .join(custody_segment_name(guard.custody_segment_index));
                        guard.custody_writer = Some(SegmentWriter::create(&path)?);
                    }
                    (&mut guard.custody_writer, max_segment_bytes)
                }
                StorageClass::Permanent => {
                    if guard.ledger_writer.is_none() {
                        let path = guard
                            .dir
                            .join(ledger_segment_name(guard.ledger_segment_index));
                        guard.ledger_writer = Some(SegmentWriter::create(&path)?);
                    }
                    (&mut guard.ledger_writer, max_segment_bytes)
                }
                StorageClass::Rolling => {
                    if guard.market_writer.is_none() {
                        let path = guard
                            .dir
                            .join(market_segment_name(guard.market_segment_index));
                        guard.market_writer =
                            Some(SegmentWriter::create_with_level(&path, ZSTD_LEVEL_ROLLING)?);
                    }
                    (&mut guard.market_writer, rolling_max_bytes)
                }
            };
            let segment = writer.as_mut().expect("segment opened above");
            let rotate = match segment.append(&env).and_then(|_| {
                let full = segment.uncompressed_bytes() >= limit;
                if end_run && !full {
                    segment.flush()?;
                }
                Ok(full)
            }) {
                Ok(full) => full,
                Err(err) => {
                    writer.take();
                    guard.needs_recovery = true;
                    return Err(err);
                }
            };
            guard.next_seq = env.seq.next();
            match class {
                StorageClass::Custody => guard.open_custody_runs.insert_seq(env.seq),
                StorageClass::Permanent => guard.open_ledger_runs.insert_seq(env.seq),
                StorageClass::Rolling => guard.open_market_runs.insert_seq(env.seq),
            }
            if rotate {
                let result = match class {
                    StorageClass::Custody => Self::rotate_custody_locked(&mut guard),
                    StorageClass::Permanent => Self::rotate_ledger_locked(&mut guard),
                    StorageClass::Rolling => Self::rotate_market_locked(&mut guard),
                };
                if let Err(err) = result {
                    guard.needs_recovery = true;
                    let _ = guard.custody_writer.take();
                    let _ = guard.ledger_writer.take();
                    let _ = guard.market_writer.take();
                    return Err(err);
                }
            }
        }
        Ok(count)
    }

    /// Append a permanent record inside its own `xxHash64`-checksummed zstd frame with causal
    /// market-store barrier and `F_FULLFSYNC` before returning.
    pub fn append_durable(&self, record: Record) -> io::Result<Envelope> {
        self.append_inner(record, self.default_durable_class(), true, &[], None)
    }

    /// Append a durable permanent record while atomically pinning `evidence_seqs` so those
    /// evidence records can never be dropped by rolling retention without verbatim promotion.
    pub fn append_durable_with_deps(
        &self,
        record: Record,
        evidence_seqs: &[Seq],
    ) -> io::Result<Envelope> {
        self.append_inner(record, self.default_durable_class(), true, evidence_seqs, None)
    }

    /// Group-commit a batch of durable records in one custody WAL write + single `sync_data()`
    /// barrier when backed by a live custody file, preserving strict tape sequence order.
    pub fn append_batch_durable_with_deps(
        &self,
        items: Vec<(Record, Vec<Seq>)>,
    ) -> io::Result<Vec<Envelope>> {
        if items.is_empty() {
            return Ok(Vec::new());
        }
        let class = self.default_durable_class();
        if let (Some(live), Some(custody)) = (&self.live, &self.custody) {
            let mut file = custody.lock().expect("custody file poisoned");
            let mut envs = Vec::with_capacity(items.len());
            for (record, evidence_seqs) in items {
                envs.push(live.sequence_durable(record, class, evidence_seqs, None)?);
            }
            file.append_batch(&envs)?;
            let next_committed = envs
                .last()
                .expect("non-empty batch")
                .seq
                .next();
            drop(file);
            live.note_committed(next_committed);
            return Ok(envs.into_iter().map(Arc::unwrap_or_clone).collect());
        }
        let mut out = Vec::with_capacity(items.len());
        for (record, evidence_seqs) in items {
            out.push(self.append_inner(record, class, true, &evidence_seqs, None)?);
        }
        Ok(out)
    }

    /// Append a durable permanent record while atomically flushing & fsyncing the rolling market
    /// store and committing a compact `O(1)` [`RetentionRecord::EvidenceRangePin`] protecting the
    /// ENTIRE contiguous prefix `[prefix_start ..= env.seq - 1]` (inclusive of every intervening
    /// receipt up to physical append under the writer mutex lock).
    pub fn append_durable_with_prefix(
        &self,
        record: Record,
        prefix_start: Seq,
    ) -> io::Result<Envelope> {
        self.append_inner(
            record,
            self.default_durable_class(),
            true,
            &[],
            Some(prefix_start),
        )
    }

    /// Highest `Seq` durably committed across BOTH rolling and permanent stores (`None` until
    /// recovery or the first durable barrier commit succeeds).
    pub fn durable_contiguous_watermark(&self) -> Option<Seq> {
        let guard = self.inner.lock().expect("tape mutex poisoned");
        guard.durable_watermark
    }

    /// Durably pin `evidence_seqs` on behalf of `dependent_seq` so rolling retention promotes
    /// their exact original envelopes into `retention.zst` before any segment containing them
    /// can be unlinked.
    pub fn pin_evidence(&self, dependent_seq: Seq, evidence_seqs: &[Seq]) -> io::Result<()> {
        if evidence_seqs.is_empty() {
            return Ok(());
        }
        let mut guard = self.inner.lock().expect("tape mutex poisoned");
        guard.ensure_writable()?;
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
        prefix_start: Option<Seq>,
    ) -> io::Result<Envelope> {
        // A durable record of a live writer waits for its own bytes in the custody file, never
        // for the receipts sequenced before it to reach the disk: it is sequenced at once and
        // the disk's thread appends it durably in its place, with its pins.
        if durable {
            if let (Some(live),Some(custody))=(&self.live,&self.custody) {
                // The custody file is taken before the record is given its place, so its records
                // lie in the file in the tape's order whoever appends at once.
                let mut file=custody.lock().expect("custody file poisoned");
                let env=live.sequence_durable(record,class,evidence_seqs.to_vec(),prefix_start)?;
                file.append(&env)?;
                drop(file);
                live.note_committed(env.seq.next());
                return Ok(Arc::unwrap_or_clone(env));
            }
        }
        let mut front=self.ordered()?;
        let guard = self.inner.lock().expect("tape mutex poisoned");
        let env=Self::append_locked(guard, record, class, durable, evidence_seqs, prefix_start, None)?;
        if let Some(f)=&mut front {f.committed(&env)?;}
        if durable {
            if let Some(live)=&self.live {live.note_committed(env.seq.next());}
        }
        Ok(env)
    }

    /// The disk thread's durable append of a record the sequencer has already placed at
    /// `env.seq` and stamped: the same append, barrier and pins as any durable record, at the
    /// sequence number and stamp it was given. A pin the tape can no longer make (evidence
    /// pruned or torn away since) is said and the record is appended without it: the record's
    /// caller was answered long before, and the tape never loses the record itself.
    pub(crate) fn append_sequenced_durable(
        &self,
        env: Envelope,
        class: StorageClass,
        evidence_seqs: &[Seq],
        prefix_start: Option<Seq>,
    ) -> io::Result<()> {
        let Envelope { seq, stamp, record } = env;
        let guard = self.inner.lock().expect("tape mutex poisoned");
        if guard.next_seq != seq {
            return Err(io::Error::other("a durable record reached the disk out of its place"));
        }
        let pinned = Self::append_locked(guard, record.clone(), class, true, evidence_seqs, prefix_start, Some(stamp));
        let written = match pinned {
            Err(err) if err.kind() == io::ErrorKind::InvalidInput && !(evidence_seqs.is_empty() && prefix_start.is_none()) => {
                eprintln!("tape: the record at {} is appended without its evidence pins: {err}", seq.0);
                let guard = self.inner.lock().expect("tape mutex poisoned");
                Self::append_locked(guard, record, class, true, &[], None, Some(stamp))?
            }
            other => other?,
        };
        if written.seq == seq {
            Ok(())
        } else {
            Err(io::Error::other("a durable record was written out of its place"))
        }
    }

    fn append_locked(
        mut guard: std::sync::MutexGuard<'_, Inner>,
        record: Record,
        class: StorageClass,
        durable: bool,
        evidence_seqs: &[Seq],
        prefix_start: Option<Seq>,
        stamped: Option<crate::clock::Stamp>,
    ) -> io::Result<Envelope> {
        guard.ensure_writable()?;
        if !evidence_seqs.is_empty() {
            Self::validate_evidence_seqs(&guard, evidence_seqs)?;
        }
        let prefix_range: Option<(Seq, Seq)> = match prefix_start {
            Some(start) => {
                if start > guard.next_seq {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidInput,
                        format!(
                            "cannot pin future prefix_start {} (next_seq={})",
                            start.0, guard.next_seq.0
                        ),
                    ));
                }
                if start < guard.next_seq {
                    let end = Seq(guard.next_seq.0 - 1);
                    let run = SeqRun {
                        start: start.0,
                        end_inclusive: end.0,
                    };
                    if guard.retention.pruned_runs.intersects_run(run)
                        || guard.retention.torn_runs.intersects_run(run)
                    {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidInput,
                            format!(
                                "cannot pin prefix {}..={} containing already omitted sequence numbers",
                                start.0, end.0
                            ),
                        ));
                    }
                    Some((start, end))
                } else {
                    None
                }
            }
            None => None,
        };

        let env = Envelope {
            seq: guard.next_seq,
            stamp: match stamped {
                Some(stamp) => stamp,
                None => now(),
            },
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
            if let Some((start, end_inclusive)) = prefix_range {
                let pin_rec = RetentionRecord::EvidenceRangePin {
                    dependent_seq: env.seq,
                    start,
                    end_inclusive,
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
        let rolling_max_bytes = guard.config.rolling_max_bytes();
        let write_res: io::Result<bool> = match class {
            StorageClass::Custody => {
                if guard.custody_writer.is_none() {
                    let path = guard
                        .dir
                        .join(custody_segment_name(guard.custody_segment_index));
                    guard.custody_writer = Some(SegmentWriter::create(&path)?);
                }
                let writer = guard.custody_writer.as_mut().ok_or_else(|| {
                    io::Error::new(io::ErrorKind::BrokenPipe, "no open custody segment")
                })?;
                let res: io::Result<()> = if durable {
                    writer.append_durable_frame(&env).map(|_| ())
                } else {
                    writer.append(&env).and_then(|_| writer.flush())
                };
                res.map(|()| writer.uncompressed_bytes() >= max_segment_bytes)
            }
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
                res.map(|()| writer.uncompressed_bytes() >= rolling_max_bytes)
            }
        };

        let should_rotate = match write_res {
            Ok(rot) => rot,
            Err(err) => {
                guard.needs_recovery = true;
                match class {
                    StorageClass::Custody => {
                        let _ = guard.custody_writer.take();
                    }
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
        if durable {
            guard.durable_watermark = Some(env.seq);
        }
        match class {
            StorageClass::Custody => guard.open_custody_runs.insert_seq(env.seq),
            StorageClass::Permanent => guard.open_ledger_runs.insert_seq(env.seq),
            StorageClass::Rolling => guard.open_market_runs.insert_seq(env.seq),
        }

        if should_rotate {
            let rot_res = match class {
                StorageClass::Custody => Self::rotate_custody_locked(&mut guard),
                StorageClass::Permanent => Self::rotate_ledger_locked(&mut guard),
                StorageClass::Rolling => Self::rotate_market_locked(&mut guard),
            };
            if let Err(err) = rot_res {
                guard.needs_recovery = true;
                let _ = guard.custody_writer.take();
                let _ = guard.ledger_writer.take();
                let _ = guard.market_writer.take();
                return Err(err);
            }
        }

        Ok(env)
    }

    fn seal_custody_receipt_locked(guard: &mut Inner, closed_idx: u64, (file_sha256, file_bytes): ([u8;32],u64)) -> io::Result<()> {
        let finished_runs = std::mem::take(&mut guard.open_custody_runs);
        if finished_runs.is_empty() {
            return Ok(());
        }

        let rec = RetentionRecord::CustodySegmentSealed {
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

    fn rotate_custody_locked(guard: &mut Inner) -> io::Result<()> {
        let closed_idx = guard.custody_segment_index;
        if let Some(writer) = guard.custody_writer.take() {
            Self::seal_custody_receipt_locked(guard, closed_idx, writer.finish_receipt()?)?;
        }
        guard.custody_segment_index = guard
            .custody_segment_index
            .checked_add(1)
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "custody index overflow"))?;
        Ok(())
    }

    fn seal_ledger_receipt_locked(guard: &mut Inner, closed_idx: u64, (file_sha256, file_bytes): ([u8;32],u64)) -> io::Result<()> {
        let finished_runs = std::mem::take(&mut guard.open_ledger_runs);
        if finished_runs.is_empty() {
            return Ok(());
        }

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
            Self::seal_ledger_receipt_locked(guard, closed_idx, writer.finish_receipt()?)?;
        }
        guard.ledger_segment_index = guard
            .ledger_segment_index
            .checked_add(1)
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "ledger index overflow"))?;
        Ok(())
    }

    fn seal_market_receipt_locked(
        guard: &mut Inner,
        closed_idx: u64,
        finished_runs: &SeqRuns,
        (file_sha256, file_bytes): ([u8;32],u64),
    ) -> io::Result<()> {
        if finished_runs.is_empty() {
            return Ok(());
        }

        let rec = RetentionRecord::MarketSegmentSealed {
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

    fn rotate_market_locked(guard: &mut Inner) -> io::Result<()> {
        let closed_idx = guard.market_segment_index;
        let closed_path = guard.dir.join(market_segment_name(closed_idx));
        let receipt = guard.market_writer.take().map(SegmentWriter::finish_receipt).transpose()?;
        let finished_runs = std::mem::take(&mut guard.open_market_runs);
        if let Some(digest) = receipt {
            Self::seal_market_receipt_locked(guard, closed_idx, &finished_runs, digest)?;
            guard.closed_market_runs.insert(closed_idx, finished_runs);
        }
        guard.market_segment_index = guard
            .market_segment_index
            .checked_add(1)
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "market index overflow"))?;

        if receipt.is_some() && !guard.retention.pruned_segments.contains(&closed_idx) {
            if let Some(ref tx) = guard.compactor_tx {
                let _ = tx.send(CompactJob {
                    segment_index: closed_idx,
                    path: closed_path,
                });
            }
        }
        Ok(())
    }

    fn segment_intersects_range_pins(guard: &Inner, seg_idx: u64) -> bool {
        if guard.retention.pinned_ranges.is_empty() {
            return false;
        }
        if let Some(runs) = guard.closed_market_runs.get(&seg_idx) {
            return guard.retention.pinned_ranges.intersects(runs);
        }
        if let Some((_, _, sealed_runs)) = guard.retention.sealed_markets.get(&seg_idx) {
            return sealed_runs
                .iter()
                .any(|&r| guard.retention.pinned_ranges.intersects_run(r));
        }
        if let Some(sum) = guard.retention.prefix_markets.get(&seg_idx) {
            return guard.retention.pinned_ranges.intersects_run(SeqRun {
                start: sum.min_seq,
                end_inclusive: sum.max_seq,
            });
        }
        false
    }

    /// The recorder for an archive that is a local directory: copy every closed market segment
    /// that has no receipt for its sealed bytes into `archive_dir`, check the copy, and leave
    /// its receipt. Returns the indices archived. Copies run without the tape lock; a segment
    /// compacted while it was being copied gets a receipt for bytes the writer no longer seals,
    /// which frees nothing, and is archived again on the next call.
    pub fn archive_closed_to(&self, archive_dir: &Path) -> io::Result<Vec<u64>> {
        let (dir, candidates) = {
            let guard = self.inner.lock().expect("tape mutex poisoned");
            let open = guard.market_segment_index;
            let mut candidates = Vec::new();
            for (idx, path) in list_segments(&guard.dir)? {
                if idx >= open || guard.retention.pruned_segments.contains(&idx) {
                    continue;
                }
                let sealed = match guard.retention.sealed_markets.get(&idx) {
                    Some((sha, bytes, _)) => Some((*sha, *bytes)),
                    None => guard
                        .retention
                        .prefix_markets
                        .get(&idx)
                        .map(|s| (s.file_sha256, s.file_bytes)),
                };
                let receipted = read_archive_receipt(&guard.dir, &market_segment_name(idx))?
                    .map(|r| (r.sha256, r.bytes));
                if sealed.is_some() && sealed != receipted {
                    candidates.push((idx, path));
                }
            }
            (guard.dir.clone(), candidates)
        };
        fs::create_dir_all(archive_dir)?;
        let mut archived = Vec::new();
        for (idx, path) in candidates {
            let file_name = market_segment_name(idx);
            let staged = archive_dir.join(format!("{file_name}.archive.tmp"));
            let dest = archive_dir.join(&file_name);
            match fs::copy(&path, &staged) {
                Ok(_) => {}
                // Pruned on an earlier receipt between the listing and the copy.
                Err(err) if err.kind() == io::ErrorKind::NotFound => continue,
                Err(err) => return Err(err),
            }
            flush_process(&File::open(&staged)?)?;
            let (sha256, bytes) = hash_file(&staged)?;
            fs::rename(&staged, &dest)?;
            sync_parent_dir(&dest)?;
            let uri = format!("file://{}", dest.display());
            write_archive_receipt(&dir, &file_name, &uri, bytes, &sha256)?;
            archived.push(idx);
        }
        Ok(archived)
    }

    /// Remove every closed market segment that the recorder has archived and no local reader
    /// still needs, and return their indices.
    ///
    /// A segment goes only when all three hold: its `archive/<file>.receipt` names exactly the
    /// bytes this writer sealed (same SHA-256, same length), every sequence number in it is
    /// below `below` (the cut every local reader has passed), and no evidence pin covers it as a
    /// range. Individually pinned records are first copied into `retention.zst`. The durable
    /// `SegmentPruned` receipt, carrying the archive's address, is written before the unlink.
    pub fn prune_archived(&self, below: Seq) -> io::Result<Vec<u64>> {
        let mut guard = self.inner.lock().expect("tape mutex poisoned");
        guard.ensure_writable()?;
        let open = guard.market_segment_index;
        let mut pruned = Vec::new();
        for (idx, path) in list_segments(&guard.dir)? {
            if idx >= open || guard.retention.pruned_segments.contains(&idx) {
                continue;
            }
            let sealed = match guard.retention.sealed_markets.get(&idx) {
                Some((sha, bytes, runs)) => runs.iter().map(|r| r.end_inclusive).max().map(|max| (*sha, *bytes, max)),
                None => guard
                    .retention
                    .prefix_markets
                    .get(&idx)
                    .map(|s| (s.file_sha256, s.file_bytes, s.max_seq)),
            };
            let Some((file_sha256, file_bytes, max_seq)) = sealed else {
                continue;
            };
            if max_seq >= below.0 {
                continue;
            }
            let Some(receipt) = read_archive_receipt(&guard.dir, &market_segment_name(idx))? else {
                continue;
            };
            if receipt.sha256 != file_sha256 || receipt.bytes != file_bytes {
                // The recorder archived other bytes under this name (the row form, before
                // compaction). It archives the sealed bytes next; until then the file stays.
                continue;
            }
            if Self::promote_and_prune_locked(
                &mut guard,
                idx,
                &path,
                (file_sha256, file_bytes),
                receipt.uri,
            )? {
                pruned.push(idx);
            }
        }
        Ok(pruned)
    }

    fn promote_and_prune_locked(
        guard: &mut Inner,
        seg_idx: u64,
        seg_path: &Path,
        (file_sha256, file_bytes): ([u8; 32], u64),
        archived_uri: String,
    ) -> io::Result<bool> {
        if Self::segment_intersects_range_pins(guard, seg_idx) {
            return Ok(false);
        }

        // 2. Promote any sparse individual `EvidencePin` envelopes verbatim into retention.zst
        //    before unlinking; if an uncached legacy segment turns out to intersect a compact
        //    `EvidenceRangePin`, keep the segment intact on disk without bloating retention.zst.
        let cached_runs: Option<SeqRuns> = guard
            .closed_market_runs
            .get(&seg_idx)
            .cloned()
            .or_else(|| {
                guard
                    .retention
                    .sealed_markets
                    .get(&seg_idx)
                    .map(|(_, _, runs)| SeqRuns::from_runs(runs))
            });
        let needs_scan_for_pins = match &cached_runs {
            Some(runs) => guard.retention.any_pinned_in_runs(runs),
            None => !guard.retention.pinned_seqs.is_empty()
                || !guard.retention.pinned_ranges.is_empty(),
        };

        let dir = guard.dir.clone();
        let unpinned_runs = if needs_scan_for_pins {
            let envs = verify_closed_envelopes(seg_path)?;
            if !guard.retention.pinned_ranges.is_empty()
                && envs
                    .iter()
                    .any(|e| guard.retention.pinned_ranges.contains(e.seq))
            {
                let mut runs = SeqRuns::new();
                for env in &envs {
                    runs.insert_seq(env.seq);
                }
                guard.closed_market_runs.insert(seg_idx, runs);
                return Ok(false);
            }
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
                Some(runs) => runs,
                None => {
                    let envs = verify_closed_envelopes(seg_path)?;
                    let mut unpinned = SeqRuns::new();
                    for env in envs {
                        unpinned.insert_seq(env.seq);
                    }
                    unpinned
                }
            }
        };

        // 3. Commit durable SegmentPruned receipt BEFORE unlinking local segment.
        let pruned_rec = RetentionRecord::SegmentPruned {
            segment_index: seg_idx,
            file_sha256,
            file_bytes,
            archived_uri: Some(archived_uri),
            seq_runs: unpinned_runs.to_vec(),
        };
        append_retention_durable(&dir, &mut guard.retention_writer, &pruned_rec)?;
        guard.retention.apply(pruned_rec)?;
        guard.closed_market_runs.remove(&seg_idx);

        // 4. Unlink local rolling segment and sync parent directory.
        fs::remove_file(seg_path)?;
        sync_parent_dir(seg_path)?;
        Ok(true)
    }

    /// Flush buffered zstd blocks on both open stores so external readers see the latest append.
    pub fn flush(&self) -> io::Result<()> {
        let _front=self.ordered()?;
        let mut guard = self.inner.lock().expect("tape mutex poisoned");
        if let Some(writer) = guard.custody_writer.as_mut() {
            writer.flush()?;
        }
        if let Some(writer) = guard.ledger_writer.as_mut() {
            writer.flush()?;
        }
        if let Some(writer) = guard.market_writer.as_mut() {
            writer.flush()?;
        }
        Ok(())
    }

    /// Exclusive end of the published live prefix, sampled under the append lock.
    /// A reader still has to verify continuity through this cut. Visibility does
    /// not imply durability or coverage of records removed by retention.
    pub fn published_cut(&self) -> io::Result<Seq> {
        if let Some(live)=&self.live{return live.visible();}
        let guard = self.inner.lock().expect("tape mutex poisoned");
        guard.ensure_writable()?;
        Ok(guard.next_seq)
    }

    /// Next sequence number to be assigned.
    pub fn next_seq(&self) -> Seq {
        if let Some(live)=&self.live{return live.next_seq();}
        let guard = self.inner.lock().expect("tape mutex poisoned");
        guard.next_seq
    }

    /// Highest active segment index across all stores.
    pub fn segment_index(&self) -> u64 {
        let guard = self.inner.lock().expect("tape mutex poisoned");
        guard
            .market_segment_index
            .max(guard.ledger_segment_index)
            .max(guard.custody_segment_index)
    }

    /// Active permanent custody segment index.
    pub fn custody_segment_index(&self) -> u64 {
        let guard = self.inner.lock().expect("tape mutex poisoned");
        guard.custody_segment_index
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

    /// Append a permanent durable `Stopped` record, seal both active zstd segments cleanly, wait
    /// for any single in-flight background compaction to finish safely, and release the tape lock.
    pub fn close(&self, reason: impl Into<String>) -> io::Result<Seq> {
        let mut front=self.ordered()?;
        let (tx, jh) = {
            let mut guard = self.inner.lock().expect("tape mutex poisoned");
            if guard.closed {
                return Ok(guard.next_seq);
            }
            guard.compactor_stop.store(true, Ordering::Release);
            (guard.compactor_tx.take(), guard.compactor_handle.take())
        };
        drop(tx);
        if let Some(handle) = jh {
            let _ = handle.join();
        }

        let mut guard = self.inner.lock().expect("tape mutex poisoned");
        if guard.closed {
            return Ok(guard.next_seq);
        }
        if guard.needs_recovery {
            Self::recover_locked(&mut guard)?;
        }
        if let Some(mw) = guard.market_writer.take() {
            let closed_idx = guard.market_segment_index;
            let receipt = mw.finish_receipt()?;
            let finished_runs = std::mem::take(&mut guard.open_market_runs);
            if !finished_runs.is_empty() {
                Self::seal_market_receipt_locked(&mut guard, closed_idx, &finished_runs, receipt)?;
                guard.closed_market_runs.insert(closed_idx, finished_runs);
            }
        }
        let env = Envelope {
            seq: guard.next_seq,
            stamp: now(),
            record: Record::Stopped {
                reason: reason.into(),
            },
        };
        if guard.retention.custody_lane_since.is_some() {
            if let Some(lw) = guard.ledger_writer.take() {
                let closed_idx = guard.ledger_segment_index;
                let receipt = lw.finish_receipt()?;
                Self::seal_ledger_receipt_locked(&mut guard, closed_idx, receipt)?;
            }
            if guard.custody_writer.is_none() {
                let path = guard
                    .dir
                    .join(custody_segment_name(guard.custody_segment_index));
                guard.custody_writer = Some(SegmentWriter::create(&path)?);
            }
            if let Some(mut cw) = guard.custody_writer.take() {
                let closed_idx = guard.custody_segment_index;
                cw.append(&env)?;
                let receipt = cw.finish_receipt()?;
                guard.next_seq = env.seq.next();
                guard.durable_watermark = Some(env.seq);
                guard.open_custody_runs.insert_seq(env.seq);
                Self::seal_custody_receipt_locked(&mut guard, closed_idx, receipt)?;
            }
        } else {
            if let Some(cw) = guard.custody_writer.take() {
                let closed_idx = guard.custody_segment_index;
                let receipt = cw.finish_receipt()?;
                Self::seal_custody_receipt_locked(&mut guard, closed_idx, receipt)?;
            }
            if guard.ledger_writer.is_none() {
                let path = guard
                    .dir
                    .join(ledger_segment_name(guard.ledger_segment_index));
                guard.ledger_writer = Some(SegmentWriter::create(&path)?);
            }
            if let Some(mut lw) = guard.ledger_writer.take() {
                let closed_idx = guard.ledger_segment_index;
                lw.append(&env)?;
                let receipt = lw.finish_receipt()?;
                guard.next_seq = env.seq.next();
                guard.durable_watermark = Some(env.seq);
                guard.open_ledger_runs.insert_seq(env.seq);
                Self::seal_ledger_receipt_locked(&mut guard, closed_idx, receipt)?;
            }
        }
        if let Some(rw) = guard.retention_writer.take() {
            rw.finish()?;
        }
        guard.closed = true;
        if let Some(f)=&mut front { f.committed(&env)?; f.finish(); }
        guard.lock = None;
        Ok(env.seq)
    }
}

/// Summary of losslessly compacting `retention.zst` (deduplicating superseded pre-compaction
/// sealed receipts and rewriting historical V1 receipts into compact V2 delta-varint form).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RetentionCompactionSummary {
    pub orig_bytes: u64,
    pub compact_bytes: u64,
    pub records_before: usize,
    pub records_after: usize,
}

/// Losslessly compact `retention.zst` in a closed tape directory under `DirLock`:
/// - Replays every existing record into `orig_state: RetentionState`,
/// - Emits a minimal V2 delta-varint manifest preserving all pins, range pins, promoted envelopes,
///   pruned/torn receipts, and the latest sealed receipt per segment,
/// - Re-decodes the temporary file and verifies **`check_state == orig_state`** bit-for-bit before
///   `F_FULLFSYNC` + atomic rename over `retention.zst`.
pub fn compact_retention_manifest(dir: &Path) -> io::Result<RetentionCompactionSummary> {
    let _lock = DirLock::acquire(dir)?;
    let path = dir.join(RETENTION_FILE);
    if !path.exists() {
        return Ok(RetentionCompactionSummary::default());
    }
    let orig_bytes = fs::metadata(&path)?.len();
    let recov = recover_raw_segment_tail(&path, decode_retention_body)?;
    let records_before = recov.items.len();

    let mut orig_state = RetentionState::default();
    let mut kept_non_sealed: Vec<RetentionRecord> = Vec::new();
    for rec in recov.items {
        orig_state.apply(rec.clone())?;
        match rec {
            RetentionRecord::LedgerSegmentSealed { .. }
            | RetentionRecord::MarketSegmentSealed { .. }
            | RetentionRecord::CustodySegmentSealed { .. }
            | RetentionRecord::VerifiedPrefix { .. } => {}
            other @ (RetentionRecord::EvidencePin { .. }
            | RetentionRecord::EvidenceRangePin { .. }
            | RetentionRecord::PromotedEnvelope(_)
            | RetentionRecord::SegmentPruned { .. }
            | RetentionRecord::TornTailDropped { .. }
            | RetentionRecord::CustodyRecovered { .. }
            | RetentionRecord::CustodyLaneActivated { .. }) => kept_non_sealed.push(other),
        }
    }

    // Detect if an existing `VerifiedPrefix` was straddled by any later sealed segment; if so,
    // drop the stale summary so every affected segment is re-verified directly from disk below.
    if let Some(prev_end) = orig_state.verified_prefix_through {
        let prev_run = SeqRun {
            start: 0,
            end_inclusive: prev_end,
        };
        let straddled = orig_state
            .sealed_ledgers
            .iter()
            .filter(|(idx, _)| !orig_state.prefix_ledgers.contains_key(idx))
            .flat_map(|(_, (_, _, runs))| runs.iter())
            .chain(
                orig_state
                    .sealed_markets
                    .iter()
                    .filter(|(idx, _)| {
                        !orig_state.pruned_segments.contains(idx)
                            && !orig_state.prefix_markets.contains_key(idx)
                    })
                    .flat_map(|(_, (_, _, runs))| runs.iter()),
            )
            .chain(
                orig_state
                    .sealed_custodies
                    .iter()
                    .flat_map(|(_, (_, _, runs))| runs.iter()),
            )
            .any(|r| r.start <= prev_run.end_inclusive);
        if straddled {
            orig_state.verified_prefix_through = None;
            orig_state.prefix_ledgers.clear();
            orig_state.prefix_markets.clear();
        }
    }

    // Backfill exact receipts for any closed unsealed segments on disk so 100% of historical
    // segments participate in the contiguous `VerifiedPrefix` checkpoint.
    let ledger_segs_on_disk = list_ledger_segments(dir)?;
    let ledger_last_pos = ledger_segs_on_disk.len().checked_sub(1);
    for (pos, (idx, seg_path)) in ledger_segs_on_disk.iter().enumerate() {
        if orig_state.prefix_ledgers.contains_key(idx)
            || orig_state.sealed_ledgers.contains_key(idx)
        {
            continue;
        }
        let envs = if Some(pos) == ledger_last_pos {
            let r = recover_envelopes_tail(seg_path)?;
            if r.removed_empty {
                continue;
            }
            r.items
        } else {
            verify_closed_envelopes(seg_path)?
        };
        let mut runs = SeqRuns::new();
        for env in &envs {
            runs.insert_seq(env.seq);
        }
        if !runs.is_empty() {
            let (sha, bytes) = hash_file(seg_path)?;
            orig_state
                .sealed_ledgers
                .insert(*idx, (sha, bytes, runs.to_vec()));
        }
    }
    let custody_segs_on_disk = list_custody_segments(dir)?;
    let custody_last_pos = custody_segs_on_disk.len().checked_sub(1);
    for (pos, (idx, seg_path)) in custody_segs_on_disk.iter().enumerate() {
        if orig_state.sealed_custodies.contains_key(idx) {
            continue;
        }
        let envs = if Some(pos) == custody_last_pos {
            let r = recover_envelopes_tail(seg_path)?;
            if r.removed_empty {
                continue;
            }
            r.items
        } else {
            verify_closed_envelopes(seg_path)?
        };
        let mut runs = SeqRuns::new();
        for env in &envs {
            runs.insert_seq(env.seq);
        }
        if !runs.is_empty() {
            let (sha, bytes) = hash_file(seg_path)?;
            orig_state
                .sealed_custodies
                .insert(*idx, (sha, bytes, runs.to_vec()));
        }
    }
    let market_segs_on_disk = list_segments(dir)?;
    let market_last_pos = market_segs_on_disk.len().checked_sub(1);
    for (pos, (idx, seg_path)) in market_segs_on_disk.iter().enumerate() {
        if orig_state.pruned_segments.contains(idx)
            || orig_state.prefix_markets.contains_key(idx)
            || orig_state.sealed_markets.contains_key(idx)
        {
            continue;
        }
        let envs = if Some(pos) == market_last_pos {
            let r = recover_envelopes_tail(seg_path)?;
            if r.removed_empty {
                continue;
            }
            r.items
        } else {
            verify_closed_envelopes(seg_path)?
        };
        let mut runs = SeqRuns::new();
        for env in &envs {
            runs.insert_seq(env.seq);
        }
        if !runs.is_empty() {
            let (sha, bytes) = hash_file(seg_path)?;
            orig_state
                .sealed_markets
                .insert(*idx, (sha, bytes, runs.to_vec()));
        }
    }

    // Compute the exact maximal verified contiguous prefix `[0..=covered_through_seq]` across all
    // sealed segments (checking zero duplicates and exact on-disk file lengths) so millions of
    // interleaved micro-runs collapse into one O(segments) `VerifiedPrefix` checkpoint.
    let mut post_ledger_runs = SeqRuns::new();
    let mut post_market_runs = SeqRuns::new();
    for (&idx, (_sha, expected_bytes, runs)) in &orig_state.sealed_ledgers {
        if orig_state.prefix_ledgers.contains_key(&idx) {
            continue;
        }
        let seg_path = dir.join(ledger_segment_name(idx));
        let meta = fs::metadata(&seg_path)?;
        if !meta.is_file() || meta.len() != *expected_bytes {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("cannot compact manifest: ledger_{idx:08}.zst size mismatch on disk"),
            ));
        }
        for &run in runs {
            if post_ledger_runs.intersects_run(run) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("duplicate seq in sealed ledger_{idx:08}.zst during compaction"),
                ));
            }
            post_ledger_runs.insert_run(run);
        }
    }
    for (&idx, (_sha, expected_bytes, runs)) in &orig_state.sealed_markets {
        if orig_state.pruned_segments.contains(&idx)
            || orig_state.prefix_markets.contains_key(&idx)
        {
            continue;
        }
        let seg_path = dir.join(market_segment_name(idx));
        let meta = fs::metadata(&seg_path)?;
        if !meta.is_file() || meta.len() != *expected_bytes {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("cannot compact manifest: seg_{idx:08}.zst size mismatch on disk"),
            ));
        }
        for &run in runs {
            if post_market_runs.intersects_run(run) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("duplicate seq in sealed seg_{idx:08}.zst during compaction"),
                ));
            }
            post_market_runs.insert_run(run);
        }
    }
    if let Some(prev_end) = orig_state.verified_prefix_through {
        let prev_run = SeqRun {
            start: 0,
            end_inclusive: prev_end,
        };
        if post_ledger_runs.intersects_run(prev_run) || post_market_runs.intersects_run(prev_run) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "post-prefix sealed receipt overlaps existing VerifiedPrefix",
            ));
        }
    }
    let mut all_covered = post_ledger_runs
        .merge_disjoint(&post_market_runs)
        .map_err(|dup| {
            io::Error::new(
                io::ErrorKind::InvalidData,
                format!("duplicate seq {} across sealed stores during compaction", dup.0),
            )
        })?;
    if let Some(prev_end) = orig_state.verified_prefix_through {
        all_covered.insert_run(SeqRun {
            start: 0,
            end_inclusive: prev_end,
        });
    }
    for &seq in orig_state.promoted.keys() {
        all_covered.insert_seq(seq);
    }
    for run in orig_state.pruned_runs.to_vec() {
        all_covered.insert_run(run);
    }
    for run in orig_state.torn_runs.to_vec() {
        all_covered.insert_run(run);
    }
    let mut new_prefix_through = all_covered
        .to_vec()
        .first()
        .filter(|r| r.start == 0)
        .map(|r| r.end_inclusive);

    // Fixed-point non-straddling cut: shrink `new_prefix_through` strictly below the `min_seq` of
    // any segment whose `max_seq > new_prefix_through`, mathematically guaranteeing ZERO tail
    // segment can ever overlap `[0..=new_prefix_through]` on reopen.
    if let Some(mut through) = new_prefix_through {
        let mut valid = true;
        loop {
            let mut shrunk = false;
            for (&idx, (_, _, runs)) in &orig_state.sealed_ledgers {
                if orig_state.prefix_ledgers.contains_key(&idx) {
                    continue;
                }
                if let (Some(first), Some(last)) = (runs.first(), runs.last()) {
                    if first.start <= through && last.end_inclusive > through {
                        if first.start == 0 {
                            valid = false;
                            break;
                        }
                        through = first.start - 1;
                        shrunk = true;
                    }
                }
            }
            if !valid {
                break;
            }
            for (&idx, (_, _, runs)) in &orig_state.sealed_markets {
                if orig_state.pruned_segments.contains(&idx)
                    || orig_state.prefix_markets.contains_key(&idx)
                {
                    continue;
                }
                if let (Some(first), Some(last)) = (runs.first(), runs.last()) {
                    if first.start <= through && last.end_inclusive > through {
                        if first.start == 0 {
                            valid = false;
                            break;
                        }
                        through = first.start - 1;
                        shrunk = true;
                    }
                }
            }
            if !valid {
                break;
            }
            for (_, _, runs) in orig_state.sealed_custodies.values() {
                if let Some(first) = runs.first() {
                    if first.start <= through {
                        if first.start == 0 {
                            valid = false;
                            break;
                        }
                        through = first.start - 1;
                        shrunk = true;
                    }
                }
            }
            if !valid || !shrunk {
                break;
            }
        }
        new_prefix_through = if valid { Some(through) } else { None };
        if let (Some(prev), Some(cur)) = (orig_state.verified_prefix_through, new_prefix_through) {
            if cur < prev {
                new_prefix_through = Some(prev);
            }
        }
    }

    let mut prefix_ledgers: BTreeMap<u64, SealedSegmentSummary> = orig_state.prefix_ledgers.clone();
    let mut prefix_markets: BTreeMap<u64, SealedSegmentSummary> = orig_state.prefix_markets.clone();
    let mut tail_ledgers: Vec<(u64, [u8; 32], u64, Vec<SeqRun>)> = Vec::new();
    let mut tail_markets: Vec<(u64, [u8; 32], u64, Vec<SeqRun>)> = Vec::new();

    for (&idx, (sha, bytes, runs)) in &orig_state.sealed_ledgers {
        if prefix_ledgers.contains_key(&idx) {
            continue;
        }
        let span = runs
            .first()
            .zip(runs.last())
            .map(|(f, l)| (f.start, l.end_inclusive));
        match (new_prefix_through, span) {
            (Some(through), Some((min_s, max_s))) if max_s <= through => {
                prefix_ledgers.insert(
                    idx,
                    SealedSegmentSummary {
                        segment_index: idx,
                        file_sha256: *sha,
                        file_bytes: *bytes,
                        min_seq: min_s,
                        max_seq: max_s,
                    },
                );
            }
            _ => tail_ledgers.push((idx, *sha, *bytes, runs.clone())),
        }
    }
    for (&idx, (sha, bytes, runs)) in &orig_state.sealed_markets {
        if orig_state.pruned_segments.contains(&idx) || prefix_markets.contains_key(&idx) {
            continue;
        }
        let span = runs
            .first()
            .zip(runs.last())
            .map(|(f, l)| (f.start, l.end_inclusive));
        match (new_prefix_through, span) {
            (Some(through), Some((min_s, max_s))) if max_s <= through => {
                prefix_markets.insert(
                    idx,
                    SealedSegmentSummary {
                        segment_index: idx,
                        file_sha256: *sha,
                        file_bytes: *bytes,
                        min_seq: min_s,
                        max_seq: max_s,
                    },
                );
            }
            _ => tail_markets.push((idx, *sha, *bytes, runs.clone())),
        }
    }
    for (&idx, sum) in &prefix_ledgers {
        let meta = fs::metadata(dir.join(ledger_segment_name(idx)))?;
        if !meta.is_file() || meta.len() != sum.file_bytes {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("prefix ledger_{idx:08}.zst size mismatch on disk"),
            ));
        }
    }
    for (&idx, sum) in &prefix_markets {
        if orig_state.pruned_segments.contains(&idx) {
            continue;
        }
        let meta = fs::metadata(dir.join(market_segment_name(idx)))?;
        if !meta.is_file() || meta.len() != sum.file_bytes {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("prefix seg_{idx:08}.zst size mismatch on disk"),
            ));
        }
    }

    if let Some(through) = new_prefix_through {
        for (idx, _, _, runs) in &tail_ledgers {
            if runs.first().is_some_and(|r| r.start <= through) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!(
                        "internal compaction invariant violation: tail ledger_{idx:08}.zst overlaps VerifiedPrefix {through}"
                    ),
                ));
            }
        }
        for (idx, _, _, runs) in &tail_markets {
            if runs.first().is_some_and(|r| r.start <= through) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!(
                        "internal compaction invariant violation: tail seg_{idx:08}.zst overlaps VerifiedPrefix {through}"
                    ),
                ));
            }
        }
    }
    let tmp_path = dir.join(format!("{RETENTION_FILE}.compact.tmp"));
    if tmp_path.exists() {
        let _ = fs::remove_file(&tmp_path);
    }
    let mut expected_state = RetentionState::default();
    let mut records_after = 0usize;
    {
        let mut w = SegmentWriter::create(&tmp_path)?;
        for rec in &kept_non_sealed {
            expected_state.apply(rec.clone())?;
            let body = encode_retention_body(rec)?;
            w.append_raw(&body)?;
            records_after += 1;
        }
        if let Some(through) = new_prefix_through {
            let vp = RetentionRecord::VerifiedPrefix {
                covered_through_seq: through,
                ledgers: prefix_ledgers.into_values().collect(),
                markets: prefix_markets.into_values().collect(),
            };
            expected_state.apply(vp.clone())?;
            let body = encode_retention_body(&vp)?;
            w.append_raw(&body)?;
            records_after += 1;
        }
        for (segment_index, file_sha256, file_bytes, seq_runs) in tail_ledgers {
            let rec = RetentionRecord::LedgerSegmentSealed {
                segment_index,
                file_sha256,
                file_bytes,
                seq_runs,
            };
            expected_state.apply(rec.clone())?;
            let body = encode_retention_body(&rec)?;
            w.append_raw(&body)?;
            records_after += 1;
        }
        for (segment_index, file_sha256, file_bytes, seq_runs) in tail_markets {
            let rec = RetentionRecord::MarketSegmentSealed {
                segment_index,
                file_sha256,
                file_bytes,
                seq_runs,
            };
            expected_state.apply(rec.clone())?;
            let body = encode_retention_body(&rec)?;
            w.append_raw(&body)?;
            records_after += 1;
        }
        for (&segment_index, (file_sha256, file_bytes, seq_runs)) in &orig_state.sealed_custodies {
            let rec = RetentionRecord::CustodySegmentSealed {
                segment_index,
                file_sha256: *file_sha256,
                file_bytes: *file_bytes,
                seq_runs: seq_runs.clone(),
            };
            expected_state.apply(rec.clone())?;
            let body = encode_retention_body(&rec)?;
            w.append_raw(&body)?;
            records_after += 1;
        }
        w.finish()?;
    }

    // Re-read and verify 100% EXACT `RetentionState` structural equality before atomic swap.
    let mut check_state = RetentionState::default();
    {
        let mut r = SegmentReader::open(&tmp_path)?;
        while let Some(body) = r.next_raw_body()? {
            check_state.apply(decode_retention_body(&body)?)?;
        }
    }
    if check_state != expected_state {
        let _ = fs::remove_file(&tmp_path);
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "retention.zst compaction state verification mismatch",
        ));
    }
    let compact_bytes = fs::metadata(&tmp_path)?.len();
    fs::rename(&tmp_path, &path)?;
    sync_parent_dir(&path)?;
    Ok(RetentionCompactionSummary {
        orig_bytes,
        compact_bytes,
        records_before,
        records_after,
    })
}

/// Summary of compacting all uncompacted rolling segments in a closed tape directory.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct TapeCompactionSummary {
    pub segments_compacted: usize,
    pub segments_already_columnar: usize,
    pub orig_bytes: u64,
    pub compact_bytes: u64,
    pub total_records: usize,
}

/// Compact every surviving rolling `seg_*.zst` in a closed tape directory into verified 100%
/// bit-exact `SACOL001` columnar form under `DirLock`, updating `MarketSegmentSealed` receipts in
/// `retention.zst` so subsequent restarts remain `O(1)`.
pub fn compact_tape_dir(dir: &Path, zstd_level: i32) -> io::Result<TapeCompactionSummary> {
    let _lock = DirLock::acquire(dir)?;
    let mut recov = scan_and_recover_dir(dir)?;
    let market_segs = list_segments(dir)?;
    let mut retention_writer: Option<SegmentWriter> = None;
    let mut summary = TapeCompactionSummary::default();
    for (idx, path) in market_segs {
        if recov.retention.pruned_segments.contains(&idx) {
            continue;
        }
        let outcome = compact_segment_file(&path, zstd_level)?;
        summary.orig_bytes = summary
            .orig_bytes
            .checked_add(outcome.orig_bytes)
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "orig bytes overflow"))?;
        summary.compact_bytes = summary
            .compact_bytes
            .checked_add(outcome.compact_bytes)
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "compact bytes overflow"))?;
        summary.total_records = summary
            .total_records
            .checked_add(outcome.record_count)
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "record count overflow"))?;
        if outcome.already_columnar {
            summary.segments_already_columnar += 1;
        } else {
            summary.segments_compacted += 1;
            let rec = RetentionRecord::MarketSegmentSealed {
                segment_index: idx,
                file_sha256: outcome.file_sha256,
                file_bytes: outcome.compact_bytes,
                seq_runs: outcome.seq_runs,
            };
            append_retention_durable(dir, &mut retention_writer, &rec)?;
            recov.retention.apply(rec)?;
        }
    }
    if let Some(rw) = retention_writer {
        rw.finish()?;
    }
    Ok(summary)
}

// classified(measured_machine): coarse filesystem mtime granularity margin before caching an exhausted directory scan
const EXHAUSTED_DIR_MTIME_MARGIN_SECS: u64 = 2;

struct StoreCursor {
    dir: PathBuf,
    prefix: &'static [u8],
    archive_dir: Option<PathBuf>,
    current_index: Option<u64>,
    current_reader: Option<SegmentReader>,
    /// Directory mtime observed when the store last had no newer segment on disk, avoiding
    /// per-record `fs::read_dir` scans over thousands of segment files while `custody` is empty
    /// or caught up at EOF.
    exhausted_dir_mtime: Option<std::time::SystemTime>,
}

impl StoreCursor {
    fn new(dir: PathBuf, prefix: &'static [u8], archive_dir: Option<PathBuf>) -> Self {
        Self {
            dir,
            prefix,
            archive_dir,
            current_index: None,
            current_reader: None,
            exhausted_dir_mtime: None,
        }
    }

    fn invalidate_exhausted(&mut self) {
        self.exhausted_dir_mtime = None;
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

            let mut dir_mtime = None;
            if let Ok(meta) = fs::metadata(&self.dir) {
                if let Ok(t) = meta.modified() {
                    dir_mtime = Some(t);
                }
            }
            if let (Some(prev_m), Some(cur_m)) = (self.exhausted_dir_mtime, dir_mtime) {
                let stale = match std::time::SystemTime::now().duration_since(cur_m) {
                    Ok(age) => {
                        age >= std::time::Duration::from_secs(EXHAUSTED_DIR_MTIME_MARGIN_SECS)
                    }
                    Err(_) => false,
                };
                if prev_m == cur_m && stale {
                    return Ok(None);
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
                    self.exhausted_dir_mtime = None;
                }
                None => {
                    self.exhausted_dir_mtime = dir_mtime;
                    return Ok(None);
                }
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
    custody: StoreCursor,
    ledger: StoreCursor,
    market: StoreCursor,
    retention_reader: Option<SegmentReader>,
    retention: RetentionState,
    peek_custody: Option<Envelope>,
    peek_ledger: Option<Envelope>,
    peek_market: Option<Envelope>,
    started: bool,
    next_expected: Seq,
    has_dual_store: bool,
    rolling_limit: Option<u64>,
    rolling_read: u64,
    /// When `Some(c)`, skip all `ledger_*` records with `seq >= c` (used by `open_at_custody`
    /// once the dedicated `custody_*` lane is active at `c`).
    custody_only_from: Option<Seq>,
}

impl TapeReader {
    /// Open a tape directory for unified local replay/tailing.
    pub fn open(dir: &Path) -> io::Result<Self> {
        Self::open_inner(dir, None, None, false)
    }

    /// Open a tape directory reading 100% of permanent `custody_*` + `ledger_*` records to live EOF while
    /// capping rolling `seg_*` market-data records at `max_rolling` (enforcing zero-gap continuity
    /// across the checked rolling prefix and strict monotonicity across the full permanent stores).
    pub fn open_with_rolling_limit(dir: &Path, max_rolling: u64) -> io::Result<Self> {
        Self::open_inner(dir, None, Some(max_rolling), false)
    }

    /// Open a tape directory with an archival directory so pruned rolling segments are
    /// transparently verified by SHA-256 and rehydrated into the unpruned timeline.
    pub fn open_with_archive(dir: &Path, archive_dir: &Path) -> io::Result<Self> {
        Self::open_inner(dir, Some(archive_dir.to_path_buf()), None, false)
    }

    /// Open a tape directory directly at a specific process run starting at `began_seq`, using
    /// sealed `seq_runs` receipts to skip earlier segments in `O(1)` without decompressing them.
    ///
    /// Rejects any `began_seq` that does not exist or whose record is not `Record::Began`, and
    /// enforces strict contiguity within the requested run from `began_seq` onward (making zero
    /// coverage assertions about runs preceding `began_seq`).
    pub fn open_at_run(dir: &Path, began_seq: Seq) -> io::Result<Self> {
        Self::open_inner(dir, None, None, false)?.at(began_seq, true)
    }

    /// Open a tape directory at the record `seq`, whichever store holds it: [`Self::read_next`]
    /// returns that record first and every later one after it, as [`Self::open_at_run`] does
    /// from a run's beginning. A fold resumed from a checkpoint inside a run reads the tape from
    /// the record after the checkpoint. Segments wholly before `seq` are skipped by their sealed
    /// `seq_runs` receipts, as for a run; contiguity is enforced from `seq` on.
    pub fn open_at(dir: &Path, seq: Seq) -> io::Result<Self> {
        Self::open_inner(dir, None, None, false)?.at(seq, false)
    }

    /// Open a tape directory at `seq` reading only permanent `custody_*` + `ledger_*` records
    /// (`max_rolling = 0`), skipping all rolling `seg_*` market-data segments.
    ///
    /// Used by catalog-plane recovery (`History::bridge`), since every catalog-plane receipt is
    /// recorded in permanent stores and rolling market-data frames are discarded.
    pub fn open_at_permanent(dir: &Path, seq: Seq) -> io::Result<Self> {
        Self::open_inner(dir, None, Some(0), false)?.at(seq, false)
    }

    /// Archive-aware [`Self::open_at_permanent`]: reads only permanent `custody_*` + `ledger_*`
    /// records from `dir` (and pruned permanent segments from `archive_dir` when supplied),
    /// skipping all rolling `seg_*` market-data segments (`max_rolling = 0`).
    pub fn open_at_permanent_with_archive(
        dir: &Path,
        archive_dir: Option<&Path>,
        seq: Seq,
    ) -> io::Result<Self> {
        Self::open_inner(dir, archive_dir.map(Path::to_path_buf), Some(0), false)?.at(seq, false)
    }

    /// Open a tape directory at `seq` for custody-plane recovery:
    /// - Always skips rolling `seg_*` market-data segments (`max_rolling = 0`).
    /// - When the dedicated `custody_*` lane was activated at `since_seq` (`CustodyLaneActivated`),
    ///   skips `ledger_*` completely for `seq >= since_seq` (reading only `custody_*`).
    /// - For legacy prefixes `< since_seq` (or tapes without `CustodyLaneActivated`), reads
    ///   `ledger_*` + `custody_*` while still skipping all rolling `seg_*` segments.
    pub fn open_at_custody(dir: &Path, seq: Seq) -> io::Result<Self> {
        Self::open_inner(dir, None, Some(0), true)?.at(seq, false)
    }

    /// Archive-aware [`Self::open_at_custody`]: reads only custody-plane records (`custody_*`,
    /// plus pre-activation `ledger_*`) from `dir` (and `archive_dir` when supplied), skipping all
    /// rolling `seg_*` market-data segments (`max_rolling = 0`).
    pub fn open_at_custody_with_archive(
        dir: &Path,
        archive_dir: Option<&Path>,
        seq: Seq,
    ) -> io::Result<Self> {
        Self::open_inner(dir, archive_dir.map(Path::to_path_buf), Some(0), true)?.at(seq, false)
    }

    /// [`Self::open_at_run`], reading at most `max_rolling` rolling records. With 0 it reads the
    /// run's permanent records alone and opens no market segment, which is all a ledger-only
    /// copy of a tape holds; the rolling records it leaves out are gaps it expects.
    pub fn open_at_run_with_rolling_limit(
        dir: &Path,
        began_seq: Seq,
        max_rolling: u64,
    ) -> io::Result<Self> {
        Self::open_inner(dir, None, Some(max_rolling), false)?.at(began_seq, true)
    }

    /// Position the reader at the record `began_seq`; with `run`, that record must be a run's
    /// `Record::Began`.
    fn at(self, began_seq: Seq, run: bool) -> io::Result<Self> {
        let mut reader = self;
        let target = began_seq.0;
        let skip_ledger_all = reader.custody_only_from.is_some_and(|c| began_seq >= c);

        // 0. Seek permanent custody cursor via sealed `seq_runs` receipts.
        let mut custody_start_idx: Option<u64> = None;
        let mut last_sealed_custody_below: Option<u64> = None;
        for (&idx, (_, _, runs)) in &reader.retention.sealed_custodies {
            if runs
                .iter()
                .any(|r| r.start <= target && target <= r.end_inclusive)
            {
                custody_start_idx = Some(idx);
                break;
            }
            if runs.last().is_some_and(|r| r.end_inclusive < target) {
                last_sealed_custody_below = Some(match last_sealed_custody_below {
                    Some(prev) => prev.max(idx),
                    None => idx,
                });
            }
        }
        let custody_seek_idx = match (custody_start_idx, last_sealed_custody_below) {
            (Some(idx), _) => Some(idx),
            (None, Some(prev)) => Some(prev + 1),
            (None, None) => None,
        };
        if let Some(idx) = custody_seek_idx {
            if idx > 0 {
                reader.custody.current_index = Some(idx - 1);
            }
        }

        // 1. Seek permanent ledger cursor via VerifiedPrefix + sealed `seq_runs` receipts (skipped
        //    entirely when `open_at_custody` begins at or past `custody_lane_since`).
        if !skip_ledger_all {
            let mut ledger_start_idx: Option<u64> = None;
            let mut last_sealed_ledger_below: Option<u64> = None;
            for (&idx, sum) in &reader.retention.prefix_ledgers {
                if sum.min_seq <= target && target <= sum.max_seq {
                    ledger_start_idx = Some(idx);
                    break;
                }
                if sum.max_seq < target {
                    last_sealed_ledger_below = Some(match last_sealed_ledger_below {
                        Some(prev) => prev.max(idx),
                        None => idx,
                    });
                }
            }
            if ledger_start_idx.is_none() {
                for (&idx, (_, _, runs)) in &reader.retention.sealed_ledgers {
                    if runs
                        .iter()
                        .any(|r| r.start <= target && target <= r.end_inclusive)
                    {
                        ledger_start_idx = Some(idx);
                        break;
                    }
                    if runs.last().is_some_and(|r| r.end_inclusive < target) {
                        last_sealed_ledger_below = Some(match last_sealed_ledger_below {
                            Some(prev) => prev.max(idx),
                            None => idx,
                        });
                    }
                }
            }
            let ledger_seek_idx = match (ledger_start_idx, last_sealed_ledger_below) {
                (Some(idx), _) => Some(idx),
                (None, Some(prev)) => Some(prev + 1),
                (None, None) => None,
            };
            if let Some(idx) = ledger_seek_idx {
                if idx > 0 {
                    reader.ledger.current_index = Some(idx - 1);
                }
            }
        }

        // 2. Seek rolling market cursor via VerifiedPrefix + sealed `seq_runs` receipts ONLY past
        //    segments whose entire sequence span lies strictly below `target`.
        if !reader.rolling_capped() {
            let mut last_sealed_market_below: Option<u64> = None;
            for (&idx, sum) in &reader.retention.prefix_markets {
                if sum.max_seq < target {
                    last_sealed_market_below = Some(match last_sealed_market_below {
                        Some(prev) => prev.max(idx),
                        None => idx,
                    });
                } else if sum.min_seq >= target {
                    break;
                }
            }
            for (&idx, (_, _, runs)) in &reader.retention.sealed_markets {
                if runs.last().is_some_and(|r| r.end_inclusive < target) {
                    last_sealed_market_below = Some(match last_sealed_market_below {
                        Some(prev) => prev.max(idx),
                        None => idx,
                    });
                } else if runs.first().is_some_and(|r| r.start >= target) {
                    break;
                }
            }
            let market_seek_idx = last_sealed_market_below.map(|prev| prev + 1);
            if let Some(idx) = market_seek_idx {
                if idx > 0 {
                    reader.market.current_index = Some(idx - 1);
                }
            }
        }

        // 3. Advance custody and ledger cursors to their first records at or after `began_seq`;
        //    for a run, `began_seq` itself must exist in custody or ledger and be a `Record::Began`.
        let mut first_custody: Option<Envelope> = None;
        while let Some(env) = reader.custody.next_envelope(
            &reader.retention.pruned_segments,
            &reader.retention.pruned_segment_info,
            false,
        )? {
            if env.seq < began_seq {
                continue;
            }
            first_custody = Some(env);
            break;
        }
        let mut first_ledger: Option<Envelope> = None;
        if !skip_ledger_all {
            while let Some(env) = reader.ledger.next_envelope(
                &reader.retention.pruned_segments,
                &reader.retention.pruned_segment_info,
                false,
            )? {
                if env.seq < began_seq {
                    continue;
                }
                if reader.custody_only_from.is_some_and(|c| env.seq >= c) {
                    break;
                }
                first_ledger = Some(env);
                break;
            }
        }
        if run {
            let began_candidate = match (&first_custody, &first_ledger) {
                (Some(c), _) if c.seq == began_seq => Some(c),
                (_, Some(l)) if l.seq == began_seq => Some(l),
                _ => None,
            };
            match began_candidate {
                Some(env) => {
                    if !matches!(env.record, Record::Began { .. }) {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            format!(
                                "open_at_run({}) refused: record at seq {} is not Record::Began",
                                began_seq.0, began_seq.0
                            ),
                        ));
                    }
                }
                None => {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!("open_at_run({}) refused: Record::Began not found", began_seq.0),
                    ));
                }
            }
        }

        // 4. Advance rolling market cursor past any records `< began_seq` and drop earlier
        //    promoted records so `read_next()` begins strictly at `began_seq`.
        while !reader.rolling_capped() {
            let Some(env) = reader.market.next_envelope(
                &reader.retention.pruned_segments,
                &reader.retention.pruned_segment_info,
                false,
            )?
            else {
                break;
            };
            if env.seq < began_seq {
                continue;
            }
            reader.peek_market = Some(env);
            break;
        }
        while let Some((&prom_seq, _)) = reader.retention.promoted.first_key_value() {
            if prom_seq < began_seq {
                reader.retention.promoted.pop_first();
            } else {
                break;
            }
        }

        reader.peek_custody = first_custody;
        reader.peek_ledger = first_ledger;
        reader.started = true;
        reader.next_expected = began_seq;
        Ok(reader)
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
        custody_only: bool,
    ) -> io::Result<Self> {
        let mut reader = Self {
            dir: dir.to_path_buf(),
            archive_dir: archive_dir.clone(),
            blob_dir: None,
            custody: StoreCursor::new(dir.to_path_buf(), b"custody_", None),
            ledger: StoreCursor::new(dir.to_path_buf(), b"ledger_", None),
            market: StoreCursor::new(dir.to_path_buf(), b"seg_", archive_dir),
            retention_reader: None,
            retention: RetentionState::default(),
            peek_custody: None,
            peek_ledger: None,
            peek_market: None,
            started: false,
            next_expected: Seq(0),
            has_dual_store: false,
            rolling_limit,
            rolling_read: 0,
            custody_only_from: None,
        };
        reader.refresh_retention()?;
        if custody_only {
            reader.custody_only_from = reader.retention.custody_lane_since;
        }
        Ok(reader)
    }

    /// If the record at `seq` was recovered from the crash-safe custody `write_ahead` file at a
    /// lower tape sequence than the one it held before the crash, return its pre-crash sequence.
    pub fn custody_original_seq(&mut self, seq: Seq) -> io::Result<Option<Seq>> {
        self.refresh_retention()?;
        Ok(self.retention.custody_recovered.get(&seq).copied())
    }

    fn rolling_capped(&self) -> bool {
        self.rolling_limit
            .is_some_and(|lim| self.rolling_read >= lim)
    }

    fn ledger_capped(&self) -> bool {
        self.custody_only_from
            .is_some_and(|since| self.next_expected >= since)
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
        if !self.has_dual_store
            && (!list_ledger_segments(&self.dir)?.is_empty()
                || !list_custody_segments(&self.dir)?.is_empty())
        {
            self.has_dual_store = true;
        }
        Ok(())
    }

    fn fill_peeks(&mut self) -> io::Result<()> {
        let enforce_zero = self.has_dual_store;
        if self.peek_custody.is_none() {
            self.peek_custody = self.custody.next_envelope(
                &self.retention.pruned_segments,
                &self.retention.pruned_segment_info,
                true,
            )?;
        }
        if self.ledger_capped() {
            self.peek_ledger = None;
        } else if self.peek_ledger.is_none() {
            let env = self.ledger.next_envelope(
                &self.retention.pruned_segments,
                &self.retention.pruned_segment_info,
                true,
            )?;
            self.peek_ledger = match env {
                Some(e) if self.custody_only_from.is_some_and(|c| e.seq >= c) => None,
                other => other,
            };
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
                && self.custody_only_from.is_none()
                && (self.has_dual_store
                    || self.market.current_index == Some(0)
                    || self.ledger.current_index == Some(0)
                    || self.custody.current_index == Some(0));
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
                || self.custody_only_from.is_some()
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
        let c = self.peek_custody.as_ref().map(|e| e.seq);
        let l = self.peek_ledger.as_ref().map(|e| e.seq);
        let m = self.peek_market.as_ref().map(|e| e.seq);
        let p = self.retention.promoted.keys().next().copied();
        [c, l, m, p].into_iter().flatten().min()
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
        // landed between the store reads (skipped once rolling/ledger cap is active).
        if !self.rolling_capped()
            && self.custody_only_from.is_none()
            && ((self.started && min_seq > self.next_expected)
                || (!self.started && self.has_dual_store && min_seq > Seq(0)))
        {
            self.custody.invalidate_exhausted();
            self.ledger.invalidate_exhausted();
            self.market.invalidate_exhausted();
            self.refresh_retention()?;
            self.fill_peeks()?;
            if let Some(m2) = self.min_candidate_seq() {
                min_seq = m2;
            }
        }

        // Verify strict uniqueness across stores (with exact byte-equality deduplication ONLY for
        // a promoted envelope overlapping its not-yet-unlinked rolling segment).
        let from_custody = self.peek_custody.as_ref().is_some_and(|e| e.seq == min_seq);
        let from_ledger = self.peek_ledger.as_ref().is_some_and(|e| e.seq == min_seq);
        let from_market = self.peek_market.as_ref().is_some_and(|e| e.seq == min_seq);
        let from_promoted = self.retention.promoted.contains_key(&min_seq);

        if from_custody && (from_ledger || from_market || from_promoted) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!(
                    "duplicate seq {} in custody and another store",
                    min_seq.0
                ),
            ));
        }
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

        let env = if from_custody {
            self.peek_custody.take().expect("checked")
        } else if from_ledger {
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

    /// What a recorder does for one sealed file: keep its bytes elsewhere and leave the receipt.
    fn archive_as_recorder(dir: &Path, arch: &Path, file_name: &str) {
        fs::create_dir_all(arch).expect("archive dir");
        fs::copy(dir.join(file_name), arch.join(file_name)).expect("store object");
        let (sha, bytes) = hash_file(&dir.join(file_name)).expect("hash");
        write_receipt(dir, arch, file_name, &sha, bytes);
    }

    fn write_receipt(dir: &Path, arch: &Path, file_name: &str, sha: &[u8; 32], bytes: u64) {
        let uri = format!("file://{}", arch.join(file_name).display());
        write_archive_receipt(dir, file_name, &uri, bytes, sha).expect("receipt");
    }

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
    fn live_delivery_while_archive_mutex_is_held() -> io::Result<()> {
        let dir=fresh_dir("no-hol");
        let writer=TapeWriter::open_live(&dir,TapeConfig::unbounded())?;
        let mut tap=writer.tap(usize::MAX)?;
        let held=writer.inner.lock().expect("archive");
        let stamp=now();
        let frame=rolling_frame("blocked",32);
        writer.ingest(stamp,frame.clone(),StorageClass::Rolling)?;
        // The tap holds the receipt as soon as it is sequenced, while the disk's lock is held.
        let Some(crate::live::Taken::Receipt(env))=tap.try_take() else {
            panic!("the tap holds the sequenced receipt");
        };
        let env=(*env).clone();
        assert_eq!(env,Envelope{seq:Seq(0),stamp,record:frame});
        assert_eq!(held.next_seq,Seq(0));
        drop(held);
        assert_eq!(writer.published_cut()?,Seq(1));
        writer.close("done")?;
        assert_eq!(TapeReader::open(&dir)?.read_next()?,Some(env));
        fs::remove_dir_all(dir)
    }

    #[test]
    fn the_archive_lag_read_from_another_thread_never_counts_a_receipt_written_before_it_is_sequenced()->io::Result<()>{
        // capture's report thread reads the lag while the readers' frames are sequenced and the
        // disk's thread writes them. Every read is a consistent pair: no receipt is counted as
        // written that is not also counted as sequenced (with overflow checks on, a read that
        // saw otherwise would panic here, as capture's main thread did at 23:06Z).
        let dir=fresh_dir("lag-race");
        let writer=std::sync::Arc::new(TapeWriter::open_live(&dir,TapeConfig::unbounded())?);
        let frames=200_000u64;
        let done=std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let reader={
            let (writer,done)=(std::sync::Arc::clone(&writer),std::sync::Arc::clone(&done));
            std::thread::spawn(move||{
                let mut reads=0u64;
                while !done.load(std::sync::atomic::Ordering::Acquire) {
                    let lag=writer.archive_lag().expect("a live writer");
                    assert!(lag.frames<=frames);
                    reads+=1;
                }
                reads
            })
        };
        let frame=rolling_frame("raced",8);
        for i in 0..frames {
            let stamp=crate::clock::Stamp{wall_ns:i,monotonic_ns:1_000+i};
            writer.ingest(stamp,frame.clone(),StorageClass::Rolling)?;
        }
        assert_eq!(writer.published_cut()?,Seq(frames));
        done.store(true,std::sync::atomic::Ordering::Release);
        assert!(reader.join().expect("no read saw more written than sequenced")>0);
        assert_eq!(writer.archive_lag(),Some(crate::live::ArchiveLag{frames:0,ns:0}));
        std::sync::Arc::into_inner(writer).expect("the only holder").close("done")?;
        fs::remove_dir_all(dir)
    }

    #[test]
    fn a_stalled_disk_delays_the_archive_and_refuses_no_receipt()->io::Result<()>{
        let dir=fresh_dir("stalled-archive");
        let writer=TapeWriter::open_live(&dir,TapeConfig::unbounded())?;
        // The disk takes nothing while this is held.
        let held=writer.inner.lock().expect("archive");
        // More receipts than the fixed queue this replaced could hold (262,144) before it
        // revoked the feed and ended the process.
        let frames=300_000u64;
        let frame=rolling_frame("stalled",8);
        for i in 0..frames {
            let stamp=crate::clock::Stamp{wall_ns:i,monotonic_ns:1_000+i};
            writer.ingest(stamp,frame.clone(),StorageClass::Rolling)?;
        }
        assert!(!writer.live_failed());
        // Every one of them is behind, by the span of their own stamps, and that is readable.
        assert_eq!(writer.archive_lag(),Some(crate::live::ArchiveLag{frames,ns:frames-1}));
        assert_eq!(held.next_seq,Seq(0));
        drop(held);
        // Released, the disk takes all of it in order and is level.
        assert_eq!(writer.published_cut()?,Seq(frames));
        assert_eq!(writer.archive_lag(),Some(crate::live::ArchiveLag{frames:0,ns:0}));
        writer.close("done")?;
        let mut reader=TapeReader::open(&dir)?;
        for i in 0..frames {
            let env=reader.read_next()?.expect("a receipt the disk was behind on");
            assert_eq!((env.seq,env.stamp.monotonic_ns),(Seq(i),1_000+i));
        }
        assert!(matches!(reader.read_next()?.map(|env|env.record),Some(Record::Stopped{..})));
        fs::remove_dir_all(dir)
    }

    #[test]
    fn write_rotate_recover_and_read_roundtrip_including_large_unclosed_blocks() {
        let dir = fresh_dir("roundtrip");
        let config = TapeConfig {
            max_segment_bytes: 512 * 1024,
            rolling_segment_bytes: None,
            compact_rolling: false,
            blob_dir: None,
        };
        let writer = TapeWriter::open(&dir, config).expect("open tape");
        let mut reader = TapeReader::open(&dir).expect("live reader");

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
                    manifest_blob: None,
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
        assert!(writer.published_cut().is_err());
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
            rolling_segment_bytes: None,
            compact_rolling: false,
            blob_dir: None,
        };
        let writer = TapeWriter::open(&dir, config.clone()).expect("open");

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
        // Seq 4 & 5: two more rolling segments, so seg_00000000 and seg_00000001 are closed.
        let e4 = writer
            .append_with_class(rolling_frame("seg1-a", 18_000), StorageClass::Rolling)
            .expect("seg1");
        let e5 = writer
            .append_with_class(rolling_frame("seg2-a", 18_000), StorageClass::Rolling)
            .expect("seg2");

        // Nothing is pruned until the recorder has left a receipt.
        let head = writer.next_seq();
        assert!(writer.prune_archived(head).expect("prune").is_empty());
        archive_as_recorder(&dir, &arch, "seg_00000000.zst");
        // A receipt for other bytes under the same name frees nothing.
        let (sha1, bytes1) = hash_file(&dir.join("seg_00000001.zst")).expect("hash seg1");
        fs::copy(dir.join("seg_00000001.zst"), arch.join("seg_00000001.zst")).expect("store");
        write_receipt(&dir, &arch, "seg_00000001.zst", &sha1, bytes1 + 1);
        // seg_00000000 holds seqs 1 and 2: a local reader that has not passed 2 keeps it.
        assert!(writer.prune_archived(Seq(2)).expect("prune").is_empty());
        assert_eq!(writer.prune_archived(head).expect("prune"), vec![0]);
        assert!(dir.join("seg_00000001.zst").exists());
        write_receipt(&dir, &arch, "seg_00000001.zst", &sha1, bytes1);
        assert_eq!(writer.prune_archived(head).expect("prune"), vec![1]);
        // seg_00000002 is closed too and has no receipt, so it stays.
        assert!(writer.prune_archived(writer.next_seq()).expect("prune").is_empty());
        assert!(dir.join("seg_00000002.zst").exists());
        writer.close("done").expect("close");

        // seg_00000000 and seg_00000001 are gone locally and whole in the archive.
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

        // Archival replay rehydrates all 7 envelopes: the six the writer returned as it wrote
        // them, the two pruned ones included, and the run's Stopped.
        let mut arch_reader = TapeReader::open_with_archive(&dir, &arch).expect("arch reader");
        let mut arch_envs = Vec::new();
        while let Some(env) = arch_reader.read_next().expect("arch read") {
            arch_envs.push(env);
        }
        assert_eq!(arch_envs.len(), 7);
        assert_eq!(arch_envs[..6], [e0, e1_pinned, e2_unpinned, e3_intent, e4, e5]);
        assert!(matches!(arch_envs[6].record, Record::Stopped { .. }));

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
                acting: vec!["kalshi".to_owned()],
                withdrawn_bound: None,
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
            let _ = verify_closed_envelopes(&p).expect("ledger clean-room valid");
        }
        for (_, p) in list_segments(&dir).expect("list market") {
            let _ = verify_closed_envelopes(&p).expect("market clean-room valid");
        }

        let _ = fs::remove_dir_all(&dir);
    }

    // Use the recorded payload bytes, not a reserialized approximation. Neither
    // a filesystem flush by the test nor a clean shutdown may make the test pass.
    fn recorded_frame(class: StorageClass) -> Record {
        let fixture = match class {
            StorageClass::Rolling => include_str!(
                "../../../rows/evidence/fixtures/kalshi/orderbook_snapshot_populated.json"
            ),
            StorageClass::Custody | StorageClass::Permanent => {
                include_str!("../../../rows/evidence/fixtures/kalshi/lifecycle_settled.json")
            }
        };
        let (_, rest) = fixture.split_once("\"payload\": ").expect("payload");
        let (payload, _) = rest.split_once(",\n  \"payload_sha256\"").expect("digest");
        Record::Frame {
            stream_id: 1,
            origin: "kalshi".into(),
            channel: "ws/v2".into(),
            account: String::new(),
            direction: Direction::In,
            kind: 1,
            payload: payload.as_bytes().to_vec(),
        }
    }

    #[test]
    fn receipt_publication_follows_both_stores_and_the_durable_job() -> io::Result<()> {
        use StorageClass::{Permanent as P, Rolling as R};
        let dir = fresh_dir("publication-durable");
        let writer = TapeWriter::open_live(&dir, TapeConfig::unbounded())?;
        let tap = writer.tap(1)?;
        let mut reader = TapeReader::open(&dir)?;
        let held = writer.inner.lock().expect("stall disk");
        let first = writer.ingest(now(), recorded_frame(R), R)?;
        let durable = writer.append_durable(recorded_frame(P))?;
        let last = writer.ingest(now(), recorded_frame(R), R)?;
        // The custody file has already acknowledged the durable record.
        // No part of this interval can yet be read from the two stores.
        assert_eq!(writer.committed_next(), durable.seq.next());
        assert_eq!(reader.read_next()?, None);
        thread::scope(|scope| -> io::Result<()> {
            let follows = scope.spawn(|| -> io::Result<()> {
                for expected in [first.as_ref(), &durable, last.as_ref()] {
                    tap.wait_archived(expected.seq)?;
                    assert_eq!(reader.read_next()?.as_ref(), Some(expected));
                }
                Ok(())
            });
            drop(held);
            follows.join().expect("spill reader")
        })?;
        // A later write must not hold up a read of the published prefix.
        let held = writer.inner.lock().expect("stall again");
        writer.ingest(now(), recorded_frame(P), P)?;
        tap.wait_archived(last.seq)?;
        drop(held);
        writer.close("done")?;
        fs::remove_dir_all(dir)
    }

    #[test]
    fn archive_failure_releases_all_spill_readers() -> io::Result<()> {
        use StorageClass::Rolling;
        let dir = fresh_dir("publication-revoked");
        let writer = TapeWriter::open_live(&dir, TapeConfig::unbounded())?;
        let taps = [writer.tap(1)?, writer.tap(1)?];
        let (failure, notifications) = std::sync::mpsc::channel();
        let before = failure.clone();
        writer.on_live_failure(move || before.send("observed").unwrap())?;
        let mut held = writer.inner.lock().expect("stall disk");
        let receipt = writer.ingest(now(), recorded_frame(Rolling), Rolling)?;
        // Force a real append refusal at the writer's recovery boundary.
        held.needs_recovery = true;
        thread::scope(|scope| {
            let followers = taps.each_ref().map(|tap| {
                scope.spawn(|| tap.wait_archived(receipt.seq))
            });
            drop(held);
            for follower in followers {
                let err = follower.join().expect("spill reader").unwrap_err();
                assert_eq!(err.kind(), io::ErrorKind::BrokenPipe);
            }
        });
        assert!(writer.live_failed());
        assert!(taps[0].wait_archived(receipt.seq).is_err());
        assert_eq!(notifications.recv().unwrap(), "observed");
        writer.on_live_failure(move || failure.send("late").unwrap())?;
        assert_eq!(notifications.try_recv().unwrap(), "late");
        assert!(notifications.recv().is_err());
        drop(writer);
        fs::remove_dir_all(dir)
    }

    #[test]
    fn publication_matches_every_returned_cut_without_a_later_write() {
        use StorageClass::{Permanent as P, Rolling as R};
        for classes in [&[R, P][..], &[R], &[P, R, R, P, R]] {
            let dir = fresh_dir("visible-prefix");
            let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open");
            let mut live = TapeReader::open(&dir).expect("reader");
            let seed = writer.append(recorded_frame(P)).expect("seed");
            assert_eq!(live.read_next().expect("seed"), Some(seed));
            assert_eq!(live.read_next().expect("open tail"), None);
            let batch: Vec<_> = classes
                .iter()
                .map(|&k| (now(), recorded_frame(k), k))
                .collect();
            writer.append_batch_stamped(batch.clone()).expect("batch");
            for (seq, (stamp, record, _)) in (1..).zip(batch) {
                let expected = Envelope {
                    seq: Seq(seq),
                    stamp,
                    record,
                };
                assert_eq!(live.read_next().expect("published prefix"), Some(expected));
            }
            assert_eq!(live.next_seq(), writer.published_cut().expect("published"));
            assert_eq!(live.read_next().expect("exact end"), None);
            writer.close("done").expect("close");
            assert!(writer.published_cut().is_err());
            fs::remove_dir_all(dir).expect("remove");
        }
    }

    #[test]
    fn publication_never_overtakes_another_store_during_rotation() {
        use StorageClass::{Permanent as P, Rolling as R};
        let dir = fresh_dir("rotation-prefix");
        let mut config = TapeConfig::unbounded();
        config.max_segment_bytes = 16 * 1024;
        config.rolling_segment_bytes = Some(192 * 1024);
        let writer = TapeWriter::open(&dir, config).expect("open");
        let mut live = TapeReader::open(&dir).expect("live");
        let batch: Vec<_> = [R, P, R, P, P, R]
            .into_iter()
            .cycle()
            .take(192)
            .map(|k| (now(), recorded_frame(k), k))
            .collect();
        let expected: Vec<_> = (0..)
            .zip(&batch)
            .map(|(seq, (stamp, record, _))| Envelope {
                seq: Seq(seq),
                stamp: *stamp,
                record: record.clone(),
            })
            .collect();
        thread::scope(|s| {
            let append = s.spawn(|| writer.append_batch_stamped(batch).expect("append"));
            // A reader of the files, following the writer while it rotates both stores, is
            // handed every record once and in sequence: never a later record of one store
            // ahead of an earlier record of the other.
            for env in &expected {
                let next = loop {
                    match live.read_next().expect("live") {
                        Some(next) => break next,
                        None => thread::yield_now(),
                    }
                };
                assert_eq!(&next, env);
            }
            assert_eq!(append.join().expect("writer"), expected.len());
        });
        assert!(writer.ledger_segment_index() > 0 && writer.market_segment_index() > 0);
        let last = writer.append_durable(recorded_frame(P)).expect("barrier");
        assert_eq!(live.read_next().expect("after batch"), Some(last.clone()));
        writer.close("done").expect("close");
        let mut cold = TapeReader::open(&dir).expect("cold");
        for env in expected.into_iter().chain([last]) {
            assert_eq!(cold.read_next().expect("cold"), Some(env));
        }
        fs::remove_dir_all(dir).expect("remove");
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
            let _ = verify_closed_envelopes(&p).expect("ledger clean-room valid");
        }
        for (_, p) in list_segments(&dir).expect("list market") {
            let _ = verify_closed_envelopes(&p).expect("market clean-room valid");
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
            rolling_segment_bytes: None,
            compact_rolling: false,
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

    #[allow(clippy::too_many_arguments)]
    fn build_sbe_t2(
        sid: u64,
        sseq: u64,
        send_ms: i64,
        clk: u64,
        muuid: [u8; 16],
        px: u16,
        qty: i64,
        side: u8,
        upd_ms: i64,
        ticker: &[u8],
    ) -> Vec<u8> {
        let mut p = Vec::new();
        p.extend_from_slice(&75u16.to_le_bytes());
        p.extend_from_slice(&2u16.to_le_bytes());
        p.extend_from_slice(&1u16.to_le_bytes());
        p.extend_from_slice(&1u16.to_le_bytes());
        p.extend_from_slice(&sid.to_le_bytes());
        p.extend_from_slice(&sseq.to_le_bytes());
        p.extend_from_slice(&send_ms.to_le_bytes());
        p.extend_from_slice(&0u64.to_le_bytes());
        p.extend_from_slice(&clk.to_le_bytes());
        p.extend_from_slice(&muuid);
        p.extend_from_slice(&px.to_le_bytes());
        p.extend_from_slice(&qty.to_le_bytes());
        p.push(side);
        p.extend_from_slice(&upd_ms.to_le_bytes());
        p.extend_from_slice(&u32::try_from(ticker.len()).expect("len").to_le_bytes());
        p.extend_from_slice(ticker);
        p
    }

    #[allow(clippy::too_many_arguments)]
    fn build_sbe_t5(
        sid: u64,
        sseq: u64,
        send_ms: i64,
        muuid: [u8; 16],
        vol: i64,
        bpx: u16,
        apx: u16,
        ticker: &[u8],
    ) -> Vec<u8> {
        let mut p = Vec::new();
        p.extend_from_slice(&118u16.to_le_bytes());
        p.extend_from_slice(&5u16.to_le_bytes());
        p.extend_from_slice(&1u16.to_le_bytes());
        p.extend_from_slice(&1u16.to_le_bytes());
        p.extend_from_slice(&sid.to_le_bytes());
        p.extend_from_slice(&sseq.to_le_bytes());
        p.extend_from_slice(&send_ms.to_le_bytes());
        p.extend_from_slice(&0u64.to_le_bytes());
        p.extend_from_slice(&muuid);
        for v in [vol, 1000, vol * 10, 500, 200, 300, 10, send_ms - 5] {
            p.extend_from_slice(&v.to_le_bytes());
        }
        p.extend_from_slice(&bpx.to_le_bytes());
        p.extend_from_slice(&bpx.to_le_bytes());
        p.extend_from_slice(&apx.to_le_bytes());
        p.extend_from_slice(&u32::try_from(ticker.len()).expect("len").to_le_bytes());
        p.extend_from_slice(ticker);
        p
    }

    fn build_sbe_t4(
        sid: u64,
        sseq: u64,
        send_ms: i64,
        qty: i64,
        px: u16,
        tuuid: [u8; 16],
        ticker: &[u8],
    ) -> Vec<u8> {
        let mut p = Vec::new();
        p.extend_from_slice(&68u16.to_le_bytes());
        p.extend_from_slice(&4u16.to_le_bytes());
        p.extend_from_slice(&1u16.to_le_bytes());
        p.extend_from_slice(&1u16.to_le_bytes());
        p.extend_from_slice(&sid.to_le_bytes());
        p.extend_from_slice(&sseq.to_le_bytes());
        p.extend_from_slice(&send_ms.to_le_bytes());
        p.extend_from_slice(&0u64.to_le_bytes());
        p.extend_from_slice(&qty.to_le_bytes());
        p.extend_from_slice(&(send_ms - 1).to_le_bytes());
        p.extend_from_slice(&px.to_le_bytes());
        p.push(1);
        p.push(0);
        p.extend_from_slice(&tuuid);
        p.extend_from_slice(&u32::try_from(ticker.len()).expect("len").to_le_bytes());
        p.extend_from_slice(ticker);
        p
    }

    fn push_sbe_str_test(p: &mut Vec<u8>, s: &[u8]) {
        p.extend_from_slice(&u32::try_from(s.len()).expect("len").to_le_bytes());
        p.extend_from_slice(s);
    }

    fn build_sbe_t16(
        sid: u64,
        sseq: u64,
        send_ms: i64,
        chash: [u8; 32],
        rfq_id: &[u8],
        mt: &[u8],
        et: &[u8],
    ) -> Vec<u8> {
        let mut p = Vec::new();
        p.extend_from_slice(&95u16.to_le_bytes());
        p.extend_from_slice(&16u16.to_le_bytes());
        p.extend_from_slice(&1u16.to_le_bytes());
        p.extend_from_slice(&1u16.to_le_bytes());
        p.extend_from_slice(&sid.to_le_bytes());
        p.extend_from_slice(&sseq.to_le_bytes());
        p.extend_from_slice(&send_ms.to_le_bytes());
        p.extend_from_slice(&0u64.to_le_bytes());
        p.extend_from_slice(&chash);
        p.extend_from_slice(&(send_ms / 1000).to_le_bytes());
        p.extend_from_slice(&123_456_789u32.to_le_bytes());
        p.push(1);
        p.extend_from_slice(&500i64.to_le_bytes());
        p.push(1);
        p.extend_from_slice(&4500i64.to_le_bytes());
        p.push(0);
        p.extend_from_slice(&10u16.to_le_bytes());
        p.extend_from_slice(&2u32.to_le_bytes());
        // Leg 1: side=1 (YES), yesSettlementValueDollars absent (0, 0)
        p.push(1);
        p.push(0);
        p.extend_from_slice(&0i64.to_le_bytes());
        push_sbe_str_test(&mut p, b"EV-LEG1");
        push_sbe_str_test(&mut p, b"MK-LEG1");
        // Leg 2: side=2 (NO), yesSettlementValueDollars present (1, 10_000)
        p.push(2);
        p.push(1);
        p.extend_from_slice(&10_000i64.to_le_bytes());
        push_sbe_str_test(&mut p, b"EV-LEG2");
        push_sbe_str_test(&mut p, b"MK-LEG2");
        push_sbe_str_test(&mut p, rfq_id);
        push_sbe_str_test(&mut p, mt);
        push_sbe_str_test(&mut p, et);
        push_sbe_str_test(&mut p, b"KXMVE-COLL");
        push_sbe_str_test(&mut p, b"");
        p
    }

    fn build_sbe_t17(
        sid: u64,
        sseq: u64,
        send_ms: i64,
        chash: [u8; 32],
        rfq_id: &[u8],
        mt: &[u8],
        et: &[u8],
    ) -> Vec<u8> {
        let mut p = Vec::new();
        p.extend_from_slice(&94u16.to_le_bytes());
        p.extend_from_slice(&17u16.to_le_bytes());
        p.extend_from_slice(&1u16.to_le_bytes());
        p.extend_from_slice(&1u16.to_le_bytes());
        p.extend_from_slice(&sid.to_le_bytes());
        p.extend_from_slice(&sseq.to_le_bytes());
        p.extend_from_slice(&send_ms.to_le_bytes());
        p.extend_from_slice(&0u64.to_le_bytes());
        p.extend_from_slice(&chash);
        p.extend_from_slice(&(send_ms / 1000).to_le_bytes());
        p.extend_from_slice(&987_654_321u32.to_le_bytes());
        p.push(1);
        p.extend_from_slice(&500i64.to_le_bytes());
        p.push(1);
        p.extend_from_slice(&4500i64.to_le_bytes());
        push_sbe_str_test(&mut p, rfq_id);
        push_sbe_str_test(&mut p, mt);
        push_sbe_str_test(&mut p, et);
        push_sbe_str_test(&mut p, b"");
        p
    }

    #[test]
    fn columnar_compaction_is_bit_exact_across_all_wire_classes_o1_reopen_and_rejects_tamper() {
        let dir = fresh_dir("columnar-full");
        let cfg = TapeConfig {
            max_segment_bytes: 64 * 1024,
            rolling_segment_bytes: Some(24 * 1024),
            compact_rolling: true,
            blob_dir: None,
        };
        let writer = TapeWriter::open(&dir, cfg.clone()).expect("open");
        let mut expected: Vec<Envelope> = Vec::new();

        expected.push(
            writer
                .append_durable(Record::Began {
                    run_id: 777,
                    monotonic_clock: crate::clock::MONOTONIC_CLOCK.to_owned(),
                    binary_sha256: [5u8; 32],
                })
                .expect("began"),
        );

        let m1 = [0x11u8; 16];
        let m2 = [0x22u8; 16];
        let c1 = [0xABu8; 32];
        let c2 = [0xCDu8; 32];
        let rfq1 = b"01234567-89ab-cdef-0123-456789abcdef";
        let rfq_unmatched = b"fedcba98-7654-3210-fedc-ba9876543210";
        let rfq_upper_fallback = b"01234567-89AB-CDEF-0123-456789ABCDEF";
        let base_ms: i64 = 1_765_480_000_000;

        let mut batch = Vec::new();
        let stamp = crate::clock::Stamp {
            wall_ns: 1_765_480_000_000_000_000,
            monotonic_ns: 9_000_000_000,
        };
        for i in 0..80u64 {
            let m = if i % 2 == 0 { m1 } else { m2 };
            let t = if i % 2 == 0 {
                b"KXBTC15M-26DEC11-B99000".as_slice()
            } else {
                b"KXETH15M-26DEC11-B3500".as_slice()
            };
            let px = u16::try_from(4800 + (i % 7) * 100).expect("px");
            batch.push((
                stamp,
                Record::Frame {
                    stream_id: 10,
                    origin: "kalshi".to_owned(),
                    channel: "ws/v2".to_owned(),
                    account: "acct-uuid".to_owned(),
                    direction: Direction::In,
                    kind: 2,
                    payload: build_sbe_t2(
                        1,
                        i + 1,
                        base_ms + i64::try_from(i).expect("i"),
                        1000 + i,
                        m,
                        px,
                        100,
                        1,
                        base_ms + i64::try_from(i).expect("i"),
                        t,
                    ),
                },
                StorageClass::Rolling,
            ));
            if i % 5 == 0 {
                batch.push((
                    stamp,
                    Record::Frame {
                        stream_id: 11,
                        origin: "kalshi".to_owned(),
                        channel: "ws/v2".to_owned(),
                        account: "acct-uuid".to_owned(),
                        direction: Direction::In,
                        kind: 2,
                        payload: build_sbe_t5(
                            2,
                            i / 5 + 1,
                            base_ms + i64::try_from(i).expect("i"),
                            m,
                            10_000 + i64::try_from(i).expect("i") * 5,
                            px,
                            px + 100,
                            t,
                        ),
                    },
                    StorageClass::Rolling,
                ));
                batch.push((
                    stamp,
                    Record::Frame {
                        stream_id: 12,
                        origin: "polymarket-us".to_owned(),
                        channel: "ws/markets".to_owned(),
                        account: String::new(),
                        direction: Direction::In,
                        kind: 1,
                        payload: format!(
                            "{{\"requestId\":\"req-{i}\",\"marketData\":{{\"marketSlug\":\"btc-up-5m\",\"bids\":[{{\"px\":\"0.48\",\"sz\":\"100\"}},{{\"px\":\"0.47\",\"sz\":\"250\"}}]}}}}"
                        )
                        .into_bytes(),
                    },
                    StorageClass::Rolling,
                ));
                batch.push((
                    stamp,
                    Record::Frame {
                        stream_id: 13,
                        origin: "coinbase".to_owned(),
                        channel: "ws/advanced".to_owned(),
                        account: String::new(),
                        direction: Direction::In,
                        kind: 1,
                        payload: format!(
                            "{{\"channel\":\"l2_data\",\"events\":[{{\"product_id\":\"BTC-USD\",\"updates\":[{{\"price_level\":\"99100.{i}\",\"new_quantity\":\"0.5\"}}]}}]}}"
                        )
                        .into_bytes(),
                    },
                    StorageClass::Rolling,
                ));
            }
        }
        // Add T=4 trade, T=16 create, matched T=17 delete, unmatched T=17, uppercase-UUID fallback,
        // and unknown future SBE schema template fallback.
        batch.push((
            stamp,
            Record::Frame {
                stream_id: 10,
                origin: "kalshi".to_owned(),
                channel: "ws/v2".to_owned(),
                account: "acct-uuid".to_owned(),
                direction: Direction::In,
                kind: 2,
                payload: build_sbe_t4(3, 1, base_ms, 250, 5100, [0x77u8; 16], b"KXBTC15M-26DEC11-B99000"),
            },
            StorageClass::Rolling,
        ));
        batch.push((
            stamp,
            Record::Frame {
                stream_id: 14,
                origin: "kalshi".to_owned(),
                channel: "ws/v2".to_owned(),
                account: "acct-uuid".to_owned(),
                direction: Direction::In,
                kind: 2,
                payload: build_sbe_t16(4, 1, base_ms, c1, rfq1, b"MVE-MKT-1", b"MVE-EV-1"),
            },
            StorageClass::Rolling,
        ));
        batch.push((
            stamp,
            Record::Frame {
                stream_id: 14,
                origin: "kalshi".to_owned(),
                channel: "ws/v2".to_owned(),
                account: "acct-uuid".to_owned(),
                direction: Direction::In,
                kind: 2,
                payload: build_sbe_t17(4, 2, base_ms + 9000, c1, rfq1, b"MVE-MKT-1", b"MVE-EV-1"),
            },
            StorageClass::Rolling,
        ));
        batch.push((
            stamp,
            Record::Frame {
                stream_id: 14,
                origin: "kalshi".to_owned(),
                channel: "ws/v2".to_owned(),
                account: "acct-uuid".to_owned(),
                direction: Direction::In,
                kind: 2,
                payload: build_sbe_t17(4, 3, base_ms + 9500, c2, rfq_unmatched, b"MVE-MKT-2", b"MVE-EV-2"),
            },
            StorageClass::Rolling,
        ));
        batch.push((
            stamp,
            Record::Frame {
                stream_id: 14,
                origin: "kalshi".to_owned(),
                channel: "ws/v2".to_owned(),
                account: "acct-uuid".to_owned(),
                direction: Direction::In,
                kind: 2,
                payload: build_sbe_t16(4, 4, base_ms + 9600, c1, rfq_upper_fallback, b"MVE-MKT-3", b"MVE-EV-3"),
            },
            StorageClass::Rolling,
        ));
        batch.push((
            stamp,
            Record::Frame {
                stream_id: 15,
                origin: "kalshi".to_owned(),
                channel: "ws/v2".to_owned(),
                account: "acct-uuid".to_owned(),
                direction: Direction::In,
                kind: 2,
                payload: vec![99, 0, 250, 0, 2, 0, 1, 0, 1, 2, 3, 4, 5],
            },
            StorageClass::Rolling,
        ));

        for (seq_cursor, (st, rec, _)) in (1u64..).zip(batch.iter()) {
            expected.push(Envelope {
                seq: Seq(seq_cursor),
                stamp: *st,
                record: rec.clone(),
            });
        }
        writer.append_batch_stamped(batch).expect("batch");
        // Pin an envelope inside seg_00000000 to verify pinned promotion works through columnar segments.
        expected.push(
            writer
                .append_durable_with_deps(
                    Record::Forecast {
                        cut: Seq(5),
                        model_training_cut: Seq(0),
                        listing_registry: "kalshi".to_owned(),
                        listing_code: "KXBTC15M-26DEC11-B99000".to_owned(),
                        probabilities: vec!["0.52".to_owned(), "0.48".to_owned()],
                        weights_sha256: [3u8; 32],
                        manifest_blob: None,
                    },
                    &[Seq(2)],
                )
                .expect("pin forecast"),
        );
        let stop_seq = writer.close("columnar-done").expect("close");
        assert_eq!(stop_seq.0, u64::try_from(expected.len()).expect("len"));

        // Verify all structured SBE templates (T=2, T=5, T=4, T=16 leg_bl=10, matched T=17, full T=17)
        // actually hit their dedicated columnar paths rather than silently falling back to raw_grouped!
        let all_seg_paths: Vec<PathBuf> = list_segments(&dir)
            .expect("list segs")
            .into_iter()
            .map(|(_, p)| p)
            .collect();
        let bench = crate::segment::benchmark_columnar_segments(&all_seg_paths, ZSTD_LEVEL_COMPACT)
            .expect("bench-compact");
        assert_eq!(bench.stats.kalshi_t2_frames, 80);
        assert_eq!(bench.stats.kalshi_t5_frames, 16);
        assert_eq!(bench.stats.kalshi_t4_frames, 1);
        assert_eq!(bench.stats.kalshi_t16_frames, 1);
        assert_eq!(bench.stats.kalshi_t17_matched_frames, 1);
        assert_eq!(bench.stats.kalshi_t17_full_frames, 1);

        // Offline compact_tape_dir compacts any remaining final uncompacted rolling segment too.
        let sum = compact_tape_dir(&dir, ZSTD_LEVEL_COMPACT).expect("compact_tape_dir");
        assert!(sum.segments_compacted + sum.segments_already_columnar >= 2);
        for (_, p) in list_segments(&dir).expect("list segs") {
            assert!(
                crate::segment::is_segment_columnar(&p).expect("is_columnar"),
                "expected {} to be SACOL001 columnar",
                p.display()
            );
        }

        // Exact 100% bit-identical replay through TapeReader over compacted SACOL001 segments!
        let mut reader = TapeReader::open(&dir).expect("open reader");
        let mut got = Vec::new();
        while let Some(env) = reader.read_next().expect("read") {
            got.push(env);
        }
        assert_eq!(got.len(), expected.len() + 1);
        for (idx, exp) in expected.iter().enumerate() {
            assert_eq!(&got[idx], exp, "bit-exact mismatch at seq {idx}");
        }

        // O(1) reopen via MarketSegmentSealed receipts preserves exact next_seq, and pruning a
        // compacted SACOL001 segment promotes pinned Seq(2) verbatim and archives cleanly.
        let arch = fresh_dir("columnar-arch");
        let cfg_prune = TapeConfig {
            max_segment_bytes: 64 * 1024,
            rolling_segment_bytes: Some(8 * 1024),
            compact_rolling: true,
            blob_dir: None,
        };
        let writer2 = TapeWriter::open(&dir, cfg_prune.clone()).expect("o1 reopen");
        assert_eq!(
            writer2.next_seq().0,
            u64::try_from(expected.len() + 1).expect("next")
        );
        // Append rolling frames, then prune the compacted seg_00000000.zst on its receipt.
        let mut extra = Vec::new();
        for k in 0..40u64 {
            extra.push((
                stamp,
                rolling_frame(&format!("post-reopen-{k}"), 400),
                StorageClass::Rolling,
            ));
        }
        writer2.append_batch_stamped(extra).expect("post-reopen batch");
        archive_as_recorder(&dir, &arch, "seg_00000000.zst");
        assert_eq!(
            writer2.prune_archived(writer2.next_seq()).expect("prune"),
            vec![0]
        );
        writer2.close("reopen-close").expect("close2");

        // Replaying with archive MUST reconstruct every single record from Seq(0) bit-for-bit,
        // and local replay without archive MUST still carry promoted pinned Seq(2)!
        let mut arch_reader = TapeReader::open_with_archive(&dir, &arch).expect("archive reader");
        let mut arch_count = 0u64;
        while let Some(env) = arch_reader.read_next().expect("arch read") {
            if let Some(exp) = expected.get(usize::try_from(arch_count).expect("idx")) {
                assert_eq!(&env, exp, "archived columnar mismatch at seq {arch_count}");
            }
            assert_eq!(env.seq, Seq(arch_count));
            arch_count += 1;
        }
        assert!(arch_count > u64::try_from(expected.len() + 40).expect("count"));

        let mut local_reader = TapeReader::open(&dir).expect("local reader");
        let mut saw_promoted_seq2 = false;
        while let Some(env) = local_reader.read_next().expect("local read") {
            if env.seq == Seq(2) {
                assert_eq!(env, expected[2]);
                saw_promoted_seq2 = true;
            }
        }
        assert!(
            saw_promoted_seq2,
            "pinned Seq(2) must be promoted verbatim before pruning compacted SACOL001 segment"
        );

        // Adversarial control 1: corrupting a byte inside a compacted SACOL001 segment MUST fail
        // closed on verify_closed_envelopes.
        let corrupt_path = dir.join("corrupt_columnar.zst");
        let arch_seg0 = arch.join("seg_00000000.zst");
        assert!(
            crate::segment::is_segment_columnar(&arch_seg0).expect("archived seg0 columnar"),
            "archived seg_00000000.zst must be SACOL001 columnar"
        );
        let mut raw_col = fs::read(&arch_seg0).expect("read arch seg0");
        let mid = raw_col.len() / 2;
        raw_col[mid] ^= 0xff;
        fs::write(&corrupt_path, &raw_col).expect("write corrupt");
        assert!(
            verify_closed_envelopes(&corrupt_path).is_err(),
            "corrupted SACOL001 segment must fail verification"
        );
        let _ = fs::remove_file(&corrupt_path);

        // Adversarial control 2: tampering size of a surviving sealed non-final rolling segment
        // MUST fail closed on TapeWriter::open.
        let surviving = list_segments(&dir).expect("list surviving");
        assert!(surviving.len() >= 2, "expected >=2 surviving rolling segments");
        {
            let mut f = OpenOptions::new()
                .append(true)
                .open(&surviving[0].1)
                .expect("open surviving seg 0");
            f.write_all(b"tamper").expect("tamper");
        }
        let err = match TapeWriter::open(&dir, cfg_prune) {
            Ok(_) => panic!("tampered sealed compacted market segment must fail TapeWriter::open"),
            Err(e) => e,
        };
        assert_eq!(err.kind(), io::ErrorKind::InvalidData);

        let _ = fs::remove_dir_all(&arch);

        // Adversarial control 2: conflicting seq_runs in duplicate MarketSegmentSealed MUST fail closed.
        let mut rs = RetentionState::default();
        rs.apply(RetentionRecord::MarketSegmentSealed {
            segment_index: 0,
            file_sha256: [1u8; 32],
            file_bytes: 100,
            seq_runs: vec![SeqRun {
                start: 1,
                end_inclusive: 10,
            }],
        })
        .expect("first seal");
        // Same seq_runs with updated compacted hash/size succeeds.
        rs.apply(RetentionRecord::MarketSegmentSealed {
            segment_index: 0,
            file_sha256: [2u8; 32],
            file_bytes: 20,
            seq_runs: vec![SeqRun {
                start: 1,
                end_inclusive: 10,
            }],
        })
        .expect("compacted receipt update");
        // Different seq_runs MUST fail closed!
        let conflict = rs.apply(RetentionRecord::MarketSegmentSealed {
            segment_index: 0,
            file_sha256: [3u8; 32],
            file_bytes: 20,
            seq_runs: vec![SeqRun {
                start: 1,
                end_inclusive: 9,
            }],
        });
        assert!(conflict.is_err());

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn stream_id_base_advances_monotonically_across_restarts_and_legacy_reopens() {
        let dir = fresh_dir("stream-epoch");
        // Run 0 (fresh tape): stream_id_base == 1.
        {
            let w0 = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open run 0");
            assert_eq!(w0.stream_id_base(), 1);
            w0.append_durable(Record::Began {
                run_id: 1,
                monotonic_clock: crate::clock::MONOTONIC_CLOCK.to_owned(),
                binary_sha256: [1u8; 32],
            })
            .expect("began 0");
            w0.close("stop 0").expect("close 0");
        }
        // Run 1 (restart on same tape): stream_id_base == (1 << 32) | 1.
        {
            let w1 = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open run 1");
            assert_eq!(w1.stream_id_base(), (1u64 << 32) | 1);
            w1.close("stop 1").expect("close 1");
        }
        // Run 2 (second restart): stream_id_base == (2 << 32) | 1.
        {
            let w2 = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open run 2");
            assert_eq!(w2.stream_id_base(), (2u64 << 32) | 1);
            w2.close("stop 2").expect("close 2");
        }
        // Legacy reopened tape missing `.stream_epoch` with `next_seq > 0` MUST NOT reuse epoch 0!
        let _ = fs::remove_file(dir.join(STREAM_EPOCH_FILE));
        {
            let w_leg = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open legacy");
            assert_eq!(w_leg.stream_id_base(), (1u64 << 32) | 1);
            w_leg.close("stop leg").expect("close leg");
        }
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn append_durable_with_prefix_pins_intervening_receipts_survives_pruning_and_advances_watermark() {
        let dir = fresh_dir("prefix-pin-watermark");
        let cfg = TapeConfig {
            max_segment_bytes: 64 * 1024,
            rolling_segment_bytes: Some(2048),
            compact_rolling: false,
            blob_dir: None,
        };
        let arch = fresh_dir("prefix-pin-arch");
        let writer = TapeWriter::open(&dir, cfg).expect("open");
        assert_eq!(writer.durable_contiguous_watermark(), None);

        let began = writer
            .append_durable(Record::Began {
                run_id: 1,
                monotonic_clock: crate::clock::MONOTONIC_CLOCK.to_owned(),
                binary_sha256: [0x11; 32],
            })
            .expect("began");
        assert_eq!(began.seq, Seq(0));
        assert_eq!(writer.durable_contiguous_watermark(), Some(Seq(0)));

        // Intervening rolling frames (Seq 1..=6) before durable forecast at Seq 7.
        for i in 1u64..=6 {
            let env = writer
                .append_with_class(
                    Record::Frame {
                        stream_id: 1,
                        origin: "kalshi".to_owned(),
                        channel: "ws/v2".to_owned(),
                        account: String::new(),
                        direction: Direction::In,
                        kind: 1,
                        payload: format!("{{\"tick\":{i},\"pad\":\"{}\"}}", "x".repeat(160))
                            .into_bytes(),
                    },
                    StorageClass::Rolling,
                )
                .expect("rolling frame");
            assert_eq!(env.seq, Seq(i));
        }
        // Watermark stays at Seq(0) until durable barrier commits.
        assert_eq!(writer.durable_contiguous_watermark(), Some(Seq(0)));

        let fc = writer
            .append_durable_with_prefix(
                Record::Forecast {
                    cut: Seq(4),
                    model_training_cut: Seq(0),
                    listing_registry: "kalshi".to_owned(),
                    listing_code: "KXBTC-1".to_owned(),
                    probabilities: vec!["1/3".to_owned(), "2/3".to_owned()],
                    weights_sha256: [0x55; 32],
                    manifest_blob: Some(([0xAB; 32], 1234)),
                },
                Seq(1),
            )
            .expect("durable forecast with O(1) prefix pin");
        assert_eq!(fc.seq, Seq(7));
        assert_eq!(writer.durable_contiguous_watermark(), Some(Seq(7)));

        // Stream additional unpinned rolling frames so multiple unpinned segments rotate & prune
        // while range-pinned `seg_00000000.zst` stays intact on disk with ZERO `retention.zst`
        // envelope-copy bloat!
        for i in 8u64..=80 {
            writer
                .append_with_class(
                    Record::Frame {
                        stream_id: 1,
                        origin: "kalshi".to_owned(),
                        channel: "ws/v2".to_owned(),
                        account: String::new(),
                        direction: Direction::In,
                        kind: 1,
                        payload: format!("{{\"after\":{i},\"pad\":\"{}\"}}", "y".repeat(200))
                            .into_bytes(),
                    },
                    StorageClass::Rolling,
                )
                .expect("post rolling");
        }
        // The recorder archives every closed segment, the range-pinned first one included.
        // Pruning removes the unpinned ones and leaves the pinned one on disk.
        let archived = writer.archive_closed_to(&arch).expect("archive");
        assert!(archived.contains(&0));
        let pruned = writer.prune_archived(writer.next_seq()).expect("prune");
        assert!(!pruned.is_empty() && !pruned.contains(&0));
        // Everything closed is receipted, so a second pass has nothing to archive.
        assert!(writer.archive_closed_to(&arch).expect("archive").is_empty());
        writer.close("done").expect("close");
        let _ = fs::remove_dir_all(&arch);

        // Replay MUST contain EVERY single seq in [0..=7] verbatim (including intervening
        // Seq 5 and Seq 6 after cut=4 up to physical append Seq 7!) kept intact on disk via
        // segment-level `EvidenceRangePin` (0 promoted envelopes), while later unpinned rolling
        // segments were pruned cleanly!
        let mut reader = TapeReader::open(&dir).expect("reopen");
        let mut seen = BTreeSet::new();
        let mut saw_manifest = false;
        while let Some(env) = reader.read_next().expect("read") {
            seen.insert(env.seq.0);
            if env.seq == Seq(7) {
                if let Record::Forecast {
                    manifest_blob: Some((sha, bytes)),
                    ..
                } = env.record
                {
                    assert_eq!(sha, [0xAB; 32]);
                    assert_eq!(bytes, 1234);
                    saw_manifest = true;
                }
            }
        }
        assert!(saw_manifest, "manifest_blob must survive durable round-trip");
        for s in 0u64..=7 {
            assert!(
                seen.contains(&s),
                "range-pinned evidence seq {s} must survive rolling pruning verbatim"
            );
        }
        assert!(
            dir.join(market_segment_name(0)).exists(),
            "range-pinned seg_00000000.zst must remain intact on disk in O(1)"
        );
        assert_eq!(
            reader.retention_summary().promoted_envelopes,
            0,
            "EvidenceRangePin must NOT bloat retention.zst with per-envelope PromotedEnvelope copies"
        );
        assert!(
            reader.retention_summary().pruned_segments > 0,
            "unpinned rolling segments after the pinned prefix must still prune cleanly"
        );
        // Reopening the tape after non-prefix pruning MUST also succeed cleanly!
        let w_reopen = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("reopen after range-pin prune");
        w_reopen.close("reopen done").expect("close reopen");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn crash_between_rolling_sync_and_ledger_commit_preserves_durable_prefix() {
        let dir = fresh_dir("crash-between-stores");
        // Write Began (0), rolling frames (1..=3), and durable Forecast with prefix pin (4).
        {
            let w = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open");
            w.append_durable(Record::Began {
                run_id: 1,
                monotonic_clock: crate::clock::MONOTONIC_CLOCK.to_owned(),
                binary_sha256: [0x22; 32],
            })
            .expect("began");
            for i in 1u64..=3 {
                w.append_with_class(
                    Record::Frame {
                        stream_id: 1,
                        origin: "kalshi".to_owned(),
                        channel: "ws/v2".to_owned(),
                        account: String::new(),
                        direction: Direction::In,
                        kind: 1,
                        payload: format!("{{\"r\":{i}}}").into_bytes(),
                    },
                    StorageClass::Rolling,
                )
                .expect("rolling");
            }
            let fc = w
                .append_durable_with_prefix(
                    Record::Forecast {
                        cut: Seq(3),
                        model_training_cut: Seq(0),
                        listing_registry: "kalshi".to_owned(),
                        listing_code: "KX-CRASH".to_owned(),
                        probabilities: vec!["1/2".to_owned(), "1/2".to_owned()],
                        weights_sha256: [0x33; 32],
                        manifest_blob: Some(([0xCD; 32], 512)),
                    },
                    Seq(1),
                )
                .expect("durable forecast");
            assert_eq!(fc.seq, Seq(4));
            assert_eq!(w.durable_contiguous_watermark(), Some(Seq(4)));
            // Drop writer WITHOUT close() to simulate power loss right after durable forecast!
            std::mem::drop(w);
        }

        // Simulate crash AFTER rolling sync on seq 5 (valid rolling) + partial torn garbage
        // appended to ledger_00000000.zst (interrupted second commit before ledger fsync!).
        {
            let ledger_path = dir.join(ledger_segment_name(0));
            let mut f = OpenOptions::new()
                .append(true)
                .open(&ledger_path)
                .expect("open ledger");
            use std::io::Write as _;
            f.write_all(b"\x28\xb5\x2f\xfdCORRUPT_UNCOMMITTED_FORECAST_TAIL")
                .expect("append torn ledger tail");
            f.sync_all().expect("sync");
        }

        // Reopen MUST cleanly truncate the uncommitted torn ledger tail while preserving the
        // ENTIRE committed durable prefix [0..=4] across both rolling and permanent stores!
        {
            let w2 = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("recover after crash");
            assert_eq!(w2.next_seq(), Seq(5));
            assert_eq!(w2.durable_contiguous_watermark(), Some(Seq(4)));
            w2.close("recovered").expect("close");
        }
        let mut reader = TapeReader::open(&dir).expect("read recovered");
        let mut seqs = Vec::new();
        while let Some(env) = reader.read_next().expect("read") {
            seqs.push(env.seq.0);
        }
        assert_eq!(seqs, vec![0, 1, 2, 3, 4, 5]);

        // Adversarial control: corrupting a RANGE-PINNED rolling frame (Seq 3) MUST NOT be
        // silently swallowed as TornTailDropped — TapeWriter::open MUST fail closed!
        let dir_adv = fresh_dir("crash-pinned-refused");
        {
            let w = TapeWriter::open(&dir_adv, TapeConfig::unbounded()).expect("open adv");
            w.append_durable(Record::Began {
                run_id: 1,
                monotonic_clock: crate::clock::MONOTONIC_CLOCK.to_owned(),
                binary_sha256: [0x44; 32],
            })
            .expect("began");
            w.append_with_class(
                Record::Frame {
                    stream_id: 1,
                    origin: "kalshi".to_owned(),
                    channel: "ws/v2".to_owned(),
                    account: String::new(),
                    direction: Direction::In,
                    kind: 1,
                    payload: b"{\"pinned\":1}".to_vec(),
                },
                StorageClass::Rolling,
            )
            .expect("rolling 1");
            w.append_durable_with_prefix(
                Record::Forecast {
                    cut: Seq(1),
                    model_training_cut: Seq(0),
                    listing_registry: "kalshi".to_owned(),
                    listing_code: "KX-PIN".to_owned(),
                    probabilities: vec!["1/2".to_owned(), "1/2".to_owned()],
                    weights_sha256: [0x77; 32],
                    manifest_blob: None,
                },
                Seq(1),
            )
            .expect("pinned forecast");
            std::mem::drop(w);
        }
        // Truncate seg_00000000.zst to corrupt bytes so pinned Seq(1) is lost on disk.
        fs::write(dir_adv.join(market_segment_name(0)), b"\x28\xb5\x2f\xfdBAD")
            .expect("corrupt pinned rolling seg");
        assert!(
            TapeWriter::open(&dir_adv, TapeConfig::unbounded()).is_err(),
            "recovery MUST refuse TornTailDropped when a range-pinned sequence is missing"
        );
        let _ = fs::remove_dir_all(&dir);
        let _ = fs::remove_dir_all(&dir_adv);
    }

    #[test]
    fn open_at_run_seeks_began_across_multiple_runs_and_rejects_non_began_cut() {
        let dir = fresh_dir("open-at-run");
        let run1_began_seq;
        // Run 0: Began (0), rolling (1..=3), Stopped (4) -> sealed!
        {
            let w0 = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open 0");
            w0.append_durable(Record::Began {
                run_id: 1,
                monotonic_clock: crate::clock::MONOTONIC_CLOCK.to_owned(),
                binary_sha256: [0x01; 32],
            })
            .expect("began 0");
            for i in 1u64..=3 {
                w0.append_with_class(
                    Record::Frame {
                        stream_id: 1,
                        origin: "kalshi".to_owned(),
                        channel: "ws/v2".to_owned(),
                        account: String::new(),
                        direction: Direction::In,
                        kind: 1,
                        payload: format!("{{\"run0\":{i}}}").into_bytes(),
                    },
                    StorageClass::Rolling,
                )
                .expect("r0");
            }
            w0.close("stop 0").expect("close 0");
        }
        // Run 1: Began (5), rolling (6..=8), ledger frame (9), Stopped (10) -> sealed!
        {
            let w1 = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open 1");
            let b1 = w1
                .append_durable(Record::Began {
                    run_id: 2,
                    monotonic_clock: crate::clock::MONOTONIC_CLOCK.to_owned(),
                    binary_sha256: [0x02; 32],
                })
                .expect("began 1");
            run1_began_seq = b1.seq;
            assert_eq!(run1_began_seq, Seq(5));
            for i in 6u64..=8 {
                w1.append_with_class(
                    Record::Frame {
                        stream_id: w1.stream_id_base(),
                        origin: "kalshi".to_owned(),
                        channel: "ws/v2".to_owned(),
                        account: String::new(),
                        direction: Direction::In,
                        kind: 1,
                        payload: format!("{{\"run1\":{i}}}").into_bytes(),
                    },
                    StorageClass::Rolling,
                )
                .expect("r1");
            }
            w1.append_with_class(
                Record::Frame {
                    stream_id: w1.stream_id_base(),
                    origin: "kalshi".to_owned(),
                    channel: "rest/events_open".to_owned(),
                    account: String::new(),
                    direction: Direction::In,
                    kind: 200,
                    payload: b"{}".to_vec(),
                },
                StorageClass::Permanent,
            )
            .expect("r1 ledger");
            w1.close("stop 1").expect("close 1");
        }

        // Positive control: open_at_run(Seq(5)) starts strictly at run 1 Began and reads [5..=10].
        let mut r1 = TapeReader::open_at_run(&dir, run1_began_seq).expect("open_at_run 5");
        let mut got = Vec::new();
        while let Some(env) = r1.read_next().expect("read") {
            got.push(env.seq.0);
        }
        assert_eq!(got, vec![5, 6, 7, 8, 9, 10]);

        // Adversarial controls: non-Began seq (Seq(6) rolling, Seq(9) ledger frame, Seq(4) Stopped)
        // and missing future seq (Seq(999)) MUST all be rejected!
        assert!(TapeReader::open_at_run(&dir, Seq(6)).is_err());
        assert!(TapeReader::open_at_run(&dir, Seq(9)).is_err());
        assert!(TapeReader::open_at_run(&dir, Seq(4)).is_err());
        assert!(TapeReader::open_at_run(&dir, Seq(999)).is_err());

        // open_at starts at any record, whichever store holds it: a rolling record inside run 1
        // (7), the run's permanent frame (9), the previous run's Stopped (4), and from the start.
        let read_from = |seq: u64| {
            let mut reader = TapeReader::open_at(&dir, Seq(seq)).expect("open_at");
            let mut got = Vec::new();
            while let Some(env) = reader.read_next().expect("read") {
                got.push(env.seq.0);
            }
            got
        };
        assert_eq!(read_from(7), vec![7, 8, 9, 10]);
        assert_eq!(read_from(9), vec![9, 10]);
        assert_eq!(read_from(4), vec![4, 5, 6, 7, 8, 9, 10]);
        assert_eq!(read_from(0), (0..=10).collect::<Vec<u64>>());
        // Past the tape's last record there is nothing yet to read.
        assert_eq!(read_from(11), Vec::<u64>::new());

        // Partial-receipt safety control: removing `retention.zst` (no sealed receipts at all, or
        // only later receipts) MUST still find run 1 cleanly without skipping unreceipted segments,
        // and MUST still reject any unaccounted gap inside run 1!
        let dir_noreceipt = fresh_dir("open-at-run-no-receipt");
        fs::create_dir_all(&dir_noreceipt).expect("mkdir");
        for entry in fs::read_dir(&dir).expect("readdir") {
            let entry = entry.expect("entry");
            let name = entry.file_name();
            if name != RETENTION_FILE && entry.path().is_file() {
                fs::copy(entry.path(), dir_noreceipt.join(name)).expect("copy");
            }
        }
        let mut r_noreceipt =
            TapeReader::open_at_run(&dir_noreceipt, run1_began_seq).expect("open without receipts");
        let mut got_nr = Vec::new();
        while let Some(env) = r_noreceipt.read_next().expect("read nr") {
            got_nr.push(env.seq.0);
        }
        assert_eq!(got_nr, vec![5, 6, 7, 8, 9, 10]);

        // Unaccounted gap inside run 1 (remove seg_00000001.zst carrying seq 6..=8) MUST fail!
        fs::remove_file(dir_noreceipt.join(market_segment_name(1))).expect("remove run1 seg");
        let mut r_gap = TapeReader::open_at_run(&dir_noreceipt, run1_began_seq).expect("open gap");
        let mut saw_gap_err = false;
        while let Some(res) = match r_gap.read_next() {
            Ok(Some(env)) => Some(Ok(env)),
            Ok(None) => None,
            Err(e) => Some(Err(e)),
        } {
            if res.is_err() {
                saw_gap_err = true;
                break;
            }
        }
        assert!(
            saw_gap_err,
            "open_at_run MUST fail closed on an unaccounted gap inside the requested run"
        );

        // That copy now holds run 1's permanent records and none of its rolling ones, with no
        // receipts: a ledger-only copy. Capped at zero rolling records, the reader starts at the
        // run and yields exactly what a capped read of the whole tape yields from there on.
        let ledgers = |mut reader: TapeReader| {
            let mut seqs = Vec::new();
            while let Some(env) = reader.read_next().expect("capped read") {
                seqs.push(env.seq.0);
            }
            seqs
        };
        let from_run = ledgers(
            TapeReader::open_at_run_with_rolling_limit(&dir_noreceipt, run1_began_seq, 0)
                .expect("open at run, capped"),
        );
        let whole = ledgers(TapeReader::open_with_rolling_limit(&dir_noreceipt, 0).expect("capped"));
        assert_eq!(from_run, [5, 9, 10]);
        assert_eq!(
            from_run,
            whole
                .into_iter()
                .filter(|seq| *seq >= run1_began_seq.0)
                .collect::<Vec<_>>()
        );
        // The cap does not relax what a run is: a sequence that is not a run boundary is refused.
        assert!(TapeReader::open_at_run_with_rolling_limit(&dir_noreceipt, Seq(9), 0).is_err());
        let _ = fs::remove_dir_all(&dir_noreceipt);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn compact_retention_manifest_deduplicates_sealed_receipts_and_preserves_exact_reopen() {
        let dir = fresh_dir("compact-retention");
        {
            let w = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open");
            w.append_durable(Record::Began {
                run_id: 1,
                monotonic_clock: crate::clock::MONOTONIC_CLOCK.to_owned(),
                binary_sha256: [0x11; 32],
            })
            .expect("began");
            for i in 1u64..=10 {
                w.append_with_class(
                    Record::Frame {
                        stream_id: 1,
                        origin: "kalshi".to_owned(),
                        channel: "ws/v2".to_owned(),
                        account: String::new(),
                        direction: Direction::In,
                        kind: 1,
                        payload: format!("{{\"k\":{i}}}").into_bytes(),
                    },
                    StorageClass::Rolling,
                )
                .expect("rolling");
            }
            w.append_durable_with_prefix(
                Record::Forecast {
                    cut: Seq(10),
                    model_training_cut: Seq(0),
                    listing_registry: "kalshi".to_owned(),
                    listing_code: "KX-RET".to_owned(),
                    probabilities: Vec::new(),
                    weights_sha256: [0x22; 32],
                    manifest_blob: Some(([0x33; 32], 64)),
                },
                Seq(1),
            )
            .expect("forecast");
            w.close("done").expect("close");
        }
        // Compact rolling segment (adds a second MarketSegmentSealed receipt for seg_0) then
        // compact retention.zst and verify record count drops while TapeWriter::open + TapeReader
        // remain 100% exact (including sealed `is_last` O(1) reopen!).
        let _ = compact_tape_dir(&dir, 3).expect("compact rolling");
        let sum = compact_retention_manifest(&dir).expect("compact retention");
        assert!(sum.records_after < sum.records_before);
        let w2 = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("o1 reopen after compact");
        assert_eq!(w2.next_seq(), Seq(13));
        w2.close("done2").expect("close2");

        let mut reader = TapeReader::open(&dir).expect("read");
        let mut count = 0u64;
        while let Some(env) = reader.read_next().expect("next") {
            assert_eq!(env.seq.0, count);
            count += 1;
        }
        assert_eq!(count, 14);

        // Verify `open_at_run` seeks cleanly through `VerifiedPrefix` checkpoint.
        let mut r_seek = TapeReader::open_at_run(&dir, Seq(0)).expect("open_at_run on prefix");
        assert!(matches!(
            r_seek.read_next().expect("began"),
            Some(Envelope {
                seq: Seq(0),
                record: Record::Began { .. },
                ..
            })
        ));

        // Adversarial control: mutating 1 byte (changing length) of a checkpointed ledger segment
        // MUST fail closed on `TapeWriter::open`!
        let mut bytes = fs::read(dir.join(ledger_segment_name(0))).expect("read ledger 0");
        bytes.push(0u8);
        fs::write(dir.join(ledger_segment_name(0)), bytes).expect("corrupt ledger 0");
        assert!(
            TapeWriter::open(&dir, TapeConfig::unbounded()).is_err(),
            "checkpointed segment size mismatch MUST fail closed"
        );
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn compact_retention_manifest_backfills_unsealed_segments_and_never_creates_straddling_prefix() {
        let dir = fresh_dir("compact-straddle");
        {
            let w = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open");
            // Interleave permanent & rolling records so rolling seg_0 spans across ledger records.
            w.append_durable(Record::Began {
                run_id: 1,
                monotonic_clock: crate::clock::MONOTONIC_CLOCK.to_owned(),
                binary_sha256: [0x11; 32],
            })
            .expect("began");
            for i in 0u64..6 {
                w.append_with_class(
                    Record::Frame {
                        stream_id: 1,
                        origin: "kalshi".to_owned(),
                        channel: "ws/v2".to_owned(),
                        account: String::new(),
                        direction: Direction::In,
                        kind: 1,
                        payload: format!("{{\"i\":{i}}}").into_bytes(),
                    },
                    StorageClass::Rolling,
                )
                .expect("rolling");
                if i == 2 {
                    w.append_durable(Record::Frame {
                        stream_id: 1,
                        origin: "kalshi".to_owned(),
                        channel: "rest/balance".to_owned(),
                        account: "a".to_owned(),
                        direction: Direction::In,
                        kind: 200,
                        payload: b"{\"balance\":100}".to_vec(),
                    })
                    .expect("permanent frame");
                }
            }
            // Drop writer WITHOUT calling close() (simulating legacy abrupt SIGTERM unsealed tail!).
            std::mem::drop(w);
        }
        // Reopen recovers the unsealed tail, then compact_retention_manifest backfills its
        // receipts and collapses into a non-straddling VerifiedPrefix cleanly.
        {
            let w2 = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("recover open");
            w2.close("clean").expect("clean close");
        }
        let sum = compact_retention_manifest(&dir).expect("compact with backfilled segments");
        assert_eq!(sum.records_after, 1, "all segments collapse into 1 VerifiedPrefix");
        let w3 = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("reopen after compact");
        assert_eq!(w3.next_seq(), Seq(9));
        w3.close("done").expect("done");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn take_custody_records_custody_recovered_when_write_ahead_seq_exceeds_reopened_tape_seq() {
        let dir = fresh_dir("custody_recovered");
        // 1. Seed a normal tape with records 0..=2 (`next_seq == 3`).
        {
            let w = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("seed open");
            for i in 0u64..3 {
                w.append_durable(Record::Stopped {
                    reason: format!("seed-{i}"),
                })
                .expect("seed record");
            }
            w.close("seed").expect("seed close");
        }
        // 2. Simulate an abrupt crash where transient market frames 3..=9 never reached disk,
        //    while an OrderIntent at original seq 10 WAS durably synced in `write_ahead`.
        {
            let (mut custody, held) = crate::custody::Custody::open(&dir).expect("open custody");
            assert!(held.is_empty());
            custody
                .append(&Envelope {
                    seq: Seq(10),
                    stamp: crate::clock::Stamp {
                        wall_ns: 100,
                        monotonic_ns: 100,
                    },
                    record: Record::OrderIntent {
                        client_order_id: "crashed-ord".to_owned(),
                        origin: "kalshi".to_owned(),
                        account: "acct".to_owned(),
                        asset: "USD".to_owned(),
                        worst_debit: "1.00".to_owned(),
                        worst_loss: "1.00".to_owned(),
                        deadline_monotonic_ns: 200,
                        payload: b"{}".to_vec(),
                    },
                })
                .expect("write custody wal");
            // Also include an already-persisted record (seq 1 < next_seq 3) and an equal-seq
            // record (seq 11 -> re-sequenced to 4 < 11).
            custody
                .append(&Envelope {
                    seq: Seq(1),
                    stamp: crate::clock::Stamp {
                        wall_ns: 10,
                        monotonic_ns: 10,
                    },
                    record: Record::Stopped {
                        reason: "already-on-tape".to_owned(),
                    },
                })
                .expect("write old wal");
        }
        // 3. Reopen: `w.close("seed")` wrote Seq(3), so `take_custody` recovers seq 10 onto tape
        //    seq 4 (`next_seq == 5`) and commits CustodyRecovered { tape_seq: 4, original_seq: 10 }.
        {
            let w2 = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("recover open");
            assert_eq!(w2.next_seq(), Seq(5));
            w2.close("recovered").expect("close recovered");
        }
        let mut reader = TapeReader::open(&dir).expect("open reader");
        assert_eq!(reader.custody_original_seq(Seq(0)).expect("q0"), None);
        assert_eq!(reader.custody_original_seq(Seq(3)).expect("q3"), None);
        assert_eq!(
            reader.custody_original_seq(Seq(4)).expect("q4"),
            Some(Seq(10)),
            "recovered record must carry its pre-crash original_seq"
        );
        assert_eq!(reader.custody_original_seq(Seq(5)).expect("q5"), None);
        let mut recs = Vec::new();
        while let Some(env) = reader.read_next().expect("read") {
            recs.push(env);
        }
        assert_eq!(recs.len(), 6, "3 seed + 1 seed-close + 1 recovered + 1 close");
        assert_eq!(recs[4].seq, Seq(4));
        assert!(matches!(
            &recs[4].record,
            Record::OrderIntent { client_order_id, .. } if client_order_id == "crashed-ord"
        ));
        // Compaction MUST preserve CustodyRecovered metadata across VerifiedPrefix collapse.
        compact_retention_manifest(&dir).expect("compact preserves custody_recovered");
        let mut reader2 = TapeReader::open(&dir).expect("reopen after compact");
        assert_eq!(
            reader2.custody_original_seq(Seq(4)).expect("q4 after compact"),
            Some(Seq(10))
        );
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn custody_lane_separates_segments_skips_ledger_and_market_and_handles_legacy_prefix() {
        // Part 1: Fresh tape with custody lane activated at Seq(0).
        let dir = fresh_dir("custody-lane-fresh");
        {
            let w = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open fresh");
            assert_eq!(w.activate_custody_lane().expect("activate"), Seq(0));
            let b = w
                .append_durable(Record::Began {
                    run_id: 1,
                    monotonic_clock: crate::clock::MONOTONIC_CLOCK.to_owned(),
                    binary_sha256: [7u8; 32],
                })
                .expect("began");
            assert_eq!(b.seq, Seq(0));
            let cat = w
                .append_with_class(rolling_frame("catalog-dump", 1), StorageClass::Permanent)
                .expect("catalog");
            assert_eq!(cat.seq, Seq(1));
            let mkt = w
                .append_with_class(rolling_frame("l2-tick", 2), StorageClass::Rolling)
                .expect("market");
            assert_eq!(mkt.seq, Seq(2));
            let cust = w
                .append_with_class(rolling_frame("private-fill", 3), StorageClass::Custody)
                .expect("custody");
            assert_eq!(cust.seq, Seq(3));
            let cat2 = w
                .append_with_class(rolling_frame("catalog-dump-2", 4), StorageClass::Permanent)
                .expect("catalog2");
            assert_eq!(cat2.seq, Seq(4));
            assert_eq!(w.close("done").expect("close"), Seq(5));
        }

        assert_eq!(list_custody_segments(&dir).expect("cust").len(), 1);
        assert_eq!(list_ledger_segments(&dir).expect("ledg").len(), 1);
        assert_eq!(list_segments(&dir).expect("mkt").len(), 1);

        // Full reader merges all 3 lanes in exact ascending order [0..=5].
        let mut full = TapeReader::open(&dir).expect("full");
        let mut full_seqs = Vec::new();
        while let Some(env) = full.read_next().expect("read full") {
            full_seqs.push(env.seq.0);
        }
        assert_eq!(full_seqs, vec![0, 1, 2, 3, 4, 5]);

        // open_at_run finds Began inside custody_00000000.zst.
        let mut run = TapeReader::open_at_run(&dir, Seq(0)).expect("open_at_run custody began");
        assert_eq!(run.read_next().expect("began").expect("some").seq, Seq(0));

        // open_at_permanent reads custody + ledger, skipping rolling seg_*.zst.
        let mut perm = TapeReader::open_at_permanent(&dir, Seq(0)).expect("open_at_permanent");
        let mut perm_seqs = Vec::new();
        while let Some(env) = perm.read_next().expect("read perm") {
            perm_seqs.push(env.seq.0);
        }
        assert_eq!(perm_seqs, vec![0, 1, 3, 4, 5]);

        // Compaction preserves CustodyLaneActivated & CustodySegmentSealed cleanly.
        compact_retention_manifest(&dir).expect("compact fresh custody lane");

        // Adversarial control: corrupt BOTH ledger_00000000.zst and seg_00000000.zst;
        // open_at_custody(Seq(0)) MUST NOT even open them and still returns [0, 3, 5]!
        fs::write(dir.join(ledger_segment_name(0)), b"corrupt-ledger").expect("corrupt ledger");
        fs::write(dir.join(market_segment_name(0)), b"corrupt-market").expect("corrupt market");
        let mut cust_reader = TapeReader::open_at_custody(&dir, Seq(0)).expect("open_at_custody");
        let mut cust_seqs = Vec::new();
        while let Some(env) = cust_reader.read_next().expect("read custody") {
            cust_seqs.push(env.seq.0);
        }
        assert_eq!(cust_seqs, vec![0, 3, 5]);
        let _ = fs::remove_dir_all(&dir);

        // Part 2: Legacy upgrade mid-tape — Run 1 writes legacy ledger + seg; Run 2 activates
        // custody lane at Seq(4). open_at_custody(Seq(0)) reads legacy permanent [0, 2, 3]
        // (skipping rolling 1), then switches to custody_* at Seq(4) reading [4, 7, 8]
        // (skipping post-activation ledger 5 and rolling 6).
        let dir2 = fresh_dir("custody-lane-upgrade");
        {
            let w1 = TapeWriter::open(&dir2, TapeConfig::unbounded()).expect("open legacy");
            assert_eq!(
                w1.append_durable(Record::Began {
                    run_id: 1,
                    monotonic_clock: crate::clock::MONOTONIC_CLOCK.to_owned(),
                    binary_sha256: [1u8; 32],
                })
                .expect("b0")
                .seq,
                Seq(0)
            );
            assert_eq!(
                w1.append_with_class(rolling_frame("legacy-l2", 1), StorageClass::Rolling)
                    .expect("m1")
                    .seq,
                Seq(1)
            );
            assert_eq!(
                w1.append_with_class(rolling_frame("legacy-fill", 2), StorageClass::Permanent)
                    .expect("p2")
                    .seq,
                Seq(2)
            );
            assert_eq!(w1.close("run1").expect("c1"), Seq(3));
        }
        {
            let w2 = TapeWriter::open(&dir2, TapeConfig::unbounded()).expect("open upgraded");
            assert_eq!(w2.activate_custody_lane().expect("activate run2"), Seq(4));
            // Idempotent across second activation call:
            assert_eq!(w2.activate_custody_lane().expect("idempotent"), Seq(4));
            assert_eq!(
                w2.append_durable(Record::Began {
                    run_id: 2,
                    monotonic_clock: crate::clock::MONOTONIC_CLOCK.to_owned(),
                    binary_sha256: [2u8; 32],
                })
                .expect("b4")
                .seq,
                Seq(4)
            );
            assert_eq!(
                w2.append_with_class(rolling_frame("post-catalog", 3), StorageClass::Permanent)
                    .expect("p5")
                    .seq,
                Seq(5)
            );
            assert_eq!(
                w2.append_with_class(rolling_frame("post-l2", 4), StorageClass::Rolling)
                    .expect("m6")
                    .seq,
                Seq(6)
            );
            assert_eq!(
                w2.append_with_class(rolling_frame("post-fill", 5), StorageClass::Custody)
                    .expect("c7")
                    .seq,
                Seq(7)
            );
            assert_eq!(w2.close("run2").expect("c2"), Seq(8));
        }
        let mut from0 = TapeReader::open_at_custody(&dir2, Seq(0)).expect("open_at_custody 0");
        let mut seqs0 = Vec::new();
        while let Some(env) = from0.read_next().expect("read0") {
            seqs0.push(env.seq.0);
        }
        assert_eq!(seqs0, vec![0, 2, 3, 4, 7, 8]);

        let mut from4 = TapeReader::open_at_custody(&dir2, Seq(4)).expect("open_at_custody 4");
        let mut seqs4 = Vec::new();
        while let Some(env) = from4.read_next().expect("read4") {
            seqs4.push(env.seq.0);
        }
        assert_eq!(seqs4, vec![4, 7, 8]);

        let mut full2 = TapeReader::open(&dir2).expect("full2");
        let mut full2_seqs = Vec::new();
        while let Some(env) = full2.read_next().expect("read full2") {
            full2_seqs.push(env.seq.0);
        }
        assert_eq!(full2_seqs, vec![0, 1, 2, 3, 4, 5, 6, 7, 8]);
        let _ = fs::remove_dir_all(&dir2);
    }

    #[test]
    fn store_cursor_caches_exhausted_dir_mtime_and_picks_up_new_custody_segment() {
        let dir = fresh_dir("exhausted-dir-mtime");
        let w = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open");
        assert_eq!(
            w.append_durable(Record::Began {
                run_id: 1,
                monotonic_clock: crate::clock::MONOTONIC_CLOCK.to_owned(),
                binary_sha256: [1u8; 32],
            })
            .expect("b0")
            .seq,
            Seq(0)
        );
        assert_eq!(
            w.append_with_class(rolling_frame("market-1", 1), StorageClass::Rolling)
                .expect("m1")
                .seq,
            Seq(1)
        );
        w.flush().expect("flush1");

        let mut reader = TapeReader::open(&dir).expect("open reader");
        assert_eq!(reader.read_next().expect("r0").expect("e0").seq, Seq(0));
        assert!(
            reader.custody.exhausted_dir_mtime.is_some(),
            "empty custody store must record exhausted_dir_mtime to avoid per-record read_dir"
        );
        assert_eq!(reader.read_next().expect("r1").expect("e1").seq, Seq(1));

        // Now write a brand-new custody segment live while the reader is open and ensure it is
        // picked up immediately without dropping seq 2.
        assert_eq!(
            w.append_with_class(rolling_frame("custody-2", 2), StorageClass::Custody)
                .expect("c2")
                .seq,
            Seq(2)
        );
        w.flush().expect("flush2");
        assert_eq!(reader.read_next().expect("r2").expect("e2").seq, Seq(2));
        assert!(
            reader.custody.exhausted_dir_mtime.is_none(),
            "picking up a new custody segment must clear exhausted_dir_mtime"
        );
        assert_eq!(w.close("done").expect("close"), Seq(3));
        assert_eq!(reader.read_next().expect("r3").expect("e3").seq, Seq(3));
        assert!(reader.read_next().expect("eof").is_none());
        let _ = fs::remove_dir_all(&dir);
    }
}
