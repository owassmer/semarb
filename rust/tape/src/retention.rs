//! Storage classification, dependency pinning, exact sequence-run accounting, and durable
//! retention/archival manifest records (`retention.zst`).

use std::collections::{BTreeMap, BTreeSet};
use std::io;

use crate::record::{decode_body, encode_envelope, Envelope, Seq, MAX_ENVELOPE_BYTES};

/// Storage class for a tape record.
///
/// - `Permanent`: stored in unpruned `ledger_XXXXXXXX.zst` segments (never dropped by
///   `--retain-segments`). Default for all custody, account, provenance, lifecycle, determination,
///   mixed, and unrecognized records.
/// - `Rolling`: stored in `seg_XXXXXXXX.zst` segments eligible for bounded retention pruning once
///   closed, archived (if configured), and verified to have zero unpromoted pinned dependencies.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StorageClass {
    Permanent,
    Rolling,
}

/// Physical segment store family within one tape directory.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StoreKind {
    Ledger,
    Market,
}

/// Inclusive sequence range `[start..=end_inclusive]`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct SeqRun {
    pub start: u64,
    pub end_inclusive: u64,
}

/// Exact sorted, disjoint, coalesced set of inclusive sequence runs.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SeqRuns {
    /// Map from `start` -> `end_inclusive`, maintaining strict disjointness and non-adjacency.
    runs: BTreeMap<u64, u64>,
}

impl SeqRuns {
    pub fn new() -> Self {
        Self {
            runs: BTreeMap::new(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.runs.is_empty()
    }

    /// Insert a single sequence number into the coalesced run set.
    pub fn insert_seq(&mut self, seq: Seq) {
        self.insert_run(SeqRun {
            start: seq.0,
            end_inclusive: seq.0,
        });
    }

    /// Insert an inclusive sequence run, merging any overlapping or adjacent runs.
    pub fn insert_run(&mut self, run: SeqRun) {
        if run.start > run.end_inclusive {
            return;
        }
        let mut new_start = run.start;
        let mut new_end = run.end_inclusive;

        // Check predecessor whose end touches or overlaps `new_start`.
        if let Some((&prev_start, &prev_end)) = self.runs.range(..=new_start).next_back() {
            let touches = match prev_end.checked_add(1) {
                Some(next) => next >= new_start,
                None => true,
            };
            if touches {
                new_start = prev_start;
                new_end = new_end.max(prev_end);
            }
        }

        // Collect every existing run starting in `[new_start ..= new_end + 1]`.
        let to_merge: Vec<(u64, u64)> = match new_end.checked_add(1) {
            Some(upper) => self
                .runs
                .range(new_start..=upper)
                .map(|(&s, &e)| (s, e))
                .collect(),
            None => self
                .runs
                .range(new_start..)
                .map(|(&s, &e)| (s, e))
                .collect(),
        };
        for (s, e) in to_merge {
            self.runs.remove(&s);
            new_end = new_end.max(e);
        }
        self.runs.insert(new_start, new_end);
    }

    /// Whether `seq` is contained in this run set.
    pub fn contains(&self, seq: Seq) -> bool {
        if let Some((_, &end)) = self.runs.range(..=seq.0).next_back() {
            seq.0 <= end
        } else {
            false
        }
    }

    /// Whether EVERY integer in `[start..=end_inclusive]` is covered by this run set.
    pub fn covers_range(&self, start: u64, end_inclusive: u64) -> bool {
        if start > end_inclusive {
            return true;
        }
        if let Some((_, &end)) = self.runs.range(..=start).next_back() {
            end >= end_inclusive
        } else {
            false
        }
    }

    /// Highest sequence number contained in this run set, if any.
    pub fn max_seq(&self) -> Option<Seq> {
        self.runs.values().next_back().map(|&e| Seq(e))
    }

    /// Total count of distinct sequence numbers covered by this run set.
    pub fn len_seqs(&self) -> u64 {
        let mut total: u64 = 0;
        for (&s, &e) in &self.runs {
            let span = (e - s)
                .checked_add(1)
                .expect("sequence span overflow");
            total = total.checked_add(span).expect("sequence count overflow");
        }
        total
    }

    /// Whether any sequence number in `other` overlaps this run set.
    pub fn intersects(&self, other: &SeqRuns) -> bool {
        for (&s, &e) in &other.runs {
            if let Some((_, &prev_end)) = self.runs.range(..=s).next_back() {
                if prev_end >= s {
                    return true;
                }
            }
            if let Some((&next_start, _)) = self.runs.range(s..=e).next() {
                if next_start <= e {
                    return true;
                }
            }
        }
        false
    }

    /// Export all coalesced runs in ascending order.
    pub fn to_vec(&self) -> Vec<SeqRun> {
        self.runs
            .iter()
            .map(|(&start, &end_inclusive)| SeqRun {
                start,
                end_inclusive,
            })
            .collect()
    }
}

/// Durable retention/archival manifest record stored in `retention.zst`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RetentionRecord {
    /// Records that permanent `dependent_seq` depends on the evidence at `evidence_seqs`,
    /// forbidding any of those evidence records from being dropped without promotion.
    EvidencePin {
        dependent_seq: Seq,
        evidence_seqs: Vec<Seq>,
    },
    /// Exact original envelope (preserving original `Seq`, `Stamp`, and raw bytes) promoted out
    /// of a rolling market segment before that segment is pruned.
    PromotedEnvelope(Box<Envelope>),
    /// Durable receipt committed BEFORE unlinking closed rolling segment `seg_{segment_index:08}.zst`,
    /// accounting for every unpinned sequence number removed with that segment and its SHA-256.
    SegmentPruned {
        segment_index: u64,
        file_sha256: [u8; 32],
        file_bytes: u64,
        archived_uri: Option<String>,
        seq_runs: Vec<SeqRun>,
    },
    /// Durable receipt recorded ONLY by crash recovery when an un-fsynced torn tail of the final
    /// rolling market segment lost transient unpinned records preceding an un-fsynced ledger
    /// record. Never emitted for closed segments, ledger records, or pinned dependencies.
    TornTailDropped {
        store: StoreKind,
        segment_index: u64,
        seq_runs: Vec<SeqRun>,
    },
    /// Durable receipt committed when permanent `ledger_{segment_index:08}.zst` is sealed cleanly,
    /// recording its exact SHA-256, compressed byte length, and covered sequence runs so restarts
    /// recover in `O(1)` without decompressing every historical sealed permanent ledger segment.
    LedgerSegmentSealed {
        segment_index: u64,
        file_sha256: [u8; 32],
        file_bytes: u64,
        seq_runs: Vec<SeqRun>,
    },
    /// Durable receipt committed when rolling `seg_{segment_index:08}.zst` is sealed cleanly (and
    /// updated atomically upon lossless in-place columnar compaction strictly preserving `seq_runs`),
    /// enabling `O(1)` restart recovery across thousands of retained rolling segments.
    MarketSegmentSealed {
        segment_index: u64,
        file_sha256: [u8; 32],
        file_bytes: u64,
        seq_runs: Vec<SeqRun>,
    },
}

/// Reconstructed in-memory view of `retention.zst`.
#[derive(Debug, Clone, Default)]
pub struct RetentionState {
    pub pinned_seqs: BTreeSet<Seq>,
    pub pins_by_dependent: BTreeMap<Seq, Vec<Seq>>,
    pub promoted: BTreeMap<Seq, Envelope>,
    pub pruned_segments: BTreeSet<u64>,
    pub pruned_segment_info: BTreeMap<u64, ([u8; 32], u64, Option<String>)>,
    pub pruned_runs: SeqRuns,
    pub torn_runs: SeqRuns,
    pub sealed_ledgers: BTreeMap<u64, ([u8; 32], u64, Vec<SeqRun>)>,
    pub sealed_markets: BTreeMap<u64, ([u8; 32], u64, Vec<SeqRun>)>,
}

impl RetentionState {
    /// Apply one decoded `RetentionRecord`, verifying strict consistency (e.g. byte equality if
    /// the same promoted `Seq` is ever written twice across an interrupted crash).
    pub fn apply(&mut self, rec: RetentionRecord) -> io::Result<()> {
        match rec {
            RetentionRecord::EvidencePin {
                dependent_seq,
                evidence_seqs,
            } => {
                for &s in &evidence_seqs {
                    self.pinned_seqs.insert(s);
                }
                self.pins_by_dependent
                    .entry(dependent_seq)
                    .or_default()
                    .extend(evidence_seqs);
            }
            RetentionRecord::PromotedEnvelope(env) => {
                let env = *env;
                if let Some(existing) = self.promoted.get(&env.seq) {
                    if existing != &env {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            format!(
                                "conflicting promoted envelope bytes for seq {}",
                                env.seq.0
                            ),
                        ));
                    }
                } else {
                    self.promoted.insert(env.seq, env);
                }
            }
            RetentionRecord::SegmentPruned {
                segment_index,
                file_sha256,
                file_bytes,
                archived_uri,
                seq_runs,
            } => {
                self.pruned_segments.insert(segment_index);
                self.pruned_segment_info
                    .insert(segment_index, (file_sha256, file_bytes, archived_uri));
                for run in seq_runs {
                    if run.start > run.end_inclusive {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            format!(
                                "invalid pruned seq run {}..={} for segment {segment_index}",
                                run.start, run.end_inclusive
                            ),
                        ));
                    }
                    self.pruned_runs.insert_run(run);
                }
            }
            RetentionRecord::TornTailDropped {
                store,
                segment_index,
                seq_runs,
            } => {
                if store != StoreKind::Market {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!(
                            "TornTailDropped is forbidden for permanent ledger segment {segment_index}"
                        ),
                    ));
                }
                for run in seq_runs {
                    if run.start > run.end_inclusive {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            format!(
                                "invalid torn seq run {}..={} for segment {segment_index}",
                                run.start, run.end_inclusive
                            ),
                        ));
                    }
                    self.torn_runs.insert_run(run);
                }
            }
            RetentionRecord::LedgerSegmentSealed {
                segment_index,
                file_sha256,
                file_bytes,
                seq_runs,
            } => {
                for run in &seq_runs {
                    if run.start > run.end_inclusive {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            format!(
                                "invalid sealed ledger seq run {}..={} for ledger {segment_index}",
                                run.start, run.end_inclusive
                            ),
                        ));
                    }
                }
                if let Some((prev_sha, prev_bytes, prev_runs)) =
                    self.sealed_ledgers.get(&segment_index)
                {
                    if prev_sha != &file_sha256
                        || prev_bytes != &file_bytes
                        || prev_runs != &seq_runs
                    {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            format!(
                                "conflicting LedgerSegmentSealed receipt for ledger_{segment_index:08}.zst"
                            ),
                        ));
                    }
                } else {
                    self.sealed_ledgers
                        .insert(segment_index, (file_sha256, file_bytes, seq_runs));
                }
            }
            RetentionRecord::MarketSegmentSealed {
                segment_index,
                file_sha256,
                file_bytes,
                seq_runs,
            } => {
                for run in &seq_runs {
                    if run.start > run.end_inclusive {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            format!(
                                "invalid sealed market seq run {}..={} for seg_{segment_index:08}.zst",
                                run.start, run.end_inclusive
                            ),
                        ));
                    }
                }
                if let Some((_, _, prev_runs)) = self.sealed_markets.get(&segment_index) {
                    if prev_runs != &seq_runs {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            format!(
                                "conflicting seq_runs in MarketSegmentSealed receipt for seg_{segment_index:08}.zst"
                            ),
                        ));
                    }
                }
                self.sealed_markets
                    .insert(segment_index, (file_sha256, file_bytes, seq_runs));
            }
        }
        Ok(())
    }

    /// Whether every integer in `[start..=end_inclusive]` is accounted for by committed pruning
    /// or verified crash-torn transient tail accounting.
    pub fn covers_omitted_range(&self, start: u64, end_inclusive: u64) -> bool {
        if start > end_inclusive {
            return true;
        }
        if self.pruned_runs.covers_range(start, end_inclusive)
            || self.torn_runs.covers_range(start, end_inclusive)
        {
            return true;
        }
        // Combined coverage check when a gap spans both pruned and torn runs.
        let mut combined = self.pruned_runs.clone();
        for run in self.torn_runs.to_vec() {
            combined.insert_run(run);
        }
        combined.covers_range(start, end_inclusive)
    }

    /// Maximum sequence number referenced anywhere in retention state.
    pub fn max_seq(&self) -> Option<Seq> {
        let a = self.promoted.keys().next_back().copied();
        let b = self.pruned_runs.max_seq();
        let c = self.torn_runs.max_seq();
        [a, b, c].into_iter().flatten().max()
    }
}

const RTAG_EVIDENCE_PIN: u8 = 1;
const RTAG_PROMOTED_ENVELOPE: u8 = 2;
const RTAG_SEGMENT_PRUNED: u8 = 3;
const RTAG_TORN_TAIL_DROPPED: u8 = 4;
const RTAG_LEDGER_SEGMENT_SEALED: u8 = 5;
const RTAG_MARKET_SEGMENT_SEALED: u8 = 6;

const MAX_PIN_SEQS: usize = 1_048_576;
const MAX_SEQ_RUNS: usize = 1_048_576;

fn put_u32(out: &mut Vec<u8>, v: u32) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn put_u64(out: &mut Vec<u8>, v: u64) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn put_bytes(out: &mut Vec<u8>, b: &[u8]) -> io::Result<()> {
    let len = u32::try_from(b.len())
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "retention field exceeds u32"))?;
    put_u32(out, len);
    out.extend_from_slice(b);
    Ok(())
}

/// Encode a `RetentionRecord` body (without outer 4-byte frame length prefix).
pub fn encode_retention_body(rec: &RetentionRecord) -> io::Result<Vec<u8>> {
    let mut body = Vec::with_capacity(96);
    match rec {
        RetentionRecord::EvidencePin {
            dependent_seq,
            evidence_seqs,
        } => {
            if evidence_seqs.len() > MAX_PIN_SEQS {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "evidence_seqs exceeds MAX_PIN_SEQS",
                ));
            }
            body.push(RTAG_EVIDENCE_PIN);
            put_u64(&mut body, dependent_seq.0);
            let n = u32::try_from(evidence_seqs.len()).map_err(|_| {
                io::Error::new(io::ErrorKind::InvalidInput, "evidence_seqs count overflow")
            })?;
            put_u32(&mut body, n);
            for s in evidence_seqs {
                put_u64(&mut body, s.0);
            }
        }
        RetentionRecord::PromotedEnvelope(env) => {
            let framed = encode_envelope(env)?;
            // `encode_envelope` prepends a 4-byte length; store the inner envelope body cleanly.
            let env_body = framed.get(4..).ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "short encoded envelope")
            })?;
            body.push(RTAG_PROMOTED_ENVELOPE);
            put_bytes(&mut body, env_body)?;
        }
        RetentionRecord::SegmentPruned {
            segment_index,
            file_sha256,
            file_bytes,
            archived_uri,
            seq_runs,
        } => {
            if seq_runs.len() > MAX_SEQ_RUNS {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "seq_runs exceeds MAX_SEQ_RUNS",
                ));
            }
            body.push(RTAG_SEGMENT_PRUNED);
            put_u64(&mut body, *segment_index);
            body.extend_from_slice(file_sha256);
            put_u64(&mut body, *file_bytes);
            match archived_uri {
                None => body.push(0),
                Some(uri) => {
                    body.push(1);
                    put_bytes(&mut body, uri.as_bytes())?;
                }
            }
            let n = u32::try_from(seq_runs.len()).map_err(|_| {
                io::Error::new(io::ErrorKind::InvalidInput, "seq_runs count overflow")
            })?;
            put_u32(&mut body, n);
            for run in seq_runs {
                put_u64(&mut body, run.start);
                put_u64(&mut body, run.end_inclusive);
            }
        }
        RetentionRecord::TornTailDropped {
            store,
            segment_index,
            seq_runs,
        } => {
            if seq_runs.len() > MAX_SEQ_RUNS {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "seq_runs exceeds MAX_SEQ_RUNS",
                ));
            }
            body.push(RTAG_TORN_TAIL_DROPPED);
            body.push(match store {
                StoreKind::Ledger => 0,
                StoreKind::Market => 1,
            });
            put_u64(&mut body, *segment_index);
            let n = u32::try_from(seq_runs.len()).map_err(|_| {
                io::Error::new(io::ErrorKind::InvalidInput, "seq_runs count overflow")
            })?;
            put_u32(&mut body, n);
            for run in seq_runs {
                put_u64(&mut body, run.start);
                put_u64(&mut body, run.end_inclusive);
            }
        }
        RetentionRecord::LedgerSegmentSealed {
            segment_index,
            file_sha256,
            file_bytes,
            seq_runs,
        }
        | RetentionRecord::MarketSegmentSealed {
            segment_index,
            file_sha256,
            file_bytes,
            seq_runs,
        } => {
            if seq_runs.len() > MAX_SEQ_RUNS {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "seq_runs exceeds MAX_SEQ_RUNS",
                ));
            }
            let rtag = match rec {
                RetentionRecord::LedgerSegmentSealed { .. } => RTAG_LEDGER_SEGMENT_SEALED,
                RetentionRecord::MarketSegmentSealed { .. } => RTAG_MARKET_SEGMENT_SEALED,
                RetentionRecord::EvidencePin { .. }
                | RetentionRecord::PromotedEnvelope(_)
                | RetentionRecord::SegmentPruned { .. }
                | RetentionRecord::TornTailDropped { .. } => unreachable!(),
            };
            body.push(rtag);
            put_u64(&mut body, *segment_index);
            body.extend_from_slice(file_sha256);
            put_u64(&mut body, *file_bytes);
            let n = u32::try_from(seq_runs.len()).map_err(|_| {
                io::Error::new(io::ErrorKind::InvalidInput, "seq_runs count overflow")
            })?;
            put_u32(&mut body, n);
            for run in seq_runs {
                put_u64(&mut body, run.start);
                put_u64(&mut body, run.end_inclusive);
            }
        }
    }
    if body.len() > MAX_ENVELOPE_BYTES {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "retention body exceeds MAX_ENVELOPE_BYTES",
        ));
    }
    Ok(body)
}

struct Cursor<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Cursor<'a> {
    fn remaining(&self) -> usize {
        self.bytes.len() - self.pos
    }

    fn take(&mut self, n: usize) -> io::Result<&'a [u8]> {
        let end = self
            .pos
            .checked_add(n)
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "cursor overflow"))?;
        let slice = self.bytes.get(self.pos..end).ok_or_else(|| {
            io::Error::new(io::ErrorKind::UnexpectedEof, "truncated retention record")
        })?;
        self.pos = end;
        Ok(slice)
    }

    fn u8(&mut self) -> io::Result<u8> {
        Ok(self.take(1)?[0])
    }

    fn u32(&mut self) -> io::Result<u32> {
        let mut b = [0u8; 4];
        b.copy_from_slice(self.take(4)?);
        Ok(u32::from_le_bytes(b))
    }

    fn u64(&mut self) -> io::Result<u64> {
        let mut b = [0u8; 8];
        b.copy_from_slice(self.take(8)?);
        Ok(u64::from_le_bytes(b))
    }

    fn bytes(&mut self) -> io::Result<&'a [u8]> {
        let len = usize::try_from(self.u32()?)
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "length exceeds usize"))?;
        if len > self.remaining() {
            return Err(io::Error::new(
                io::ErrorKind::UnexpectedEof,
                "retention field exceeds remaining bytes",
            ));
        }
        self.take(len)
    }
}

/// Decode one `RetentionRecord` body.
pub fn decode_retention_body(body: &[u8]) -> io::Result<RetentionRecord> {
    if body.len() > MAX_ENVELOPE_BYTES {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "retention body exceeds MAX_ENVELOPE_BYTES",
        ));
    }
    let mut cur = Cursor {
        bytes: body,
        pos: 0,
    };
    let tag = cur.u8()?;
    let rec = match tag {
        RTAG_EVIDENCE_PIN => {
            let dependent_seq = Seq(cur.u64()?);
            let count = usize::try_from(cur.u32()?)
                .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "pin count overflow"))?;
            if count > MAX_PIN_SEQS {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "pin count exceeds MAX_PIN_SEQS",
                ));
            }
            let min_bytes = count.checked_mul(8).ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "pin byte bound overflow")
            })?;
            if min_bytes > cur.remaining() {
                return Err(io::Error::new(
                    io::ErrorKind::UnexpectedEof,
                    "pin count exceeds remaining bytes",
                ));
            }
            let mut evidence_seqs = Vec::with_capacity(count);
            for _ in 0..count {
                evidence_seqs.push(Seq(cur.u64()?));
            }
            RetentionRecord::EvidencePin {
                dependent_seq,
                evidence_seqs,
            }
        }
        RTAG_PROMOTED_ENVELOPE => {
            let env_body = cur.bytes()?;
            let env = decode_body(env_body)?;
            RetentionRecord::PromotedEnvelope(Box::new(env))
        }
        RTAG_SEGMENT_PRUNED => {
            let segment_index = cur.u64()?;
            let mut file_sha256 = [0u8; 32];
            file_sha256.copy_from_slice(cur.take(32)?);
            let file_bytes = cur.u64()?;
            let archived_uri = match cur.u8()? {
                0 => None,
                1 => {
                    let raw = cur.bytes()?;
                    let s = String::from_utf8(raw.to_vec()).map_err(|err| {
                        io::Error::new(io::ErrorKind::InvalidData, format!("uri utf8: {err}"))
                    })?;
                    Some(s)
                }
                other => {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!("invalid archived_uri flag {other}"),
                    ))
                }
            };
            let count = usize::try_from(cur.u32()?)
                .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "run count overflow"))?;
            if count > MAX_SEQ_RUNS {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "run count exceeds MAX_SEQ_RUNS",
                ));
            }
            let min_bytes = count.checked_mul(16).ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "run byte bound overflow")
            })?;
            if min_bytes > cur.remaining() {
                return Err(io::Error::new(
                    io::ErrorKind::UnexpectedEof,
                    "run count exceeds remaining bytes",
                ));
            }
            let mut seq_runs = Vec::with_capacity(count);
            for _ in 0..count {
                let start = cur.u64()?;
                let end_inclusive = cur.u64()?;
                seq_runs.push(SeqRun {
                    start,
                    end_inclusive,
                });
            }
            RetentionRecord::SegmentPruned {
                segment_index,
                file_sha256,
                file_bytes,
                archived_uri,
                seq_runs,
            }
        }
        RTAG_TORN_TAIL_DROPPED => {
            let store = match cur.u8()? {
                0 => StoreKind::Ledger,
                1 => StoreKind::Market,
                other => {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!("invalid store kind tag {other}"),
                    ))
                }
            };
            let segment_index = cur.u64()?;
            let count = usize::try_from(cur.u32()?)
                .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "run count overflow"))?;
            if count > MAX_SEQ_RUNS {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "run count exceeds MAX_SEQ_RUNS",
                ));
            }
            let min_bytes = count.checked_mul(16).ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "run byte bound overflow")
            })?;
            if min_bytes > cur.remaining() {
                return Err(io::Error::new(
                    io::ErrorKind::UnexpectedEof,
                    "run count exceeds remaining bytes",
                ));
            }
            let mut seq_runs = Vec::with_capacity(count);
            for _ in 0..count {
                let start = cur.u64()?;
                let end_inclusive = cur.u64()?;
                seq_runs.push(SeqRun {
                    start,
                    end_inclusive,
                });
            }
            RetentionRecord::TornTailDropped {
                store,
                segment_index,
                seq_runs,
            }
        }
        RTAG_LEDGER_SEGMENT_SEALED | RTAG_MARKET_SEGMENT_SEALED => {
            let segment_index = cur.u64()?;
            let mut file_sha256 = [0u8; 32];
            file_sha256.copy_from_slice(cur.take(32)?);
            let file_bytes = cur.u64()?;
            let count = usize::try_from(cur.u32()?)
                .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "run count overflow"))?;
            if count > MAX_SEQ_RUNS {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "run count exceeds MAX_SEQ_RUNS",
                ));
            }
            let min_bytes = count.checked_mul(16).ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "run byte bound overflow")
            })?;
            if min_bytes > cur.remaining() {
                return Err(io::Error::new(
                    io::ErrorKind::UnexpectedEof,
                    "run count exceeds remaining bytes",
                ));
            }
            let mut seq_runs = Vec::with_capacity(count);
            for _ in 0..count {
                let start = cur.u64()?;
                let end_inclusive = cur.u64()?;
                seq_runs.push(SeqRun {
                    start,
                    end_inclusive,
                });
            }
            if tag == RTAG_LEDGER_SEGMENT_SEALED {
                RetentionRecord::LedgerSegmentSealed {
                    segment_index,
                    file_sha256,
                    file_bytes,
                    seq_runs,
                }
            } else {
                RetentionRecord::MarketSegmentSealed {
                    segment_index,
                    file_sha256,
                    file_bytes,
                    seq_runs,
                }
            }
        }
        other => {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("unknown retention record tag {other}"),
            ))
        }
    };
    if cur.pos != body.len() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "trailing bytes in retention record body",
        ));
    }
    Ok(rec)
}
