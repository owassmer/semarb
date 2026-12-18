//! Storage classification, dependency pinning, exact sequence-run accounting, and durable
//! retention/archival manifest records (`retention.zst`).

use std::collections::{BTreeMap, BTreeSet};
use std::io;

use crate::record::{decode_body, encode_envelope, Envelope, Seq, MAX_ENVELOPE_BYTES};

/// Storage class for a tape record.
///
/// - `Custody`: stored in dedicated unpruned `custody_XXXXXXXX.zst` segments (never dropped by
///   `--retain-segments`). Holds every custody-plane record (`Began`, `Stopped`, `Word`,
///   `OrderIntent`, `OrderOutcome`, `EconomicDecision`, `Forecast`, declarations, private
///   order/fill/balance/position frames, and unplaced frames) so custody recovery replays only
///   the tiny custody lane without scanning catalog REST dumps or rolling market data.
/// - `Permanent`: stored in unpruned `ledger_XXXXXXXX.zst` segments (never dropped by
///   `--retain-segments`). Holds catalog declarations, governing bodies, and other non-rolling
///   permanent records.
/// - `Rolling`: stored in `seg_XXXXXXXX.zst` segments eligible for bounded retention pruning once
///   closed, archived (if configured), and verified to have zero unpromoted pinned dependencies.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StorageClass {
    Custody,
    Permanent,
    Rolling,
}

/// Physical segment store family within one tape directory.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StoreKind {
    Ledger,
    Market,
    Custody,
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
    ///
    /// Includes an `O(1)` zero-allocation tail fast-path for monotonic appends (eliminating
    /// millions of temporary `Vec` allocations when replaying large `retention.zst` manifests).
    pub fn insert_run(&mut self, run: SeqRun) {
        if run.start > run.end_inclusive {
            return;
        }
        if let Some((&last_start, &last_end)) = self.runs.last_key_value() {
            if last_end < run.start {
                if last_end.checked_add(1) == Some(run.start) {
                    self.runs.insert(last_start, run.end_inclusive);
                } else {
                    self.runs.insert(run.start, run.end_inclusive);
                }
                return;
            }
        } else {
            self.runs.insert(run.start, run.end_inclusive);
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

    /// Construct a `SeqRuns` set directly from a slice of runs (using the `O(1)` tail fast-path
    /// when already ascending).
    pub fn from_runs(runs: &[SeqRun]) -> Self {
        let mut out = Self::new();
        for &r in runs {
            out.insert_run(r);
        }
        out
    }

    /// Lowest sequence number contained in this run set, if any.
    pub fn min_seq(&self) -> Option<Seq> {
        self.runs.keys().next().map(|&s| Seq(s))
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

    /// Whether a single inclusive `run` intersects this run set (`O(1)` bounding-box reject).
    pub fn intersects_run(&self, run: SeqRun) -> bool {
        if run.start > run.end_inclusive {
            return false;
        }
        let (Some(min_s), Some(max_s)) = (self.min_seq(), self.max_seq()) else {
            return false;
        };
        if run.end_inclusive < min_s.0 || run.start > max_s.0 {
            return false;
        }
        if let Some((_, &prev_end)) = self.runs.range(..=run.start).next_back() {
            if prev_end >= run.start {
                return true;
            }
        }
        if let Some((&next_start, _)) = self.runs.range(run.start..=run.end_inclusive).next() {
            if next_start <= run.end_inclusive {
                return true;
            }
        }
        false
    }

    /// Whether any sequence number in `other` overlaps this run set.
    pub fn intersects(&self, other: &SeqRuns) -> bool {
        let (Some(a_min), Some(a_max)) = (self.min_seq(), self.max_seq()) else {
            return false;
        };
        let (Some(b_min), Some(b_max)) = (other.min_seq(), other.max_seq()) else {
            return false;
        };
        if a_max.0 < b_min.0 || b_max.0 < a_min.0 {
            return false;
        }
        let (small, large) = if self.runs.len() <= other.runs.len() {
            (self, other)
        } else {
            (other, self)
        };
        for (&s, &e) in &small.runs {
            if large.intersects_run(SeqRun {
                start: s,
                end_inclusive: e,
            }) {
                return true;
            }
        }
        false
    }

    /// Linear `O(|self| + |other|)` two-pointer merge of two sorted `SeqRuns`, returning
    /// `Err(dup_seq)` if any sequence number appears in both sets, and otherwise returning their
    /// exact coalesced union without intermediate `Vec` allocations or map removals.
    pub fn merge_disjoint(&self, other: &SeqRuns) -> Result<SeqRuns, Seq> {
        let mut out = SeqRuns::new();
        let mut a = self.runs.iter().peekable();
        let mut b = other.runs.iter().peekable();
        let mut cur: Option<(u64, u64)> = None;
        loop {
            let next = match (a.peek(), b.peek()) {
                (Some((&as_, &ae)), Some((&bs, &be))) => {
                    if as_ <= bs {
                        a.next();
                        (as_, ae)
                    } else {
                        b.next();
                        (bs, be)
                    }
                }
                (Some((&as_, &ae)), None) => {
                    a.next();
                    (as_, ae)
                }
                (None, Some((&bs, &be))) => {
                    b.next();
                    (bs, be)
                }
                (None, None) => break,
            };
            match cur {
                None => cur = Some(next),
                Some((cs, ce)) => {
                    if next.0 <= ce {
                        return Err(Seq(next.0));
                    }
                    if ce.checked_add(1) == Some(next.0) {
                        cur = Some((cs, next.1));
                    } else {
                        out.runs.insert(cs, ce);
                        cur = Some(next);
                    }
                }
            }
        }
        if let Some((cs, ce)) = cur {
            out.runs.insert(cs, ce);
        }
        Ok(out)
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

/// Compact `O(1)`-size summary of one sealed segment inside a [`RetentionRecord::VerifiedPrefix`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SealedSegmentSummary {
    pub segment_index: u64,
    pub file_sha256: [u8; 32],
    pub file_bytes: u64,
    pub min_seq: u64,
    pub max_seq: u64,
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
    /// Compact `O(1)` contiguous-prefix evidence pin protecting every sequence number in
    /// `[start..=end_inclusive]` on behalf of `dependent_seq` without enumerating every `Seq`.
    EvidenceRangePin {
        dependent_seq: Seq,
        start: Seq,
        end_inclusive: Seq,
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
    /// Durable `O(segments)` checkpoint certifying that EVERY sequence number in
    /// `[0..=covered_through_seq]` is accounted for with zero duplicates and zero gaps by the union
    /// of `ledgers`, `markets`, `pruned_runs`, `torn_runs`, and `promoted` — collapsing millions of
    /// interleaved micro-runs into ~56 bytes per segment for sub-second `TapeWriter::open` and
    /// `TapeReader::open_at_run`.
    VerifiedPrefix {
        covered_through_seq: u64,
        ledgers: Vec<SealedSegmentSummary>,
        markets: Vec<SealedSegmentSummary>,
    },
    /// Records that a durable custody `write_ahead` record originally sequenced at `original_seq`
    /// was recovered onto the permanent ledger at `tape_seq < original_seq` after transient market
    /// frames sequenced ahead of the disk thread were lost in an abrupt crash.
    CustodyRecovered {
        tape_seq: Seq,
        original_seq: Seq,
    },
    /// Sealed receipt for a closed permanent custody segment `custody_XXXXXXXX.zst`.
    CustodySegmentSealed {
        segment_index: u64,
        file_sha256: [u8; 32],
        file_bytes: u64,
        seq_runs: Vec<SeqRun>,
    },
    /// Records the sequence number from which the dedicated `custody_XXXXXXXX.zst` lane holds
    /// every custody-plane receipt so `TapeReader::open_at_custody` skips `ledger_*.zst` at and
    /// past `since_seq` (and skips `ledger_*.zst` entirely when `since_seq == Seq(0)`).
    CustodyLaneActivated {
        since_seq: Seq,
    },
}

/// Reconstructed in-memory view of `retention.zst`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RetentionState {
    pub pinned_seqs: BTreeSet<Seq>,
    pub pinned_ranges: SeqRuns,
    pub pins_by_dependent: BTreeMap<Seq, Vec<Seq>>,
    pub range_pins_by_dependent: BTreeMap<Seq, Vec<SeqRun>>,
    pub promoted: BTreeMap<Seq, Envelope>,
    pub pruned_segments: BTreeSet<u64>,
    pub pruned_segment_info: BTreeMap<u64, ([u8; 32], u64, Option<String>)>,
    pub pruned_runs: SeqRuns,
    pub torn_runs: SeqRuns,
    pub sealed_ledgers: BTreeMap<u64, ([u8; 32], u64, Vec<SeqRun>)>,
    pub sealed_markets: BTreeMap<u64, ([u8; 32], u64, Vec<SeqRun>)>,
    pub sealed_custodies: BTreeMap<u64, ([u8; 32], u64, Vec<SeqRun>)>,
    pub verified_prefix_through: Option<u64>,
    pub prefix_ledgers: BTreeMap<u64, SealedSegmentSummary>,
    pub prefix_markets: BTreeMap<u64, SealedSegmentSummary>,
    /// Mapping `tape_seq -> original_seq` for custody `write_ahead` records re-sequenced after
    /// an abrupt crash dropped unpersisted market frames ahead of the archive thread.
    pub custody_recovered: BTreeMap<Seq, Seq>,
    /// First `Seq` at which every custody-plane record is written to `custody_*.zst`.
    pub custody_lane_since: Option<Seq>,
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
            RetentionRecord::EvidenceRangePin {
                dependent_seq,
                start,
                end_inclusive,
            } => {
                if start > end_inclusive {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!(
                            "invalid EvidenceRangePin {}..={} for dependent {}",
                            start.0, end_inclusive.0, dependent_seq.0
                        ),
                    ));
                }
                let run = SeqRun {
                    start: start.0,
                    end_inclusive: end_inclusive.0,
                };
                self.pinned_ranges.insert_run(run);
                self.range_pins_by_dependent
                    .entry(dependent_seq)
                    .or_default()
                    .push(run);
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
                if let Some(prev) = self.prefix_markets.get_mut(&segment_index) {
                    let new_min = seq_runs.first().map(|r| r.start);
                    let new_max = seq_runs.last().map(|r| r.end_inclusive);
                    if new_min != Some(prev.min_seq) || new_max != Some(prev.max_seq) {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            format!(
                                "conflicting span in MarketSegmentSealed update for prefix seg_{segment_index:08}.zst"
                            ),
                        ));
                    }
                    prev.file_sha256 = file_sha256;
                    prev.file_bytes = file_bytes;
                }
                self.sealed_markets
                    .insert(segment_index, (file_sha256, file_bytes, seq_runs));
            }
            RetentionRecord::VerifiedPrefix {
                covered_through_seq,
                ledgers,
                markets,
            } => {
                if let Some(prev) = self.verified_prefix_through {
                    if covered_through_seq < prev {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            format!(
                                "non-monotonic VerifiedPrefix {covered_through_seq} < {prev}"
                            ),
                        ));
                    }
                }
                for sum in ledgers {
                    if sum.min_seq > sum.max_seq || sum.max_seq > covered_through_seq {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            format!(
                                "invalid VerifiedPrefix ledger_{:08}.zst span {}..={} (through {})",
                                sum.segment_index, sum.min_seq, sum.max_seq, covered_through_seq
                            ),
                        ));
                    }
                    if let Some(prev) = self.prefix_ledgers.get(&sum.segment_index) {
                        if prev != &sum {
                            return Err(io::Error::new(
                                io::ErrorKind::InvalidData,
                                format!(
                                    "conflicting VerifiedPrefix entry for ledger_{:08}.zst",
                                    sum.segment_index
                                ),
                            ));
                        }
                    } else {
                        self.prefix_ledgers.insert(sum.segment_index, sum);
                    }
                }
                for sum in markets {
                    if sum.min_seq > sum.max_seq || sum.max_seq > covered_through_seq {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            format!(
                                "invalid VerifiedPrefix seg_{:08}.zst span {}..={} (through {})",
                                sum.segment_index, sum.min_seq, sum.max_seq, covered_through_seq
                            ),
                        ));
                    }
                    if let Some(prev) = self.prefix_markets.get(&sum.segment_index) {
                        if prev.min_seq != sum.min_seq || prev.max_seq != sum.max_seq {
                            return Err(io::Error::new(
                                io::ErrorKind::InvalidData,
                                format!(
                                    "conflicting VerifiedPrefix span for seg_{:08}.zst",
                                    sum.segment_index
                                ),
                            ));
                        }
                    }
                    self.prefix_markets.insert(sum.segment_index, sum);
                }
                self.verified_prefix_through = Some(covered_through_seq);
            }
            RetentionRecord::CustodyRecovered {
                tape_seq,
                original_seq,
            } => {
                if original_seq <= tape_seq {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!(
                            "invalid CustodyRecovered original_seq {} <= tape_seq {}",
                            original_seq.0, tape_seq.0
                        ),
                    ));
                }
                if let Some(&prev) = self.custody_recovered.get(&tape_seq) {
                    if prev != original_seq {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            format!(
                                "conflicting CustodyRecovered original_seq for tape_seq {}: {} vs {}",
                                tape_seq.0, prev.0, original_seq.0
                            ),
                        ));
                    }
                } else {
                    self.custody_recovered.insert(tape_seq, original_seq);
                }
            }
            RetentionRecord::CustodySegmentSealed {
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
                                "invalid sealed custody seq run {}..={} for custody {segment_index}",
                                run.start, run.end_inclusive
                            ),
                        ));
                    }
                }
                if let Some((prev_sha, prev_bytes, prev_runs)) =
                    self.sealed_custodies.get(&segment_index)
                {
                    if prev_sha != &file_sha256
                        || prev_bytes != &file_bytes
                        || prev_runs != &seq_runs
                    {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            format!(
                                "conflicting CustodySegmentSealed receipt for custody_{segment_index:08}.zst"
                            ),
                        ));
                    }
                } else {
                    self.sealed_custodies
                        .insert(segment_index, (file_sha256, file_bytes, seq_runs));
                }
            }
            RetentionRecord::CustodyLaneActivated { since_seq } => match self.custody_lane_since {
                None => self.custody_lane_since = Some(since_seq),
                Some(prev) if since_seq >= prev => {}
                Some(prev) => {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!(
                            "non-monotonic CustodyLaneActivated {} < {}",
                            since_seq.0, prev.0
                        ),
                    ));
                }
            },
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

    /// Whether `seq` is pinned by either an individual `EvidencePin` or a compact
    /// `EvidenceRangePin`.
    pub fn is_seq_pinned(&self, seq: Seq) -> bool {
        self.pinned_seqs.contains(&seq) || self.pinned_ranges.contains(seq)
    }

    /// Whether ANY sequence number in `runs` is protected by an individual or range pin.
    pub fn any_pinned_in_runs(&self, runs: &SeqRuns) -> bool {
        self.pinned_ranges.intersects(runs)
            || self.pinned_seqs.iter().any(|&s| runs.contains(s))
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
const RTAG_PROMOTED_ENVELOPE: u8 = 2; // classified(wire_fact): SemArb tape retention record tag v1
const RTAG_SEGMENT_PRUNED: u8 = 3; // classified(wire_fact): SemArb tape retention record tag v1
const RTAG_TORN_TAIL_DROPPED: u8 = 4; // classified(wire_fact): SemArb tape retention record tag v1
const RTAG_LEDGER_SEGMENT_SEALED: u8 = 5; // classified(wire_fact): SemArb tape retention record tag v1
const RTAG_MARKET_SEGMENT_SEALED: u8 = 6; // classified(wire_fact): SemArb tape retention record tag v1
const RTAG_EVIDENCE_RANGE_PIN: u8 = 7; // classified(wire_fact): SemArb tape retention record tag v1
const RTAG_LEDGER_SEGMENT_SEALED_V2: u8 = 8; // classified(wire_fact): SemArb tape retention record tag v1
const RTAG_MARKET_SEGMENT_SEALED_V2: u8 = 9; // classified(wire_fact): SemArb tape retention record tag v1
const RTAG_VERIFIED_PREFIX: u8 = 10; // classified(wire_fact): SemArb tape retention record tag v1
const RTAG_CUSTODY_RECOVERED: u8 = 11; // classified(wire_fact): SemArb tape retention record tag v1
const RTAG_CUSTODY_SEGMENT_SEALED_V2: u8 = 12; // classified(wire_fact): SemArb tape retention record tag v1
const RTAG_CUSTODY_LANE_ACTIVATED: u8 = 13; // classified(wire_fact): SemArb tape retention record tag v1

fn put_uvarint(out: &mut Vec<u8>, mut v: u64) {
    loop {
        let low = u8::try_from(v & 0x7F).expect("7 bits fit u8");
        v >>= 7;
        if v == 0 {
            out.push(low);
            break;
        }
        out.push(low | 0x80);
    }
}

fn encode_runs_delta_varint(out: &mut Vec<u8>, runs: &[SeqRun]) -> io::Result<()> {
    let n = u32::try_from(runs.len())
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "seq_runs count overflow"))?;
    put_u32(out, n);
    let mut prev_end: Option<u64> = None;
    for run in runs {
        if run.start > run.end_inclusive {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "invalid seq run start > end",
            ));
        }
        let delta = match prev_end {
            None => run.start,
            Some(pe) => {
                if run.start <= pe {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidInput,
                        "unsorted or overlapping seq_runs for delta-varint encoding",
                    ));
                }
                run.start - pe
            }
        };
        put_uvarint(out, delta);
        put_uvarint(out, run.end_inclusive - run.start);
        prev_end = Some(run.end_inclusive);
    }
    Ok(())
}

// classified(measured_machine): wire decode cap on pinned sequence count per retention record
const MAX_PIN_SEQS: usize = 1_048_576;
// classified(measured_machine): wire decode cap on sequence-run count per retention record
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
        RetentionRecord::EvidenceRangePin {
            dependent_seq,
            start,
            end_inclusive,
        } => {
            if start > end_inclusive {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "EvidenceRangePin start > end_inclusive",
                ));
            }
            body.push(RTAG_EVIDENCE_RANGE_PIN);
            put_u64(&mut body, dependent_seq.0);
            put_u64(&mut body, start.0);
            put_u64(&mut body, end_inclusive.0);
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
                StoreKind::Custody => 2,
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
        }
        | RetentionRecord::CustodySegmentSealed {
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
                RetentionRecord::LedgerSegmentSealed { .. } => RTAG_LEDGER_SEGMENT_SEALED_V2,
                RetentionRecord::MarketSegmentSealed { .. } => RTAG_MARKET_SEGMENT_SEALED_V2,
                RetentionRecord::CustodySegmentSealed { .. } => RTAG_CUSTODY_SEGMENT_SEALED_V2,
                RetentionRecord::EvidencePin { .. }
                | RetentionRecord::EvidenceRangePin { .. }
                | RetentionRecord::PromotedEnvelope(_)
                | RetentionRecord::SegmentPruned { .. }
                | RetentionRecord::TornTailDropped { .. }
                | RetentionRecord::VerifiedPrefix { .. }
                | RetentionRecord::CustodyRecovered { .. }
                | RetentionRecord::CustodyLaneActivated { .. } => unreachable!(),
            };
            body.push(rtag);
            put_u64(&mut body, *segment_index);
            body.extend_from_slice(file_sha256);
            put_u64(&mut body, *file_bytes);
            encode_runs_delta_varint(&mut body, seq_runs)?;
        }
        RetentionRecord::VerifiedPrefix {
            covered_through_seq,
            ledgers,
            markets,
        } => {
            if ledgers.len() > MAX_SEQ_RUNS || markets.len() > MAX_SEQ_RUNS {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "VerifiedPrefix segment count exceeds MAX_SEQ_RUNS",
                ));
            }
            body.push(RTAG_VERIFIED_PREFIX);
            put_u64(&mut body, *covered_through_seq);
            let n_l = u32::try_from(ledgers.len()).map_err(|_| {
                io::Error::new(io::ErrorKind::InvalidInput, "prefix ledger count overflow")
            })?;
            put_u32(&mut body, n_l);
            for s in ledgers {
                put_u64(&mut body, s.segment_index);
                body.extend_from_slice(&s.file_sha256);
                put_u64(&mut body, s.file_bytes);
                put_u64(&mut body, s.min_seq);
                put_u64(&mut body, s.max_seq);
            }
            let n_m = u32::try_from(markets.len()).map_err(|_| {
                io::Error::new(io::ErrorKind::InvalidInput, "prefix market count overflow")
            })?;
            put_u32(&mut body, n_m);
            for s in markets {
                put_u64(&mut body, s.segment_index);
                body.extend_from_slice(&s.file_sha256);
                put_u64(&mut body, s.file_bytes);
                put_u64(&mut body, s.min_seq);
                put_u64(&mut body, s.max_seq);
            }
        }
        RetentionRecord::CustodyRecovered {
            tape_seq,
            original_seq,
        } => {
            if original_seq <= tape_seq {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "CustodyRecovered original_seq must exceed tape_seq",
                ));
            }
            body.push(RTAG_CUSTODY_RECOVERED);
            put_u64(&mut body, tape_seq.0);
            put_u64(&mut body, original_seq.0);
        }
        RetentionRecord::CustodyLaneActivated { since_seq } => {
            body.push(RTAG_CUSTODY_LANE_ACTIVATED);
            put_u64(&mut body, since_seq.0);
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

    fn uvarint(&mut self) -> io::Result<u64> {
        let mut val = 0u64;
        let mut shift = 0u32;
        for _ in 0..10 {
            let byte = self.u8()?;
            let low = u64::from(byte & 0x7F);
            if shift == 63 && low > 1 {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "uvarint overflow in retention record",
                ));
            }
            val |= low << shift;
            if (byte & 0x80) == 0 {
                return Ok(val);
            }
            shift += 7;
        }
        Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "unterminated uvarint in retention record",
        ))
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
        RTAG_EVIDENCE_RANGE_PIN => {
            let dependent_seq = Seq(cur.u64()?);
            let start = Seq(cur.u64()?);
            let end_inclusive = Seq(cur.u64()?);
            if start > end_inclusive {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "EvidenceRangePin start > end_inclusive",
                ));
            }
            RetentionRecord::EvidenceRangePin {
                dependent_seq,
                start,
                end_inclusive,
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
                2 => StoreKind::Custody,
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
        RTAG_LEDGER_SEGMENT_SEALED_V2
        | RTAG_MARKET_SEGMENT_SEALED_V2
        | RTAG_CUSTODY_SEGMENT_SEALED_V2 => {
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
            // Each delta-varint run takes at least 2 bytes.
            let min_bytes = count.checked_mul(2).ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "run byte bound overflow")
            })?;
            if min_bytes > cur.remaining() {
                return Err(io::Error::new(
                    io::ErrorKind::UnexpectedEof,
                    "run count exceeds remaining bytes",
                ));
            }
            let mut seq_runs = Vec::with_capacity(count);
            let mut prev_end: Option<u64> = None;
            for _ in 0..count {
                let delta = cur.uvarint()?;
                let span = cur.uvarint()?;
                let start = match prev_end {
                    None => delta,
                    Some(pe) => {
                        if delta == 0 {
                            return Err(io::Error::new(
                                io::ErrorKind::InvalidData,
                                "overlapping delta-varint seq_run (delta == 0)",
                            ));
                        }
                        pe.checked_add(delta).ok_or_else(|| {
                            io::Error::new(io::ErrorKind::InvalidData, "delta-varint start overflow")
                        })?
                    }
                };
                let end_inclusive = start.checked_add(span).ok_or_else(|| {
                    io::Error::new(io::ErrorKind::InvalidData, "delta-varint end overflow")
                })?;
                seq_runs.push(SeqRun {
                    start,
                    end_inclusive,
                });
                prev_end = Some(end_inclusive);
            }
            if tag == RTAG_LEDGER_SEGMENT_SEALED_V2 {
                RetentionRecord::LedgerSegmentSealed {
                    segment_index,
                    file_sha256,
                    file_bytes,
                    seq_runs,
                }
            } else if tag == RTAG_MARKET_SEGMENT_SEALED_V2 {
                RetentionRecord::MarketSegmentSealed {
                    segment_index,
                    file_sha256,
                    file_bytes,
                    seq_runs,
                }
            } else {
                RetentionRecord::CustodySegmentSealed {
                    segment_index,
                    file_sha256,
                    file_bytes,
                    seq_runs,
                }
            }
        }
        RTAG_VERIFIED_PREFIX => {
            let covered_through_seq = cur.u64()?;
            let read_summaries = |cur: &mut Cursor<'_>| -> io::Result<Vec<SealedSegmentSummary>> {
                let count = usize::try_from(cur.u32()?).map_err(|_| {
                    io::Error::new(io::ErrorKind::InvalidData, "prefix count overflow")
                })?;
                if count > MAX_SEQ_RUNS {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "prefix count exceeds MAX_SEQ_RUNS",
                    ));
                }
                let min_bytes = count.checked_mul(64).ok_or_else(|| {
                    io::Error::new(io::ErrorKind::InvalidData, "prefix byte bound overflow")
                })?;
                if min_bytes > cur.remaining() {
                    return Err(io::Error::new(
                        io::ErrorKind::UnexpectedEof,
                        "prefix summary count exceeds remaining bytes",
                    ));
                }
                let mut out = Vec::with_capacity(count);
                for _ in 0..count {
                    let segment_index = cur.u64()?;
                    let mut file_sha256 = [0u8; 32];
                    file_sha256.copy_from_slice(cur.take(32)?);
                    let file_bytes = cur.u64()?;
                    let min_seq = cur.u64()?;
                    let max_seq = cur.u64()?;
                    out.push(SealedSegmentSummary {
                        segment_index,
                        file_sha256,
                        file_bytes,
                        min_seq,
                        max_seq,
                    });
                }
                Ok(out)
            };
            let ledgers = read_summaries(&mut cur)?;
            let markets = read_summaries(&mut cur)?;
            RetentionRecord::VerifiedPrefix {
                covered_through_seq,
                ledgers,
                markets,
            }
        }
        RTAG_CUSTODY_RECOVERED => {
            let tape_seq = Seq(cur.u64()?);
            let original_seq = Seq(cur.u64()?);
            if original_seq <= tape_seq {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "CustodyRecovered original_seq <= tape_seq",
                ));
            }
            RetentionRecord::CustodyRecovered {
                tape_seq,
                original_seq,
            }
        }
        RTAG_CUSTODY_LANE_ACTIVATED => RetentionRecord::CustodyLaneActivated {
            since_seq: Seq(cur.u64()?),
        },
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn seq_runs_tail_fast_path_out_of_order_merge_and_merge_disjoint_controls() {
        let mut a = SeqRuns::new();
        for s in [0u64, 2, 4, 6, 7, 10] {
            a.insert_seq(Seq(s));
        }
        let mut b = SeqRuns::new();
        for r in [
            SeqRun {
                start: 8,
                end_inclusive: 9,
            },
            SeqRun {
                start: 1,
                end_inclusive: 1,
            },
            SeqRun {
                start: 3,
                end_inclusive: 3,
            },
            SeqRun {
                start: 5,
                end_inclusive: 5,
            },
        ] {
            b.insert_run(r);
        }
        let merged = a.merge_disjoint(&b).expect("disjoint merge");
        assert_eq!(
            merged.to_vec(),
            vec![SeqRun {
                start: 0,
                end_inclusive: 10
            }]
        );
        assert!(merged.covers_range(0, 10));
        assert!(!merged.intersects_run(SeqRun {
            start: 11,
            end_inclusive: 20
        }));

        // Adversarial control: single overlapping seq MUST fail with Err(Seq(dup)).
        let mut c = SeqRuns::new();
        c.insert_seq(Seq(6));
        assert_eq!(a.merge_disjoint(&c), Err(Seq(6)));
    }

    #[test]
    fn retention_range_pin_and_sealed_v2_v1_wire_compatibility_and_rejections() {
        // 1. EvidenceRangePin round-trip and invalid range rejection.
        let pin = RetentionRecord::EvidenceRangePin {
            dependent_seq: Seq(500),
            start: Seq(10),
            end_inclusive: Seq(499),
        };
        let enc = encode_retention_body(&pin).expect("encode range pin");
        assert_eq!(enc.len(), 1 + 8 + 8 + 8);
        assert_eq!(decode_retention_body(&enc).expect("decode range pin"), pin);
        let mut st = RetentionState::default();
        st.apply(pin).expect("apply range pin");
        assert!(st.is_seq_pinned(Seq(10)));
        assert!(st.is_seq_pinned(Seq(499)));
        assert!(!st.is_seq_pinned(Seq(9)));
        assert!(!st.is_seq_pinned(Seq(500)));
        assert!(encode_retention_body(&RetentionRecord::EvidenceRangePin {
            dependent_seq: Seq(500),
            start: Seq(20),
            end_inclusive: Seq(19),
        })
        .is_err());

        // 2. Delta-varint V2 sealed receipts round-trip compactly and reject overlapping runs.
        let runs = vec![
            SeqRun {
                start: 100,
                end_inclusive: 100,
            },
            SeqRun {
                start: 102,
                end_inclusive: 105,
            },
            SeqRun {
                start: 110,
                end_inclusive: 110,
            },
        ];
        let sealed_m = RetentionRecord::MarketSegmentSealed {
            segment_index: 7,
            file_sha256: [0xAB; 32],
            file_bytes: 99_999,
            seq_runs: runs.clone(),
        };
        let enc_v2 = encode_retention_body(&sealed_m).expect("encode v2");
        assert_eq!(enc_v2[0], RTAG_MARKET_SEGMENT_SEALED_V2);
        // Header = 1 + 8 + 32 + 8 + 4 = 53 bytes; 3 runs in V1 would be 48 bytes (total 101),
        // while V2 delta-varint uses only 6 bytes (total 59 bytes).
        assert!(enc_v2.len() < 70, "V2 delta-varint must be compact");
        assert_eq!(
            decode_retention_body(&enc_v2).expect("decode v2"),
            sealed_m
        );

        // 3. Legacy V1 (tag 5 & tag 6) raw bytes still decode identically to the same enum variant.
        let mut raw_v1 = Vec::new();
        raw_v1.push(RTAG_LEDGER_SEGMENT_SEALED);
        raw_v1.extend_from_slice(&3u64.to_le_bytes());
        raw_v1.extend_from_slice(&[0xCD; 32]);
        raw_v1.extend_from_slice(&4096u64.to_le_bytes());
        raw_v1.extend_from_slice(&2u32.to_le_bytes());
        raw_v1.extend_from_slice(&0u64.to_le_bytes());
        raw_v1.extend_from_slice(&10u64.to_le_bytes());
        raw_v1.extend_from_slice(&20u64.to_le_bytes());
        raw_v1.extend_from_slice(&25u64.to_le_bytes());
        assert_eq!(
            decode_retention_body(&raw_v1).expect("decode legacy v1"),
            RetentionRecord::LedgerSegmentSealed {
                segment_index: 3,
                file_sha256: [0xCD; 32],
                file_bytes: 4096,
                seq_runs: vec![
                    SeqRun {
                        start: 0,
                        end_inclusive: 10
                    },
                    SeqRun {
                        start: 20,
                        end_inclusive: 25
                    },
                ],
            }
        );

        // 4. Overlapping runs in V2 MUST fail closed on encode AND decode (delta == 0).
        assert!(encode_retention_body(&RetentionRecord::MarketSegmentSealed {
            segment_index: 8,
            file_sha256: [0; 32],
            file_bytes: 10,
            seq_runs: vec![
                SeqRun {
                    start: 5,
                    end_inclusive: 10
                },
                SeqRun {
                    start: 10,
                    end_inclusive: 12
                },
            ],
        })
        .is_err());
        let mut corrupt_v2 = Vec::new();
        corrupt_v2.push(RTAG_MARKET_SEGMENT_SEALED_V2);
        corrupt_v2.extend_from_slice(&8u64.to_le_bytes());
        corrupt_v2.extend_from_slice(&[0u8; 32]);
        corrupt_v2.extend_from_slice(&10u64.to_le_bytes());
        corrupt_v2.extend_from_slice(&2u32.to_le_bytes());
        corrupt_v2.extend_from_slice(&[5, 5, 0, 2]); // second run has delta=0 -> overlap at 10!
        assert!(decode_retention_body(&corrupt_v2).is_err());
    }

    #[test]
    fn custody_recovered_round_trips_and_rejects_non_decreasing_or_conflicting_sequences() {
        let rec = RetentionRecord::CustodyRecovered {
            tape_seq: Seq(12),
            original_seq: Seq(87),
        };
        let encoded = encode_retention_body(&rec).expect("encode custody recovered");
        assert_eq!(encoded[0], RTAG_CUSTODY_RECOVERED);
        assert_eq!(
            decode_retention_body(&encoded).expect("decode custody recovered"),
            rec
        );

        let mut state = RetentionState::default();
        state.apply(rec.clone()).expect("apply once");
        state.apply(rec).expect("idempotent re-apply");
        assert_eq!(state.custody_recovered.get(&Seq(12)), Some(&Seq(87)));

        // Adversarial: conflicting original_seq for same tape_seq fails closed.
        assert!(state
            .apply(RetentionRecord::CustodyRecovered {
                tape_seq: Seq(12),
                original_seq: Seq(99),
            })
            .is_err());

        // Adversarial: original_seq <= tape_seq fails on encode, decode, and apply.
        for bad in [
            RetentionRecord::CustodyRecovered {
                tape_seq: Seq(12),
                original_seq: Seq(12),
            },
            RetentionRecord::CustodyRecovered {
                tape_seq: Seq(12),
                original_seq: Seq(5),
            },
        ] {
            assert!(encode_retention_body(&bad).is_err());
            assert!(state.apply(bad).is_err());
        }
        let mut raw_bad = vec![RTAG_CUSTODY_RECOVERED];
        raw_bad.extend_from_slice(&12u64.to_le_bytes());
        raw_bad.extend_from_slice(&12u64.to_le_bytes());
        assert!(decode_retention_body(&raw_bad).is_err());
    }
}
