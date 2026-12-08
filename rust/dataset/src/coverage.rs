//! Desk-writer coverage fold over `tape::record` (`2026-12-07-dataset-fold.md` §4).
//!
//! Keeps two orthogonal premises strictly separate:
//! - [`KeepClass`]: which keys or subset a writer's keep rule retains (`Whole`, `KeyedHashMod`,
//!   `ChosenLegSet`, `UniformSample`, `Unstated`).
//! - [`ContinuityProof`]: whether the stream missed or duplicated wire frames (`ContiguousSequence`
//!   ONLY when `breaks == 0` AND `last - first + 1 == frames_observed` AND a sourced sequence law
//!   is cited; `GapOrDuplicateDetected` when `breaks > 0` even if `last - first + 1 == frames`,
//!   directly closing `sierra`'s PID `33610` -> `36231` witness!).
//!
//! Also enforces `papa`'s AtReceipt vs. Imported boundary:
//! - For `AtReceipt` desk writers, `Opened`/`Ended`/`Stopped`/`tape/held` establish connection
//!   coverage intervals directly on the tape.
//! - For `Imported` writers (e.g. `record_tape 1`), connection intervals are NOT established by
//!   `Opened`/`Ended` alone and require an explicit historical writer attestation row!

use std::collections::{BTreeMap, BTreeSet};

use exact::num::{Int, Mag, Sign};
use tape::record::{
    Carried, Cut, Digest, Identity, Opened, Record, Run, RunId, Seq, Stamp, StreamId, What, Why,
};

use crate::clock::{ClockId, ClockInstant};
use crate::num_util::{int_add, int_cmp, int_sub};
use crate::objects::Dataset;
use crate::DatasetError;

/// Identifier for a recorded coverage claim referenced by assessments.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CoverageClaimId(pub u64);

/// Typed entry projection licensed by a coverage statement (`World/Evidence.lean` `ProjectionSpec`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProjectionSpec {
    pub projection_id: String,
    pub fields: Vec<String>,
}

/// Positive MECE classification of a precision-bounded instant relative to a [`TimeWindow`]
/// (`reviews/sierra-world-b3ff4b5.md`: coarse buckets straddling a boundary stay open!).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WindowMembership {
    /// Every compatible nanosecond in the instant's precision bucket lies inside `[start_ns, end_ns)`.
    CertainlyInside,
    /// The precision bucket straddles a window boundary: cannot assert exclusion or inclusion.
    BoundaryOverlap,
    /// Every compatible nanosecond lies strictly outside `[start_ns, end_ns)`.
    CertainlyOutside,
    /// Instant and window belong to different clock domains.
    DifferentDomain,
}

/// Valid-time half-open window `[start_ns, end_ns)` on an explicit [`ClockId`] in unbounded `Int`
/// (`World/Evidence.lean` `TimeWindow`).
#[derive(Clone, PartialEq, Eq)]
pub struct TimeWindow {
    pub clock: ClockId,
    pub start_ns: Int,
    pub end_ns: Int,
}

impl std::fmt::Debug for TimeWindow {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("TimeWindow")
            .field("clock", &self.clock)
            .field(
                "start_ns",
                &crate::num_util::int_to_decimal_string(&self.start_ns),
            )
            .field(
                "end_ns",
                &crate::num_util::int_to_decimal_string(&self.end_ns),
            )
            .finish()
    }
}

impl TimeWindow {
    /// Classify a half-open nanosecond bucket `[lo_ns, lo_ns + width_ns)` against `[start_ns, end_ns)`.
    pub fn classify_bucket(
        &self,
        clock: &ClockId,
        lo_ns: &Int,
        width_ns: &Mag,
    ) -> WindowMembership {
        use std::cmp::Ordering;
        if &self.clock != clock {
            return WindowMembership::DifferentDomain;
        }
        if int_cmp(&self.end_ns, &self.start_ns) != Ordering::Greater || width_ns.is_zero() {
            return WindowMembership::CertainlyOutside;
        }
        let end_bucket = int_add(lo_ns, &Int::of(Sign::Pos, width_ns.clone()));
        let hi_ns = int_sub(&end_bucket, &Int::of(Sign::Pos, Mag::one()));
        if int_cmp(lo_ns, &self.start_ns) != Ordering::Less
            && int_cmp(&hi_ns, &self.end_ns) == Ordering::Less
        {
            WindowMembership::CertainlyInside
        } else if int_cmp(&hi_ns, &self.start_ns) == Ordering::Less
            || int_cmp(lo_ns, &self.end_ns) != Ordering::Less
        {
            WindowMembership::CertainlyOutside
        } else {
            WindowMembership::BoundaryOverlap
        }
    }

    /// Classify a typed [`ClockInstant`] at its full stated `exact::instant::Precision` interval.
    pub fn classify_instant(&self, instant: &ClockInstant) -> WindowMembership {
        self.classify_bucket(
            &instant.clock,
            &instant.ticks_ns,
            instant.precision.step_ns().as_mag(),
        )
    }

    /// Strict whole-range containment (`certainlyContains`): `true` ONLY when every instant
    /// compatible with the precision bucket lies inside `[start_ns, end_ns)`.
    pub fn certainly_contains(&self, instant: &ClockInstant) -> bool {
        self.classify_instant(instant) == WindowMembership::CertainlyInside
    }

    /// Strict containment for an arbitrary bucket `[lo_ns, lo_ns + width_ns)`.
    pub fn certainly_contains_bucket(&self, clock: &ClockId, lo_ns: &Int, width_ns: &Mag) -> bool {
        self.classify_bucket(clock, lo_ns, width_ns) == WindowMembership::CertainlyInside
    }
}

/// Authenticated checkpoint and sequence continuity evidence (`World/Evidence.lean`
/// `CheckpointEvidence`, hardened against `reviews/sierra-world-b3ff4b5.md` witness 1).
///
/// Binds the checkpoint to an authenticated tape prefix [`Cut`], an actual opened [`StreamId`]
/// matching `(origin, channel)`, its subscription epoch, and its covered tape-ordinal interval
/// `[covered_from_seq, covered_to_seq)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckpointEvidence {
    pub checkpoint_cut: Cut,
    pub stream_id: StreamId,
    pub origin: String,
    pub channel: String,
    pub subscription_id: u64,
    pub covered_from_seq: Seq,
    pub covered_to_seq: Seq,
    pub first_seq: u64,
    pub last_seq: u64,
    pub frames_observed: u64,
    pub breaks: u64,
    pub unsequenced_frames: u64,
    pub sequence_law_ref: String,
}

impl CheckpointEvidence {
    /// True iff this checkpoint is cryptographically authenticated on `dataset`, matches an actual
    /// opened, attested, hold-free stream in `coverage` over `[covered_from_seq, covered_to_seq)`,
    /// AND holds exact break-free sequence span continuity (`reviews/sierra-world-b3ff4b5.md`).
    pub fn licenses_whole_on(&self, dataset: &Dataset, coverage: &CoverageState) -> bool {
        if dataset
            .assert_authenticated_cut(self.checkpoint_cut)
            .is_err()
        {
            return false;
        }
        if self.covered_to_seq <= self.covered_from_seq
            || self.covered_to_seq > coverage.tape_cut.next
            || self.checkpoint_cut.next > self.covered_to_seq
        {
            return false;
        }
        let Some(cov) = coverage.streams.get(&self.stream_id) else {
            return false;
        };
        if cov.origin != self.origin || cov.channel != self.channel {
            return false;
        }
        if cov.opened_seq > self.covered_from_seq || cov.opened_seq >= self.checkpoint_cut.next {
            return false;
        }
        if let Some((end_seq, _, _)) = &cov.ended {
            if *end_seq < self.covered_to_seq {
                return false;
            }
        }
        if let Some(held) = coverage.held_events_by_run.get(&cov.run_id) {
            if held
                .iter()
                .any(|&s| s >= self.covered_from_seq && s < self.covered_to_seq)
            {
                return false;
            }
        }
        if let Some(undescribed) = coverage.undescribed_events_by_stream.get(&self.stream_id) {
            if undescribed.iter().any(|&s| s < self.covered_to_seq) {
                return false;
            }
        }
        match &cov.basis {
            WriterCoverageBasis::NativeAtReceipt { .. } => {}
            WriterCoverageBasis::ImportedRequiresAttestation {
                attestation_ref: Some(_),
                ..
            } => {}
            WriterCoverageBasis::ImportedRequiresAttestation {
                attestation_ref: None,
                ..
            } => return false,
        }
        if self.frames_observed == 0 || self.breaks != 0 || self.unsequenced_frames != 0 {
            return false;
        }
        self.last_seq
            .checked_sub(self.first_seq)
            .and_then(|d| d.checked_add(1))
            == Some(self.frames_observed)
    }
}

/// What subset of subjects/events a stream's keep rule retains (orthogonal to continuity!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum KeepClass {
    /// Every frame matching the channel subscription is retained without filtering.
    Whole,
    /// Deterministic hash partition (e.g. `SHA-256(key) mod divisor == remainder`).
    KeyedHashMod {
        key_field: String,
        divisor: u64,
        remainder: u64,
    },
    /// Rule 5.3(n)(vii)-clean chosen leg set (e.g. `K = 1,000` active combo legs from prints/closures).
    ChosenLegSet {
        selection_rule_ref: String,
        target_size: usize,
    },
    /// Unbiased uniform symbol sample (e.g. `N = 2,000`).
    UniformSample {
        seed_ref: String,
        sample_size: usize,
    },
    /// Keep class not attested by the writer; cannot assert population completeness.
    Unstated,
}

/// Sequence-number observation across a subscription epoch (`[first, last, frames, breaks]`)
/// bound explicitly to the tape-ordinal interval `[covered_from_seq, covered_to_seq)` it covers.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SequenceSpanReport {
    pub subscription_id: u64,
    pub first_seq: u64,
    pub last_seq: u64,
    pub frames_observed: u64,
    /// Number of adjacent observations where `seq != prev + 1` (`None` for PID `33610` 3-tuples!).
    pub breaks: Option<u64>,
    pub unsequenced_frames: u64,
    /// Tape ordinal interval `[covered_from_seq, covered_to_seq)` actually spanned by these frames.
    pub covered_from_seq: Seq,
    pub covered_to_seq: Seq,
}

/// Positive MECE proof state of frame continuity on one stream epoch (§4).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ContinuityProof {
    /// Proven contiguous strictly over `[covered_from_seq, covered_to_seq)`: `breaks == Some(0)`,
    /// `unsequenced == 0`, `last - first + 1 == frames`, backed by a sourced sequence law.
    ContiguousSequence {
        sequence_law_ref: String,
        subscription_id: u64,
        first_seq: u64,
        last_seq: u64,
        frames_observed: u64,
        covered_from_seq: Seq,
        covered_to_seq: Seq,
    },
    /// Sequence span lacked a `breaks` counter (e.g. PID `33610` 3-tuple `[first, last, frames]`):
    /// a lost frame paired with a duplicate frame produces the same span and count (`sierra`).
    UnverifiedBreaks {
        first_seq: u64,
        last_seq: u64,
        frames_observed: u64,
    },
    /// Positive gap, duplicate, or unsequenced frame detected.
    GapOrDuplicateDetected {
        breaks: u64,
        unsequenced_frames: u64,
        span_delta_mismatch: bool,
    },
    /// Channel carries no origin sequence numbers (e.g. Polymarket US, Kalshi `ticker`).
    UnnumberedChannel { origin: String, channel: String },
    /// Continuity holds only after an explicit checkpoint; pre-checkpoint state is NOT covered (§4).
    PostCheckpointOnly {
        checkpoint_seq: Seq,
        post_checkpoint_frames: u64,
    },
    /// Backpressure hold (`tape/held`) interrupted capture on this writer.
    HeldBackpressure { held_record_seqs: Vec<Seq> },
    /// One or more frames on this stream were `NotAsDescribed` (`exact::evidence`), breaking
    /// stream coverage from the first undescribed record onward.
    UndescribedFrame { undescribed_record_seqs: Vec<Seq> },
}

/// Evaluate a [`SequenceSpanReport`] under a sourced sequence law without conflating span equality
/// with break-free continuity (`sierra`'s PID 33610 -> 36231 witness).
pub fn classify_sequence_span(
    report: SequenceSpanReport,
    sequence_law_ref: impl Into<String>,
) -> ContinuityProof {
    if report.frames_observed == 0 || report.covered_to_seq <= report.covered_from_seq {
        return ContinuityProof::GapOrDuplicateDetected {
            breaks: 0,
            unsequenced_frames: report.unsequenced_frames,
            span_delta_mismatch: true,
        };
    }
    let expected_frames = report
        .last_seq
        .checked_sub(report.first_seq)
        .and_then(|d| d.checked_add(1));
    let span_matches = expected_frames == Some(report.frames_observed);

    match report.breaks {
        None => {
            if !span_matches || report.unsequenced_frames > 0 {
                ContinuityProof::GapOrDuplicateDetected {
                    breaks: 0,
                    unsequenced_frames: report.unsequenced_frames,
                    span_delta_mismatch: !span_matches,
                }
            } else {
                ContinuityProof::UnverifiedBreaks {
                    first_seq: report.first_seq,
                    last_seq: report.last_seq,
                    frames_observed: report.frames_observed,
                }
            }
        }
        Some(0) if span_matches && report.unsequenced_frames == 0 => {
            ContinuityProof::ContiguousSequence {
                sequence_law_ref: sequence_law_ref.into(),
                subscription_id: report.subscription_id,
                first_seq: report.first_seq,
                last_seq: report.last_seq,
                frames_observed: report.frames_observed,
                covered_from_seq: report.covered_from_seq,
                covered_to_seq: report.covered_to_seq,
            }
        }
        Some(breaks) => ContinuityProof::GapOrDuplicateDetected {
            breaks,
            unsequenced_frames: report.unsequenced_frames,
            span_delta_mismatch: !span_matches,
        },
    }
}

/// Whether a stream's lifecycle interval on the tape directly licenses connection coverage.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WriterCoverageBasis {
    /// Native `AtReceipt` desk writer: `Opened`/`Ended`/`Stopped` directly establish connection
    /// intervals on this tape.
    NativeAtReceipt {
        host: String,
        boot: String,
        transport: String,
        endpoint: String,
    },
    /// Imported writer (e.g. `record_tape 1`): connection intervals are NOT established by
    /// `Opened`/`Ended` alone and require an external writer attestation row.
    ImportedRequiresAttestation {
        format: String,
        host_pid: u64,
        attestation_ref: Option<String>,
    },
}

/// Coverage record accumulated for one stream on the tape.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StreamCoverage {
    pub stream_id: StreamId,
    pub run_id: RunId,
    pub origin: String,
    pub channel: String,
    pub basis: WriterCoverageBasis,
    pub opened_seq: Seq,
    pub opened_at: Stamp,
    pub ended: Option<(Seq, Stamp, StreamEndCause)>,
    pub received_frames: u64,
    pub sent_frames: u64,
    pub keep_class: KeepClass,
    pub continuity: ContinuityProof,
}

/// How a stream's coverage interval terminated.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StreamEndCause {
    Ended(Why),
    WriterStopped { by: RunId },
}

/// Channel name emitted by a desk writer when backpressure holds or drops frames.
pub const TAPE_HELD_CHANNEL: &str = "tape/held";

/// Folded coverage state across all writers and streams seen through `tape_cut`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CoverageState {
    pub tape_cut: Cut,
    pub runs: BTreeMap<RunId, Run>,
    pub stopped_runs: BTreeMap<RunId, (Seq, Stamp, RunId)>,
    pub streams: BTreeMap<StreamId, StreamCoverage>,
    pub held_events_by_run: BTreeMap<RunId, Vec<Seq>>,
    /// Sequence positions of `NotAsDescribed` records on each stream (breaks stream coverage from
    /// that record onward!).
    pub undescribed_events_by_stream: BTreeMap<StreamId, Vec<Seq>>,
    /// Count of `NotAsDescribed` records per `(origin, channel)` for export accounting.
    pub undescribed_counts_by_channel: BTreeMap<(String, String), u64>,
    /// Optional external attestation refs keyed by imported `host_pid`.
    pub imported_attestations: BTreeMap<u64, String>,
}

impl Default for CoverageState {
    fn default() -> Self {
        Self::new()
    }
}

impl CoverageState {
    pub fn new() -> Self {
        CoverageState {
            tape_cut: Cut::empty(),
            runs: BTreeMap::new(),
            stopped_runs: BTreeMap::new(),
            streams: BTreeMap::new(),
            held_events_by_run: BTreeMap::new(),
            undescribed_events_by_stream: BTreeMap::new(),
            undescribed_counts_by_channel: BTreeMap::new(),
            imported_attestations: BTreeMap::new(),
        }
    }

    /// Record a `NotAsDescribed` frame (`exact::evidence`), incrementing the per-`(origin, channel)`
    /// counter and breaking stream coverage on `stream` from `record_seq` onward.
    pub fn record_undescribed_frame(
        &mut self,
        stream: Option<StreamId>,
        origin: String,
        channel: String,
        record_seq: Seq,
    ) {
        let count = self
            .undescribed_counts_by_channel
            .entry((origin, channel))
            .or_insert(0);
        *count += 1;
        if let Some(sid) = stream {
            let entry = self.undescribed_events_by_stream.entry(sid).or_default();
            entry.push(record_seq);
            if let Some(cov) = self.streams.get_mut(&sid) {
                cov.continuity = ContinuityProof::UndescribedFrame {
                    undescribed_record_seqs: entry.clone(),
                };
            }
        }
    }

    /// Register an attestation reference for an imported writer PID (e.g. Python `record_tape.py`).
    pub fn attach_imported_attestation(
        &mut self,
        host_pid: u64,
        attestation_ref: impl Into<String>,
    ) {
        let att = attestation_ref.into();
        self.imported_attestations.insert(host_pid, att.clone());
        for stream in self.streams.values_mut() {
            if let WriterCoverageBasis::ImportedRequiresAttestation {
                host_pid: pid,
                attestation_ref: slot,
                ..
            } = &mut stream.basis
            {
                if *pid == host_pid {
                    *slot = Some(att.clone());
                }
            }
        }
    }

    /// Fold one tape record into the coverage state.
    pub fn take_record(&mut self, record: &Record, cut_after: Cut) {
        self.tape_cut = cut_after;
        match &record.what {
            What::Began(run) => {
                self.runs.insert(RunId(record.seq), run.clone());
            }
            What::Stopped { run, by } => {
                self.stopped_runs.insert(*run, (record.seq, record.at, *by));
                for stream in self.streams.values_mut() {
                    if stream.run_id == *run && stream.ended.is_none() {
                        stream.ended = Some((
                            record.seq,
                            record.at,
                            StreamEndCause::WriterStopped { by: *by },
                        ));
                    }
                }
            }
            What::Opened(opened) => {
                let basis = self.basis_for_opened(opened);
                let continuity = ContinuityProof::UnnumberedChannel {
                    origin: opened.origin.clone(),
                    channel: opened.channel.clone(),
                };
                self.streams.insert(
                    StreamId(record.seq),
                    StreamCoverage {
                        stream_id: StreamId(record.seq),
                        run_id: opened.run,
                        origin: opened.origin.clone(),
                        channel: opened.channel.clone(),
                        basis,
                        opened_seq: record.seq,
                        opened_at: record.at,
                        ended: None,
                        received_frames: 0,
                        sent_frames: 0,
                        keep_class: KeepClass::Unstated,
                        continuity,
                    },
                );
            }
            What::Received { stream, .. } => {
                if let Some(cov) = self.streams.get_mut(stream) {
                    cov.received_frames += 1;
                }
            }
            What::Sent { stream, .. } => {
                if let Some(cov) = self.streams.get_mut(stream) {
                    cov.sent_frames += 1;
                }
            }
            What::Ended { stream, why } => {
                if let Some(cov) = self.streams.get_mut(stream) {
                    cov.ended = Some((record.seq, record.at, StreamEndCause::Ended(why.clone())));
                }
            }
            What::Stated { run, channel, .. } => {
                if channel == TAPE_HELD_CHANNEL {
                    let entry = self.held_events_by_run.entry(*run).or_default();
                    entry.push(record.seq);
                    for stream in self.streams.values_mut() {
                        if stream.run_id == *run && stream.ended.is_none() {
                            stream.continuity = ContinuityProof::HeldBackpressure {
                                held_record_seqs: entry.clone(),
                            };
                        }
                    }
                }
            }
        }
    }

    fn basis_for_opened(&self, opened: &Opened) -> WriterCoverageBasis {
        match self.runs.get(&opened.run) {
            Some(Run {
                identity: Identity::AtReceipt { host, boot, .. },
                ..
            }) => match &opened.carried {
                Carried::Connection {
                    transport,
                    endpoint,
                } => WriterCoverageBasis::NativeAtReceipt {
                    host: host.clone(),
                    boot: boot.clone(),
                    transport: transport.clone(),
                    endpoint: endpoint.clone(),
                },
                Carried::Unstated => WriterCoverageBasis::NativeAtReceipt {
                    host: host.clone(),
                    boot: boot.clone(),
                    transport: "unstated".to_owned(),
                    endpoint: "unstated".to_owned(),
                },
            },
            Some(Run {
                process,
                identity: Identity::Imported { format },
                ..
            }) => WriterCoverageBasis::ImportedRequiresAttestation {
                format: format.clone(),
                host_pid: *process,
                attestation_ref: self.imported_attestations.get(process).cloned(),
            },
            None => WriterCoverageBasis::ImportedRequiresAttestation {
                format: "unknown_writer".to_owned(),
                host_pid: 0,
                attestation_ref: None,
            },
        }
    }

    /// Update a stream's keep class and sequence-continuity proof from a sourced statement.
    pub fn set_stream_attestation(
        &mut self,
        stream: StreamId,
        keep_class: KeepClass,
        continuity: ContinuityProof,
    ) {
        if let Some(cov) = self.streams.get_mut(&stream) {
            cov.keep_class = keep_class;
            cov.continuity = continuity;
        }
    }

    /// True iff `stream` has zero `tape/held` backpressure events inside `[from_seq, to_seq)` AND
    /// unbroken attested continuity whose covered tape interval actually spans `[from_seq, to_seq)`
    /// within the folded tape (`to_seq <= self.tape_cut.next`).
    ///
    /// A one-frame report over `[2..3)` or a 4-record tape can NEVER certify `[2..100)`, and a
    /// later clean span NEVER erases an earlier `tape/held` hole inside `[from_seq, to_seq)`.
    pub fn stream_covers_unbroken(&self, stream: StreamId, from_seq: Seq, to_seq: Seq) -> bool {
        if to_seq <= from_seq || to_seq > self.tape_cut.next {
            return false;
        }
        let Some(cov) = self.streams.get(&stream) else {
            return false;
        };
        if cov.opened_seq > from_seq {
            return false;
        }
        if let Some((end_seq, _, _)) = &cov.ended {
            if *end_seq < to_seq {
                return false;
            }
        }
        if let Some(held) = self.held_events_by_run.get(&cov.run_id) {
            if held.iter().any(|&s| s >= from_seq && s < to_seq) {
                return false;
            }
        }
        if let Some(undescribed) = self.undescribed_events_by_stream.get(&stream) {
            if undescribed.iter().any(|&s| s < to_seq) {
                return false;
            }
        }
        match &cov.basis {
            WriterCoverageBasis::NativeAtReceipt { .. } => {}
            WriterCoverageBasis::ImportedRequiresAttestation {
                attestation_ref: Some(_),
                ..
            } => {}
            WriterCoverageBasis::ImportedRequiresAttestation {
                attestation_ref: None,
                ..
            } => return false,
        }
        match &cov.continuity {
            ContinuityProof::ContiguousSequence {
                covered_from_seq,
                covered_to_seq,
                ..
            } => *covered_from_seq <= from_seq && to_seq <= *covered_to_seq,
            ContinuityProof::UnverifiedBreaks { .. }
            | ContinuityProof::GapOrDuplicateDetected { .. }
            | ContinuityProof::UnnumberedChannel { .. }
            | ContinuityProof::PostCheckpointOnly { .. }
            | ContinuityProof::HeldBackpressure { .. }
            | ContinuityProof::UndescribedFrame { .. } => false,
        }
    }
}

/// Result of checking join completeness across two streams on a declared population (§4).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum JoinCompleteness {
    /// Both sides hold attested unbroken coverage over the required keys and interval.
    Complete {
        left_stream: StreamId,
        right_stream: StreamId,
        population_keys: BTreeSet<String>,
    },
    /// Incomplete: names the exact missing coverage premise (never conflating a capture hole with
    /// "still due" or a keep-filtered key with a lost frame!).
    Incomplete { reasons: Vec<String> },
}

/// Declared population and interval for a cross-stream join completeness check (§4).
#[derive(Debug, Clone, Copy)]
pub struct JoinScope<'a> {
    pub left: StreamId,
    pub right: StreamId,
    pub from_seq: Seq,
    pub to_seq: Seq,
    pub required_keys: &'a BTreeSet<String>,
}

/// Verify whether joining `scope.left` and `scope.right` across `[from_seq, to_seq)` on
/// `required_keys` is licensed complete by their coverage records.
pub fn check_join_completeness(
    state: &CoverageState,
    scope: JoinScope<'_>,
    left_keep_includes: impl Fn(&KeepClass, &str) -> bool,
    right_keep_includes: impl Fn(&KeepClass, &str) -> bool,
) -> JoinCompleteness {
    let mut reasons = Vec::new();
    for (label, sid) in [("left", scope.left), ("right", scope.right)] {
        if !state.stream_covers_unbroken(sid, scope.from_seq, scope.to_seq) {
            reasons.push(format!(
                "{label} stream {} lacks unbroken attested coverage across [{}..{})",
                sid.0 .0, scope.from_seq.0, scope.to_seq.0
            ));
        }
    }
    if let Some(lcov) = state.streams.get(&scope.left) {
        let excluded: Vec<&String> = scope
            .required_keys
            .iter()
            .filter(|k| !left_keep_includes(&lcov.keep_class, k))
            .collect();
        if !excluded.is_empty() {
            reasons.push(format!(
                "left keep class excludes {} declared population keys (filtered, not lost)",
                excluded.len()
            ));
        }
    }
    if let Some(rcov) = state.streams.get(&scope.right) {
        let excluded: Vec<&String> = scope
            .required_keys
            .iter()
            .filter(|k| !right_keep_includes(&rcov.keep_class, k))
            .collect();
        if !excluded.is_empty() {
            reasons.push(format!(
                "right keep class excludes {} declared population keys (filtered, not lost)",
                excluded.len()
            ));
        }
    }
    if reasons.is_empty() {
        JoinCompleteness::Complete {
            left_stream: scope.left,
            right_stream: scope.right,
            population_keys: scope.required_keys.clone(),
        }
    } else {
        JoinCompleteness::Incomplete { reasons }
    }
}

/// Cut-authenticated coverage claim for a recorded catalog / rulebook snapshot
/// (`sierra-centre-a399a10.md` §1: eliminates timeless un-cut REST caches by binding every
/// universe/rulebook snapshot to an authenticated tape cut, explicit observation clock, exact
/// snapshot digest, and pagination completeness!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CatalogSnapshotCoverage {
    pub authority: String,
    pub scope_description: String,
    pub snapshot_digest: Digest,
    pub observed_at_cut: Cut,
    pub observed_instant: ClockInstant,
    pub pagination_complete: bool,
    pub record_seqs: Vec<Seq>,
    /// Explicit missing premise whenever `pagination_complete == false` (e.g. page budget cap).
    pub missing_premise: Option<String>,
}

impl CatalogSnapshotCoverage {
    /// Authenticate this catalog snapshot against `dataset`'s folded cut history.
    ///
    /// Returns `Ok(true)` ONLY when `observed_at_cut` is authenticated on `dataset`,
    /// `record_seqs` is non-empty with every sequence `< observed_at_cut.next`,
    /// `pagination_complete == true`, and `missing_premise.is_none()`.
    pub fn licenses_whole_snapshot_on(&self, dataset: &Dataset) -> Result<bool, DatasetError> {
        dataset.assert_authenticated_cut(self.observed_at_cut)?;
        if self.authority.is_empty() || self.scope_description.is_empty() {
            return Ok(false);
        }
        if self.record_seqs.is_empty() {
            return Ok(false);
        }
        if self
            .record_seqs
            .iter()
            .any(|&s| s >= self.observed_at_cut.next)
        {
            return Err(DatasetError::CutViolation {
                detail: format!(
                    "catalog snapshot for `{}` cites record seq >= observed_at_cut {}",
                    self.authority, self.observed_at_cut.next.0
                ),
            });
        }
        Ok(self.pagination_complete && self.missing_premise.is_none())
    }
}
