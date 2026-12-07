//! Availability bounds, positive MECE [`InformationTerm`], and sealed [`PermittedPrefix`]
//! projection (`2026-12-07-dataset-fold.md` §3, `reviews/sierra-centre-08cdd4e.md` §§1–2).
//!
//! Enforces four foundational invariants:
//! 1. **Per-writer availability & usability:** `AtReceipt` writers publish at tape `Marked`
//!    instants (completed `sync()`); `Imported` writers record `jsonl/available` flush-request
//!    markers. Records from an unmarked imported writer are withheld until covered by `jsonl/available`.
//! 2. **Positive MECE `InformationTerm` (`Unrestricted` vs. `Restricted`):** Prevents accidentally
//!    installing `allow_all` under a restricted term (`Fold::unrestricted` accepts ONLY `Unrestricted`).
//! 3. **Sealed `PermittedPrefix` (`pub(crate)` fields, read-only getters):** Cannot be constructed
//!    or forged outside `dataset`'s authenticated projection boundary.
//! 4. **Identical simultaneous-batch release semantics across cold and incremental paths:**
//!    Both `project_permitted_prefix` and `Fold::step_record` execute the exact same 2-phase causal
//!    batch pass (newly usable `Permitted` items first collecting all releases, followed by a
//!    fixed-point pass over any newly-released barred items — so an imported flush `[B, release(B), A]`
//!    emits `[release(B), A, B]` identically in BOTH paths!).

use std::collections::{BTreeMap, BTreeSet};

use sha2::{Digest as _, Sha256};
use tape::record::{Cut, Digest, Identity, Live, Record, RunId, Seq, Stamp, StreamId, What};

use crate::DatasetError;

/// What a tape establishes about when records from a writer became readable to consumers.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AvailabilityBound {
    /// `AtReceipt` writer: records before `marked_cut` were synced to drive by `written_at`.
    MarkedAtReceipt { marked_cut: Cut, written_at: Stamp },
    /// `Imported` writer: `jsonl/available` flush-request marker stamped before flush at
    /// `marker_seq` / `marker_at`; consumer readability needs flush-completion evidence.
    ImportedFlushRequestMarker {
        writer: RunId,
        marker_seq: Seq,
        marker_at: Stamp,
        attested_max_stamp_lag_ns: Option<u64>,
    },
    /// No availability marker or tape mark has yet covered this writer's records.
    Unmarked {
        writer: RunId,
        acquisition_job: String,
    },
}

/// Positive MECE flush-completion usability status distinguishing `AtReceipt` completed marks
/// from `Imported` flush-request markers (`sierra-centre-a399a10.md` §1 &
/// `2026-12-07-python-recorder-attestation.md:44`: the imported recorder dates `jsonl/available`
/// BEFORE write and flush complete, so completion wall-time requires an attested lag bound!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FlushUsabilityStatus {
    /// Native `AtReceipt` writer whose tape mark established completed drive sync by `marked_at`.
    AtReceiptMarked { marked_at: Stamp },
    /// Imported writer whose `jsonl/available` marker plus attested `attested_max_stamp_lag_ns`
    /// establishes flush completion no later than `earliest_completed_wall_ns`.
    ImportedFlushCompleted {
        marker_at: Stamp,
        attested_max_stamp_lag_ns: u64,
        earliest_completed_wall_ns: u64,
    },
    /// Imported writer emitted a flush-request marker, but NO attested lag bound exists for this
    /// PID/run: completion wall-time remains open and MUST NOT be treated as instant readability!
    ImportedFlushRequestOnly {
        marker_at: Stamp,
        open_premise: String,
    },
    /// Record is not yet covered by any tape mark or `jsonl/available` marker.
    Unmarked { acquisition_job: String },
}

/// Tracks per-writer availability and usable-record watermarks directly from `tape::record`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct AvailabilityTracker {
    pub by_writer: BTreeMap<RunId, AvailabilityBound>,
    pub usable_through_by_writer: BTreeMap<RunId, Seq>,
    pub distinct_imported_writers: BTreeSet<RunId>,
    pub attested_lag_ns_by_pid: BTreeMap<u64, u64>,
    run_pids: BTreeMap<RunId, u64>,
}

impl AvailabilityTracker {
    pub fn observe_record(&mut self, record: &Record) {
        match &record.what {
            What::Began(run) => {
                let id = RunId(record.seq);
                self.run_pids.insert(id, run.process);
                match &run.identity {
                    Identity::AtReceipt { .. } => {
                        self.by_writer.insert(
                            id,
                            AvailabilityBound::Unmarked {
                                writer: id,
                                acquisition_job: "await next tape mark covering AtReceipt writer"
                                    .to_owned(),
                            },
                        );
                    }
                    Identity::Imported { format } => {
                        self.distinct_imported_writers.insert(id);
                        self.by_writer.insert(
                            id,
                            AvailabilityBound::Unmarked {
                                writer: id,
                                acquisition_job: format!(
                                    "await jsonl/available marker for imported writer ({format})"
                                ),
                            },
                        );
                    }
                }
            }
            What::Stated { run, channel, .. } if channel == tape::import::AVAILABLE => {
                let lag = self
                    .run_pids
                    .get(run)
                    .and_then(|pid| self.attested_lag_ns_by_pid.get(pid))
                    .copied();
                self.by_writer.insert(
                    *run,
                    AvailabilityBound::ImportedFlushRequestMarker {
                        writer: *run,
                        marker_seq: record.seq,
                        marker_at: record.at,
                        attested_max_stamp_lag_ns: lag,
                    },
                );
                self.usable_through_by_writer.insert(*run, record.seq);
            }
            What::Stopped { .. }
            | What::Opened(_)
            | What::Received { .. }
            | What::Sent { .. }
            | What::Ended { .. }
            | What::Stated { .. } => {}
        }
    }

    pub fn observe_mark(
        &mut self,
        marked_cut: Cut,
        written_at: Stamp,
        active_at_receipt: &[RunId],
    ) {
        for run in active_at_receipt {
            self.by_writer.insert(
                *run,
                AvailabilityBound::MarkedAtReceipt {
                    marked_cut,
                    written_at,
                },
            );
            self.usable_through_by_writer.insert(*run, marked_cut.next);
        }
    }

    pub fn is_record_usable(&self, writer: RunId, record_seq: Seq) -> bool {
        match self.usable_through_by_writer.get(&writer) {
            Some(&usable_until) => record_seq < usable_until,
            None => false,
        }
    }

    /// Return the positive MECE flush-completion usability status for `(writer, record_seq)`.
    ///
    /// For `Imported` writers, `jsonl/available` is stamped at flush *request* time before write
    /// and flush complete; completion wall-time is licensed ONLY when `attested_max_stamp_lag_ns`
    /// is recorded for that writer (`earliest_completed_wall_ns = marker_at.wall_ns + lag_ns`).
    pub fn flush_usability_status(&self, writer: RunId, record_seq: Seq) -> FlushUsabilityStatus {
        if !self.is_record_usable(writer, record_seq) {
            return FlushUsabilityStatus::Unmarked {
                acquisition_job: format!(
                    "await covering tape mark or jsonl/available marker for writer {} seq {}",
                    writer.0 .0, record_seq.0
                ),
            };
        }
        match self.by_writer.get(&writer) {
            Some(AvailabilityBound::MarkedAtReceipt { written_at, .. }) => {
                FlushUsabilityStatus::AtReceiptMarked {
                    marked_at: *written_at,
                }
            }
            Some(AvailabilityBound::ImportedFlushRequestMarker {
                marker_at,
                attested_max_stamp_lag_ns,
                ..
            }) => {
                let resolved_lag = match attested_max_stamp_lag_ns {
                    Some(lag) => Some(*lag),
                    None => self
                        .run_pids
                        .get(&writer)
                        .and_then(|pid| self.attested_lag_ns_by_pid.get(pid))
                        .copied(),
                };
                match resolved_lag {
                    Some(lag_ns) => match marker_at.wall_ns.checked_add(lag_ns) {
                        Some(done_ns) => FlushUsabilityStatus::ImportedFlushCompleted {
                            marker_at: *marker_at,
                            attested_max_stamp_lag_ns: lag_ns,
                            earliest_completed_wall_ns: done_ns,
                        },
                        None => FlushUsabilityStatus::ImportedFlushRequestOnly {
                            marker_at: *marker_at,
                            open_premise: "attested lag overflowed u64 wall_ns".to_owned(),
                        },
                    },
                    None => FlushUsabilityStatus::ImportedFlushRequestOnly {
                        marker_at: *marker_at,
                        open_premise: format!(
                            "imported writer {} has flush-request marker only; attested max flush/stamp lag is required before treating request wall_ns as completed readability",
                            writer.0 .0
                        ),
                    },
                }
            }
            Some(AvailabilityBound::Unmarked {
                acquisition_job, ..
            }) => FlushUsabilityStatus::Unmarked {
                acquisition_job: acquisition_job.clone(),
            },
            None => FlushUsabilityStatus::Unmarked {
                acquisition_job: format!("unknown writer {}", writer.0 .0),
            },
        }
    }

    /// Earliest wall-clock nanosecond at which `(writer, record_seq)` is attested flush-completed.
    /// Returns `None` for unmarked records OR imported records lacking an attested flush-lag bound!
    pub fn earliest_completed_wall_ns(&self, writer: RunId, record_seq: Seq) -> Option<u64> {
        match self.flush_usability_status(writer, record_seq) {
            FlushUsabilityStatus::AtReceiptMarked { marked_at } => Some(marked_at.wall_ns),
            FlushUsabilityStatus::ImportedFlushCompleted {
                earliest_completed_wall_ns,
                ..
            } => Some(earliest_completed_wall_ns),
            FlushUsabilityStatus::ImportedFlushRequestOnly { .. }
            | FlushUsabilityStatus::Unmarked { .. } => None,
        }
    }

    /// True ONLY when `(writer, record_seq)` is covered AND its attested flush completion wall-time
    /// is `<= query_wall_ns` (strictly refusing pre-completion imported flush-request timestamps!).
    pub fn is_flush_completed_by_wall_ns(
        &self,
        writer: RunId,
        record_seq: Seq,
        query_wall_ns: u64,
    ) -> bool {
        match self.earliest_completed_wall_ns(writer, record_seq) {
            Some(done_ns) => done_ns <= query_wall_ns,
            None => false,
        }
    }

    pub fn has_unmerged_multi_writer_availability(&self) -> bool {
        self.distinct_imported_writers.len() > 1
    }
}

/// Classification of a tape record under an [`InformationTerm`] at a specific cut.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RecordClearance {
    /// Permitted immediately once usable.
    Permitted,
    /// Barred under the active restricted term until `release_key` is positively established.
    BarredUntilReleased { release_key: String },
}

/// Positive MECE governing information-use regime matching `Realization/Latent.lean::InformationTerm`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InformationTerm {
    /// No information restriction active (e.g. unrestricted public-only audit or full desk view
    /// outside any refrain obligation).
    Unrestricted,
    /// Active information restriction (e.g. Polymarket US Rule 5.3(n)(vii)) requiring an explicit
    /// term-bound clearance classifier — NEVER constructible with `allow_all`!
    Restricted {
        term_id: String,
        party: String,
        purpose: String,
        source_authority_ref: String,
    },
}

impl InformationTerm {
    /// Canonical Rule 5.3(n)(vii) restriction: live RFQ request information is barred for
    /// non-RFQ-response purposes until closure or trade is positively established at a usable cut.
    pub fn pmus_rule_5_3_n_vii(purpose: impl Into<String>) -> Self {
        InformationTerm::Restricted {
            term_id: "pmus.rule_5_3_n_vii".to_owned(),
            party: "desk".to_owned(),
            purpose: purpose.into(),
            source_authority_ref: "Polymarket US Rulebook Rule 5.3(n)(vii)".to_owned(),
        }
    }

    pub fn is_restricted(&self) -> bool {
        matches!(self, InformationTerm::Restricted { .. })
    }

    pub(crate) fn hash_into(&self, hasher: &mut Sha256) {
        match self {
            InformationTerm::Unrestricted => {
                hasher.update([0u8]);
            }
            InformationTerm::Restricted {
                term_id,
                party,
                purpose,
                source_authority_ref,
            } => {
                hasher.update([1u8]);
                for s in [term_id, party, purpose, source_authority_ref] {
                    let len = u64::try_from(s.len()).expect("len fits u64");
                    hasher.update(len.to_le_bytes());
                    hasher.update(s.as_bytes());
                }
            }
        }
    }

    pub fn term_digest(&self) -> Digest {
        let mut h = Sha256::new();
        self.hash_into(&mut h);
        let mut out = [0u8; 32];
        out.copy_from_slice(&h.finalize());
        Digest(out)
    }
}

/// One permitted record inside a sealed [`PermittedPrefix`], preserving its writer-scoped
/// `(origin, channel)` identity and dense permitted-only `projected_stream_id` while stripping
/// raw tape ordinals.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PermittedEntry {
    pub projected_index: u64,
    pub exposed_at_permitted_step: u64,
    pub projected_stream_id: Option<u64>,
    pub source_stream: Option<(String, String)>,
    pub permitted_stamp: Option<Stamp>,
    pub payload_bytes: Vec<u8>,
}

/// **Sealed** projected prefix visible to a restricted consumer (`reviews/sierra-centre-08cdd4e.md` §2:
/// fields are `pub(crate)` so external callers cannot forge or mutate a `PermittedPrefix`!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PermittedPrefix {
    pub(crate) term: InformationTerm,
    pub(crate) permitted_step: u64,
    pub(crate) entries: Vec<PermittedEntry>,
    pub(crate) projection_digest: Digest,
}

impl PermittedPrefix {
    pub fn term(&self) -> &InformationTerm {
        &self.term
    }

    pub fn permitted_step(&self) -> u64 {
        self.permitted_step
    }

    pub fn entries(&self) -> &[PermittedEntry] {
        &self.entries
    }

    pub fn projection_digest(&self) -> Digest {
        self.projection_digest
    }
}

/// **Verifier-boundary ONLY** custody record binding a [`PermittedPrefix`] back to the
/// authenticated physical tape cut (NEVER pass into any restricted consumer!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CustodyBinding {
    pub raw_tape_cut: Cut,
    pub projection_digest: Digest,
    pub released_keys_at_cut: BTreeMap<String, Seq>,
    pub barred_count_redacted: u64,
    pub unmarked_imported_redacted: u64,
}

/// Project an **authenticated** raw tape prefix up to `raw_tape_cut` through `term` using the
/// **exact same 2-phase causal simultaneous-batch release semantics** as [`crate::fold::Fold`]:
///
/// - Pass 1 over newly usable items: emit all `Permitted` items in receipt order and collect all
///   release keys (`extract_releases` may return `0..N` keys per record!).
/// - Pass 2 (fixed-point): emit all barred items (previously pending OR in the current simultaneous
///   batch!) unlocked by any active release key, repeating if a released item unlocks further keys!
/// - Thus on a simultaneous imported flush `[B (barred), release(B), A (permitted)]`, BOTH cold
///   projection and incremental `Fold` emit `[release(B), A, B]` identically!
pub fn project_permitted_prefix<F, R>(
    term: InformationTerm,
    raw_tape_cut: Cut,
    records_through_cut: &[Record],
    permit_timing_metadata: bool,
    mut classify: F,
    mut extract_releases: R,
) -> Result<(PermittedPrefix, CustodyBinding), DatasetError>
where
    F: FnMut(&Record) -> RecordClearance,
    R: FnMut(&Record) -> Vec<String>,
{
    let mut live = Live::default();
    let mut availability = AvailabilityTracker::default();
    let mut computed_cut = Cut::empty();
    let mut stream_sources: BTreeMap<StreamId, (RunId, String, String)> = BTreeMap::new();
    let mut imported_runs: BTreeSet<RunId> = BTreeSet::new();

    let mut pending_imported_by_writer: BTreeMap<RunId, Vec<usize>> = BTreeMap::new();
    let mut pending_barred_by_key: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    let mut released_keys_at_cut: BTreeMap<String, Seq> = BTreeMap::new();

    let mut projected_streams: BTreeMap<StreamId, u64> = BTreeMap::new();
    let mut next_projected_stream = 0u64;
    let mut entries: Vec<PermittedEntry> = Vec::new();
    let mut permitted_step = 0u64;
    let mut emitted_flags = vec![false; records_through_cut.len()];

    let mut hasher = Sha256::new();
    term.hash_into(&mut hasher);

    let emit_record = |rec: &Record,
                       step_num: u64,
                       stream_sources: &BTreeMap<StreamId, (RunId, String, String)>,
                       projected_streams: &mut BTreeMap<StreamId, u64>,
                       next_projected_stream: &mut u64,
                       entries: &mut Vec<PermittedEntry>,
                       hasher: &mut Sha256| {
        let projected_index = u64::try_from(entries.len()).expect("entries length fits u64");
        let (projected_stream_id, source_stream) = match &rec.what {
            What::Opened(o) => {
                let sid = StreamId(rec.seq);
                let psid = *projected_streams.entry(sid).or_insert_with(|| {
                    let id = *next_projected_stream;
                    *next_projected_stream += 1;
                    id
                });
                (Some(psid), Some((o.origin.clone(), o.channel.clone())))
            }
            What::Received { stream, .. }
            | What::Sent { stream, .. }
            | What::Ended { stream, .. } => {
                let psid = *projected_streams.entry(*stream).or_insert_with(|| {
                    let id = *next_projected_stream;
                    *next_projected_stream += 1;
                    id
                });
                let src = stream_sources
                    .get(stream)
                    .map(|(_, orig, ch)| (orig.clone(), ch.clone()));
                (Some(psid), src)
            }
            What::Began(_) | What::Stopped { .. } | What::Stated { .. } => (None, None),
        };
        let payload_bytes = canonical_permitted_bytes(&rec.what, source_stream.as_ref());
        let permitted_stamp = if permit_timing_metadata {
            Some(rec.at)
        } else {
            None
        };
        hasher.update(projected_index.to_le_bytes());
        hasher.update(step_num.to_le_bytes());
        match projected_stream_id {
            Some(psid) => {
                hasher.update([1u8]);
                hasher.update(psid.to_le_bytes());
            }
            None => hasher.update([0u8]),
        }
        match &source_stream {
            Some((orig, ch)) => {
                hasher.update([1u8]);
                hasher.update(u64::try_from(orig.len()).expect("len").to_le_bytes());
                hasher.update(orig.as_bytes());
                hasher.update(u64::try_from(ch.len()).expect("len").to_le_bytes());
                hasher.update(ch.as_bytes());
            }
            None => hasher.update([0u8]),
        }
        match permitted_stamp {
            Some(s) => {
                hasher.update([1u8]);
                hasher.update(s.wall_ns.to_le_bytes());
                hasher.update(s.monotonic_ns.to_le_bytes());
            }
            None => hasher.update([0u8]),
        }
        let len_u64 = u64::try_from(payload_bytes.len()).expect("payload length fits u64");
        hasher.update(len_u64.to_le_bytes());
        hasher.update(&payload_bytes);
        entries.push(PermittedEntry {
            projected_index,
            exposed_at_permitted_step: step_num,
            projected_stream_id,
            source_stream,
            permitted_stamp,
            payload_bytes,
        });
    };

    for (rec_idx, rec) in records_through_cut.iter().enumerate() {
        if rec.seq != computed_cut.next {
            return Err(DatasetError::CutViolation {
                detail: format!(
                    "prefix record seq {} does not match expected ordinal {}",
                    rec.seq.0, computed_cut.next.0
                ),
            });
        }
        if !live.take(rec.seq, &rec.what) {
            return Err(DatasetError::Tape {
                detail: format!("unlawful tape record at seq {}", rec.seq.0),
            });
        }
        computed_cut =
            computed_cut
                .after(rec.at, &rec.what)
                .ok_or_else(|| DatasetError::CutViolation {
                    detail: "tape sequence space exhausted during projection".to_owned(),
                })?;
        availability.observe_record(rec);

        match &rec.what {
            What::Began(run) => {
                if matches!(run.identity, Identity::Imported { .. }) {
                    imported_runs.insert(RunId(rec.seq));
                }
            }
            What::Opened(opened) => {
                stream_sources.insert(
                    StreamId(rec.seq),
                    (opened.run, opened.origin.clone(), opened.channel.clone()),
                );
            }
            What::Stopped { .. }
            | What::Received { .. }
            | What::Sent { .. }
            | What::Ended { .. }
            | What::Stated { .. } => {}
        }

        // Gather newly usable records at this step:
        let mut newly_usable: Vec<usize> = Vec::new();
        if let What::Stated { run, channel, .. } = &rec.what {
            if channel == tape::import::AVAILABLE {
                if let Some(waiting) = pending_imported_by_writer.remove(run) {
                    newly_usable.extend(waiting);
                }
            }
        }
        let imported_payload_writer = match &rec.what {
            What::Received { stream, .. } | What::Sent { stream, .. } => {
                stream_sources.get(stream).map(|(run, _, _)| *run)
            }
            What::Stated { run, channel, .. } if channel != tape::import::AVAILABLE => Some(*run),
            What::Began(_)
            | What::Stopped { .. }
            | What::Opened(_)
            | What::Ended { .. }
            | What::Stated { .. } => None,
        };
        if let Some(run) = imported_payload_writer {
            if imported_runs.contains(&run) && !availability.is_record_usable(run, rec.seq) {
                pending_imported_by_writer
                    .entry(run)
                    .or_default()
                    .push(rec_idx);
            } else {
                newly_usable.push(rec_idx);
            }
        } else {
            newly_usable.push(rec_idx);
        }

        // Unified 2-phase causal batch pass (BIT-IDENTICAL to `Fold::step_record` across ALL
        // simultaneous batch orderings, including `[release(B), B, A]` — `sierra-centre-c1ddd7d.md` §3!):
        // Phase A: emit all newly usable `Permitted` items (or items released at a PRIOR cut)
        //          first in receipt order, collecting batch-new releases separately in `batch_released`
        //          so barred items unlocked by THIS batch always wait for Phase B!
        let mut to_emit_this_step: Vec<usize> = Vec::new();
        let mut release_queue: Vec<String> = Vec::new();
        let mut batch_released: BTreeSet<String> = BTreeSet::new();
        for idx in newly_usable {
            let candidate = &records_through_cut[idx];
            match classify(candidate) {
                RecordClearance::Permitted => {
                    to_emit_this_step.push(idx);
                    for rel in extract_releases(candidate) {
                        if !released_keys_at_cut.contains_key(&rel)
                            && batch_released.insert(rel.clone())
                        {
                            release_queue.push(rel);
                        }
                    }
                }
                RecordClearance::BarredUntilReleased { release_key } => {
                    if released_keys_at_cut.contains_key(&release_key) {
                        to_emit_this_step.push(idx);
                    } else {
                        pending_barred_by_key
                            .entry(release_key)
                            .or_default()
                            .push(idx);
                    }
                }
            }
        }
        // Phase B (fixed-point): commit batch-new releases and drain every newly unlocked barred
        // item (including chained releases!) AFTER Phase A's permitted items!
        let mut q_head = 0usize;
        while q_head < release_queue.len() {
            let rel_key = release_queue[q_head].clone();
            q_head += 1;
            released_keys_at_cut
                .entry(rel_key.clone())
                .or_insert(computed_cut.next);
            if let Some(released_indices) = pending_barred_by_key.remove(&rel_key) {
                for ridx in released_indices {
                    to_emit_this_step.push(ridx);
                    for chained_rel in extract_releases(&records_through_cut[ridx]) {
                        if !released_keys_at_cut.contains_key(&chained_rel)
                            && batch_released.insert(chained_rel.clone())
                        {
                            release_queue.push(chained_rel);
                        }
                    }
                }
            }
        }

        if !to_emit_this_step.is_empty() {
            permitted_step += 1;
            for idx in to_emit_this_step {
                if !emitted_flags[idx] {
                    emitted_flags[idx] = true;
                    emit_record(
                        &records_through_cut[idx],
                        permitted_step,
                        &stream_sources,
                        &mut projected_streams,
                        &mut next_projected_stream,
                        &mut entries,
                        &mut hasher,
                    );
                }
            }
        }
    }

    if computed_cut != raw_tape_cut {
        return Err(DatasetError::CutViolation {
            detail: format!(
                "raw_tape_cut ({}, {}) does not match authenticated prefix ({}, {})",
                raw_tape_cut.next.0, raw_tape_cut.digest, computed_cut.next.0, computed_cut.digest
            ),
        });
    }

    let unmarked_imported_redacted: u64 = pending_imported_by_writer
        .values()
        .map(|v| u64::try_from(v.len()).expect("len fits u64"))
        .sum();
    let barred_count_redacted: u64 = pending_barred_by_key
        .values()
        .map(|v| u64::try_from(v.len()).expect("len fits u64"))
        .sum();

    let mut digest_bytes = [0u8; 32];
    digest_bytes.copy_from_slice(&hasher.finalize());
    let projection_digest = Digest(digest_bytes);

    let prefix = PermittedPrefix {
        term,
        permitted_step,
        entries,
        projection_digest,
    };
    let custody = CustodyBinding {
        raw_tape_cut,
        projection_digest,
        released_keys_at_cut,
        barred_count_redacted,
        unmarked_imported_redacted,
    };
    Ok((prefix, custody))
}

fn canonical_permitted_bytes(what: &What, source_stream: Option<&(String, String)>) -> Vec<u8> {
    let mut out = Vec::new();
    let push_source = |buf: &mut Vec<u8>, src: Option<&(String, String)>| {
        if let Some((orig, ch)) = src {
            buf.extend_from_slice(orig.as_bytes());
            buf.push(0);
            buf.extend_from_slice(ch.as_bytes());
            buf.push(0);
        }
    };
    match what {
        What::Received { frame, .. } => {
            out.push(b'R');
            push_source(&mut out, source_stream);
            out.push(frame.kind);
            out.extend_from_slice(&frame.bytes);
        }
        What::Sent { frame, .. } => {
            out.push(b'S');
            push_source(&mut out, source_stream);
            out.push(frame.kind);
            out.extend_from_slice(&frame.bytes);
        }
        What::Stated { channel, bytes, .. } => {
            out.push(b'T');
            let len = u64::try_from(channel.len()).expect("channel len fits u64");
            out.extend_from_slice(&len.to_le_bytes());
            out.extend_from_slice(channel.as_bytes());
            out.extend_from_slice(bytes);
        }
        What::Opened(o) => {
            out.push(b'O');
            out.extend_from_slice(o.origin.as_bytes());
            out.push(0);
            out.extend_from_slice(o.channel.as_bytes());
        }
        What::Ended { why, .. } => {
            out.push(b'E');
            push_source(&mut out, source_stream);
            match why {
                tape::record::Why::Desk => out.push(0),
                tape::record::Why::Origin => out.push(1),
                tape::record::Why::Failed(w) => {
                    out.push(2);
                    out.extend_from_slice(w.as_bytes());
                }
            }
        }
        What::Began(run) => {
            out.push(b'B');
            out.extend_from_slice(run.monotonic_clock.as_bytes());
        }
        What::Stopped { .. } => {
            out.push(b'X');
        }
    }
    out
}

/// Complete 7-axis dependency lineage accompanying a restricted read or decision (`§3`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompositionLineage {
    pub term: InformationTerm,
    pub query_family_digest: Digest,
    pub posing_schedule_and_eligibility_digest: Digest,
    pub admitted_target_evidence_digest: Digest,
    pub init_and_loaded_state_digest: Digest,
    pub fitting_and_selection_digest: Digest,
    pub scope_selection_digest: Digest,
    pub randomness_seed_digest: Digest,
    pub decision_read_digest: Digest,
}

/// Verify full-composition factoring (`2026-12-07-dataset-fold.md` §§3, 8).
pub fn verify_factored_composition<T: PartialEq + std::fmt::Debug>(
    lhs_prefix: &PermittedPrefix,
    rhs_prefix: &PermittedPrefix,
    lhs_lineage: &CompositionLineage,
    rhs_lineage: &CompositionLineage,
    lhs_output: &T,
    rhs_output: &T,
) -> Result<(), DatasetError> {
    if lhs_prefix.projection_digest != rhs_prefix.projection_digest {
        return Err(DatasetError::FactoringViolation {
            detail: "factoring test precondition failed: permitted projections themselves differ"
                .to_owned(),
        });
    }
    if lhs_lineage != rhs_lineage {
        return Err(DatasetError::FactoringViolation {
            detail: format!(
                "restricted composition lineage diverged under identical permitted projection {}",
                lhs_prefix.projection_digest
            ),
        });
    }
    if lhs_output != rhs_output {
        return Err(DatasetError::FactoringViolation {
            detail: format!(
                "restricted output diverged under identical permitted projection {}: lhs={lhs_output:?}, rhs={rhs_output:?}",
                lhs_prefix.projection_digest
            ),
        });
    }
    Ok(())
}
