//! Availability bounds and permitted-information projection (`2026-12-07-dataset-fold.md` §3).
//!
//! Enforces three foundational invariants:
//! 1. **Per-writer availability & usability:** `AtReceipt` writers publish at tape `Marked`
//!    instants (completed `sync()`); `Imported` writers record `jsonl/available` flush-request
//!    markers (requiring completion evidence for consumer-readability bounds). Records from an
//!    unmarked imported writer are NOT treated as usable until covered by an availability marker.
//! 2. **Authenticated cuts & preserved permitted source identity:** `project_permitted_prefix`
//!    recomputes and authenticates the exact tape cut chain over `records_through_cut` (refusing
//!    mismatched or advertised-empty cuts!), requires every release key to carry its releasing
//!    usable cut (`release_cut <= raw_tape_cut.next`), and preserves each permitted delivery's
//!    `(origin, channel)` source identity while stripping raw tape ordinals so barred records
//!    never leak through sequence gaps!
//! 3. **Whole-composition permitted-information factoring (7 axes):** Verifies that identical
//!    [`PermittedPrefix`] inputs produce bit-identical 7-axis [`CompositionLineage`] and outputs.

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
        /// Optional empirical upper-bound receipt lag attested for this run's configuration.
        attested_max_stamp_lag_ns: Option<u64>,
    },
    /// No availability marker or tape mark has yet covered this writer's records.
    Unmarked {
        writer: RunId,
        acquisition_job: String,
    },
}

/// Tracks per-writer availability and usable-record watermarks directly from `tape::record`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct AvailabilityTracker {
    /// Latest availability bound known per writer.
    pub by_writer: BTreeMap<RunId, AvailabilityBound>,
    /// Highest tape `Seq` covered by an availability/mark event per writer (`None` while unmarked!).
    pub usable_through_by_writer: BTreeMap<RunId, Seq>,
    /// Whether records span multiple independent imported writers (no merged publication order
    /// unless an external host-order attestation establishes one).
    pub distinct_imported_writers: BTreeSet<RunId>,
    /// Optional per-PID empirical stamp lag (from historical Python recorder attestation).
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

    /// True iff `record_seq` written by `writer` has been covered by a tape mark or availability marker.
    pub fn is_record_usable(&self, writer: RunId, record_seq: Seq) -> bool {
        match self.usable_through_by_writer.get(&writer) {
            Some(&usable_until) => record_seq < usable_until,
            None => false,
        }
    }

    /// True iff multiple imported writers contributed records without a merged publication order.
    pub fn has_unmerged_multi_writer_availability(&self) -> bool {
        self.distinct_imported_writers.len() > 1
    }
}

/// Classification of a tape record under an [`InformationTerm`] at a specific cut.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RecordClearance {
    /// Permitted immediately once usable.
    Permitted,
    /// Barred under `term_id` until `release_key` is positively established at a usable cut.
    BarredUntilReleased { release_key: String },
}

/// A governing information restriction (e.g. Polymarket US Rule 5.3(n)(vii) on live RFQ info).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InformationTerm {
    pub term_id: String,
    pub party: String,
    pub purpose: String,
    pub source_authority_ref: String,
}

impl InformationTerm {
    /// Canonical Rule 5.3(n)(vii) restriction: live RFQ request information is barred for
    /// non-RFQ-response purposes until closure or trade is positively established at a usable cut.
    pub fn pmus_rule_5_3_n_vii(purpose: impl Into<String>) -> Self {
        InformationTerm {
            term_id: "pmus.rule_5_3_n_vii".to_owned(),
            party: "desk".to_owned(),
            purpose: purpose.into(),
            source_authority_ref: "Polymarket US Rulebook Rule 5.3(n)(vii)".to_owned(),
        }
    }
}

/// One permitted record inside a [`PermittedPrefix`], preserving its writer-scoped
/// `(origin, channel)` identity and a dense permitted-only `projected_stream_id` while stripping
/// raw tape `Seq`/`StreamId`/`RunId` ordinals so barred record counts never leak through gaps!
///
/// Emitted in strict **exposure order** (identical to [`crate::fold::Fold`]): when a barred
/// record `B` arrives before permitted record `A` and is later released by evidence at cut `c`,
/// `A` precedes `B` in BOTH incremental and cold projections (`reviews/sierra-centre-3a26ad9c.md`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PermittedEntry {
    /// Dense projected index (`0, 1, 2, ...`) inside the permitted projection ONLY.
    pub projected_index: u64,
    /// Dense permitted transition step (`1, 2, ...`) at which this entry became usable & permitted.
    pub exposed_at_permitted_step: u64,
    /// Dense stream ordinal (`0, 1, 2, ...`) counting ONLY permitted streams (never raw `StreamId`!).
    pub projected_stream_id: Option<u64>,
    /// Permitted source identity (`(origin, channel)`) when the record belongs to a stream.
    pub source_stream: Option<(String, String)>,
    /// Permitted timestamp (only when the term permits timing metadata).
    pub permitted_stamp: Option<Stamp>,
    /// Permitted canonical payload bytes.
    pub payload_bytes: Vec<u8>,
}

/// The projected prefix visible to a restricted consumer under an [`InformationTerm`].
///
/// Contains ZERO raw tape cuts, ZERO raw ordinals, and ZERO barred counts.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PermittedPrefix {
    pub term: InformationTerm,
    /// Dense monotonic count of permitted transitions that produced `entries`.
    pub permitted_step: u64,
    /// Dense exposure-order permitted entries (preserving permitted source identities).
    pub entries: Vec<PermittedEntry>,
    /// Canonical SHA-256 over `(term, entries)` alone — invariant to barred records' existence,
    /// payloads, and timing, while strictly distinguishing deliveries from different sources!
    pub projection_digest: Digest,
}

/// **Verifier-boundary ONLY** custody record binding a [`PermittedPrefix`] back to the
/// authenticated physical tape cut (`reviews/sierra-centre-3a26ad9c.md` §1: NEVER pass
/// `CustodyBinding` into any restricted consumer!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CustodyBinding {
    pub raw_tape_cut: Cut,
    pub projection_digest: Digest,
    /// Map of `release_key -> releasing_cut_seq` derived from permitted usable evidence inside the prefix.
    pub released_keys_at_cut: BTreeMap<String, Seq>,
    pub barred_count_redacted: u64,
    /// Count of unmarked imported records withheld until covered by `jsonl/available`.
    pub unmarked_imported_redacted: u64,
}

/// Project an **authenticated** raw tape prefix up to `raw_tape_cut` through `term` using the
/// **exact same exposure-order transition relation** as [`crate::fold::Fold`]:
///
/// 1. Authenticates every record against `Live` and the chained `Cut` digest (`computed_cut == raw_tape_cut`).
/// 2. Withholds `Imported` writer payloads until a `jsonl/available` marker covers them.
/// 3. Derives permission releases strictly from permitted usable records inside the prefix via
///    `extract_release` (zero unauthenticated caller-forged release maps!).
/// 4. Emits entries in strict **exposure order** (when `B` is barred, `A` is permitted, and a later
///    record releases `B`, BOTH cold projection and incremental `Fold` emit `A` before `B`!).
/// 5. Preserves permitted `(origin, channel)` + dense permitted-only `projected_stream_id` while
///    stripping raw tape ordinals.
pub fn project_permitted_prefix<F, R>(
    term: InformationTerm,
    raw_tape_cut: Cut,
    records_through_cut: &[Record],
    permit_timing_metadata: bool,
    mut classify: F,
    mut extract_release: R,
) -> Result<(PermittedPrefix, CustodyBinding), DatasetError>
where
    F: FnMut(&Record) -> RecordClearance,
    R: FnMut(&Record) -> Option<String>,
{
    let mut live = Live::default();
    let mut availability = AvailabilityTracker::default();
    let mut computed_cut = Cut::empty();
    let mut stream_sources: BTreeMap<StreamId, (RunId, String, String)> = BTreeMap::new();
    let mut imported_runs: BTreeSet<RunId> = BTreeSet::new();

    // Pending queues matching `Fold`'s exact exposure-order transition semantics:
    let mut pending_imported_by_writer: BTreeMap<RunId, Vec<usize>> = BTreeMap::new();
    let mut pending_barred_by_key: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    let mut released_keys_at_cut: BTreeMap<String, Seq> = BTreeMap::new();

    let mut projected_streams: BTreeMap<StreamId, u64> = BTreeMap::new();
    let mut next_projected_stream = 0u64;
    let mut entries: Vec<PermittedEntry> = Vec::new();
    let mut permitted_step = 0u64;
    let mut emitted_flags = vec![false; records_through_cut.len()];

    let mut hasher = Sha256::new();
    hasher.update(term.term_id.as_bytes());
    hasher.update([0u8]);
    hasher.update(term.party.as_bytes());
    hasher.update([0u8]);
    hasher.update(term.purpose.as_bytes());
    hasher.update([0u8]);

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

        // Gather records that become usable at this exact step:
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

        // Process newly usable records + any barred records released by them at this exact step!
        let mut to_emit_this_step: Vec<usize> = Vec::new();
        let mut newly_released_keys: Vec<String> = Vec::new();
        for idx in newly_usable {
            let candidate = &records_through_cut[idx];
            match classify(candidate) {
                RecordClearance::Permitted => {
                    to_emit_this_step.push(idx);
                    if let Some(rel) = extract_release(candidate) {
                        if let std::collections::btree_map::Entry::Vacant(v) =
                            released_keys_at_cut.entry(rel.clone())
                        {
                            v.insert(computed_cut.next);
                            newly_released_keys.push(rel);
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
        // Append barred records awakened by releases established at THIS step (AFTER earlier
        // permitted records — exact exposure order matching `Fold`!).
        for rel_key in newly_released_keys {
            if let Some(released_indices) = pending_barred_by_key.remove(&rel_key) {
                to_emit_this_step.extend(released_indices);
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
