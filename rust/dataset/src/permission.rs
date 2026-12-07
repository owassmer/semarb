//! Availability bounds and permitted-information projection (`2026-12-07-dataset-fold.md` §3).
//!
//! Enforces two foundational invariants:
//! 1. **Per-writer availability:** A decision cut identifies the published prefix readable by the
//!    consumer. `AtReceipt` writers publish at tape `Marked` instants; `Imported` writers publish
//!    at `jsonl/available` markers (and pre-23:55Z records carry an explicit late-stamp bound).
//!    Multiple imported writers do NOT by themselves establish a single merged publication order.
//! 2. **Whole-composition permitted-information factoring (7 axes):** A filter on payloads alone
//!    is insufficient because barred record existence, timing, counts, scope selection, or random
//!    seeds leak the barred bit. Under a restricted [`InformationTerm`] (such as Rule 5.3(n)(vii),
//!    releasing request information only at the cut where closure or trade is positively
//!    established), the entire composition — query family, posing times & eligibility, admitted
//!    target evidence, initialization/loaded state, fitting, scope selection, decision read, and
//!    randomness — must factor strictly through [`PermittedPrefix`].

use std::collections::{BTreeMap, BTreeSet};

use sha2::{Digest as _, Sha256};
use tape::record::{Cut, Digest, Identity, Record, RunId, Seq, Stamp, What};

use crate::DatasetError;

/// What a tape establishes about when records from a writer became readable to consumers.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AvailabilityBound {
    /// `AtReceipt` writer: records before `marked_cut` were durable & readable by `written_at`.
    MarkedAtReceipt { marked_cut: Cut, written_at: Stamp },
    /// `Imported` writer: records before `marker_seq` were flushed to disk by `marker_at`.
    ImportedFlushMarker {
        writer: RunId,
        marker_seq: Seq,
        marker_at: Stamp,
        /// Optional attested maximum receipt-stamp lag (e.g. `15_000_000_000` ns pre-23:55Z).
        attested_max_stamp_lag_ns: Option<u64>,
    },
    /// No availability marker or tape mark has yet covered this writer's records.
    Unmarked {
        writer: RunId,
        acquisition_job: String,
    },
}

/// Tracks per-writer availability markers directly from `tape::record`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct AvailabilityTracker {
    /// Latest availability bound known per writer.
    pub by_writer: BTreeMap<RunId, AvailabilityBound>,
    /// Whether records span multiple independent imported writers (no merged publication order
    /// unless an external host-order attestation establishes one).
    pub distinct_imported_writers: BTreeSet<RunId>,
    /// Optional per-PID attested stamp lag (supplied by the historical Python attestation row).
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
                    AvailabilityBound::ImportedFlushMarker {
                        writer: *run,
                        marker_seq: record.seq,
                        marker_at: record.at,
                        attested_max_stamp_lag_ns: lag,
                    },
                );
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
    /// Permitted immediately at its arrival cut.
    Permitted,
    /// Barred under `term_id` until `release_key` is positively established at or before the cut.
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
    /// non-RFQ-response purposes until closure or trade is positively established at the cut.
    pub fn pmus_rule_5_3_n_vii(purpose: impl Into<String>) -> Self {
        InformationTerm {
            term_id: "pmus.rule_5_3_n_vii".to_owned(),
            party: "desk".to_owned(),
            purpose: purpose.into(),
            source_authority_ref: "Polymarket US Rulebook Rule 5.3(n)(vii)".to_owned(),
        }
    }
}

/// One permitted record inside a [`PermittedPrefix`], with its raw tape `Seq` stripped so a
/// restricted consumer cannot infer the count or existence of intervening barred records!
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PermittedEntry {
    /// Dense projected index (`0, 1, 2, ...`) inside the permitted projection ONLY.
    pub projected_index: u64,
    /// Permitted timestamp (only when the term permits timing metadata).
    pub permitted_stamp: Option<Stamp>,
    /// Permitted canonical payload bytes.
    pub payload_bytes: Vec<u8>,
}

/// The projected prefix visible to a restricted consumer under an [`InformationTerm`] at a cut.
///
/// Notice the critical security design (`2026-12-07-dataset-fold.md` §3):
/// - Raw tape `Seq` numbers and physical custody `Cut.digest` are NOT exposed inside the consumer
///   projection (because raw `Seq` gaps reveal barred-record counts and timing!).
/// - Physical custody binding is kept separately in [`CustodyBinding`], audited outside the model.
/// - Every downstream stage (posing, fitting, scope selection, randomness seed) derives ONLY from
///   [`PermittedPrefix::projection_digest`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PermittedPrefix {
    pub term: InformationTerm,
    /// Dense permitted entries (zero gaps, zero barred-record existence leak).
    pub entries: Vec<PermittedEntry>,
    /// Canonical SHA-256 over `(term, entries)` alone — invariant to barred records' existence,
    /// payloads, and timing!
    pub projection_digest: Digest,
}

/// External custody record binding a [`PermittedPrefix`] back to the physical raw tape cut.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CustodyBinding {
    pub raw_tape_cut: Cut,
    pub projection_digest: Digest,
    pub released_keys_at_cut: BTreeSet<String>,
    pub barred_count_redacted: u64,
}

/// Project a raw tape prefix up to `cut` through `term`.
///
/// A record classified as `BarredUntilReleased { release_key }` is included ONLY if `release_key`
/// is positively established in `established_releases` at or before `cut` (never on unrecorded
/// expiry!). Its original `Seq` is replaced by a dense `projected_index` so barred counts never
/// leak through sequence gaps.
pub fn project_permitted_prefix<F>(
    term: InformationTerm,
    raw_tape_cut: Cut,
    records_through_cut: &[Record],
    established_releases: &BTreeSet<String>,
    permit_timing_metadata: bool,
    mut classify: F,
) -> (PermittedPrefix, CustodyBinding)
where
    F: FnMut(&Record) -> RecordClearance,
{
    let mut entries = Vec::new();
    let mut barred_count_redacted = 0u64;
    let mut hasher = Sha256::new();
    hasher.update(term.term_id.as_bytes());
    hasher.update([0u8]);
    hasher.update(term.party.as_bytes());
    hasher.update([0u8]);
    hasher.update(term.purpose.as_bytes());
    hasher.update([0u8]);

    for rec in records_through_cut {
        let allowed = match classify(rec) {
            RecordClearance::Permitted => true,
            RecordClearance::BarredUntilReleased { release_key } => {
                established_releases.contains(&release_key)
            }
        };
        if !allowed {
            barred_count_redacted += 1;
            continue;
        }
        let projected_index = u64::try_from(entries.len()).expect("entries length fits u64");
        let payload_bytes = canonical_permitted_bytes(&rec.what);
        let permitted_stamp = if permit_timing_metadata {
            Some(rec.at)
        } else {
            None
        };
        hasher.update(projected_index.to_le_bytes());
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
            permitted_stamp,
            payload_bytes,
        });
    }

    let mut digest_bytes = [0u8; 32];
    digest_bytes.copy_from_slice(&hasher.finalize());
    let projection_digest = Digest(digest_bytes);

    let prefix = PermittedPrefix {
        term,
        entries,
        projection_digest,
    };
    let custody = CustodyBinding {
        raw_tape_cut,
        projection_digest,
        released_keys_at_cut: established_releases.clone(),
        barred_count_redacted,
    };
    (prefix, custody)
}

fn canonical_permitted_bytes(what: &What) -> Vec<u8> {
    let mut out = Vec::new();
    match what {
        What::Received { frame, .. } => {
            out.push(b'R');
            out.push(frame.kind);
            out.extend_from_slice(&frame.bytes);
        }
        What::Sent { frame, .. } => {
            out.push(b'S');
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

/// Verify full-composition factoring (`2026-12-07-dataset-fold.md` §§3, 8):
/// given two runs whose permitted projections are identical (`lhs_prefix == rhs_prefix`) while
/// barred payloads, barred presence, barred timing, or upstream custody differ, EVERY stage of
/// the 7-axis composition MUST produce bit-identical digests and outputs.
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
