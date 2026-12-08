//! Kernel-native dataset fold (`2026-12-07-dataset-fold.md`, `2026-12-07-lcf-kernel-spec.md`).
//!
//! Zero duplicate arithmetic (`exact::num::Q` everywhere), zero duplicate counterparty ontology
//! (`exact::history::Occurrence` enters unmodified), zero dataset-forged force or finality
//! (`ViewAttribution` enters strictly from `exact::view`), and streaming `.jsonl.zst` export.
//!
//! Orthogonal modules:
//! - [`num_util`]: arbitrary-precision formatting, parsing, ordering, and hashing over `exact`.
//! - [`clock`]: opaque `exact::name::Clock`-backed instants, `exact::instant::Precision`, and
//!   unbounded `exact::num::Int` multi-hop clock bridges.
//! - [`objects`]: opaque [`EntityKey`] and the five canonical fold objects (`Query`, `Posing`,
//!   `Forecast`, `Assessment`, `Dataset`) with revision-chain tracking (`revises: Opt<Scoped>`).
//! - [`evaluator`]: kernel-native [`AssertionPayload`] (`World(exact::history::Occurrence)` |
//!   `Protocol(ProtocolObservation)` | `DeskReader(DeskReaderRecord)`) + sealed `PermittedAssertion`.
//! - [`permission`]: per-writer availability bounds, Rule 5.3(n)(vii) release-at-evidenced-cut
//!   information terms, and 7-axis full-composition factoring verification.
//! - [`coverage`]: desk-writer coverage fold over `tape::record`, keeping `KeepClass` orthogonal
//!   to `ContinuityProof` and `AtReceipt` distinct from `Imported`.
//! - [`scoring`]: three separated scoring claims on arbitrary-precision `exact::num::Q`.
//! - [`fold`]: unified incremental and cold fold over `tape::directory::Reader`.
//! - [`export`]: lossless streaming `.jsonl` / `.jsonl.zst` serializer over every `Written` variant.

#![forbid(unsafe_code)]

pub mod clock;
pub mod coverage;
pub mod evaluator;
pub mod export;
pub mod fold;
pub mod num_util;
pub mod objects;
pub mod permission;
pub mod scoring;

use std::fmt;

/// A prefix of the tape, a record's position on it, and a digest, as the tape names them, for
/// the crates that read the permitted view. Those crates do not depend on the tape (kernel
/// spec, section 5), so with these they can hold a cut and cannot read a record.
pub use tape::record::{Cut, Digest, Seq};

/// Refusals and contract violations surfaced positively by the dataset fold.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DatasetError {
    /// Exact arithmetic failure (e.g. division by zero or invalid rational string).
    Arithmetic(&'static str),
    /// A cut or record violated prefix monotonicity or non-mutation invariants.
    CutViolation { detail: String },
    /// An assessment, revision, or posing violated its contract.
    ContractViolation { detail: String },
    /// A restricted read or pipeline failed full-composition permitted-information factoring.
    FactoringViolation { detail: String },
    /// A statistical or escrow scoring claim violated its mathematical premise.
    ScoringViolation { detail: String },
    /// Underlying tape or streaming I/O error.
    Tape { detail: String },
}

impl fmt::Display for DatasetError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DatasetError::Arithmetic(msg) => write!(f, "exact arithmetic failure: {msg}"),
            DatasetError::CutViolation { detail } => write!(f, "cut violation: {detail}"),
            DatasetError::ContractViolation { detail } => write!(f, "contract violation: {detail}"),
            DatasetError::FactoringViolation { detail } => {
                write!(f, "permitted-information factoring violation: {detail}")
            }
            DatasetError::ScoringViolation { detail } => write!(f, "scoring violation: {detail}"),
            DatasetError::Tape { detail } => write!(f, "tape/io error: {detail}"),
        }
    }
}

impl std::error::Error for DatasetError {}

/// Helper comparing cut sequence positions (`lhs` is an earlier or equal prefix of `rhs`).
pub fn cut_le(lhs: Cut, rhs: Cut) -> bool {
    lhs.next <= rhs.next
}

/// Helper checking whether a record sequence index lies strictly inside a cut (`seq < cut.next`).
pub fn seq_in_cut(seq: Seq, cut: Cut) -> bool {
    seq < cut.next
}
