//! The dataset fold, realized from canonical realization (`2026-12-07-dataset-fold.md`).
//!
//! The fold reconstructs each input at its recorded cut and assesses its typed target at each
//! evaluation cut the measurement requires. It holds references to evidence on the canonical
//! `tape`, never copies payloads into feature tables, and grows **zero private `Establishes`
//! evaluator**: evidence evaluation enters through the single [`evaluator::EvidenceEvaluator`]
//! contract so `exact`'s verified evaluator plugs in directly once `World/Evidence.lean` lands.
//!
//! Orthogonal modules:
//! - [`rat`]: exact checked reduced rationals (`ExactRat`), matching Lean's `ℚ` with zero floats
//!   or saturating arithmetic.
//! - [`clock`]: clock domains, precision intervals, clock-bridge evidence, and positive MECE
//!   temporal ordering (`Uncomparable` names the acquisition job).
//! - [`objects`]: the five canonical objects (`Query`, `Posing`, `Forecast`, `Assessment`,
//!   `Dataset`), with immutable cut-indexed accumulation and distinct issuance vs. finality cuts.
//! - [`evaluator`]: the single injected `Establishes` boundary and provenance types.
//! - [`permission`]: per-writer availability bounds, Rule 5.3(n)(vii) release-at-evidenced-cut
//!   information terms, and 7-axis full-composition factoring verification.
//! - [`coverage`]: desk-writer coverage fold over `tape::record`, keeping `KeepClass` orthogonal
//!   to `ContinuityProof` and `AtReceipt` distinct from `Imported`.
//! - [`scoring`]: three separated scoring claims — (A) proper scores + exact `[s/n, (s+m)/n]`
//!   censoring brackets, (B) escrow-grounded anytime e-processes enforcing conditional
//!   supermartingale checks over every null law, and (C) keeper-tied economic assessments.
//! - [`fold`]: incremental and from-scratch fold over `tape::directory::Reader`, prefix agreement,
//!   and physical re-encoding invariance checks.

#![forbid(unsafe_code)]

pub mod clock;
pub mod coverage;
pub mod evaluator;
pub mod export;
pub mod fold;
pub mod objects;
pub mod permission;
pub mod rat;
pub mod scoring;

use std::fmt;

use tape::record::{Cut, Seq};

/// Refusals and contract violations surfaced positively by the dataset fold.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DatasetError {
    /// Checked exact arithmetic overflowed `i128`/`u128` or divided by zero.
    Arithmetic(&'static str),
    /// A cut or record violated prefix monotonicity or non-mutation invariants.
    CutViolation { detail: String },
    /// An assessment or posing violated its contract (e.g. evaluation cut precedes posing cut,
    /// duplicate distinct assessment at the same cut, or missing referenced posing).
    ContractViolation { detail: String },
    /// A restricted read or pipeline failed full-composition permitted-information factoring.
    FactoringViolation { detail: String },
    /// A statistical or escrow scoring claim violated its mathematical premise (e.g. negative
    /// capital, or conditional supermartingale mean exceeding `1` under a null law).
    ScoringViolation { detail: String },
    /// Underlying tape reader error.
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
            DatasetError::Tape { detail } => write!(f, "tape read error: {detail}"),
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
