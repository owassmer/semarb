//! System One (`rust/reading`): structured rulebook compilation, bidirectional pull–push closure,
//! Catala default-bilattice merge, premised omitted-influence widening, joint-family-preserving
//! Kleene/Fréchet composition, and recorded decision-model transport — strictly **one feed** into
//! `rust/latent` (`2026-12-07-centre-latent-reading-model.md` §3, `reviews/sierra-centre-3a26ad9c.md` §4).
//!
//! Realizes Layer-0 machine-checked proofs in `lean/S1/` (`CorpusClosure`, `WorkspaceProvenance`,
//! `CompositionalFidelity`, `CredalComposition`, `JointProvenanceBounds`) and `World/Judgment.lean`.

#![forbid(unsafe_code)]

pub mod bilattice;
pub mod client;
pub mod closure;
pub mod compose;
pub mod passage;
pub mod tail;

use std::fmt;

use dataset::DatasetError;
use tape::record::Digest;

/// Positive MECE refusals surfaced by System One (`rust/reading`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReadingError {
    /// Two distinct admitted byte payloads hashed to the same 256-bit digest (`sierra-centre-3a26ad9c.md` §4).
    DigestCollision { digest: Digest },
    /// Source payload is not valid UTF-8 for textual passage unitization.
    InvalidUtf8 { detail: String },
    /// Referenced writer-scoped source binding or payload digest is not admitted.
    UnboundSource { detail: String },
    /// Probability distribution or interval violated `[0, 1]` or normalization `sum == 1`.
    InvalidProbability { detail: String },
    /// Empty alternative or passage set where Lean contract requires `≠ []`.
    EmptyNonemptyWitness { detail: String },
    /// Question framing violated positive conservativity (`World/Judgment.lean` `FramingConservative`).
    NonConservativeFraming { detail: String },
    /// Publication cuts failed authenticated prefix verification (`sierra-centre-3a26ad9c.md` §2).
    CausalPrefixViolation { detail: String },
    /// Attempted to apply omitted-influence widening without a licensed `OmittedInfluenceCertificate`.
    UnlicensedOmittedInfluence { detail: String },
    /// Decision model transport refusal (recorded failure, auth/rate limit, malformed grid).
    Transport { detail: String },
    /// Underlying `dataset` exact-arithmetic or contract error.
    Dataset(DatasetError),
}

impl From<DatasetError> for ReadingError {
    fn from(value: DatasetError) -> Self {
        ReadingError::Dataset(value)
    }
}

impl fmt::Display for ReadingError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ReadingError::DigestCollision { digest } => {
                write!(
                    f,
                    "SHA-256 digest collision detected on admitted payload {digest}"
                )
            }
            ReadingError::InvalidUtf8 { detail } => write!(f, "invalid UTF-8 source: {detail}"),
            ReadingError::UnboundSource { detail } => write!(f, "unbound source: {detail}"),
            ReadingError::InvalidProbability { detail } => {
                write!(f, "invalid probability or normalization: {detail}")
            }
            ReadingError::EmptyNonemptyWitness { detail } => {
                write!(f, "nonempty witness violated: {detail}")
            }
            ReadingError::NonConservativeFraming { detail } => {
                write!(f, "non-conservative question framing refused: {detail}")
            }
            ReadingError::CausalPrefixViolation { detail } => {
                write!(f, "causal prefix violation: {detail}")
            }
            ReadingError::UnlicensedOmittedInfluence { detail } => {
                write!(f, "unlicensed omitted-influence bound refused: {detail}")
            }
            ReadingError::Transport { detail } => {
                write!(f, "decision-model transport refusal: {detail}")
            }
            ReadingError::Dataset(err) => write!(f, "dataset error: {err}"),
        }
    }
}

impl std::error::Error for ReadingError {}
