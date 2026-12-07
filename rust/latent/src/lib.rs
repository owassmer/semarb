//! The Centre (`rust/latent`): learned canonical realization `Z* = W / ~_{Q,T}`.
//!
//! Realizes every pillar of `lean/SemArb/Realization/Latent.lean` (605 lines) and
//! `docs/NORTH_STAR_AND_REALITY.md` §2 in `#![forbid(unsafe_code)]` Rust with exact
//! tensor-for-tensor parity against `model/` (`mlx` Metal GPU autodiff + pretrained semantic
//! block representations from `bge-small-en-v1.5` / `bison-1` / Gemma 4 31B):
//!
//! 1. **Open polymorphic `QueryUniverse`:** graded set-valued cash-completion correspondences
//!    `C : Omega => Q^n`, certified KL-ball credal families, continuation value & capital velocity,
//!    funded `VoI`, arbitrary-arity scopes, exact-checkable dual proposals, and `ScalarLeafUniverse`
//!    as one subfamily.
//! 2. **Authenticated permitted-view boundary (`rust/dataset`):** consumes strictly
//!    `PermittedAssertionView` and `PermittedCoverageSummary` under the active `InformationTerm`,
//!    with ZERO raw tape `Seq`/`Cut`/`RunId` in restricted bundles or latent states.
//! 3. **Orthogonal 3-coordinate state `z_t = (S_t, F_t, A_t)`:**
//!    - `S_t`: collision-checked `PayloadStore` + writer-scoped `SourceBindingMap` + pretrained
//!      semantic block states with cross-block attention (ZERO hashed n-grams);
//!    - `F_t`: continuous-time clock-uncertainty-aware neural SSM + shared market-factor summary
//!      `g_t` + minute-one semantic initialization (`init_subject_from_meaning`) before first print;
//!    - `A_t`: 5-stratum non-interfering `ProvenanceWorkspace` (`QueryHyp` isolated).
//! 4. **Dynamics, test-time CEGIS `RecurrentReasoner`, 3-direction `discover`, & `DeskMove`:**
//!    action- & exogenous-conditioned `predict`, superposition reasoning consuming
//!    `CheckerVerdict::Refuted` counterexamples with provable `halt_sound`, all 4 `ProposalKind`s,
//!    and unified meta-agency `move_value`.
//! 5. **Checked-enclosure governance & Gate Step 10:** preserves `raw_learned` separately from
//!    `GovernedAnswer` (`Exact | WithinEnclosure | RejectedOutsideEnclosure`) and measures all 5
//!    realization equations including two-sided `Eq3_FundedBisimulation`.

#![forbid(unsafe_code)]

pub mod bridge;
pub mod bundle;
pub mod engine;
pub mod gate;
pub mod math;
pub mod query;
pub mod reason;
pub mod state;

use std::fmt;

use dataset::DatasetError;
use reading::ReadingError;
use tape::record::Digest;

/// Positive MECE refusals surfaced by `rust/latent`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LatentError {
    /// `WeightBundle` digest, byte length, SHA-256, or JSON manifest integrity check failed.
    BundleIntegrity { detail: String },
    /// Tensor dimension mismatch against `ArchSpec` or runtime input vector length.
    TensorShape { detail: String },
    /// Non-finite floating-point value (`NaN` or `Inf`) encountered in weights or inputs.
    NonFiniteValue { detail: String },
    /// Attempted to activate or run a bundle without authenticated cut authorization.
    UnauthorizedActivation { detail: String },
    /// Permitted view or record `InformationTerm` disagrees with active `WeightBundle` / `LatentState`.
    InformationTermMismatch { detail: String },
    /// Attempted illegal information flow across `ProvenanceStratum` boundaries.
    StratumViolation { detail: String },
    /// Missing required subject, source binding, or malformed query specification.
    QueryError { detail: String },
    /// Underlying `reading` (System One) refusal.
    Reading(ReadingError),
    /// Underlying `dataset` refusal.
    Dataset(DatasetError),
    /// Digest mismatch helper.
    DigestMismatch { expected: Digest, actual: Digest },
}

impl From<ReadingError> for LatentError {
    fn from(value: ReadingError) -> Self {
        LatentError::Reading(value)
    }
}

impl From<DatasetError> for LatentError {
    fn from(value: DatasetError) -> Self {
        LatentError::Dataset(value)
    }
}

impl fmt::Display for LatentError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LatentError::BundleIntegrity { detail } => {
                write!(f, "weight bundle integrity refusal: {detail}")
            }
            LatentError::TensorShape { detail } => write!(f, "tensor shape mismatch: {detail}"),
            LatentError::NonFiniteValue { detail } => {
                write!(f, "non-finite value refused: {detail}")
            }
            LatentError::UnauthorizedActivation { detail } => {
                write!(f, "unauthorized bundle activation: {detail}")
            }
            LatentError::InformationTermMismatch { detail } => {
                write!(f, "information-term mismatch: {detail}")
            }
            LatentError::StratumViolation { detail } => {
                write!(f, "provenance stratum violation: {detail}")
            }
            LatentError::QueryError { detail } => write!(f, "latent query error: {detail}"),
            LatentError::Reading(err) => write!(f, "reading error: {err}"),
            LatentError::Dataset(err) => write!(f, "dataset error: {err}"),
            LatentError::DigestMismatch { expected, actual } => {
                write!(f, "digest mismatch: expected {expected}, got {actual}")
            }
        }
    }
}

impl std::error::Error for LatentError {}
