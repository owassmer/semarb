//! The latent space: the desk's own learned state.
//!
//! Filters public subjects and per-listing desk interventions separately. Custody and authorization
//! remain in the canonical view. Payout reads aggregate only exogenous subjects, with the universe as
//! an exact integer sum on a $2^{-12}$ grid. One model defined once in Burn: what steps live on
//! Flex is the exact definition that trains with autodiff.
//!
//! Canonical behavioral invariants (realizing `docs/mathematics.md` and `Latent.lean`):
//! - **Subject locality & commutativity:** every event moves only the subject(s) it concerns;
//!   disjoint subjects commute and batched replay equals incremental live stepping to the bit.
//! - **Exact set & universe summation:** book levels, listing terms, legs, and subject universe
//!   contributions are summed on an integer grid (`GRID = 4096`), independent of arrival order.
//! - **Whole & equivariant encoding:** numbers enter by `(is_zero, is_neg, log2|q|)` from exact
//!   rationals, unit-valued quantities are scale-invariant (`UnitSpec::quantity`), instants enter
//!   as exact interval ends relative to `stamp`, and names enter by structural identity relations
//!   only (never by raw bytes).
//! - **Cut-guarded exact rational reads:** every payout read checks `state.cut == view.cut` and
//!   `weights.fitted_through <= view.cut`, outputs exact rationals summing to `1`, supports
//!   counterfactual `Branch` moves without mutating state, and trains on native joint
//!   payout vectors through `begin_receipt`.

pub mod archive;
pub mod discovery;
mod encode;
pub mod factor;
mod fit;
mod joint;
mod model;
mod number;
pub mod projection;
pub mod world;
mod read;
mod state;
mod step;
mod subject;
mod training;

pub use fit::{Fit, PayoutLesson};
pub use joint::{JointDomain, JointEvidence, JointLaw, JointLesson, ReceiptFit, Revelation};
pub use model::{Latent, LatentError};
pub use read::{Branch, Evidence, IssuedPayout, Paid, Payout, PayoutLaw, Reading, Refused};
pub use state::{LatentState, SubjectState};
pub use step::{Stepped, What};
pub use subject::Subject;
