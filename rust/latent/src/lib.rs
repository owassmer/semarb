//! The latent space: the desk's own learned state.
//!
//! Holds every subject the desk observes (a listing/agreement, an account, a source, a publisher's
//! reported quantity, or the desk itself) as a filter its own events advance, and the universe as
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
//!   counterfactual `Branch` moves without mutating state, and trains via `fit_payouts`.

mod encode;
mod fit;
mod model;
mod number;
mod read;
mod state;
mod step;
mod subject;

pub use fit::{Fit, PayoutLesson};
pub use model::{Latent, LatentError};
pub use read::{Branch, Evidence, IssuedPayout, Paid, Payout, PayoutLaw, Reading, Refused};
pub use state::{LatentState, SubjectState};
pub use step::{Stepped, What};
pub use subject::Subject;
