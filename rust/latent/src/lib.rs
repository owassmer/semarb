//! The latent space: the desk's own learned state.
//!
//! The state holds every subject the desk has a record of (a listing, an account, a rail, an
//! agreement, a source, a quantity a publisher reports) as a filter its own records advance, and
//! the subjects together as an exact sum. It is one model, defined once in Burn: what steps in
//! the loop here is the definition that trains, on whatever device it is given.
//!
//! Each property below is derived from the law the state answers to (`docs/mathematics.md`, and
//! `Latent.lean`'s `LatentSystem`):
//!
//! - **A record moves the subject its log is about, and no other** (`move_changes_exactly_own_part`
//!   in `World/Selection.lean`). So the steps of two subjects commute: a replay can step them
//!   together, and a replay cut in two gives the replay whole. The desk's own log is about the
//!   desk, and an act of the desk's is also about what it asks something of: it moves the desk,
//!   and the listing and the account it names. A record the kernel says changes nothing (the same
//!   instruction again, a tie of an act that awaited none, a withhold by a run with no right to
//!   send) moves nothing.
//! - **Subjects meet when they are read.** A step reads its own subject's state and nothing else.
//!   A read fuses the subject it asks about with what its terms state, the reports of what they
//!   name, and the universe.
//! - **A set enters as an exact sum.** The members of a set (a book's levels, a trade's legs, a
//!   listing's terms) and the subjects of the universe are summed as integers on a grid, so a set
//!   is the same bits in whatever order its members came.
//! - **What enters, enters whole.** A number enters by its sign, whether it is zero, and its size,
//!   computed from its exact parts. An instant enters by both ends of its interval. A part its
//!   writer did not say has a channel of its own, so unsaid is never zero. A name enters by its
//!   relations to other names and never by its bytes, so renaming every name at once changes no
//!   bit.
//! - **A step is a function of the state and what one record gave.** It reads no clock and no
//!   global: time is the record's stamp, and a deadline's time left is read on the record's own
//!   clock.
//! - **A lone record steps as a batch of two.** On Flex a matrix product of one row takes another
//!   path than a product of two or more, and gives other bits; from two rows on, a row's bits do
//!   not depend on the batch or on its place in it. So live stepping and batched replay agree to
//!   the bit.
//!
//! - **A read stands on the view, and its answer is whole.** It is asked of a state at the view's
//!   cut and refuses one behind it. Each question has its own answer type, in exact rationals,
//!   and what the evidence leaves open stays open: a part of a whole is an open interval, never a
//!   point. A reading carries what it rests on: the cut, the weights and the cut they were fitted
//!   through, and the subjects it fused.
//!
//! What a record gives reaches the state through [`Latent::step`], once per record, beside the
//! view that took it. What the state says of a question comes from a read, the first of which is
//! [`Latent::payout`].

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
pub use step::{Arrival, Record, Stepped, What};
pub use subject::Subject;
