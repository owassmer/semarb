//! The single shared learned world state $Z^*$ (`latent::world`).
//!
//! Wraps the trainable governing-text [`reading::governance::Reader`], continuous-time learned
//! RTRL temporal filters, full-book depth summaries, relational neighborhood aggregation, and
//! action-conditional / joint-scope predictive heads into one checkpoint, one optimizer, and one
//! representation. Private custody balances and authorization bounds never enter predictive
//! coordinates (`Subject::of_event` drops all custody/account events).

pub mod discovery;
mod encode;
mod number;
mod subject;
pub mod world;

pub use subject::Subject;
