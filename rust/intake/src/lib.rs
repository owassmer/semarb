//! The single door from [`tape`] records through [`codec`] into [`view::View`].
//!
//! Both live following and offline replay step through [`Fold::take`], guaranteeing bit-exact
//! equivalence across every record.

pub mod admission;
pub mod book_lane;
pub mod execution;
pub mod fold;
pub mod forecast;
pub mod liquidity;
mod history;
pub mod transport;

pub use codec::delivery::TradeDelivery;
pub use codec::order_wire;
pub use codec::provenance;
pub use codec::terms;
pub use fold::{ChannelStats, Count, Fold, FoldOutcome};
