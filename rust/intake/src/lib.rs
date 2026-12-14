//! The single door from [`tape`] records through [`codec`] into [`view::View`].
//!
//! Both live following and offline replay step through [`Fold::take`], guaranteeing bit-exact
//! equivalence across every record.

pub mod admission;
#[cfg(feature = "test-fixtures")]
pub mod fixture;
pub mod book_lane;
pub mod bus;
pub mod clearing;
pub mod entry;
pub mod execution;
pub mod fold;
pub mod ops;
pub mod forecast;
pub mod liquidity;
pub mod predecode;
mod history;
pub mod wallets;
pub mod transport;

pub use codec::delivery::{ReportablePrint, TradeDelivery};
pub use codec::{declared as declared_codecs, Codecs};
pub use codec::order_wire;
pub use codec::provenance;
pub use codec::terms;
pub use fold::{ChannelStats, Count, Fold, FoldOutcome, LatencyRow, Route, Session, Sessioned, SessionElsewhere};
