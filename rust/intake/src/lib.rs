//! The single door from [`tape`] records through [`codec`] into [`view::View`].
//!
//! Both live following and offline replay step through [`Fold::take`], guaranteeing bit-exact
//! equivalence across every record.

pub mod admission;
pub mod declarations;
pub mod book_lane;
pub mod book_cells;
pub mod bus;
pub mod clearing;
pub mod entry;
pub mod execution;
pub mod fold;
pub mod hot_path;
pub mod lane;
pub mod guards;
pub mod ops;
pub mod forecast;
pub mod lifecycle;
pub mod liquidity;
pub mod markets;
pub mod pin;
pub mod predecode;
pub mod split;
mod history;
pub mod wallets;
pub mod transport;

pub use codec::delivery::{ReportablePrint, TradeDelivery};
pub use codec::{declared as declared_codecs, Codecs, Plane, DECLARATIONS};
pub use codec::order_wire;
pub use codec::provenance;
pub use codec::superseded;
pub use codec::terms;
/// What each declared series is (its role, unit and subject) and a socket's reader of its series'
/// values, as codec states them: the desk reads series through intake.
pub use codec::message::ticks::{SeriesTick, TickReader};
pub use codec::message::{series_meaning, series_meanings, Scale, SeriesMeaning, TickUnit};
pub use fold::{ChannelStats, Count, Fold, FoldOutcome, LatencyRow, Route, Session, Sessioned, SessionElsewhere};
