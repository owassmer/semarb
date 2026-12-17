//! Series a venue relays from their publisher, as Kalshi relays CF Benchmarks' indices and Pyth's
//! prices. Each relayed value is stated under the venue's own name for the channel it came on, and
//! the venue's declaration (`relays` in its source declaration) says which publisher that channel
//! carries. [`crate::Codecs`] applies it, so a relayed series is the publisher's by key: party
//! `("publisher", <publisher>)`, series `(<publisher>, <series id>)`, the keys a term's observation
//! names its published series by. A statistic the venue computes over the series (Kalshi's trailing
//! averages of the ticks it received) is the venue's statement about the publisher's series.
use exact::instant::UtcInstant;
use exact::name::{Party, Quantity, Scoped};
use exact::num::Q;
use exact::unit::{Denominator, Dimension, UnitSpec};
use view::Event;

use crate::message::Scale;
use crate::DecodeError;

include!(concat!(env!("OUT_DIR"), "/relay_units.rs"));

pub(crate) fn declared_unit(origin: &str, channel: &str, series: &str) -> Option<UnitSpec> {
    unit(origin, channel, series)
}

fn stated_unit(origin: &str, channel: &str, series: &str) -> Result<UnitSpec, DecodeError> {
    unit(origin, channel, series).ok_or_else(|| {
        DecodeError::new(origin, channel, format!("no declared unit for series {series:?}"))
    })
}

/// A venue's average of the series' values over `[T - 60 s, T)`, `T` the instant it is stated at,
/// rounded to eight places: Kalshi's `indexNumber8` "carries the signed value times 100,000,000,
/// rounded to nearest with ties to even", and its JSON renders the same eight fractional digits.
pub const TRAILING_60_CLOSED_OPEN: &str = "trailing_mean 60 start_closed_end_open round 8";
/// A venue's average of the series' values over the minute before a quarter-hour close,
/// `(close - 60 s, close]`, as the close tick states it: the whole minute's average. Each tick
/// before the close states the average so far, under [`quarter_hour_statistic`] of its own count.
pub const QUARTER_HOUR_60_OPEN_CLOSED: &str = "trailing_mean 60 start_open_end_closed quarter_hour round 8";

// classified(wire_fact): Kalshi's quarter-hour final-minute window counts 60 one-second ticks, :01 -> 1 through the close tick -> 60
/// The ticks a quarter-hour final-minute window holds: Kalshi's AsyncAPI states its counts as
/// second-indexed, `:01 -> 1` through the close tick `-> 60` (cfbenchmarks_value,
/// last_60s_windowed_average_15min).
const QUARTER_HOUR_TICKS: u64 = 60;

/// The statistic a quarter-hour final-minute average of `ticks` ticks is: the average of the
/// series' values over the first `ticks` seconds of `(close - 60 s, close]`, the window the venue
/// accumulates, stated at its last tick. Only the close tick's, of all 60, is the whole minute's
/// ([`QUARTER_HOUR_60_OPEN_CLOSED`]); an earlier one is labelled by its own count, so no running
/// average is read as the minute's. `None` for a count the window cannot hold.
pub fn quarter_hour_statistic(ticks: u64) -> Option<String> {
    (ticks > 0 && ticks <= QUARTER_HOUR_TICKS)
        .then(|| format!("trailing_mean {ticks} start_open_end_closed quarter_hour round 8"))
}

/// The registry a relayed value's party is named in until its venue's declaration names the
/// publisher: the code is the venue's name for the channel.
pub const RELAY: &[u8] = b"relay";

/// A value of `series` as the publisher states it, relayed on `channel`.
pub fn spot(venue: &str, channel: &str, series: &str, value: Q, valid_at: Option<UtcInstant>) -> Result<Event, DecodeError> {
    let unit = stated_unit(venue, channel, series)?;
    Ok(spot_with_unit(channel, series, value, unit, valid_at))
}

/// A value of `series` relayed on `channel` with an explicit wire-stated unit (used for
/// open-universe asset-price feeds whose series currency is stated in each payload).
pub fn spot_with_unit(
    channel: &str,
    series: &str,
    value: Q,
    unit: UnitSpec,
    valid_at: Option<UtcInstant>,
) -> Event {
    Event::StreamTick {
        party: Party::of(Scoped::of(RELAY, channel.as_bytes())),
        quantity: Quantity::of(Scoped::of(channel.as_bytes(), series.as_bytes())),
        stream_label: series.to_owned(),
        value,
        unit,
        valid_at,
    }
}

/// `venue`'s statistic of `series` relayed on `channel`, labelled by the statistic and its window.
pub fn average(
    venue: &str,
    channel: &str,
    series: &str,
    statistic: &str,
    value: Q,
    valid_at: Option<UtcInstant>,
) -> Result<Event, DecodeError> {
    Ok(Event::StreamTick {
        party: Party::of(Scoped::of(b"party", venue.as_bytes())),
        quantity: Quantity::of(Scoped::of(channel.as_bytes(), series.as_bytes())),
        stream_label: statistic.to_owned(),
        value,
        unit: stated_unit(venue, channel, series)?,
        valid_at,
    })
}
