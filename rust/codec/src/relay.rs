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
use view::Event;

/// A venue's average of the series' values over `[T - 60 s, T)`, `T` the instant it is stated at,
/// rounded to eight places: Kalshi's `indexNumber8` "carries the signed value times 100,000,000,
/// rounded to nearest with ties to even", and its JSON renders the same eight fractional digits.
pub const TRAILING_60_CLOSED_OPEN: &str = "trailing_mean 60 start_closed_end_open round 8";
/// A venue's average of the series' values over the minute before a quarter-hour close,
/// `(close - 60 s, close]`, stated at the window's end as it accumulates.
pub const QUARTER_HOUR_60_OPEN_CLOSED: &str = "trailing_mean 60 start_open_end_closed quarter_hour round 8";

/// The registry a relayed value's party is named in until its venue's declaration names the
/// publisher: the code is the venue's name for the channel.
pub const RELAY: &[u8] = b"relay";

/// A value of `series` as the publisher states it, relayed on `channel`.
pub fn spot(channel: &str, series: &str, value: Q, valid_at: Option<UtcInstant>) -> Event {
    Event::StreamTick {
        party: Party::of(Scoped::of(RELAY, channel.as_bytes())),
        quantity: Quantity::of(Scoped::of(channel.as_bytes(), series.as_bytes())),
        stream_label: series.to_owned(),
        value,
        unit: crate::num::usd_unit(),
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
) -> Event {
    Event::StreamTick {
        party: Party::of(Scoped::of(b"party", venue.as_bytes())),
        quantity: Quantity::of(Scoped::of(channel.as_bytes(), series.as_bytes())),
        stream_label: statistic.to_owned(),
        value,
        unit: crate::num::usd_unit(),
        valid_at,
    }
}
