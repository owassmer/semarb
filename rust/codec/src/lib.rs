//! Typed venue and primary-source wire decoders emitting canonical [`view::Event`]s.
//!
//! Every channel is matched whole by `(origin, channel)` with zero prefix or regex proxies, zero
//! floating-point parsing, and zero silent numeric defaults.

pub mod coinbase;
pub mod gzip;
pub mod ibkr;
pub mod kalshi;
pub mod num;
pub mod pmus;
pub mod sources;

use std::fmt;

use view::Event;

/// Explicit decoding error reported when a wire payload violates its venue's grammar or schema.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DecodeError {
    pub origin: String,
    pub channel: String,
    pub detail: String,
}

impl DecodeError {
    pub fn new(
        origin: impl Into<String>,
        channel: impl Into<String>,
        detail: impl Into<String>,
    ) -> Self {
        Self {
            origin: origin.into(),
            channel: channel.into(),
            detail: detail.into(),
        }
    }
}

impl fmt::Display for DecodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}/{}: {}", self.origin, self.channel, self.detail)
    }
}

impl std::error::Error for DecodeError {}

/// Decode one inbound wire frame from `(origin, channel, account)` into canonical domain events.
pub fn decode_frame(
    origin: &str,
    channel: &str,
    account: &str,
    payload: &[u8],
) -> Result<Vec<Event>, DecodeError> {
    match origin {
        "kalshi" => kalshi::decode(channel, account, payload),
        "polymarket-us" => pmus::decode(channel, account, payload),
        "coinbase" => coinbase::decode(channel, account, payload),
        "ibkr" => ibkr::decode(channel, account, payload),
        "cloudflare_ntp" | "nws" | "bls" | "sec_edgar" | "issuer" => {
            sources::decode(origin, channel, payload)
        }
        other => Err(DecodeError::new(
            other,
            channel,
            format!("unrecognized origin {other:?}"),
        )),
    }
}
