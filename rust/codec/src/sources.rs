//! Decoders for authoritative external primary sources (NTP, NWS, BLS, SEC EDGAR, served docs).

use exact::name::{Party, Quantity, Scoped, Source};
use exact::num::Q;
use exact::schema::Digest;
use view::Event;

use crate::num::{pure_unit, unix_secs_instant};
use crate::DecodeError;

const NTP_UNIX_OFFSET_SECS: u64 = 2_208_988_800;

pub fn decode(origin: &str, channel: &str, payload: &[u8]) -> Result<Vec<Event>, DecodeError> {
    match origin {
        "cloudflare_ntp" => decode_ntp(origin, channel, payload),
        "issuer" => {
            if payload.len() != 32 {
                return Err(DecodeError::new(
                    origin,
                    channel,
                    "issuer digest payload must be 32 bytes",
                ));
            }
            let digest = Digest::from_bytes(payload)
                .ok_or_else(|| DecodeError::new(origin, channel, "invalid 32-byte digest"))?;
            Ok(vec![Event::SourceServed {
                source: Source::of(Scoped::of(b"url", channel.as_bytes())),
                digest,
            }])
        }
        "nws" | "bls" | "sec_edgar" => Ok(Vec::new()),
        other => Err(DecodeError::new(
            other,
            channel,
            format!("unrecognized source origin {other:?}"),
        )),
    }
}

fn decode_ntp(origin: &str, channel: &str, payload: &[u8]) -> Result<Vec<Event>, DecodeError> {
    if payload.len() < 48 {
        return Err(DecodeError::new(origin, channel, "short NTPv4 packet"));
    }
    let tx_secs = u64::from(u32::from_be_bytes([
        payload[40],
        payload[41],
        payload[42],
        payload[43],
    ]));
    let unix_secs = tx_secs
        .checked_sub(NTP_UNIX_OFFSET_SECS)
        .ok_or_else(|| DecodeError::new(origin, channel, "NTP timestamp precedes Unix epoch"))?;
    let unix_i64 = i64::try_from(unix_secs)
        .map_err(|_| DecodeError::new(origin, channel, "NTP seconds exceed i64"))?;
    Ok(vec![Event::Report {
        party: Party::of(Scoped::of(b"party", b"cloudflare_ntp")),
        quantity: Quantity::of(Scoped::of(b"ntp", b"transmit_unix_secs")),
        period: String::new(),
        value: Q::from_u64(unix_secs),
        unit: pure_unit(),
        valid_at: Some(unix_secs_instant("cloudflare_ntp", unix_i64)),
    }])
}
