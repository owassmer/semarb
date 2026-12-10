//! Decoders for authoritative external primary sources (NTP, served issuer documents).

use exact::name::{Party, Quantity, Scoped, Source};
use exact::num::{Mag, PosMag, Sign, Q};
use exact::schema::Digest;
use view::Event;

use crate::num::{pure_unit, unix_nanos_instant};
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
        other => Err(DecodeError::new(
            other,
            channel,
            format!("no decoder implemented for source origin {other:?}"),
        )),
    }
}

fn decode_ntp(origin: &str, channel: &str, payload: &[u8]) -> Result<Vec<Event>, DecodeError> {
    if payload.len() < 48 {
        return Err(DecodeError::new(origin, channel, "short NTPv4 packet"));
    }
    let li = (payload[0] >> 6) & 0x03;
    let mode = payload[0] & 0x07;
    let stratum = payload[1];
    if mode != 4 {
        return Err(DecodeError::new(
            origin,
            channel,
            format!("unexpected NTP mode {mode} (expected 4)"),
        ));
    }
    if li == 3 {
        return Err(DecodeError::new(
            origin,
            channel,
            "NTP server clock unsynchronized (LI=3)",
        ));
    }
    if stratum == 0 || stratum > 15 {
        return Err(DecodeError::new(
            origin,
            channel,
            format!("invalid NTP stratum {stratum}"),
        ));
    }
    let tx_secs = u64::from(u32::from_be_bytes([
        payload[40],
        payload[41],
        payload[42],
        payload[43],
    ]));
    let tx_frac = u64::from(u32::from_be_bytes([
        payload[44],
        payload[45],
        payload[46],
        payload[47],
    ]));
    let unix_secs = tx_secs
        .checked_sub(NTP_UNIX_OFFSET_SECS)
        .ok_or_else(|| DecodeError::new(origin, channel, "NTP timestamp precedes Unix epoch"))?;
    let frac_ns = (u128::from(tx_frac) * 1_000_000_000u128) >> 32;
    let total_ns = u128::from(unix_secs) * 1_000_000_000u128 + frac_ns;
    let exact_secs = Q::from_ratio(
        Sign::Pos,
        Mag::from_u128(total_ns),
        PosMag::from_u64(1_000_000_000).expect("1e9 != 0"),
    );
    Ok(vec![Event::Report {
        party: Party::of(Scoped::of(b"party", b"cloudflare_ntp")),
        quantity: Quantity::of(Scoped::of(b"ntp", b"transmit_unix_secs")),
        period: String::new(),
        value: exact_secs,
        unit: pure_unit(),
        valid_at: Some(unix_nanos_instant("cloudflare_ntp", total_ns)),
    }])
}
