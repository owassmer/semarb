//! Exact decimal and UTC timestamp parsing into `exact::num::Q` and `exact::instant::UtcInstant`.
//! Zero floating-point conversions and zero silent defaults.

use exact::decimal::{read as read_decimal, Exponents};
use exact::instant::{civil, Date, Offset, Precision, Time, TimeOfDay, UtcInstant};
use exact::name::{Asset, Clock, Scoped};
use exact::num::{Int, Mag, PosMag, PosQ, Sign, Q};
use exact::unit::{Denominator, Dimension, UnitSpec};
use serde_json::Value;

use crate::DecodeError;

/// Parse an exact decimal string (plain or scientific notation) into `exact::num::Q`.
pub fn parse_q_str(origin: &str, channel: &str, field: &str, text: &str) -> Result<Q, DecodeError> {
    let trimmed = text.trim();
    if trimmed.is_empty() {
        return Err(DecodeError::new(
            origin,
            channel,
            format!("empty decimal string in {field}"),
        ));
    }
    let exponents = Exponents::UpTo { greatest: 64 };
    read_decimal(trimmed.as_bytes(), exponents).ok_or_else(|| {
        DecodeError::new(
            origin,
            channel,
            format!("invalid decimal {trimmed:?} in {field}"),
        )
    })
}

/// Parse a JSON string or JSON number value into exact `Q` without touching `f64`.
pub fn parse_q_value(
    origin: &str,
    channel: &str,
    field: &str,
    val: &Value,
) -> Result<Q, DecodeError> {
    match val {
        Value::String(s) => parse_q_str(origin, channel, field, s),
        Value::Number(n) => parse_q_str(origin, channel, field, &n.to_string()),
        other @ (Value::Null | Value::Bool(_) | Value::Array(_) | Value::Object(_)) => {
            Err(DecodeError::new(
                origin,
                channel,
                format!("expected decimal in {field}, got {other}"),
            ))
        }
    }
}

/// Convert integer cents into exact USD `Q`.
pub fn cents_to_q(cents: i64) -> Q {
    let sign = if cents < 0 { Sign::Neg } else { Sign::Pos };
    let mag = cents.unsigned_abs();
    Q::from_u64_ratio(sign, mag, PosMag::from_u64(100).expect("100 != 0"))
}

/// Canonical USD asset identifier.
pub fn usd_asset() -> Asset {
    Asset::of(Scoped::of(b"asset", b"USD"))
}

/// Named asset identifier (e.g. `"USD"`, `"BTC"`, `"USDT"`).
pub fn asset(code: &str) -> Asset {
    Asset::of(Scoped::of(b"asset", code.as_bytes()))
}

/// Canonical USD-per-contract payout unit.
pub fn usd_per_contract() -> UnitSpec {
    UnitSpec::of(
        Dimension::Asset { asset: usd_asset() },
        Denominator::Of {
            dimension: Dimension::Count,
        },
        PosQ::one(),
    )
}

/// Canonical USD currency unit.
pub fn usd_unit() -> UnitSpec {
    UnitSpec::of(
        Dimension::Asset { asset: usd_asset() },
        Denominator::One,
        PosQ::one(),
    )
}

/// Pure scalar index unit.
pub fn pure_unit() -> UnitSpec {
    UnitSpec::of(Dimension::Ratio, Denominator::One, PosQ::one())
}

/// Convert Unix whole seconds into `UtcInstant`.
pub fn unix_secs_instant(clock_name: &str, secs: i64) -> UtcInstant {
    let sign = if secs < 0 { Sign::Neg } else { Sign::Pos };
    let ns = u128::from(secs.unsigned_abs()) * 1_000_000_000u128;
    let mag = Mag::from_u128(ns);
    UtcInstant::on(
        Clock::of(Scoped::of(b"clock", clock_name.as_bytes())),
        Int::of(sign, mag),
        Precision::of(PosMag::from_u64(1_000_000_000).expect("1e9 != 0")),
    )
}

/// Parse an RFC 3339 timestamp (`YYYY-MM-DDTHH:MM:SS[.frac](Z|±HH:MM)`) into `UtcInstant`.
pub fn parse_rfc3339(clock_name: &str, text: &str) -> Option<UtcInstant> {
    let bytes = text.as_bytes();
    if bytes.len() < 20 {
        return None;
    }
    let year = parse_u64_slice(&bytes[0..4])?;
    if bytes[4] != b'-' || bytes[7] != b'-' || (bytes[10] != b'T' && bytes[10] != b't') {
        return None;
    }
    let month = parse_u64_slice(&bytes[5..7])?;
    let day = parse_u64_slice(&bytes[8..10])?;
    let hour = parse_u64_slice(&bytes[11..13])?;
    if bytes[13] != b':' || bytes[16] != b':' {
        return None;
    }
    let minute = parse_u64_slice(&bytes[14..16])?;
    let second_whole = parse_u64_slice(&bytes[17..19])?;

    let mut pos = 19usize;
    let mut nanos: u64 = 0;
    let mut step_ns: u64 = 1_000_000_000;
    if bytes.get(pos) == Some(&b'.') {
        pos += 1;
        let frac_start = pos;
        while pos < bytes.len() && bytes[pos].is_ascii_digit() {
            pos += 1;
        }
        let frac = &bytes[frac_start..pos];
        if frac.is_empty() || frac.len() > 9 {
            return None;
        }
        let mut scale: u64 = 100_000_000;
        for &d in frac {
            nanos += u64::from(d - b'0') * scale;
            step_ns = scale;
            scale /= 10;
        }
    }
    let offset = match bytes.get(pos) {
        Some(b'Z') | Some(b'z') if pos + 1 == bytes.len() => Offset::Universal,
        Some(&sign_b @ (b'+' | b'-')) if pos + 6 == bytes.len() && bytes[pos + 3] == b':' => {
            let off_h = parse_u64_slice(&bytes[pos + 1..pos + 3])?;
            let off_m = parse_u64_slice(&bytes[pos + 4..pos + 6])?;
            if sign_b == b'+' {
                Offset::Ahead {
                    hours: Mag::from_u64(off_h),
                    minutes: Mag::from_u64(off_m),
                }
            } else {
                Offset::Behind {
                    hours: Mag::from_u64(off_h),
                    minutes: Mag::from_u64(off_m),
                }
            }
        }
        _ => return None,
    };
    let billion = PosMag::from_u64(1_000_000_000).expect("1e9 != 0");
    let second_q = Q::from_u64_ratio(Sign::Pos, second_whole * 1_000_000_000 + nanos, billion);
    let ticks_ns = civil(
        &Date {
            year: Mag::from_u64(year),
            month: Mag::from_u64(month),
            day: Mag::from_u64(day),
        },
        &Time::At {
            time: TimeOfDay {
                hour: Mag::from_u64(hour),
                minute: Mag::from_u64(minute),
                second: second_q,
            },
        },
        &offset,
    )?;
    Some(UtcInstant::on(
        Clock::of(Scoped::of(b"clock", clock_name.as_bytes())),
        ticks_ns,
        Precision::of(PosMag::from_u64(step_ns).expect("step_ns != 0")),
    ))
}

fn parse_u64_slice(bytes: &[u8]) -> Option<u64> {
    if bytes.is_empty() {
        return None;
    }
    let mut val: u64 = 0;
    for &b in bytes {
        if !b.is_ascii_digit() {
            return None;
        }
        val = val.checked_mul(10)?.checked_add(u64::from(b - b'0'))?;
    }
    Some(val)
}
