//! Exact decimal and UTC timestamp parsing into `exact::num::Q` and `exact::instant::UtcInstant`.
//! Zero floating-point conversions (`serde_json/arbitrary_precision`) and zero silent defaults.

use exact::decimal::{read as read_decimal, Exponents};
use exact::instant::{civil, Date, Offset, Precision, Time, TimeOfDay, UtcInstant};
use exact::name::{Asset, Clock, Scoped};
use exact::num::{Int, Mag, PosMag, PosQ, Sign, Q};
use exact::unit::{Denominator, Dimension, UnitSpec};
use serde_json::Value;

use crate::DecodeError;

/// The decimal these bytes write, plain or with an exponent, exactly. `None` where they do not
/// write one.
pub fn read_q(bytes: &[u8]) -> Option<Q> {
    read_decimal(bytes, Exponents::UpTo { greatest: 64 })
}

// classified(wire_fact): venues write their numbers in decimal digits, each worth ten of the next
const TEN: u128 = 10;

/// The figure these bytes write, read from the digits with no rational in between: the decimal
/// 64 bits hold where it is one, and its sign. `None` where [`read_q`] reads no numeral in them,
/// so the two read the same tokens and refuse the same tokens. A numeral with an exponent is read
/// whole by [`read_q`], whose bound on exponents is the source's.
pub fn read_figure(bytes: &[u8]) -> Option<view::Figure> {
    if bytes.iter().any(|byte| matches!(*byte, b'e' | b'E')) {
        let q = read_q(bytes)?;
        let sign = match &q {
            Q::Zero => std::cmp::Ordering::Equal,
            Q::Of { sign: Sign::Pos, .. } => std::cmp::Ordering::Greater,
            Q::Of { sign: Sign::Neg, .. } => std::cmp::Ordering::Less,
        };
        return Some(view::Figure { decimal: view::Decimal64::of(&q), sign });
    }
    let (negative, digits) = match bytes.split_first() {
        Some((&b'-', rest)) => (true, rest),
        Some((&b'+', rest)) => (false, rest),
        Some(_) | None => (false, bytes),
    };
    // The digits after leading zeros, as one integer while it fits; the zeros after its last
    // other digit are counted, not taken, so a figure's units are its fewest.
    let mut mantissa = Some(0u128);
    let (mut count, mut fraction, mut trailing) = (0usize, 0usize, 0usize);
    let (mut point, mut nonzero) = (false, false);
    for &byte in digits {
        match byte {
            b'.' if !point => point = true,
            b'0' => {
                count += 1;
                fraction += usize::from(point);
                trailing += usize::from(nonzero);
            }
            b'1'..=b'9' => {
                count += 1;
                fraction += usize::from(point);
                nonzero = true;
                let digit = u128::from(byte - b'0');
                mantissa = mantissa.and_then(|mut taken| {
                    for _ in 0..trailing {
                        taken = taken.checked_mul(TEN)?;
                    }
                    taken.checked_mul(TEN)?.checked_add(digit)
                });
                trailing = 0;
            }
            _ => return None,
        }
    }
    if count == 0 {
        return None;
    }
    if !nonzero {
        return Some(view::Figure { decimal: view::Decimal64::from_digits(negative, 0, 0, 0), sign: std::cmp::Ordering::Equal });
    }
    let sign = if negative { std::cmp::Ordering::Less } else { std::cmp::Ordering::Greater };
    let decimal = mantissa.and_then(|taken| view::Decimal64::from_digits(negative, taken, trailing, fraction));
    Some(view::Figure { decimal, sign })
}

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
    read_q(trimmed.as_bytes()).ok_or_else(|| {
        DecodeError::new(
            origin,
            channel,
            format!("invalid decimal {trimmed:?} in {field}"),
        )
    })
}

/// Parse a JSON string or JSON number value into exact `Q` without ever touching `f64`.
/// Requires `serde_json` `arbitrary_precision`, so `n.as_str()` preserves the exact wire text.
pub fn parse_q_value(
    origin: &str,
    channel: &str,
    field: &str,
    val: &Value,
) -> Result<Q, DecodeError> {
    match val {
        Value::String(s) => parse_q_str(origin, channel, field, s),
        Value::Number(n) => parse_q_str(origin, channel, field, n.as_str()),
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

/// Convert Unix milliseconds into `UtcInstant`.
pub fn unix_millis_instant(clock_name: &str, millis: i64) -> UtcInstant {
    let sign = if millis < 0 { Sign::Neg } else { Sign::Pos };
    let ns = u128::from(millis.unsigned_abs()) * 1_000_000u128;
    let mag = Mag::from_u128(ns);
    UtcInstant::on(
        Clock::of(Scoped::of(b"clock", clock_name.as_bytes())),
        Int::of(sign, mag),
        Precision::of(PosMag::from_u64(1_000_000).expect("1e6 != 0")),
    )
}

/// Convert Unix microseconds into `UtcInstant`.
pub fn unix_micros_instant(clock_name: &str, micros: i64) -> UtcInstant {
    let sign = if micros < 0 { Sign::Neg } else { Sign::Pos };
    let ns = u128::from(micros.unsigned_abs()) * 1_000u128;
    let mag = Mag::from_u128(ns);
    UtcInstant::on(
        Clock::of(Scoped::of(b"clock", clock_name.as_bytes())),
        Int::of(sign, mag),
        Precision::of(PosMag::from_u64(1_000).expect("1e3 != 0")),
    )
}

/// Convert Unix nanoseconds into `UtcInstant`.
pub fn unix_nanos_instant(clock_name: &str, nanos: u128) -> UtcInstant {
    UtcInstant::on(
        Clock::of(Scoped::of(b"clock", clock_name.as_bytes())),
        Int::of(Sign::Pos, Mag::from_u128(nanos)),
        Precision::of(PosMag::one()),
    )
}

/// Parse an ISO 8601 date and time into `UtcInstant`: RFC 3339, or the same with a space for
/// the `T` (which RFC 3339 section 5.6 allows) and with an offset of hours alone (`+00`), as
/// ISO 8601 writes one.
pub fn parse_iso8601(clock_name: &str, text: &str) -> Option<UtcInstant> {
    let mut bytes = text.as_bytes().to_vec();
    // The separator after the date, where parse_rfc3339 reads its `T`.
    if let Some(separator) = bytes.get_mut(10) {
        if *separator == b' ' {
            *separator = b'T';
        }
    }
    // An offset of hours alone ends the text with a sign and two digits; one with minutes ends
    // with a colon and two digits.
    if let [.., b'+' | b'-', tens, units] = bytes.as_slice() {
        if tens.is_ascii_digit() && units.is_ascii_digit() {
            bytes.extend_from_slice(b":00");
        }
    }
    let Ok(text) = std::str::from_utf8(&bytes) else {
        return None;
    };
    parse_rfc3339(clock_name, text)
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
            if off_h > 23 || off_m > 59 {
                return None;
            }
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

#[cfg(test)]
mod tests {
    use super::*;

    /// Proves `serde_json/arbitrary_precision` preserves 20+ decimal digits beyond IEEE-754 `f64`.
    #[test]
    fn json_number_parses_without_f64_rounding() {
        let v: Value =
            serde_json::from_str(r#"{"x": 0.123456789012345678901}"#).expect("parse json");
        let got = parse_q_value("test", "test", "x", &v["x"]).expect("exact q");
        let expected = parse_q_str("test", "test", "x", "0.123456789012345678901").expect("str");
        assert!(got == expected);
    }
}
