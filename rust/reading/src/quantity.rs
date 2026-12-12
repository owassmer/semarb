//! Numeric syntax shared by the native lexical head and the neural clause reader.
//! No implied percentage multiplier, currency scale, or inferred tick.
use exact::decimal::{self, Exponents};
use exact::num::{Mag, PosMag, Sign, Q};

// The numeric syntax here is a decimal point and optional comma-separated groups of three.
// Group separators are syntax, never rounding or an inferred change of scale.
pub fn numeral(bytes: &[u8]) -> Option<Q> {
    if !bytes.contains(&b',') {
        return decimal::read(bytes, Exponents::None);
    }
    let unsigned = match bytes {
        [b'+' | b'-', rest @ ..] => rest,
        _ => bytes,
    };
    let mut parts = unsigned.split(|b| *b == b'.');
    let mut groups = parts.next()?.split(|b| *b == b',');
    let first = groups.next()?;
    if !(1..=3).contains(&first.len())
        || !first.iter().all(u8::is_ascii_digit)
        || groups.any(|digits| digits.len() != 3 || !digits.iter().all(u8::is_ascii_digit))
        || parts
            .next()
            .is_some_and(|digits| digits.is_empty() || !digits.iter().all(u8::is_ascii_digit))
        || parts.next().is_some()
    {
        return None;
    }
    let number = bytes
        .iter()
        .copied()
        .filter(|b| *b != b',')
        .collect::<Vec<_>>();
    decimal::read(&number, Exponents::None)
}

pub fn quantity(raw: &str) -> Option<Q> {
    let (unsigned, sign) = match raw.as_bytes().first() {
        Some(b'-') => (&raw[1..], Sign::Neg),
        Some(b'+') => (&raw[1..], Sign::Pos),
        _ => (raw, Sign::Pos),
    };
    let Some((numerator, denominator)) = unsigned.split_once('/') else {
        return numeral(raw.as_bytes());
    };
    let (whole, part) = match numerator.split_once(['-', '‑', '‐']) {
        Some(pair) => pair,
        None => ("0", numerator),
    };
    let magnitude = |s: &str| -> Option<Mag> {
        if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        Some(s.bytes().fold(Mag::zero(), |x, b| {
            x.mul(&Mag::from_u64(10))
                .add(&Mag::from_u64(u64::from(b - b'0')))
        }))
    };
    let divisor = magnitude(denominator)?;
    Some(Q::from_ratio(
        sign,
        magnitude(whole)?.mul(&divisor).add(&magnitude(part)?),
        PosMag::from_mag(divisor)?,
    ))
}
