//! Preserve the publication sequence in the decision itself, without a
//! JSON allocation for every triple. Each column XORs with its predecessor.
//! Unsigned VLQ uses five low bits per digit and the sixth to continue.
//! Repeated and backward receipts, including distances through u64::MAX,
//! have the same unique representation on every machine.
use super::{Coordinate, Run};
use serde::{de::Error, Deserialize, Deserializer, Serializer};

const FORMAT: &str = "xor1";
const DIGITS: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";
// classified(wire_fact): six-bit alphabet reserves its high bit for continuation.
const BITS: u32 = 5;
const MORE: u8 = 1 << BITS;
const MASK: u8 = MORE - 1;

pub(super) trait Triple: Sized {
    fn words(&self) -> [u64; 3];
    fn from_words(words: [u64; 3]) -> Result<Self, &'static str>;
}

impl Triple for Run {
    fn words(&self) -> [u64; 3] {
        [self.0, self.1, self.2]
    }

    fn from_words([receipt, stream, count]: [u64; 3]) -> Result<Self, &'static str> {
        if count == 0 {
            return Err("empty publication");
        }
        Ok(Self(receipt, stream, count))
    }
}

impl Triple for Coordinate {
    fn words(&self) -> [u64; 3] {
        [u64::from(self.0), self.1, self.2]
    }

    fn from_words([slot, receipt, stream]: [u64; 3]) -> Result<Self, &'static str> {
        Ok(Self(
            u32::try_from(slot).map_err(|_| "market slot overflow")?,
            receipt,
            stream,
        ))
    }
}

fn put(out: &mut String, mut word: u64) {
    loop {
        let low = u8::try_from(word & u64::from(MASK)).expect("VLQ digit fits a byte");
        word >>= BITS;
        let digit = if word == 0 { low } else { low | MORE };
        out.push(char::from(DIGITS[usize::from(digit)]));
        if word == 0 {
            return;
        }
    }
}

fn take(input: &mut std::str::Bytes<'_>) -> Result<u64, &'static str> {
    let mut word = 0;
    let mut shift = 0;
    loop {
        let digit = match input.next().ok_or("truncated market coordinates")? {
            b @ b'A'..=b'Z' => b - b'A',
            b @ b'a'..=b'z' => b - b'a' + 26,
            b @ b'0'..=b'9' => b - b'0' + 52,
            b'-' => 62,
            b'_' => 63,
            _ => return Err("invalid market coordinate digit"),
        };
        let low = u64::from(digit & MASK);
        if shift >= u64::BITS || low > u64::MAX >> shift {
            return Err("market coordinate overflow");
        }
        word |= low << shift;
        if digit < MORE {
            if shift != 0 && low == 0 {
                return Err("overlong market coordinate");
            }
            return Ok(word);
        }
        shift += BITS;
    }
}

fn encode<T: Triple>(rows: &[T]) -> Result<String, &'static str> {
    let len = u64::try_from(rows.len()).map_err(|_| "too many market coordinates")?;
    let mut text = FORMAT.to_owned();
    text.push('.');
    text.reserve(
        rows.len()
            .checked_mul(3)
            .ok_or("market coordinate size overflow")?,
    );
    put(&mut text, len);
    let mut prior = [0; 3];
    for row in rows {
        let words = row.words();
        for (old, new) in prior.into_iter().zip(words) {
            put(&mut text, old ^ new);
        }
        prior = words;
    }
    Ok(text)
}

fn decode<T: Triple>(text: &str) -> Result<Vec<T>, &'static str> {
    let Some((FORMAT, digits)) = text.split_once('.') else {
        return Err("unknown market coordinate format");
    };
    let mut input = digits.bytes();
    let count = usize::try_from(take(&mut input)?).map_err(|_| "too many market coordinates")?;
    // Each complete row needs at least one digit per column.
    if count > input.len() / 3 {
        return Err("truncated market coordinates");
    }
    let mut rows = Vec::with_capacity(count);
    let mut words = [0; 3];
    for _ in 0..count {
        for word in &mut words {
            *word ^= take(&mut input)?;
        }
        rows.push(T::from_words(words)?);
    }
    if input.len() != 0 {
        return Err("trailing market coordinates");
    }
    Ok(rows)
}

pub(super) fn serialize<T: Triple, S: Serializer>(
    rows: &[T],
    serializer: S,
) -> Result<S::Ok, S::Error> {
    serializer.serialize_str(&encode(rows).map_err(serde::ser::Error::custom)?)
}

pub(super) fn deserialize<'de, T: Triple, D: Deserializer<'de>>(
    input: D,
) -> Result<Vec<T>, D::Error> {
    decode(&String::deserialize(input)?).map_err(D::Error::custom)
}

#[cfg(test)]
#[test]
fn coordinates_are_ordered_minimal_and_checked_at_every_boundary() {
    let rows = [
        Run(0, u64::MAX, 1),
        Run(u64::MAX, 0, u64::MAX),
        Run(0, u64::MAX, 1),
        Run(0, u64::MAX, 1),
    ];
    let text = encode(&rows).unwrap();
    assert_eq!(decode::<Run>(&text).unwrap(), rows);
    for boundary in 0..text.len() {
        assert!(decode::<Run>(&text[..boundary]).is_err());
    }
    let reads = [
        Coordinate(u32::MAX, u64::MAX, 0),
        Coordinate(0, 0, u64::MAX),
    ];
    assert_eq!(
        decode::<Coordinate>(&encode(&reads).unwrap()).unwrap(),
        reads
    );
    assert!(decode::<Coordinate>(&text).is_err());
    assert!(decode::<Run>(&encode(&[Run(0, 0, 0)]).unwrap()).is_err());
    assert_eq!(encode::<Run>(&[]).unwrap(), "xor1.A");
    for invalid in [
        "xor1.AA",
        "xor1.gA",
        "xor1.!",
        "xor1.____________Q",
        "xor1._____________A",
    ] {
        assert!(decode::<Run>(invalid).is_err());
    }
}
