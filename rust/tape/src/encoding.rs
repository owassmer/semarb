//! How the tape writes numbers, strings and digests as bytes, and reads them back. The forms
//! are stated at the head of `segment`. A statement on one of the desk's own channels is
//! written in the same forms.

use crate::record::Digest;

/// What is wrong with the bytes of a header or of an item.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Fault {
    /// It ends before its fields do.
    Short,
    /// Bytes follow its fields.
    Long,
    /// A varint is longer than ten bytes, is 2^64 or more, or is not in its shortest form.
    Varint,
    /// A length is greater than the format allows.
    Length,
    /// A string is not UTF-8.
    Utf8,
    /// A tag or a discriminant with no meaning in its place.
    Tag(u8),
    /// A header that continues from no record states another digest than that of no records.
    Start,
    /// A header's writers or streams are out of order, are named twice, are named for a record
    /// that is not before the segment's first, or a stream's writer is not among the writers.
    Tables,
    /// A record's number would pass 2^64 - 1.
    Number,
    /// Two instants the form states in their order are out of it: a hold that ends, on the
    /// monotonic clock, before it began.
    Order,
}

/// Where a form is written: as its bytes, or only counted. Each form is stated once, by the
/// function that writes it, and the count of its bytes is that function run on a [`Length`].
pub trait Out {
    /// One byte.
    fn put_byte(&mut self, byte: u8);
    /// Bytes, in their order.
    fn put_bytes(&mut self, bytes: &[u8]);
}

impl Out for Vec<u8> {
    fn put_byte(&mut self, byte: u8) {
        self.push(byte);
    }

    fn put_bytes(&mut self, bytes: &[u8]) {
        self.extend_from_slice(bytes);
    }
}

/// How many bytes a form takes, counted without writing them. What a form is written from is
/// held in memory, so the count fits a word.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Length(pub usize);

impl Out for Length {
    fn put_byte(&mut self, _byte: u8) {
        self.0 = self
            .0
            .checked_add(1)
            .expect("a form of what memory holds takes fewer bytes than a word counts");
    }

    fn put_bytes(&mut self, bytes: &[u8]) {
        self.0 = self
            .0
            .checked_add(bytes.len())
            .expect("a form of what memory holds takes fewer bytes than a word counts");
    }
}

/// Write a varint.
pub fn put_varint<O: Out>(out: &mut O, mut value: u64) {
    loop {
        let low = value.to_le_bytes()[0] & 0x7f;
        value >>= 7;
        if value == 0 {
            out.put_byte(low);
            return;
        }
        out.put_byte(low | 0x80);
    }
}

/// Write a string: its length in bytes as a varint, then its UTF-8.
pub fn put_string<O: Out>(out: &mut O, text: &str) {
    let length = u64::try_from(text.len()).expect("a length in memory fits 64 bits");
    put_varint(out, length);
    out.put_bytes(text.as_bytes());
}

/// A varint as its bytes arrive.
pub(crate) struct Varint {
    value: u64,
    bytes: u32,
}

impl Varint {
    pub(crate) fn new() -> Self {
        Varint { value: 0, bytes: 0 }
    }

    /// Take the next byte. The value, once the byte ends the varint.
    pub(crate) fn push(&mut self, byte: u8) -> Result<Option<u64>, Fault> {
        let low = u64::from(byte & 0x7f);
        if self.bytes == 9 && low > 1 {
            return Err(Fault::Varint);
        }
        self.value |= low << (7 * self.bytes);
        self.bytes += 1;
        if byte & 0x80 != 0 {
            return if self.bytes == 10 {
                Err(Fault::Varint)
            } else {
                Ok(None)
            };
        }
        if byte == 0 && self.bytes > 1 {
            return Err(Fault::Varint);
        }
        Ok(Some(self.value))
    }
}

/// The bytes of a header, of an item or of a statement, read from the front.
pub struct In<'a> {
    /// What has not been read yet.
    pub bytes: &'a [u8],
}

impl<'a> In<'a> {
    pub fn byte(&mut self) -> Result<u8, Fault> {
        let (first, rest) = self.bytes.split_first().ok_or(Fault::Short)?;
        self.bytes = rest;
        Ok(*first)
    }

    pub fn varint(&mut self) -> Result<u64, Fault> {
        let mut varint = Varint::new();
        loop {
            if let Some(value) = varint.push(self.byte()?)? {
                return Ok(value);
            }
        }
    }

    /// The next bytes, as many as asked for.
    pub fn take(&mut self, length: usize) -> Result<&'a [u8], Fault> {
        if length > self.bytes.len() {
            return Err(Fault::Short);
        }
        let (taken, rest) = self.bytes.split_at(length);
        self.bytes = rest;
        Ok(taken)
    }

    pub fn string(&mut self) -> Result<String, Fault> {
        let length = self.varint()?;
        // A length that does not fit this machine's memory is longer than what is left.
        let length = usize::try_from(length).map_err(|_| Fault::Short)?;
        String::from_utf8(self.take(length)?.to_vec()).map_err(|_| Fault::Utf8)
    }

    pub fn digest(&mut self) -> Result<Digest, Fault> {
        let mut bytes = [0u8; 32];
        bytes.copy_from_slice(self.take(32)?);
        Ok(Digest(bytes))
    }

    /// That nothing is left.
    pub fn end(&self) -> Result<(), Fault> {
        if self.bytes.is_empty() {
            Ok(())
        } else {
            Err(Fault::Long)
        }
    }

    /// Everything that is left.
    pub fn rest(&mut self) -> &'a [u8] {
        std::mem::take(&mut self.bytes)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn varint_of(value: u64) -> Vec<u8> {
        let mut out = Vec::new();
        put_varint(&mut out, value);
        out
    }

    #[test]
    fn a_varint_is_read_back_and_has_one_form() {
        for value in [
            0,
            1,
            127,
            128,
            300,
            16_383,
            16_384,
            u64::from(u32::MAX),
            u64::MAX - 1,
            u64::MAX,
        ] {
            let bytes = varint_of(value);
            let mut input = In { bytes: &bytes };
            assert_eq!(input.varint(), Ok(value), "{value}");
            assert_eq!(input.end(), Ok(()));
        }
        assert_eq!(varint_of(0), [0x00]);
        assert_eq!(varint_of(u64::MAX).len(), 10);
        assert_eq!(varint_of(u64::MAX).last(), Some(&0x01));
        // A longer form of 1, an eleventh byte, a tenth byte that makes 2^64 or more, and a
        // tenth byte of nothing.
        for bytes in [
            &[0x81, 0x00][..],
            &[
                0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x81, 0x00,
            ],
            &[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x02],
            &[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00],
        ] {
            assert_eq!(In { bytes }.varint(), Err(Fault::Varint), "{bytes:?}");
        }
        assert_eq!(In { bytes: &[0x80] }.varint(), Err(Fault::Short));
    }

    #[test]
    fn a_string_is_its_length_and_its_utf8() {
        let mut out = Vec::new();
        put_string(&mut out, "caf\u{e9}");
        assert_eq!(out, [5, b'c', b'a', b'f', 0xc3, 0xa9]);
        let mut input = In { bytes: &out };
        assert_eq!(input.string().as_deref(), Ok("caf\u{e9}"));
        assert_eq!(input.end(), Ok(()));
        assert_eq!(
            In {
                bytes: &[2, 0xff, 0xfe]
            }
            .string(),
            Err(Fault::Utf8)
        );
        assert_eq!(In { bytes: &[3, b'a'] }.string(), Err(Fault::Short));
        // A length no memory holds is longer than what is left, and nothing is allocated for it.
        let huge = varint_of(u64::MAX);
        assert_eq!(In { bytes: &huge }.string(), Err(Fault::Short));
    }
}
