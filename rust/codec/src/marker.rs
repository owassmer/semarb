//! What the tape holds in a credential's place: its marker, stated once here. `wire` writes it
//! where a credential crosses to the socket, and [`crate::framing`] reads it back to say which key a
//! unit went out under.
//!
//! A credential's marker states its scheme, the version of the credential as its holder names it
//! (never the secret), whether the bytes on the wire confer access beyond one request, their length
//! on the wire, and, where a key pair made the credential, the SHA-256 of that key's
//! SubjectPublicKeyInfo (DER) in lowercase hex: the key's public identity, which anyone holding the
//! public key can check. Its text is `<redacted scheme=S version=V reusable=R wire_len=N>`, with
//! ` spki_sha256=H` before the closing `>` where a key made it. A text is a marker only where every
//! byte of it is the marker's: [`Marker::read`] is the inverse of [`Marker::text`].

use std::fmt::Write as _;

/// A credential's marker.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Marker {
    /// The authentication scheme (e.g. `KALSHI-RSA-PSS`, `PMUS-ED25519`, `FTP-PASS`).
    pub scheme: String,
    /// The version of the credential, as its holder names it.
    pub version: String,
    /// Whether the bytes on the wire confer access beyond one request.
    pub reusable: bool,
    /// The length of the credential's bytes on the wire.
    pub wire_len: usize,
    /// The SHA-256 of the SubjectPublicKeyInfo of the key that made the credential, where a key
    /// pair made it.
    pub spki_sha256: Option<[u8; 32]>,
}

/// Bytes as lowercase hexadecimal.
fn hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        write!(out, "{byte:02x}").expect("writing to a String does not fail");
    }
    out
}

/// The 32 bytes 64 lowercase hexadecimal digits write.
fn digest(text: &[u8]) -> Option<[u8; 32]> {
    let nibble = |byte: u8| match byte {
        b'0'..=b'9' => Some(byte - b'0'),
        b'a'..=b'f' => Some(byte - b'a' + 10),
        _ => None,
    };
    let (pairs, rest) = text.as_chunks::<2>();
    if pairs.len() != 32 || !rest.is_empty() {
        return None;
    }
    let mut out = [0u8; 32];
    for (at, [high, low]) in pairs.iter().enumerate() {
        out[at] = (nibble(*high)? << 4) | nibble(*low)?;
    }
    Some(out)
}

/// The count decimal digits write, where every byte is a digit and the count fits a word.
fn count(digits: &[u8]) -> Option<usize> {
    digits.iter().try_fold(0usize, |count, digit| {
        if !digit.is_ascii_digit() {
            return None;
        }
        count
            .checked_mul(10)?
            .checked_add(usize::from(digit - b'0'))
    })
}

/// A marker's text read from its start: each step takes the bytes it names, or nothing.
struct Cursor<'a> {
    text: &'a [u8],
    at: usize,
}

impl<'a> Cursor<'a> {
    /// The bytes `expected`, here.
    fn literal(&mut self, expected: &[u8]) -> Option<()> {
        let end = self.at.checked_add(expected.len())?;
        if self.text.get(self.at..end)? != expected {
            return None;
        }
        self.at = end;
        Some(())
    }

    /// A value: one or more bytes up to the next space or the closing `>`.
    fn value(&mut self) -> Option<&'a [u8]> {
        let rest = self.text.get(self.at..)?;
        let length = rest
            .iter()
            .take_while(|byte| !matches!(byte, b' ' | b'>'))
            .count();
        if length == 0 {
            return None;
        }
        self.at += length;
        rest.get(..length)
    }
}

impl Marker {
    /// The marker's text, as the tape holds it.
    pub fn text(&self) -> String {
        let mut text = format!(
            "<redacted scheme={} version={} reusable={} wire_len={}",
            self.scheme, self.version, self.reusable, self.wire_len
        );
        if let Some(key) = &self.spki_sha256 {
            text.push_str(" spki_sha256=");
            text.push_str(&hex(key));
        }
        text.push('>');
        text
    }

    /// The marker a text is, read whole, or none: a text is a marker only where it is the text of
    /// the marker read from it.
    pub fn read(text: &[u8]) -> Option<Marker> {
        let mut cursor = Cursor { text, at: 0 };
        cursor.literal(b"<redacted scheme=")?;
        // A value that is not UTF-8 is read lossily, and its marker's text is then not the text
        // read, so it is no marker.
        let scheme = String::from_utf8_lossy(cursor.value()?).into_owned();
        cursor.literal(b" version=")?;
        let version = String::from_utf8_lossy(cursor.value()?).into_owned();
        cursor.literal(b" reusable=")?;
        let reusable = match cursor.value()? {
            b"true" => true,
            b"false" => false,
            _ => return None,
        };
        cursor.literal(b" wire_len=")?;
        let wire_len = count(cursor.value()?)?;
        let spki_sha256 = match cursor.literal(b" spki_sha256=") {
            Some(()) => Some(digest(cursor.value()?)?),
            None => None,
        };
        cursor.literal(b">")?;
        let marker = Marker {
            scheme,
            version,
            reusable,
            wire_len,
            spki_sha256,
        };
        (marker.text().as_bytes() == text).then_some(marker)
    }

    /// The public identity of the key that made the credential, in lowercase hex, where a key pair
    /// made it.
    pub fn key(&self) -> Option<String> {
        self.spki_sha256.as_ref().map(|key| hex(key))
    }
}

/// What the tape holds in the place of a credential a response's head carries: its length on the
/// wire.
pub fn response_credential(wire_len: usize) -> String {
    format!("<redacted-response-credential wire_len={wire_len}>")
}

#[cfg(test)]
mod tests {
    use super::*;

    fn signed() -> Marker {
        Marker {
            scheme: "PMUS-ED25519".to_owned(),
            version: "v2".to_owned(),
            reusable: false,
            wire_len: 88,
            spki_sha256: Some([0xab; 32]),
        }
    }

    /// A marker is read back from its text as itself, with its key where a key made it; and a
    /// text that only begins, ends or is spelled like a marker is none.
    #[test]
    fn a_marker_is_read_back_from_its_text_and_nothing_else_is_one() {
        let signed = signed();
        assert_eq!(
            signed.text(),
            format!(
                "<redacted scheme=PMUS-ED25519 version=v2 reusable=false wire_len=88 spki_sha256={}>",
                "ab".repeat(32)
            )
        );
        assert_eq!(Marker::read(signed.text().as_bytes()), Some(signed.clone()));
        assert_eq!(signed.key(), Some("ab".repeat(32)));
        let secret = Marker {
            spki_sha256: None,
            ..signed.clone()
        };
        assert_eq!(Marker::read(secret.text().as_bytes()), Some(secret.clone()));
        assert_eq!(secret.key(), None);
        let text = signed.text();
        for not_one in [
            format!("{text}x"),
            format!(" {text}"),
            text.replace("wire_len=88", "wire_len=088"),
            text.replace(&"ab".repeat(32), &"AB".repeat(32)),
            text.replace("reusable=false", "reusable=no"),
            text.replace(" version=v2", ""),
            text[..text.len() - 1].to_owned(),
        ] {
            assert_eq!(Marker::read(not_one.as_bytes()), None, "{not_one}");
        }
    }
}
