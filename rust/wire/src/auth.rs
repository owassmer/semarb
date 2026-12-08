//! The credential boundary: what crosses to the socket, and what the tape holds in its place.
//!
//! A credential (a secret, a signature, a signed token) stays inside [`RedactedCredential`]. The
//! socket receives its bytes; the tape receives its marker, which states its scheme, the version
//! of the credential it is, whether it confers access beyond one request, and its length on the
//! wire. Where a key pair made it, the marker also states the SHA-256 of that key's
//! SubjectPublicKeyInfo: the key's public identity, which anyone holding the public key can
//! check, so the tape says exactly which key a sent unit went out under.
//!
//! A response's head is held to the same boundary: the value of a field that carries a
//! credential reaches the tape as its marker ([`ResponseLines`]).

use std::fmt;
use std::fmt::Write as _;

/// What made a credential.
#[derive(Clone, PartialEq, Eq)]
enum Maker {
    /// The credential is itself a secret: a password, an API key, a key's identifier.
    Secret,
    /// A key pair made it: the SHA-256 of the key's SubjectPublicKeyInfo (DER).
    Key { spki_sha256: [u8; 32] },
}

/// A credential held inside the transport boundary.
///
/// Its bytes reach only the socket: `Debug` and the tape see its marker.
#[derive(Clone, PartialEq, Eq)]
pub struct RedactedCredential {
    /// The authentication scheme (e.g. `KALSHI-RSA-PSS`, `PMUS-ED25519`, `FTP-PASS`).
    scheme: String,
    /// The version of the credential, as its holder names it (never the secret itself).
    credential_version: String,
    /// Whether the bytes on the wire confer access beyond one request.
    reusable: bool,
    maker: Maker,
    /// The bytes placed on the socket.
    wire_value: String,
}

impl RedactedCredential {
    /// A credential that is itself a secret.
    pub fn secret(
        scheme: impl Into<String>,
        credential_version: impl Into<String>,
        reusable: bool,
        wire_value: impl Into<String>,
    ) -> Self {
        Self {
            scheme: scheme.into(),
            credential_version: credential_version.into(),
            reusable,
            maker: Maker::Secret,
            wire_value: wire_value.into(),
        }
    }

    /// A credential a key pair made, named by the SHA-256 of the key's SubjectPublicKeyInfo.
    pub fn signed(
        scheme: impl Into<String>,
        credential_version: impl Into<String>,
        reusable: bool,
        spki_sha256: [u8; 32],
        wire_value: impl Into<String>,
    ) -> Self {
        Self {
            scheme: scheme.into(),
            credential_version: credential_version.into(),
            reusable,
            maker: Maker::Key { spki_sha256 },
            wire_value: wire_value.into(),
        }
    }

    pub fn scheme(&self) -> &str {
        &self.scheme
    }

    pub fn credential_version(&self) -> &str {
        &self.credential_version
    }

    pub fn reusable(&self) -> bool {
        self.reusable
    }

    /// The bytes sent to the socket. Private to `wire`, so nothing outside it can log or send
    /// them elsewhere.
    pub(crate) fn wire_value(&self) -> &str {
        &self.wire_value
    }

    /// What the tape holds in the credential's place.
    pub fn authorized_marker(&self) -> String {
        let mut marker = format!(
            "<redacted scheme={} version={} reusable={} wire_len={}",
            self.scheme,
            self.credential_version,
            self.reusable,
            self.wire_value.len()
        );
        match &self.maker {
            Maker::Secret => {}
            Maker::Key { spki_sha256 } => {
                marker.push_str(" spki_sha256=");
                marker.push_str(&hex(spki_sha256));
            }
        }
        marker.push('>');
        marker
    }
}

impl fmt::Debug for RedactedCredential {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.authorized_marker())
    }
}

/// Bytes as lowercase hexadecimal.
pub(crate) fn hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        write!(out, "{byte:02x}").expect("writing to a String does not fail");
    }
    out
}

/// A request header's value: text the tape holds as written, or a credential whose bytes cross
/// only to the socket while the tape holds its marker.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HeaderValue {
    Plain(String),
    Secret(RedactedCredential),
}

/// One request header field.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Header {
    pub name: String,
    pub value: HeaderValue,
}

impl Header {
    pub fn plain(name: impl Into<String>, value: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            value: HeaderValue::Plain(value.into()),
        }
    }

    pub fn secret(name: impl Into<String>, credential: RedactedCredential) -> Self {
        Self {
            name: name.into(),
            value: HeaderValue::Secret(credential),
        }
    }

    /// The value placed on the socket.
    pub(crate) fn wire_value(&self) -> &str {
        match &self.value {
            HeaderValue::Plain(value) => value,
            HeaderValue::Secret(credential) => credential.wire_value(),
        }
    }

    /// The value placed on the tape.
    pub fn tape_value(&self) -> String {
        match &self.value {
            HeaderValue::Plain(value) => value.clone(),
            HeaderValue::Secret(credential) => credential.authorized_marker(),
        }
    }
}

/// The response fields whose values are credentials, by their whole names, compared without
/// regard to case (RFC 9110 section 5.1).
const SENSITIVE_RESPONSE_FIELDS: [&str; 3] = ["set-cookie", "authorization", "proxy-authenticate"];

fn is_sensitive_field(name: &[u8]) -> bool {
    SENSITIVE_RESPONSE_FIELDS
        .iter()
        .any(|sensitive| name.eq_ignore_ascii_case(sensitive.as_bytes()))
}

/// A line's content and its ending: CRLF, or a bare LF, which a recipient may take as a line's
/// end (RFC 9112 section 2.2). A line with neither has no ending.
pub(crate) fn line_ending(line: &[u8]) -> (&[u8], &[u8]) {
    let content = match line {
        [content @ .., b'\r', b'\n'] | [content @ .., b'\n'] => content,
        content => content,
    };
    (content, &line[content.len()..])
}

/// A field line's name: the bytes before its colon, where it has one (RFC 9112 section 5).
fn field_name(content: &[u8]) -> Option<&[u8]> {
    let mut halves = content.splitn(2, |byte| *byte == b':');
    let name = halves.next()?;
    halves.next().map(|_| name)
}

/// A value without the whitespace before it (OWS, RFC 9110 section 5.6.3).
fn without_leading_whitespace(value: &[u8]) -> &[u8] {
    let leading = value
        .iter()
        .take_while(|byte| matches!(byte, b' ' | b'\t'))
        .count();
    &value[leading..]
}

/// The lines of a response head, or of a trailer section, as the tape holds them: each line as
/// it arrived, except that the value of a field whose name is sensitive, and every line that
/// continues it (obsolete line folding, RFC 9112 section 5.2), is its marker, which keeps the
/// value's length.
pub(crate) struct ResponseLines {
    /// The next line is the status line.
    status_line: bool,
    /// The field the last line belonged to is sensitive.
    sensitive: bool,
}

impl ResponseLines {
    /// The lines of a head, the status line first.
    pub(crate) fn head() -> Self {
        Self {
            status_line: true,
            sensitive: false,
        }
    }

    /// The lines of a trailer section, every one a field line.
    pub(crate) fn trailers() -> Self {
        Self {
            status_line: false,
            sensitive: false,
        }
    }

    /// One line, through its ending, as the tape holds it.
    pub(crate) fn on_tape(&mut self, line: &[u8]) -> Vec<u8> {
        if self.status_line {
            self.status_line = false;
            return line.to_vec();
        }
        let (content, ending) = line_ending(line);
        let continues = matches!(content.first(), Some(b' ' | b'\t'));
        if !continues {
            self.sensitive = field_name(content).is_some_and(is_sensitive_field);
        }
        if !self.sensitive {
            return line.to_vec();
        }
        let mut tape = Vec::with_capacity(line.len());
        let value = if continues {
            tape.push(b' ');
            without_leading_whitespace(content)
        } else {
            let name = field_name(content).expect("a sensitive line is a field line");
            tape.extend_from_slice(name);
            tape.extend_from_slice(b": ");
            without_leading_whitespace(&content[name.len() + 1..])
        };
        tape.extend_from_slice(
            format!("<redacted-response-credential wire_len={}>", value.len()).as_bytes(),
        );
        tape.extend_from_slice(ending);
        tape
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_sensitive_field_and_its_continuation_reach_the_tape_as_markers() {
        let mut lines = ResponseLines::head();
        assert_eq!(
            lines.on_tape(b"HTTP/1.1 200 OK\r\n"),
            b"HTTP/1.1 200 OK\r\n"
        );
        assert_eq!(
            lines.on_tape(b"Set-Cookie:  sid=abc\r\n"),
            b"Set-Cookie: <redacted-response-credential wire_len=7>\r\n"
        );
        assert_eq!(
            lines.on_tape(b" more\n"),
            b" <redacted-response-credential wire_len=4>\n"
        );
        assert_eq!(
            lines.on_tape(b"Content-Length: 2\r\n"),
            b"Content-Length: 2\r\n"
        );
        assert_eq!(lines.on_tape(b"\r\n"), b"\r\n");
        // A name is compared whole: a field whose name only begins like a sensitive one is not.
        let mut trailers = ResponseLines::trailers();
        assert_eq!(
            trailers.on_tape(b"Set-Cookies: x\r\n"),
            b"Set-Cookies: x\r\n"
        );
    }

    #[test]
    fn a_marker_states_the_key_that_made_the_credential() {
        let secret = RedactedCredential::secret("FTP-PASS", "v1", true, "hunter2");
        assert_eq!(
            secret.authorized_marker(),
            "<redacted scheme=FTP-PASS version=v1 reusable=true wire_len=7>"
        );
        let signed = RedactedCredential::signed("PMUS-ED25519", "v2", false, [0xab; 32], "sig");
        assert_eq!(
            signed.authorized_marker(),
            format!(
                "<redacted scheme=PMUS-ED25519 version=v2 reusable=false wire_len=3 \
                 spki_sha256={}>",
                "ab".repeat(32)
            )
        );
        assert_eq!(format!("{signed:?}"), signed.authorized_marker());
    }
}
