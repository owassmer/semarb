//! Authorized credential boundary for transport headers and opening lines.
//!
//! A credential value that confers reusable access (or carries a secret/signature) stays inside
//! [`RedactedCredential`]. The socket receives its wire bytes; the tape receives only the
//! authorized representation naming the header/field, its scheme, its scoped credential version,
//! whether it confers reusable access, and the byte length transmitted—never the secret bytes.

use std::fmt;

/// A credential value held inside the transport boundary.
///
/// Its `wire_value` is private to `wire`: `Debug` and tape serialization never expose it.
#[derive(Clone, PartialEq, Eq)]
pub struct RedactedCredential {
    /// Authentication scheme (e.g., `"Bearer"`, `"KALSHI-RSA-PSS"`, `"PMUS-ED25519"`, `"FTP-PASS"`).
    scheme: String,
    /// Scoped credential version or key identifier (never the secret material itself).
    credential_version: String,
    /// Whether the transmitted wire value confers reusable access beyond one request.
    reusable: bool,
    /// The actual bytes placed on the socket. Never written to the tape or formatted in `Debug`.
    wire_value: String,
}

impl RedactedCredential {
    /// Construct a credential bound to its scheme, scoped version, and reusability flag.
    pub fn new(
        scheme: impl Into<String>,
        credential_version: impl Into<String>,
        reusable: bool,
        wire_value: impl Into<String>,
    ) -> Self {
        Self {
            scheme: scheme.into(),
            credential_version: credential_version.into(),
            reusable,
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

    /// The exact wire bytes sent to the socket. Crate-private so callers outside `wire`
    /// cannot accidentally log or re-emit it.
    pub(crate) fn wire_value(&self) -> &str {
        &self.wire_value
    }

    /// Authorized representation recorded on the tape in place of `wire_value`.
    pub fn authorized_marker(&self) -> String {
        format!(
            "<redacted scheme={} version={} reusable={} wire_len={}>",
            self.scheme,
            self.credential_version,
            self.reusable,
            self.wire_value.len()
        )
    }
}

impl fmt::Debug for RedactedCredential {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RedactedCredential")
            .field("scheme", &self.scheme)
            .field("credential_version", &self.credential_version)
            .field("reusable", &self.reusable)
            .field("wire_len", &self.wire_value.len())
            .finish()
    }
}

/// An HTTP/WebSocket header value: either plain text recorded verbatim, or a credential whose
/// secret bytes cross only to the socket while the tape records its authorized representation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HeaderValue {
    Plain(String),
    Secret(RedactedCredential),
}

/// One HTTP/WebSocket request header.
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

    /// Bytes placed on the socket.
    pub(crate) fn wire_value(&self) -> &str {
        match &self.value {
            HeaderValue::Plain(value) => value,
            HeaderValue::Secret(cred) => cred.wire_value(),
        }
    }

    /// Authorized text placed on the tape.
    pub fn tape_value(&self) -> String {
        match &self.value {
            HeaderValue::Plain(value) => value.clone(),
            HeaderValue::Secret(cred) => cred.authorized_marker(),
        }
    }
}

/// Whether an inbound response header carries a reusable credential that must be redacted
/// before entering the tape (`Set-Cookie`, `Authorization`, `Proxy-Authenticate`).
pub fn is_sensitive_response_header(name: &str) -> bool {
    name.eq_ignore_ascii_case("set-cookie")
        || name.eq_ignore_ascii_case("authorization")
        || name.eq_ignore_ascii_case("proxy-authenticate")
}

/// Redact sensitive inbound response header lines (such as `Set-Cookie`) before recording the
/// response head onto the tape, preserving the header name and transmitted byte length.
pub fn redact_response_head(raw_head: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(raw_head.len());
    let mut pos = 0usize;
    let mut first_line = true;
    while pos < raw_head.len() {
        let line_end = find_crlf(raw_head, pos);
        let (line, next_pos, has_crlf) = match line_end {
            Some(idx) => (&raw_head[pos..idx], idx + 2, true),
            None => (&raw_head[pos..], raw_head.len(), false),
        };
        if first_line {
            first_line = false;
            out.extend_from_slice(line);
        } else if let Some(colon) = line.iter().position(|byte| *byte == b':') {
            let name_bytes = &line[..colon];
            let redact = match std::str::from_utf8(name_bytes) {
                Ok(name) => is_sensitive_response_header(name.trim()),
                Err(_) => false,
            };
            if redact {
                let raw_val = &line[colon + 1..];
                let trimmed_len = raw_val
                    .iter()
                    .skip_while(|b| **b == b' ' || **b == b'\t')
                    .count();
                out.extend_from_slice(name_bytes);
                out.extend_from_slice(
                    format!(": <redacted-response-credential wire_len={trimmed_len}>").as_bytes(),
                );
            } else {
                out.extend_from_slice(line);
            }
        } else {
            out.extend_from_slice(line);
        }
        if has_crlf {
            out.extend_from_slice(b"\r\n");
        }
        pos = next_pos;
    }
    out
}

fn find_crlf(bytes: &[u8], start: usize) -> Option<usize> {
    let mut i = start;
    while i + 1 < bytes.len() {
        if bytes[i] == b'\r' && bytes[i + 1] == b'\n' {
            return Some(i);
        }
        i += 1;
    }
    None
}
